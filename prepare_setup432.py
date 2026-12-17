#!/usr/bin/env python3
"""Prepare Lean 4.32 --setup import artifacts without invoking Lean or Lake.

This changes artifact discovery only. It does not override the source imports,
change trust settings, modify oleans, or omit requested private/IR data.

The import propagation follows Lean.Environment.importModulesCore (4.36.0),
and the artifact format is Lean.Setup.ModuleSetup / ImportArtifacts. Lake uses
the same mechanism in Lake.Build.Module.fetchTransImportArts. With no --setup,
Lean's fallback maps all .olean parts even for ordinary modern imports.

Source headers are parsed as Lake does, with nested comments, modifiers and
the implicit ordinary + meta Init imports. If the matching compiled .ilean
exists, its declared direct imports are checked against the source. We do not
attempt to deserialize the private binary .olean representation.

Reusable API:
    resolver = SetupResolver(source_roots, olean_roots)
    setup, report = resolver.prepare(module_name, source_path=optional_path)
    # write setup as JSON, then pass --setup <path> to the existing lean command

The resolver caches only header metadata, not imported proof objects, and
invalidates cached records when the source or .ilean changes.
"""
from __future__ import annotations

import argparse
from collections import deque
from dataclasses import dataclass
import json
import os
from pathlib import Path
import threading
from typing import Iterable


@dataclass(frozen=True)
class Import:
    module: str
    is_exported: bool = True
    is_meta: bool = False
    import_all: bool = False


@dataclass(frozen=True)
class Header:
    is_module: bool
    prelude: bool
    declared_imports: tuple[Import, ...]

    @property
    def imports(self) -> tuple[Import, ...]:
        implicit = () if self.prelude else (Import("Init"), Import("Init", is_meta=True))
        return implicit + self.declared_imports


class HeaderError(ValueError):
    pass


class _HeaderParser:
    def __init__(self, text: str, path: str):
        self.text, self.path, self.pos = text, path, 0

    def whitespace(self) -> None:
        s = self.text
        while self.pos < len(s):
            if s[self.pos].isspace() or (self.pos == 0 and s[self.pos] == "\ufeff"):
                self.pos += 1
            elif s.startswith("--", self.pos):
                end = s.find("\n", self.pos)
                self.pos = len(s) if end < 0 else end + 1
            elif s.startswith("/-", self.pos) and not s.startswith(("/--", "/-!"), self.pos):
                depth = 1
                self.pos += 2
                while depth:
                    if self.pos >= len(s):
                        raise HeaderError(f"{self.path}: unterminated header comment")
                    if s.startswith("/-", self.pos):
                        depth += 1
                        self.pos += 2
                    elif s.startswith("-/", self.pos):
                        depth -= 1
                        self.pos += 2
                    else:
                        self.pos += 1
            else:
                return

    def keyword(self, word: str) -> bool:
        self.whitespace()
        end = self.pos + len(word)
        if not self.text.startswith(word, self.pos):
            return False
        if end < len(self.text) and (self.text[end].isalnum() or self.text[end] in "_'!?"):
            return False
        self.pos = end
        self.whitespace()
        return True

    def identifier(self) -> str:
        s, parts = self.text, []
        while True:
            start = self.pos
            if self.pos < len(s) and s[self.pos] == "«":
                end = s.find("»", self.pos + 1)
                if end < 0:
                    raise HeaderError(f"{self.path}: unterminated escaped module identifier")
                parts.append(s[self.pos:end + 1])
                self.pos = end + 1
            elif self.pos < len(s) and (s[self.pos].isalpha() or s[self.pos] == "_"):
                self.pos += 1
                while self.pos < len(s) and (s[self.pos].isalnum() or s[self.pos] in "_'!?"):
                    self.pos += 1
                parts.append(s[start:self.pos])
            else:
                raise HeaderError(f"{self.path}: expected module identifier at character {self.pos}")
            if self.pos >= len(s) or s[self.pos] != ".":
                break
            self.pos += 1
        self.whitespace()
        return ".".join(parts)

    def parse(self) -> Header:
        modern = self.keyword("module")
        prelude = self.keyword("prelude")
        imports = []
        while True:
            self.whitespace()
            saved = self.pos
            public = self.keyword("public")
            meta = self.keyword("meta")
            if not self.keyword("import"):
                self.pos = saved
                break
            all_ = self.keyword("all")
            if not modern and (public or meta or all_):
                raise HeaderError(f"{self.path}: import modifier without module header")
            if public and all_:
                raise HeaderError(f"{self.path}: public import all is not a valid Lean import")
            name = self.identifier()
            imports.append(Import(name, public or not modern, meta, all_))
        return Header(modern, prelude, tuple(imports))


def parse_header(path: Path | str) -> Header:
    path = Path(path)
    return _HeaderParser(path.read_text(encoding="utf-8"), str(path)).parse()


def _relative_module_path(name: str, suffix: str) -> Path:
    # Retain dots inside escaped name components instead of splitting them.
    parts, part, quoted = [], [], False
    for c in name:
        if c == "«":
            quoted = True
        elif c == "»":
            quoted = False
        elif c == "." and not quoted:
            parts.append("".join(part))
            part = []
        else:
            part.append(c)
    parts.append("".join(part))
    if quoted or not all(parts) or any(p in (".", "..") or "/" in p or "\\" in p for p in parts):
        raise HeaderError(f"unsupported or invalid module name: {name!r}")
    return Path(*parts[:-1], parts[-1] + suffix)


@dataclass(frozen=True)
class Need:
    data: bool = False
    all: bool = False
    meta: bool = False

    @property
    def ir(self) -> bool:
        return self.all or self.meta

    def union(self, other: Need) -> Need:
        return Need(self.data or other.data, self.all or other.all, self.meta or other.meta)


class SetupResolver:
    def __init__(self, source_roots: Iterable[Path], olean_roots: Iterable[Path],
                 *, cross_check_ilean: bool = True):
        self.source_roots = tuple(Path(p).resolve() for p in source_roots)
        self.olean_roots = tuple(Path(p).resolve() for p in olean_roots)
        self.cross_check_ilean = cross_check_ilean
        self._headers: dict[str, tuple[tuple, Header, bool]] = {}
        self._source_paths: dict[str, Path] = {}
        self._olean_paths: dict[str, Path] = {}
        self._companion_paths: dict[tuple[str, str], Path] = {}
        self._lock = threading.RLock()

    def _find(self, name: str, suffix: str, roots: tuple[Path, ...]) -> Path:
        relative = _relative_module_path(name, suffix)
        for root in roots:
            path = root / relative
            if path.is_file():
                return path
        raise FileNotFoundError(f"cannot resolve {name}{suffix} in: " + os.pathsep.join(map(str, roots)))

    def source(self, name: str) -> Path:
        if name not in self._source_paths:
            self._source_paths[name] = self._find(name, ".lean", self.source_roots)
        return self._source_paths[name]

    def olean(self, name: str) -> Path:
        # Artifacts can appear while a dependency build proceeds.
        if name not in self._olean_paths or not self._olean_paths[name].is_file():
            self._olean_paths[name] = self._find(name, ".olean", self.olean_roots)
        return self._olean_paths[name]

    def companion(self, name: str, suffix: str) -> Path:
        """Resolve a companion independently of the chosen public olean.

        A byte-verified public or public-plus-IR cache can precede the original
        roots. Any unstaged companion, including metadata and private/server
        parts, remains available from its original location.
        """
        key = (name, suffix)
        if key not in self._companion_paths or not self._companion_paths[key].is_file():
            self._companion_paths[key] = self._find(name, suffix, self.olean_roots)
        return self._companion_paths[key]

    def header(self, name: str, *, root_path: Path | None = None) -> Header:
        path = Path(root_path).resolve() if root_path else self.source(name)
        ilean = None
        if self.cross_check_ilean and root_path is None:
            try:
                candidate = self.companion(name, ".ilean")
                if candidate.is_file():
                    ilean = candidate
            except FileNotFoundError:
                pass
        st = path.stat()
        key = (str(path), st.st_mtime_ns, st.st_size)
        if ilean is not None:
            ist = ilean.stat()
            key += (str(ilean), ist.st_mtime_ns, ist.st_size)
        cached = self._headers.get(name)
        if cached and cached[0] == key:
            return cached[1]
        header = parse_header(path)
        checked = False
        if ilean is not None:
            compiled = json.loads(ilean.read_text(encoding="utf-8"))
            if compiled.get("module") != name:
                raise HeaderError(f"{ilean}: module name mismatch for {name}")
            raw = compiled.get("directImports")
            if not isinstance(raw, list) or any(not isinstance(i, list) or len(i) != 4 for i in raw):
                raise HeaderError(f"{ilean}: unsupported directImports metadata")
            imports = tuple(Import(i[0], not i[1], i[3], i[2]) for i in raw)
            if imports != header.declared_imports:
                raise HeaderError(f"{name}: source imports disagree with compiled .ilean metadata")
            checked = True
        self._headers[name] = (key, header, checked)
        return header

    def resolve_import_graph(self, module_name: str, *, source_path: Path | None = None) -> dict[str, Need]:
        """Return the least fixed point of Lean 4.32 import-data/IR requirements."""
        root = self.header(module_name, root_path=source_path)
        legacy = not root.is_module
        states: dict[str, Need] = {}
        work: deque[tuple[Import, Need]] = deque((i, Need(True, True, False)) for i in root.imports)
        while work:
            edge, parent = work.popleft()
            data = parent.data and (edge.is_exported or parent.all)
            all_ = legacy or (parent.all and edge.import_all)
            meta = parent.meta or (data and edge.is_meta)
            need = Need(data, all_, meta)
            if not (need.data or need.ir):
                continue
            previous = states.get(edge.module, Need())
            joined = previous.union(need)
            if edge.module in states and joined == previous:
                continue
            states[edge.module] = joined
            header = self.header(edge.module)
            if not legacy and not header.is_module:
                raise HeaderError(f"modern module {module_name} reaches non-module {edge.module}")
            work.extend((child, joined) for child in header.imports)
        return states

    def prepare(self, module_name: str, *, source_path: Path | None = None) -> tuple[dict, dict]:
        with self._lock:
            root = self.header(module_name, root_path=source_path)
            graph = self.resolve_import_graph(module_name, source_path=source_path)
            artifacts, private_names, ir_names = {}, [], []
            selected_bytes = eager_bytes = ir_bytes = 0
            checked = 0
            for name, need in sorted(graph.items()):
                public = self.olean(name)
                # Companion paths need not be adjacent to a staged public olean.
                try:
                    server = self.companion(name, ".olean.server")
                except FileNotFoundError:
                    server = None
                try:
                    private = self.companion(name, ".olean.private")
                except FileNotFoundError:
                    private = None
                header = self.header(name)
                parts = [public]
                if need.all and header.is_module:
                    if server is None or private is None:
                        raise FileNotFoundError(f"private import requires original server/private parts for {name}")
                    parts.extend([server, private])
                    private_names.append(name)
                ir_parts = []
                if need.ir and header.is_module:
                    ir_parts = [self.companion(name, ".ir")]
                    ir_names.append(name)
                for path in parts + ir_parts:
                    if not path.is_file():
                        raise FileNotFoundError(f"required artifact for {name}: {path}")
                # The importer itself decides whether this module's data or IR is activated.
                artifacts[name] = [str(public)] + ([str(ir_parts[0])] + list(map(str, parts[1:])) if ir_parts else [])
                if need.data:
                    selected_bytes += sum(p.stat().st_size for p in parts)
                    eager_bytes += sum(p.stat().st_size for p in (public, server, private)
                                       if p is not None and p.is_file())
                ir_bytes += sum(p.stat().st_size for p in ir_parts)
                checked += int(self._headers[name][2])
            setup = {"name": module_name, "isModule": root.is_module, "importArts": artifacts,
                     "options": {}, "dynlibs": [], "plugins": []}
            # Deliberately omit imports and package: preserve the source header and direct-CLI scope.
            report = {"module": module_name, "isModule": root.is_module, "modules": len(graph),
                      "compiledIleanHeadersChecked": checked, "privateModules": private_names,
                      "irModules": ir_names, "selectedOleanBytes": selected_bytes,
                      "fallbackOleanBytes": eager_bytes, "selectedIRBytes": ir_bytes,
                      "sourceRoots": list(map(str, self.source_roots)),
                      "oleanRoots": list(map(str, self.olean_roots))}
            return setup, report


def prepare_setup(module_name: str, *, source_roots: Iterable[Path], olean_roots: Iterable[Path],
                  source_path: Path | None = None) -> tuple[dict, dict]:
    return SetupResolver(source_roots, olean_roots).prepare(module_name, source_path=source_path)


def default_roots(project: Path, mathlib: Path, lean_root: Path,
                  olean_root: Path, artifact_cache: Path | None = None) -> tuple[list[Path], list[Path]]:
    packages = sorted((mathlib / ".lake/packages").glob("*"))
    sources = [project, project / "lee-bridge", project / "lee-bridge/lee", mathlib]
    sources += [p for p in packages if p.is_dir()]
    sources += [lean_root / "src/lean", lean_root / "src/lean/lake"]
    oleans = [olean_root]
    if artifact_cache is not None:
        oleans.append(artifact_cache)
    oleans.append(mathlib / ".lake/build/lib/lean")
    oleans += [p / ".lake/build/lib/lean" for p in packages if p.is_dir()]
    oleans += [lean_root / "lib/lean"]
    return sources, oleans


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("module")
    ap.add_argument("--project", type=Path, default=Path(__file__).resolve().parents[1])
    ap.add_argument("--mathlib", type=Path, required=True)
    ap.add_argument("--lean-root", type=Path, required=True)
    ap.add_argument("--olean-root", type=Path)
    ap.add_argument("--artifact-cache", type=Path)
    ap.add_argument("--source", type=Path)
    ap.add_argument("--output", type=Path, required=True)
    args = ap.parse_args()
    out = args.olean_root or args.project / "verification/build/lib/lean"
    sources, oleans = default_roots(args.project, args.mathlib, args.lean_root, out, args.artifact_cache)
    setup, report = prepare_setup(args.module, source_roots=sources, olean_roots=oleans,
                                  source_path=args.source)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(setup, separators=(",", ":")) + "\n")
    args.output.with_suffix(".report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items()
                      if k not in ("privateModules", "irModules", "sourceRoots", "oleanRoots")}, indent=2))


if __name__ == "__main__":
    main()
