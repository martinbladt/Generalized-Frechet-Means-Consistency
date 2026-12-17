"""Offline verification of the Lean formalisation of
"Uniform Consistency of Generalized Frechet Means" (Aveni, Bladt, Mukherjee).

    python3 verify.py                 check the evidence shipped in evidence/ (no Lean needed)
    python3 verify.py BUILD_DIR       check a fresh replay made by replay.py and compare it with evidence/
    (bash check.sh runs this script; see README.md)
    python3 verify.py --axioms NAME   print the recorded transitive axioms of one declaration

Run without -O (the checks are assertions).  Python 3.9 or newer.

What it checks, in this order
  1. every source in src/ has a compilation receipt and log in evidence/; the receipt records return code 0, the
     SHA-256 of the source and of the log, and the imports found in the source header;
  2. no source contains `sorry`, an `axiom` declaration, `native_decide` or `Lean.ofReduceBool`;
  3. every audit module (src/PHI1Paper/Audits/) ends its log with PHI1_CONTINUATION_AUDIT_PASSED, prints no error, and every
     declaration it lists depends only on the axioms in its own allow-list (read from the audit source); the audits
     together cover every mathematical module (a pure meta-program, which only generates theorems that are audited
     where they are stated, is the one exception);
  4. over all audit logs: the set of axioms of each declaration is consistent, `sorryAx` never occurs, and
     `Classical.choice` occurs only in the modules named in statements.json;
  5. every Lean declaration named in statements.json is an audited declaration with the recorded axioms, lies in the
     stated file at the stated line, and its text is reproduced verbatim in STATEMENTS.md;
  6. Check.lean lists exactly the declarations of the numbered statements of statements.json, expected_output.txt
     gives for each of them the axioms recorded by the audits (never sorryAx, and no Classical.choice outside the
     twins `PHI1Classical.*` and the Mathlib forms), and the table of README.md names the same declarations and files;
  7. SHA256SUMS (all files except README.md and SHA256SUMS itself).
With BUILD_DIR the same receipt and audit checks are applied to the fresh build, and its axiom records are compared with
those of evidence/.  Nothing here recompiles Lean; see README.md for the replay."""
import sys, json, hashlib, re, collections
from pathlib import Path

assert __debug__, 'run without -O'
R = Path(__file__).resolve().parent
SRC, EVI = R / 'src', R / 'evidence'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
TRIPLE = {'propext', 'Quot.sound', 'Classical.choice'}


def modules():
    return {'.'.join(f.relative_to(SRC).with_suffix('').parts): f for f in SRC.rglob('*.lean')}


def strip_comments(t):
    out, i, n, depth = [], 0, len(t), 0
    while i < n:
        if t.startswith('/-', i):
            depth += 1; i += 2
        elif depth and t.startswith('-/', i):
            depth -= 1; i += 2
        elif depth:
            i += 1
        elif t.startswith('--', i):
            j = t.find('\n', i); i = n if j < 0 else j
        else:
            out.append(t[i]); i += 1
    return ''.join(out)


IMP = re.compile(r'^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)\s*$', re.M)


def parse_audit_source(path):
    """allow-list of an audit module: the first #[...] after `runAudit`."""
    t = path.read_text(encoding='utf8')
    m = re.search(r'runAudit\s*#\[([^\]]*)\]', t)
    assert m, path
    return set(re.findall(r'`([A-Za-z0-9_.]+)', m.group(1)))


def read_audit(log, name, allowed):
    """returns (origins, endpoints, modules); origins: decl -> (module, axioms)."""
    origins, endpoints, mods, ok = {}, {}, {}, False
    with log.open(encoding='utf8', errors='replace') as f:
        for line in f:
            key, _, val = line.rstrip('\n').partition(' ')
            if key in ('ORIGIN_DECLARATION_JSON', 'ENDPOINT_JSON'):
                x = json.loads(val)
                ax = set(x['axioms'])
                assert ax <= allowed, (name, x['declaration'], sorted(ax - allowed))
                if key == 'ENDPOINT_JSON':
                    endpoints[x['declaration']] = tuple(sorted(ax))
                else:
                    assert x['declaration'] not in origins, (name, 'duplicate', x['declaration'])
                    origins[x['declaration']] = (x['source_module'], tuple(sorted(ax)))
            elif key == 'ORIGIN_MODULE_JSON':
                x = json.loads(val)
                assert x['source_module'] not in mods
                mods[x['source_module']] = x['declaration_count']
            elif key == 'PHI1_CONTINUATION_AUDIT_PASSED':
                assert val == name, (name, val)
                ok = True
            assert 'Forbidden transitive axiom' not in line and 'error:' not in line, (name, line[:200])
    assert ok, (name, 'no PHI1_CONTINUATION_AUDIT_PASSED line')
    assert collections.Counter(v[0] for v in origins.values()) == collections.Counter(mods), (name, 'module counts')
    return origins, endpoints, mods


def check_tree(root, mods, live=False):
    """receipts/logs of one evidence directory (or fresh build); returns {audit name: parsed audit}"""
    rec_names = {p.stem for p in (root / 'receipt').glob('*.json')}
    log_names = {p.stem for p in (root / 'log').glob('*.log')}
    assert rec_names == set(mods) == log_names, (sorted(set(mods) ^ rec_names)[:5], sorted(set(mods) ^ log_names)[:5])
    for m, f in mods.items():
        r = json.loads((root / 'receipt' / (m + '.json')).read_text())
        assert r['module'] == m and r['code'] == 0, m
        assert r['source'] == sha(f), ('source changed since it was compiled', m)
        assert r['log'] == sha(root / 'log' / (m + '.log')), ('log changed', m)
        imps = sorted(i for i in set(IMP.findall(f.read_text(encoding='utf8'))) if i in mods)
        assert r['imports'] == imps, ('imports differ', m)
        assert isinstance(r['olean'], str) and len(r['olean']) == 64, m
        if live:
            o = (root / 'lib' / Path(*m.split('.'))).with_suffix('.olean')
            assert sha(o) == r['olean'], ('olean hash', m)
    audits = {}
    for m, f in mods.items():
        if not m.startswith('PHI1Paper.Audits.'):
            continue
        allowed = parse_audit_source(f)
        assert allowed <= TRIPLE and 'sorryAx' not in allowed, (m, allowed)
        audits[m] = (allowed,) + read_audit(root / 'log' / (m + '.log'), m, allowed)
    return audits


def check_sources(mods):
    for m, f in mods.items():
        t = strip_comments(f.read_text(encoding='utf8'))
        assert not re.search(r'\bsorry\b', t), ('sorry in', m)
        assert not re.search(r'^\s*(?:private\s+|protected\s+)?axiom\b', t, re.M), ('axiom declaration in', m)
        assert 'native_decide' not in t and 'ofReduceBool' not in t, ('native code in', m)


def merge(audits):
    allo, ends = {}, {}
    for name, (allowed, origins, endpoints, mods) in audits.items():
        for d, (mod, ax) in origins.items():
            # a few generated equation lemmas are produced in several modules: same axioms, other module name
            assert allo.setdefault(d, ax) == ax, ('different axiom sets for', d)
        for d, ax in endpoints.items():
            assert ends.setdefault(d, ax) == ax, ('different axiom sets for endpoint', d)
    return allo, ends


def short(n):
    for p in ['PHI1Classical.PhiMeans.ChoiceFree.PHI1.', 'PhiMeans.ChoiceFree.PHI1.', 'PhiMeans.ChoiceFree.', 'PHI1Paper.']:
        if n.startswith(p):
            return (p.split('.')[0] == 'PHI1Classical' and 'PHI1Classical.' or '') + n[len(p):]
    return n


def check_statements(stm, allo, mods, n_audits):
    """Check.lean, expected_output.txt and the table of README.md against statements.json and the audits."""
    numbered = [r for r in stm['rows'] if r['paper'] != 'Other']
    decls = [e for r in numbered for e in r['declarations']]
    chk = (R / 'Check.lean').read_text(encoding='utf8')
    names = re.findall(r'^#print axioms (\S+)', chk, re.M)
    assert names == [e['name'] for e in decls], 'Check.lean does not list the declarations of statements.json'
    imps = re.findall(r'^import (\S+)', chk, re.M)
    assert sorted(imps) == sorted({e['module'] for e in decls}) and all(i in mods for i in imps), 'imports of Check.lean'
    exp = (R / 'expected_output.txt').read_text(encoding='utf8').splitlines()
    parsed = [re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", l) for l in exp]
    assert all(parsed) and [m.group(1) for m in parsed] == names, 'expected_output.txt'
    n_free = 0
    for m, e in zip(parsed, decls):
        ax = tuple(sorted(a.strip() for a in m.group(2).split(',')))
        assert ax == allo[e['name']], ('expected_output.txt differs from the audit', e['name'], ax, allo[e['name']])
        assert 'sorryAx' not in ax and set(ax) <= TRIPLE
        if e['role'] is None:
            assert 'Classical.choice' not in ax, e['name']
        if 'Classical.choice' not in ax:
            n_free += 1
    for r in numbered:                       # a twin is PHI1Classical. + the full name of its choice-free theorem
        main = [e['name'] for e in r['declarations'] if e['role'] is None]
        for e in r['declarations']:
            if e['role'] == 'wrapper':
                assert e['name'][len('PHI1Classical.'):] in main, e['name']
    readme = (R / 'README.md').read_text(encoding='utf8')
    rows = {}
    for l in readme.splitlines():
        c = [x.strip() for x in l.strip().strip('|').split(' | ')] if l.startswith('| ') else []
        if len(c) == 3:
            rows[c[0]] = c
    assert set(rows) >= {r['paper'] for r in numbered}
    for r in numbered:
        _, cell, files = rows[r['paper']]
        head, _, ml = cell.partition('; Mathlib: ')
        main = [e for e in r['declarations'] if e['role'] is None]
        wr = {e['name'][len('PHI1Classical.'):] for e in r['declarations'] if e['role'] == 'wrapper'}
        want = ['`%s`%s' % (short(e['name']), '\u2020' if e['name'] in wr else '') for e in main]
        assert head.split(', ') == want, ('README table, Lean column', r['paper'], head, want)
        wml = ['`%s`' % short(e['name']) for e in r['declarations'] if e['role'] in ('mathlib', 'mathlib_hr')]
        assert (ml.split(', ') if ml else []) == wml, ('README table, Mathlib forms', r['paper'])
        wf = []
        for e in main:
            f = '`%s`' % e['file'][len('src/'):]
            if f not in wf:
                wf.append(f)
        assert files.split(', ') == wf, ('README table, files', r['paper'])
    for s in ['%d Lean files' % len(mods), '%d audit modules' % n_audits, 'all %s declarations' % format(len(allo), ','),
              'the %d Lean statements' % len(names),
              'OK: all %d statements of Check.lean are proved; %d of them depend only on propext and Quot.sound.' % (len(names), n_free)]:
        assert s in readme, ('README.md does not say', s)
    return len(names), n_free


def main():
    args = sys.argv[1:]
    mods = modules()
    stm = json.loads((R / 'statements.json').read_text(encoding='utf8'))
    if args[:1] == ['--axioms']:
        name = args[1]
        for p in sorted((EVI / 'log').glob('PHI1Paper.Audits.*.log')):
            for line in p.open(encoding='utf8', errors='replace'):
                if line.startswith(('ORIGIN_DECLARATION_JSON ', 'ENDPOINT_JSON ')):
                    x = json.loads(line.split(' ', 1)[1])
                    if x['declaration'] == name:
                        print(name, x.get('source_module', ''), x['axioms'])
                        return
        raise SystemExit('not an audited declaration: ' + name)
    assert len(args) <= 1
    print('modules', len(mods))
    check_sources(mods)
    print('PASS 2  no sorry, axiom declaration, native_decide in', len(mods), 'sources')
    audits = check_tree(EVI, mods)
    print('PASS 1  receipts and logs of', len(mods), 'modules; audits', len(audits))
    meta = {m for m, f in mods.items() if 'public meta section' in f.read_text(encoding='utf8')}
    math = {m for m in mods if '.Audits.' not in m and m not in meta}
    covered = set()
    for allowed, origins, endpoints, ms in audits.values():
        covered |= set(ms)
    assert math <= covered, ('modules not covered by any audit', sorted(math - covered)[:5])
    print('PASS 3  all', len(audits), 'audits passed; they cover all', len(math), 'mathematical modules (not the meta-program(s) %s, whose output is audited in the module that uses it)' % ', '.join(sorted(meta)))
    allo, ends = merge(audits)
    hist = collections.Counter(allo.values())
    assert not any('sorryAx' in ax for ax in allo.values())
    # Classical.choice only in the declared modules
    declared = set(stm['axiom_summary']['choice_modules'])
    seen = {v[0] for a in audits.values() for v in a[1].values() if 'Classical.choice' in v[1]}
    assert seen == declared, ('Classical.choice in unexpected modules', sorted(seen ^ declared))
    summ = stm['axiom_summary']
    choice_audited = set()
    for a_name, a in audits.items():
        if 'Classical.choice' in a[0]:
            choice_audited |= set(a[3])
    assert choice_audited == declared, ('audits that allow Classical.choice cover other modules', sorted(choice_audited ^ declared))
    assert len(allo) == summ['declarations'], (len(allo), summ['declarations'])
    assert sum(1 for ax in allo.values() if 'Classical.choice' in ax) == summ['with_choice']
    for k, v in summ['histogram'].items():
        assert hist[tuple(sorted(k.split('+'))) if k != 'none' else ()] == v, k
    print('PASS 4  %d audited declarations; Classical.choice in %d of them (modules: %s); no sorryAx'
          % (len(allo), summ['with_choice'], ', '.join(sorted(declared))))
    readme = (R / 'STATEMENTS.md').read_text(encoding='utf8')
    n = 0
    for row in stm['rows']:
        for e in row['declarations']:
            n += 1
            d = e['name']
            assert d in allo, ('not an audited declaration', d)
            assert list(allo[d]) == e['axioms'], ('axioms differ', d, allo[d], e['axioms'])
            p = R / e['file']
            assert p.is_file() and e['file'].startswith('src/'), p
            lines = p.read_text(encoding='utf8').split('\n')
            text = '\n'.join(lines[e['start'] - 1:e['end']]) + ('\n  -- … (cut)' if e['cut'] else '')
            assert text == e['text'], ('source text differs', d)
            assert re.search(r'\b(?:theorem|lemma|def|abbrev|structure|class|instance|inductive)\s+(?:[\w.]*\.)?'
                             + re.escape(d.split('.')[-1]) + r'(?=[\s:({\[.]|$)', lines[e['line'] - 1])\
                or lines[e['line'] - 1].strip() == 'classicalize ' + d[len('PHI1Classical.'):], (d, lines[e['line'] - 1])
            axs = ', '.join('`%s`' % a for a in e['axioms']) or 'none'
            block = '- `%s` — `%s:%d` — axioms: %s\n```lean\n%s\n```' % (d, e['file'], e['line'], axs, text)
            assert block in readme, ('STATEMENTS.md does not reproduce', d)
    print('PASS 5  %d declarations named in STATEMENTS.md: audited, axioms as recorded, at the stated file and line,'
          ' Lean text reproduced verbatim' % n)
    n_stmt, n_free = check_statements(stm, allo, mods, len(audits))
    print('PASS 6  Check.lean: %d statements, axioms in expected_output.txt as recorded by the audits; README.md table agrees' % n_stmt)
    sums = (R / 'SHA256SUMS').read_text().splitlines()
    listed = {}
    for l in sums:
        h, _, f = l.partition('  ')
        listed[f] = h
    files = {str(p.relative_to(R)) for p in R.rglob('*') if p.is_file()
             and '__pycache__' not in p.parts and p.name not in ('README.md', 'SHA256SUMS')}
    assert files == set(listed), (sorted(files ^ set(listed))[:5])
    for f, h in listed.items():
        assert sha(R / f) == h, ('hash differs', f)
    print('PASS 7  SHA256SUMS: %d files' % len(listed))
    if args:
        b = Path(args[0]).resolve()
        fresh = check_tree(b, mods, live=True)
        assert set(fresh) == set(audits)
        fa, fe = merge(fresh)
        assert fa == allo and fe == ends, 'axiom records of the fresh build differ from evidence/'
        same = sum(1 for m in mods if sha(b / 'log' / (m + '.log')) == sha(EVI / 'log' / (m + '.log')))
        print('PASS 8  fresh build %s: %d receipts, %d audits, %d declarations with the same axiom sets as evidence/;'
              ' %d of %d logs are byte-identical' % (b, len(mods), len(fresh), len(fa), same, len(mods)))
    print('PASS. All checks passed.')
    print('OK: all %d statements of Check.lean are proved; %d of them depend only on propext and Quot.sound.' % (n_stmt, n_free))


main()
