module

public import PHI1ACFree.LatticeCanonicalCoefficients
public import PHI1ACFree.CutScalars
public import PHI1ACFree.Native.ChoiceFreePHI1TreeClusterGeometry
public import PHI1ACFree.Native.ChoiceFreeCutLattice

@[expose] public section

/-! # Canonical coefficients of actual native real ultrametrics

The input is the recovered native symmetric, nonnegative, zero-diagonal
distance matrix satisfying the strong triangle inequality. The scalar is the
concrete Dedekind-cut construction `CutReal`, with its native finite suprema.
No linear-order instance, coefficient selection, or hierarchy decomposition is
supplied. Excluded middle is an explicit proposition-valued proof hypothesis.
-/

namespace PHI1ACFree.NativeClusterCoefficients

open PhiMeans.ChoiceFree MaskAlgebra ClusterHeights

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

abbrev Matrix (n : ℕ) := Fin n → Fin n → CutReal

theorem total (em : ∀ P : Prop, P ∨ ¬ P) (x y : CutReal) : x ≤ y ∨ y ≤ x := by
  rcases em (x ≤ y) with h | h
  · exact Or.inl h
  · exact Or.inr (CutScalars.le_of_not_reverse_le h)

theorem lattice_ultrametric {n : ℕ} {d : Matrix n}
    (hd : TreeClusterGeometry.IsUltrametric d) : LatticeSource.IsUltrametric d :=
  ⟨hd.1, hd.2.1, hd.2.2.1, fun i j k =>
    (hd.2.2.2 i j k).elim
      (fun h => h.trans le_sup_left) (fun h => h.trans le_sup_right)⟩

theorem native_ultrametric (em : ∀ P : Prop, P ∨ ¬ P) {n : ℕ} {d : Matrix n}
    (hd : LatticeSource.IsUltrametric d) : TreeClusterGeometry.IsUltrametric d := by
  refine ⟨hd.diagonal, hd.symmetric, hd.nonnegative, ?_⟩
  intro i j k
  have h := hd.triangle i j k
  rcases total em (d i k) (d j k) with hle | hle
  · rw [sup_eq_right.mpr hle] at h
    exact Or.inr h
  · rw [sup_eq_left.mpr hle] at h
    exact Or.inl h

theorem native_iff_lattice (em : ∀ P : Prop, P ∨ ¬ P) {n : ℕ} (d : Matrix n) :
    TreeClusterGeometry.IsUltrametric d ↔ LatticeSource.IsUltrametric d :=
  ⟨lattice_ultrametric, native_ultrametric em⟩

/-- Finite suprema and Boolean Möbius inversion define these coefficients
without excluded middle or a comparison operation on arbitrary real cuts. -/
def coefficients {n : ℕ} (d : Matrix n) : Mask n → CutReal :=
  LatticeSource.canonicalCoefficients d

def rootHeight {n : ℕ} (d : Matrix n) : CutReal := LatticeSource.height d (full n)

theorem reconstruct (em : ∀ P : Prop, P ∨ ¬ P) {n : ℕ} (hn : 2 ≤ n)
    (d : Matrix n) (hd : TreeClusterGeometry.IsUltrametric d) :
    ValidCoefficients (coefficients d) ∧
      d = coefficientPoint (rootHeight d) (coefficients d) :=
  LatticeSource.canonical_coefficients_reconstruct em (total em) hn d
    (lattice_ultrametric hd)

theorem nonnegative (em : ∀ P : Prop, P ∨ ¬ P) {n : ℕ} (hn : 2 ≤ n)
    (d : Matrix n) (hd : TreeClusterGeometry.IsUltrametric d) (A : Mask n) :
    0 ≤ coefficients d A := (reconstruct em hn d hd).1.nonnegative A

theorem proper_support (em : ∀ P : Prop, P ∨ ¬ P) {n : ℕ} (hn : 2 ≤ n)
    (d : Matrix n) (hd : TreeClusterGeometry.IsUltrametric d)
    {A : Mask n} (hA : coefficients d A ≠ 0) : Proper A :=
  (reconstruct em hn d hd).1.proper A hA

theorem laminar_support (em : ∀ P : Prop, P ∨ ¬ P) {n : ℕ} (hn : 2 ≤ n)
    (d : Matrix n) (hd : TreeClusterGeometry.IsUltrametric d)
    {A B : Mask n} (hA : coefficients d A ≠ 0) (hB : coefficients d B ≠ 0) :
    Compat A B := (reconstruct em hn d hd).1.laminar A B hA hB

theorem unique_representation (em : ∀ P : Prop, P ∨ ¬ P) {n : ℕ} (hn : 2 ≤ n)
    (d : Matrix n) (hd : TreeClusterGeometry.IsUltrametric d)
    {a : Mask n → CutReal} (ha : ValidCoefficients a) (H : CutReal)
    (hform : d = coefficientPoint H a) :
    H = rootHeight d ∧ coefficients d = a :=
  ⟨LatticeSource.represented_root_eq_height em (total em) hn ha H
      (lattice_ultrametric hd) hform,
    LatticeSource.canonicalCoefficients_eq_of_representation em (total em) hn ha H
      (lattice_ultrametric hd) hform⟩

theorem equal_from_root_and_coefficients (em : ∀ P : Prop, P ∨ ¬ P)
    {n : ℕ} (hn : 2 ≤ n) {d e : Matrix n}
    (hd : TreeClusterGeometry.IsUltrametric d) (he : TreeClusterGeometry.IsUltrametric e)
    (hroot : rootHeight d = rootHeight e) (hcoeff : coefficients d = coefficients e) : d = e := by
  rw [(reconstruct em hn d hd).2, hroot, hcoeff, ← (reconstruct em hn e he).2]

theorem cell_support (em : ∀ P : Prop, P ∨ ¬ P) {n k : ℕ} (hn : 2 ≤ n)
    (F : Fin k → Mask n) (hF : IsHierarchy F) (d : Matrix n)
    (hd : TreeClusterGeometry.IsUltrametric d) (hcell : LatticeSource.ThresholdSupported F d)
    {A : Mask n} (hA : coefficients d A ≠ 0) : ∃ a, F a = A :=
  LatticeSource.canonical_coefficients_supported em (total em) hn F hF d
    (lattice_ultrametric hd) hcell hA

/-- This is a source theorem about intersections of actual tree cells; the
shared coefficient vector is constructed from the distance matrix itself. -/
theorem common_face_support (em : ∀ P : Prop, P ∨ ¬ P) {n k l : ℕ} (hn : 2 ≤ n)
    (F : Fin k → Mask n) (G : Fin l → Mask n)
    (hF : IsHierarchy F) (hG : IsHierarchy G) (d : Matrix n)
    (hd : TreeClusterGeometry.IsUltrametric d)
    (hcellF : LatticeSource.ThresholdSupported F d)
    (hcellG : LatticeSource.ThresholdSupported G d)
    {A : Mask n} (hA : coefficients d A ≠ 0) :
    (∃ a, F a = A) ∧ (∃ b, G b = A) :=
  LatticeSource.common_face_coefficients_supported em (total em) hn F G hF hG d
    (lattice_ultrametric hd) hcellF hcellG hA

end PHI1ACFree.NativeClusterCoefficients
