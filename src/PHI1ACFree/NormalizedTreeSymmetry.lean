module

public import PHI1ACFree.CanonicalTreeSymmetry
public import PHI1ACFree.SourceCentering

@[expose] public section

namespace PHI1ACFree.NormalizedTreeSymmetry
open PhiMeans.ChoiceFree MaskAlgebra NativeClusterCoefficients
open SourceCentering CanonicalTreeSymmetry

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

theorem matSum_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : Matrix n) :
    matSum (TreeClusterGeometry.relabel σ d) = matSum d := by
  change finSum (fun i => finSum (fun j => d (σ.symm i) (σ.symm j))) = _
  have hi (i : Fin n) : finSum (fun j => d (σ.symm i) (σ.symm j)) =
      finSum (d (σ.symm i)) := MaskPermutations.finSum_reindex σ.symm (d (σ.symm i))
  simp only [hi]
  exact MaskPermutations.finSum_reindex σ.symm (fun i => finSum (d i))

theorem mass_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : Matrix n) :
    mass (TreeClusterGeometry.relabel σ d) = mass d := by
  unfold mass
  rw [matSum_relabel]

theorem beta_relabel (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (d : Matrix n) (hd : TreeClusterGeometry.IsUltrametric d) (A : Mask n) :
    beta (TreeClusterGeometry.relabel σ d) (MaskPermutations.relabel σ A) = beta d A := by
  unfold beta
  rw [AtomSymmetry.denominator_relabel, coefficients_relabel em hn σ d hd A]

theorem beta_action (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (d : Matrix n) (hd : TreeClusterGeometry.IsUltrametric d) :
    beta (TreeClusterGeometry.relabel σ d) = coefficientRelabel σ (beta d) := by
  funext A
  have h := beta_relabel em hn σ d hd (MaskPermutations.relabel σ.symm A)
  have hA : MaskPermutations.relabel σ (MaskPermutations.relabel σ.symm A) = A :=
    MaskPermutations.relabel_inverse σ.symm A
  rw [hA] at h
  exact h

/-- The actual relabeling stays on the article's projective ultrametric slice. -/
def projectiveRelabel {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ProjectiveTree n → ProjectiveTree n := fun x =>
  ⟨TreeClusterGeometry.relabel σ x.val, TreeClusterGeometry.relabel_isUltrametric σ x.property.1,
    (mass_eq_one_iff_projectiveSlice _).mp (by
      rw [mass_relabel]
      exact (mass_eq_one_iff_projectiveSlice _).mpr x.property.2)⟩

theorem projectiveRelabel_inverse {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : ProjectiveTree n) : projectiveRelabel σ.symm (projectiveRelabel σ x) = x := by
  apply Subtype.ext
  exact TreeClusterGeometry.relabel_inverse σ x.val

def projectivePermutation {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ProjectiveTree n ≃ ProjectiveTree n where
  toFun := projectiveRelabel σ
  invFun := projectiveRelabel σ.symm
  left_inv := projectiveRelabel_inverse σ
  right_inv := projectiveRelabel_inverse σ.symm

theorem projectiveMap_relabel (em : ∀ P : Prop, P ∨ ¬P)
    {n d : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (v : Mask n → Fin d → CutReal) (x : ProjectiveTree n) :
    projectiveMap v (projectiveRelabel σ x) =
      ClusterFactor.combineMasks v (coefficientRelabel σ (beta x.val)) := by
  change ClusterFactor.combineMasks v (beta (TreeClusterGeometry.relabel σ x.val)) = _
  rw [beta_action em hn σ x.val x.property.1]

end PHI1ACFree.NormalizedTreeSymmetry
