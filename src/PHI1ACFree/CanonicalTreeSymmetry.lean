module

public import PHI1ACFree.AtomSymmetry
public import PHI1ACFree.NativeClusterCoefficients

@[expose] public section

/-! # Leaf-equivariance of the actual canonical tree coefficients

The source matrix is the native ultrametric matrix. The coefficient formula
is the finite-supremum/Möbius formula already constructed from that matrix;
its equivariance follows from the verified uniqueness of valid nonnegative
cluster representations. No hierarchy or coefficient vector is selected. -/

namespace PHI1ACFree.CanonicalTreeSymmetry
open PhiMeans.ChoiceFree MaskAlgebra MaskPermutations ClusterHeights
open NativeClusterCoefficients

local instance : IsOrderedRing CutReal := CutScalars.orderedRing
local instance {n : ℕ} (i : Fin n) (A : Mask n) : Decidable (Member i A) :=
  inferInstanceAs (Decidable (bit A i = true))

/-- The induced action on an actual proper-cluster coefficient vector. -/
def coefficientRelabel {n : ℕ} (σ : Equiv.Perm (Fin n))
    (a : Mask n → CutReal) (A : Mask n) : CutReal := a (MaskPermutations.relabel σ.symm A)

theorem member_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Mask n) (i : Fin n) :
    Member (σ i) (MaskPermutations.relabel σ A) ↔ Member i A := by
  unfold Member
  rw [bit_relabel_apply]

theorem compat_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) {A B : Mask n}
    (h : Compat A B) : Compat (MaskPermutations.relabel σ A) (MaskPermutations.relabel σ B) := by
  rcases h with h | h | h
  · left
    intro i hi hj
    apply h (σ.symm i)
    · change bit (MaskPermutations.relabel σ A) i = true at hi
      rwa [bit_relabel] at hi
    · change bit (MaskPermutations.relabel σ B) i = true at hj
      rwa [bit_relabel] at hj
  · exact Or.inr (Or.inl ((below_relabel_iff σ A B).mpr h))
  · exact Or.inr (Or.inr ((below_relabel_iff σ B A).mpr h))

theorem valid_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) {a : Mask n → CutReal}
    (ha : ValidCoefficients a) : ValidCoefficients (coefficientRelabel σ a) := by
  constructor
  · intro A
    exact ha.nonnegative _
  · intro A hA
    exact (proper_relabel_iff σ.symm A).mp (ha.proper _ hA)
  · intro A B hA hB
    have h := compat_relabel σ (ha.laminar _ _ hA hB)
    have hAinv : MaskPermutations.relabel σ (MaskPermutations.relabel σ.symm A) = A :=
      relabel_inverse σ.symm A
    have hBinv : MaskPermutations.relabel σ (MaskPermutations.relabel σ.symm B) = B :=
      relabel_inverse σ.symm B
    rw [hAinv, hBinv] at h
    exact h

theorem pairSum_relabel {n : ℕ} (σ : Equiv.Perm (Fin n))
    (a : Mask n → CutReal) (i j : Fin n) :
    pairSum (coefficientRelabel σ a) (σ i) (σ j) = pairSum a i j := by
  unfold pairSum
  have hs := sum_relabel σ (fun A => if Member (σ i) A ∧ Member (σ j) A then
    coefficientRelabel σ a A else 0)
  apply Eq.trans hs.symm
  apply congrArg sum
  funext A
  change (if Member (σ i) (MaskPermutations.relabel σ A) ∧
      Member (σ j) (MaskPermutations.relabel σ A) then
      a (MaskPermutations.relabel σ.symm (MaskPermutations.relabel σ A)) else 0) = _
  simp only [relabel_inverse, member_relabel]
  rfl

theorem coefficientPoint_relabel {n : ℕ} (σ : Equiv.Perm (Fin n))
    (H : CutReal) (a : Mask n → CutReal) :
    TreeClusterGeometry.relabel σ (coefficientPoint H a) =
      coefficientPoint H (coefficientRelabel σ a) := by
  funext i j
  have hs := pairSum_relabel σ a (σ.symm i) (σ.symm j)
  rw [σ.apply_symm_apply, σ.apply_symm_apply] at hs
  change (if σ.symm i = σ.symm j then 0 else H - pairSum a (σ.symm i) (σ.symm j)) =
    (if i = j then 0 else H - pairSum (coefficientRelabel σ a) i j)
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl, if_pos rfl]
  · have hij' : σ.symm i ≠ σ.symm j := fun h => hij (σ.symm.injective h)
    rw [if_neg hij, if_neg hij', hs]

/-- Canonical coefficients, rather than a supplied decomposition, are
transported by the actual matrix leaf action. -/
theorem canonical_representation_relabel (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (d : Matrix n) (hd : TreeClusterGeometry.IsUltrametric d) :
    rootHeight (TreeClusterGeometry.relabel σ d) = rootHeight d ∧
      coefficients (TreeClusterGeometry.relabel σ d) = coefficientRelabel σ (coefficients d) := by
  obtain ⟨ha, hform⟩ := reconstruct em hn d hd
  have he : TreeClusterGeometry.relabel σ d =
      coefficientPoint (rootHeight d) (coefficientRelabel σ (coefficients d)) := by
    exact (congrArg (TreeClusterGeometry.relabel σ) hform).trans
      (coefficientPoint_relabel σ _ _)
  have hu := unique_representation em hn (TreeClusterGeometry.relabel σ d)
    (TreeClusterGeometry.relabel_isUltrametric σ hd) (valid_relabel σ ha) (rootHeight d) he
  exact ⟨hu.1.symm, hu.2⟩

theorem coefficients_relabel (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (d : Matrix n) (hd : TreeClusterGeometry.IsUltrametric d) (A : Mask n) :
    coefficients (TreeClusterGeometry.relabel σ d) (MaskPermutations.relabel σ A) =
      coefficients d A := by
  rw [(canonical_representation_relabel em hn σ d hd).2]
  change coefficients d (MaskPermutations.relabel σ.symm (MaskPermutations.relabel σ A)) = _
  rw [relabel_inverse]

end PHI1ACFree.CanonicalTreeSymmetry
