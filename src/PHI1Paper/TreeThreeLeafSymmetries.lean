module

public import PHI1Paper.TreeThreeLeafSource
public import PHI1Paper.FiniteThreeGram

@[expose] public section

/-! # Exact three-leaf Gram stabilizers

The three proper clusters are identified by their omitted leaf. Consequently
leaf relabelling acts by the literal permutation of the three matrix indices.
An explicit enumeration of the six permutations proves that the stabilizer
is trivial, one transposition, or the whole symmetric group, as determined
by equality among the three off-diagonal entries.
-/

namespace PHI1Paper.TreeThreeLeafSymmetries

open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra MaskPermutations ClusterHeights SourceCentering
open PHI1Choice.FiniteGram PSDGram ProperTreeCoordinates GeneralTreeGram
open ProperTreeSymmetry TreeThreeLeafSource TreePairOrbits FiniteThreeGram

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

theorem member_cluster_index : ∀ i j : Fin 3, Member j (cluster (index i)) ↔ j≠i := by
  unfold Member
  decide

theorem indexPermutation_index (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    indexPermutation σ (index i)=index (σ i) := by
  apply cluster_injective
  rw [cluster_indexPermutation]
  apply mask_eq_of_members
  intro j
  change bit (relabel σ (cluster (index i))) j=true ↔ _
  rw [bit_relabel]
  change Member (σ.symm j) (cluster (index i)) ↔ Member j (cluster (index (σ i)))
  rw [member_cluster_index,member_cluster_index]
  constructor
  · intro h he
    apply h
    rw [he,σ.symm_apply_apply]
  · intro h he
    apply h
    rw [← he,σ.apply_symm_apply]

def identity : Equiv.Perm (Fin 3) := Equiv.refl _
def swap01 : Equiv.Perm (Fin 3) := FinitePartialPermutation.swap 0 1
def swap02 : Equiv.Perm (Fin 3) := FinitePartialPermutation.swap 0 2
def swap12 : Equiv.Perm (Fin 3) := FinitePartialPermutation.swap 1 2

def cycle120 : Equiv.Perm (Fin 3) where
  toFun := triple 1 2 0
  invFun := triple 2 0 1
  left_inv := by
    intro i
    have hi : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases hi with rfl | rfl | rfl <;> rfl
  right_inv := by
    intro i
    have hi : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases hi with rfl | rfl | rfl <;> rfl

def cycle201 : Equiv.Perm (Fin 3) := cycle120.symm

theorem perm_ext_three (σ τ : Equiv.Perm (Fin 3))
    (h0 : σ 0=τ 0) (h1 : σ 1=τ 1) (h2 : σ 2=τ 2) : σ=τ := by
  apply Equiv.ext
  intro i
  have hi : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases hi with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

theorem six_permutations (σ : Equiv.Perm (Fin 3)) :
    σ=identity ∨ σ=swap01 ∨ σ=swap02 ∨ σ=swap12 ∨ σ=cycle120 ∨ σ=cycle201 := by
  have h01 : σ 0≠σ 1 := fun h => (by decide : (0 : Fin 3)≠1) (σ.injective h)
  have h02 : σ 0≠σ 2 := fun h => (by decide : (0 : Fin 3)≠2) (σ.injective h)
  have h12 : σ 1≠σ 2 := fun h => (by decide : (1 : Fin 3)≠2) (σ.injective h)
  have hs0 : σ 0=0 ∨ σ 0=1 ∨ σ 0=2 := by omega
  have hs1 : σ 1=0 ∨ σ 1=1 ∨ σ 1=2 := by omega
  have hs2 : σ 2=0 ∨ σ 2=1 ∨ σ 2=2 := by omega
  rcases hs0 with h0 | h0 | h0 <;>
    rcases hs1 with h1 | h1 | h1 <;>
    rcases hs2 with h2 | h2 | h2
  all_goals first
    | exact False.elim (h01 (h0.trans h1.symm))
    | exact False.elim (h02 (h0.trans h2.symm))
    | exact False.elim (h12 (h1.trans h2.symm))
    | exact Or.inl (perm_ext_three σ identity h0 h1 h2)
    | exact Or.inr (Or.inl (perm_ext_three σ swap01 h0 h1 h2))
    | exact Or.inr (Or.inr (Or.inl (perm_ext_three σ swap02 h0 h1 h2)))
    | exact Or.inr (Or.inr (Or.inr (Or.inl (perm_ext_three σ swap12 h0 h1 h2))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (perm_ext_three σ cycle120 h0 h1 h2)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (perm_ext_three σ cycle201 h0 h1 h2)))))

def sourceMatrix (x y z : CutReal) : ProperMatrix 3 := matrix3 diagonal x y z

theorem sourceMatrix_diagonal (x y z : CutReal) (i : Fin (ProperClusterIndex.size 3)) :
    sourceMatrix x y z i i=diagonal := by
  have hi : i=index 0 ∨ i=index 1 ∨ i=index 2 := by
    have h : position i=0 ∨ position i=1 ∨ position i=2 := by omega
    rcases h with h | h | h
    · exact Or.inl ((index_position i).symm.trans (congrArg index h))
    · exact Or.inr (Or.inl ((index_position i).symm.trans (congrArg index h)))
    · exact Or.inr (Or.inr ((index_position i).symm.trans (congrArg index h)))
  rcases hi with rfl | rfl | rfl <;> rfl

theorem sourceMatrix_invariant_iff (x y z : CutReal) (σ : Equiv.Perm (Fin 3)) :
    PSDPermutations.Invariant (sourceMatrix x y z) (indexPermutation σ) ↔
      ∀ i j : Fin 3, matrix3 diagonal x y z (σ i) (σ j)=matrix3 diagonal x y z i j := by
  constructor
  · intro h i j
    have hh := h (index i) (index j)
    rw [indexPermutation_index,indexPermutation_index] at hh
    exact hh
  · intro h i j
    have hh := h (position i) (position j)
    have he := indexPermutation_index σ (position i)
    have hf := indexPermutation_index σ (position j)
    rw [index_position] at he hf
    change sourceMatrix x y z (index (σ (position i))) (index (σ (position j)))=
      sourceMatrix x y z (index (position i)) (index (position j)) at hh
    rw [index_position,index_position,← he,← hf] at hh
    exact hh

theorem invariant_identity (x y z : CutReal) :
    PSDPermutations.Invariant (sourceMatrix x y z) (indexPermutation identity) := by
  apply (sourceMatrix_invariant_iff x y z identity).mpr
  intro i j
  rfl

theorem invariant_swap01_iff (x y z : CutReal) :
    PSDPermutations.Invariant (sourceMatrix x y z) (indexPermutation swap01) ↔ y=z := by
  rw [sourceMatrix_invariant_iff]
  constructor
  · intro h
    exact (h 0 2).symm
  · intro h i j
    have hi : i=0 ∨ i=1 ∨ i=2 := by omega
    have hj : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    all_goals first | rfl | exact h | exact h.symm

theorem invariant_swap02_iff (x y z : CutReal) :
    PSDPermutations.Invariant (sourceMatrix x y z) (indexPermutation swap02) ↔ x=z := by
  rw [sourceMatrix_invariant_iff]
  constructor
  · intro h
    exact (h 0 1).symm
  · intro h i j
    have hi : i=0 ∨ i=1 ∨ i=2 := by omega
    have hj : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    all_goals first | rfl | exact h | exact h.symm

theorem invariant_swap12_iff (x y z : CutReal) :
    PSDPermutations.Invariant (sourceMatrix x y z) (indexPermutation swap12) ↔ x=y := by
  rw [sourceMatrix_invariant_iff]
  constructor
  · intro h
    exact (h 0 1).symm
  · intro h i j
    have hi : i=0 ∨ i=1 ∨ i=2 := by omega
    have hj : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    all_goals first | rfl | exact h | exact h.symm

theorem invariant_cycle120_iff (x y z : CutReal) :
    PSDPermutations.Invariant (sourceMatrix x y z) (indexPermutation cycle120) ↔ x=y ∧ y=z := by
  rw [sourceMatrix_invariant_iff]
  constructor
  · intro h
    have hxy : x=y := (h 0 2)
    have hxz : x=z := (h 0 1).symm
    exact ⟨hxy,hxy.symm.trans hxz⟩
  · rintro ⟨hxy,hyz⟩ i j
    have hi : i=0 ∨ i=1 ∨ i=2 := by omega
    have hj : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    all_goals first | rfl | exact hxy | exact hxy.symm | exact hyz | exact hyz.symm |
      exact hxy.trans hyz | exact (hxy.trans hyz).symm

theorem invariant_cycle201_iff (x y z : CutReal) :
    PSDPermutations.Invariant (sourceMatrix x y z) (indexPermutation cycle201) ↔ x=y ∧ y=z := by
  rw [sourceMatrix_invariant_iff]
  constructor
  · intro h
    have hxy : x=y := (h 0 1).symm
    have hyz : y=z := (h 0 2).symm
    exact ⟨hxy,hyz⟩
  · rintro ⟨hxy,hyz⟩ i j
    have hi : i=0 ∨ i=1 ∨ i=2 := by omega
    have hj : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    all_goals first | rfl | exact hxy | exact hxy.symm | exact hyz | exact hyz.symm |
      exact hxy.trans hyz | exact (hxy.trans hyz).symm

/-- Exact stabilizer membership, with all six native leaf permutations listed. -/
theorem invariant_iff_six (x y z : CutReal) (σ : Equiv.Perm (Fin 3)) :
    PSDPermutations.Invariant (sourceMatrix x y z) (indexPermutation σ) ↔
      σ=identity ∨ (σ=swap01 ∧ y=z) ∨ (σ=swap02 ∧ x=z) ∨
      (σ=swap12 ∧ x=y) ∨ (σ=cycle120 ∧ x=y ∧ y=z) ∨
      (σ=cycle201 ∧ x=y ∧ y=z) := by
  constructor
  · intro h
    rcases six_permutations σ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl,(invariant_swap01_iff x y z).mp h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,(invariant_swap02_iff x y z).mp h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,(invariant_swap12_iff x y z).mp h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,(invariant_cycle120_iff x y z).mp h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,(invariant_cycle201_iff x y z).mp h⟩))))
  · rintro (rfl | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩)
    · exact invariant_identity x y z
    · exact (invariant_swap01_iff x y z).mpr h
    · exact (invariant_swap02_iff x y z).mpr h
    · exact (invariant_swap12_iff x y z).mpr h
    · exact (invariant_cycle120_iff x y z).mpr h
    · exact (invariant_cycle201_iff x y z).mpr h

theorem distinct_entries_trivial_stabilizer (x y z : CutReal)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) (σ : Equiv.Perm (Fin 3)) :
    PSDPermutations.Invariant (sourceMatrix x y z) (indexPermutation σ) ↔ σ=identity := by
  rw [invariant_iff_six]
  constructor
  · rintro (h | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h,_⟩ | ⟨_,h,_⟩)
    · exact h
    · exact False.elim (hyz h)
    · exact False.elim (hxz h)
    · exact False.elim (hxy h)
    · exact False.elim (hxy h)
    · exact False.elim (hxy h)
  · exact Or.inl

theorem two_equal_entries_stabilizer12 (x z : CutReal) (hxz : x≠z)
    (σ : Equiv.Perm (Fin 3)) :
    PSDPermutations.Invariant (sourceMatrix x x z) (indexPermutation σ) ↔
      σ=identity ∨ σ=swap12 := by
  rw [invariant_iff_six]
  constructor
  · rintro (h | ⟨_,h⟩ | ⟨_,h⟩ | ⟨h,_⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩)
    · exact Or.inl h
    · exact False.elim (hxz h)
    · exact False.elim (hxz h)
    · exact Or.inr h
    · exact False.elim (hxz h)
    · exact False.elim (hxz h)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h,rfl⟩)))

theorem two_equal_entries_stabilizer02 (x y : CutReal) (hxy : x≠y)
    (σ : Equiv.Perm (Fin 3)) :
    PSDPermutations.Invariant (sourceMatrix x y x) (indexPermutation σ) ↔
      σ=identity ∨ σ=swap02 := by
  rw [invariant_iff_six]
  constructor
  · rintro (h | ⟨_,h⟩ | ⟨h,_⟩ | ⟨_,h⟩ | ⟨_,h,_⟩ | ⟨_,h,_⟩)
    · exact Or.inl h
    · exact False.elim (hxy h.symm)
    · exact Or.inr h
    · exact False.elim (hxy h)
    · exact False.elim (hxy h)
    · exact False.elim (hxy h)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl ⟨h,rfl⟩))

theorem two_equal_entries_stabilizer01 (x y : CutReal) (hxy : x≠y)
    (σ : Equiv.Perm (Fin 3)) :
    PSDPermutations.Invariant (sourceMatrix x y y) (indexPermutation σ) ↔
      σ=identity ∨ σ=swap01 := by
  rw [invariant_iff_six]
  constructor
  · rintro (h | ⟨h,_⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h,_⟩ | ⟨_,h,_⟩)
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (hxy h)
    · exact False.elim (hxy h)
    · exact False.elim (hxy h)
    · exact False.elim (hxy h)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h,rfl⟩)

theorem equal_entries_full_stabilizer (b : CutReal) (σ : Equiv.Perm (Fin 3)) :
    PSDPermutations.Invariant (sourceMatrix b b b) (indexPermutation σ) := by
  rcases six_permutations σ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact invariant_identity b b b
  · exact (invariant_swap01_iff b b b).mpr rfl
  · exact (invariant_swap02_iff b b b).mpr rfl
  · exact (invariant_swap12_iff b b b).mpr rfl
  · exact (invariant_cycle120_iff b b b).mpr ⟨rfl,rfl⟩
  · exact (invariant_cycle201_iff b b b).mpr ⟨rfl,rfl⟩

end PHI1Paper.TreeThreeLeafSymmetries
