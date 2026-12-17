module

public import PHI1Paper.FinitePartialPermutation
public import PHI1Paper.TreeHierarchyFaces

@[expose] public section

/-! # Actual two-leaf cluster orbits

Pairs are literal Boolean masks of two distinct leaves. The permutation
between two ordered triples of distinct leaves is constructed by finite
transpositions. Thus the orbit identification used for the symmetric pair
Gram matrix has no complement-selection hypothesis.
-/

namespace PHI1Paper.TreePairOrbits

open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra MaskPermutations ClusterHeights SourceCentering
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation
open ProperTreeCoordinates GeneralTreeGram

private instance memberDecision {n : ℕ} (i : Fin n) (A : Mask n) :
    Decidable (Member i A) := inferInstanceAs (Decidable (bit A i=true))

theorem pairMask_comm {n : ℕ} (a b : Fin n) : pairMask a b=pairMask b a := by
  apply mask_eq_of_members
  intro i
  rw [member_pairMask_iff,member_pairMask_iff]
  exact or_comm

theorem card_pairMask {n : ℕ} (a b : Fin n) (hab : a≠b) : card (pairMask a b)=2 := by
  have he : (fun i : Fin n => if bit (pairMask a b) i=true then (1 : ℤ) else 0)=
      (fun i => (unitCoefficient a : Fin n → ℤ) i+(unitCoefficient b : Fin n → ℤ) i) := by
    funext i
    change (if Member i (pairMask a b) then (1 : ℤ) else 0)=_
    by_cases hi : i=a
    · subst i
      rw [if_pos ((member_pairMask_iff a b a).mpr (Or.inl rfl))]
      simp only [unitCoefficient,ite_true,if_neg hab,add_zero]
    · by_cases hj : i=b
      · subst i
        rw [if_pos ((member_pairMask_iff a b b).mpr (Or.inr rfl))]
        simp only [unitCoefficient,if_neg (Ne.symm hab),ite_true,zero_add]
      · have hnot : ¬Member i (pairMask a b) :=
          fun h => ((member_pairMask_iff a b i).mp h).elim hi hj
        simp only [if_neg hnot,unitCoefficient,if_neg hi,if_neg hj,zero_add]
  have hc : (card (pairMask a b) : ℤ)=2 := by
    rw [← finSum_bit,he,finSum_add]
    change finSum (fun i : Fin n => if i=a then (1 : ℤ) else 0)+
      finSum (fun i : Fin n => if i=b then (1 : ℤ) else 0)=2
    rw [
      QuotientTreeEquivariance.finSum_single,QuotientTreeEquivariance.finSum_single]
    rfl
  exact Int.ofNat_inj.mp hc

theorem pairMask_proper {n : ℕ} (hn : 3≤n) (a b : Fin n) (hab : a≠b) :
    Proper (pairMask a b) := by
  change 2≤card (pairMask a b) ∧ card (pairMask a b)<n
  rw [card_pairMask a b hab]
  exact ⟨Nat.le_refl 2,hn⟩

theorem relabel_pairMask {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b : Fin n) :
    relabel σ (pairMask a b)=pairMask (σ a) (σ b) := by
  apply mask_eq_of_members
  intro i
  change bit (relabel σ (pairMask a b)) i=true ↔ _
  rw [bit_relabel]
  change Member (σ.symm i) (pairMask a b) ↔ Member i (pairMask (σ a) (σ b))
  rw [member_pairMask_iff,member_pairMask_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (by rw [← h,σ.apply_symm_apply])
    · exact Or.inr (by rw [← h,σ.apply_symm_apply])
  · rintro (h | h)
    · exact Or.inl (by rw [h,σ.symm_apply_apply])
    · exact Or.inr (by rw [h,σ.symm_apply_apply])

def triple {I : Type*} (a b c : I) : Fin 3 → I :=
  Fin.cases a (Fin.cases b (fun _ => c))

theorem triple_injective {I : Type*} (a b c : I)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) : Function.Injective (triple a b c) := by
  intro i j hij
  have hi : i=0 ∨ i=1 ∨ i=2 := by omega
  have hj : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  all_goals simp only [triple,Fin.cases_zero,Fin.cases_succ] at hij
  all_goals first | rfl | exact False.elim (hab hij) | exact False.elim (hac hij) |
    exact False.elim (hbc hij) | exact False.elim (hab hij.symm) |
    exact False.elim (hac hij.symm) | exact False.elim (hbc hij.symm)

theorem exists_pair_overlap_permutation {n : ℕ} (a b c x y z : Fin n)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    ∃ σ : Equiv.Perm (Fin n),
      relabel σ (pairMask a b)=pairMask x y ∧
      relabel σ (pairMask a c)=pairMask x z := by
  obtain ⟨σ,hσ⟩ := FinitePartialPermutation.exists_permutation_matching_injections
    (triple a b c) (triple x y z)
    (triple_injective a b c hab hac hbc) (triple_injective x y z hxy hxz hyz)
  have ha : σ a=x := hσ 0
  have hb : σ b=y := hσ 1
  have hc : σ c=z := hσ 2
  exact ⟨σ,by rw [relabel_pairMask,ha,hb],by rw [relabel_pairMask,ha,hc]⟩

def pairIndex {n : ℕ} (hn : 3≤n) (a b : Fin n) (hab : a≠b) :
    Fin (ProperClusterIndex.size n) := clusterIndex (pairMask a b) (pairMask_proper hn a b hab)

theorem cluster_pairIndex {n : ℕ} (hn : 3≤n) (a b : Fin n) (hab : a≠b) :
    cluster (pairIndex hn a b hab)=pairMask a b := cluster_clusterIndex _ _

theorem pairIndex_relabel {n : ℕ} (hn : 3≤n) (a b : Fin n) (hab : a≠b)
    (σ : Equiv.Perm (Fin n)) :
    ProperTreeSymmetry.indexPermutation σ (pairIndex hn a b hab)=
      pairIndex hn (σ a) (σ b) (fun h => hab (σ.injective h)) := by
  apply ProperTreeSymmetry.cluster_injective
  rw [ProperTreeSymmetry.cluster_indexPermutation,cluster_pairIndex,
    cluster_pairIndex,relabel_pairMask]

theorem invariant_entry_of_mask_relabel {n : ℕ} (M : ProperMatrix n)
    (hInv : ∀ σ : Equiv.Perm (Fin n), PSDPermutations.Invariant M (ProperTreeSymmetry.indexPermutation σ))
    (A B C D : Mask n) (hA : Proper A) (hB : Proper B) (hC : Proper C) (hD : Proper D)
    (σ : Equiv.Perm (Fin n)) (hAC : relabel σ A=C) (hBD : relabel σ B=D) :
    M (clusterIndex A hA) (clusterIndex B hB)=M (clusterIndex C hC) (clusterIndex D hD) := by
  have hi : ProperTreeSymmetry.indexPermutation σ (clusterIndex A hA)=clusterIndex C hC := by
    apply ProperTreeSymmetry.cluster_injective
    rw [ProperTreeSymmetry.cluster_indexPermutation,cluster_clusterIndex,cluster_clusterIndex,hAC]
  have hj : ProperTreeSymmetry.indexPermutation σ (clusterIndex B hB)=clusterIndex D hD := by
    apply ProperTreeSymmetry.cluster_injective
    rw [ProperTreeSymmetry.cluster_indexPermutation,cluster_clusterIndex,cluster_clusterIndex,hBD]
  have he := hInv σ (clusterIndex A hA) (clusterIndex B hB)
  rw [hi,hj] at he
  exact he.symm

/-- Full leaf symmetry forces every intersecting, distinct pair-cluster
Gram entry to the same value. This concerns the actual proper-mask matrix. -/
theorem fully_symmetric_overlap_entry {n : ℕ} (hn : 3≤n) (M : ProperMatrix n)
    (hInv : ∀ σ : Equiv.Perm (Fin n), PSDPermutations.Invariant M (ProperTreeSymmetry.indexPermutation σ))
    (a b c x y z : Fin n)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    M (pairIndex hn a b hab) (pairIndex hn a c hac)=
      M (pairIndex hn x y hxy) (pairIndex hn x z hxz) := by
  obtain ⟨σ,h1,h2⟩ := exists_pair_overlap_permutation a b c x y z hab hac hbc hxy hxz hyz
  exact invariant_entry_of_mask_relabel M hInv _ _ _ _
    (pairMask_proper hn a b hab) (pairMask_proper hn a c hac)
    (pairMask_proper hn x y hxy) (pairMask_proper hn x z hxz) σ h1 h2

end PHI1Paper.TreePairOrbits
