module

public import PHI1Paper.TreeThreeLeafSymmetry

@[expose] public section

/-! # Literal three-leaf source reduction

The actual proper-cluster index has exactly three entries. Two such clusters
are compatible precisely when equal, and the prescribed Gram equation is
the common diagonal 1/6. Thus every admissible coefficient vector is supported
on one actual ray; these are source facts, not assumptions about an abstract fan.
-/

namespace PHI1Paper.TreeThreeLeafSource

open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra MaskPermutations ClusterHeights SourceCentering NormalizedCompletion
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open ProperTreeCoordinates GeneralTreeGram TreePairOrbits TreePairGramSource
open FiniteOrthogonalCongruence StructuredGramBounds

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

theorem size_three : ProperClusterIndex.size 3=3 := by decide

def index (i : Fin 3) : Fin (ProperClusterIndex.size 3) :=
  ⟨i.val,by rw [size_three]; exact i.isLt⟩

def position (i : Fin (ProperClusterIndex.size 3)) : Fin 3 :=
  ⟨i.val,by simpa only [size_three] using i.isLt⟩

theorem index_position (i : Fin (ProperClusterIndex.size 3)) : index (position i)=i := rfl
theorem position_index (i : Fin 3) : position (index i)=i := rfl

theorem cluster_zero : cluster (index 0)=pairMask (1 : Fin 3) 2 := by decide
theorem cluster_one : cluster (index 1)=pairMask (0 : Fin 3) 2 := by decide
theorem cluster_two : cluster (index 2)=pairMask (0 : Fin 3) 1 := by decide

theorem compatible_iff_equal : ∀ i j : Fin (ProperClusterIndex.size 3),
    Compat (cluster i) (cluster j) ↔ i=j := by
  unfold Compat ClusterHeights.Disjoint Below Member
  decide

def diagonal : CutReal := natInverse 6

theorem diagonal_positive : 0<diagonal := natInverse_positive (by decide)

theorem proper_card_two (A : Mask 3) (hA : Proper A) : card A=2 := by
  obtain ⟨ha,hb⟩ := hA
  omega

theorem completion_diagonal (A : Mask 3) (hA : Proper A) : completion A A=diagonal := by
  have hc := proper_card_two A hA
  have hd : denominator A=2 := by rw [denominator,hc]; rfl
  have h := nested_entry_cleared (by decide : 2≤3) hA hA (below_refl A)
  rw [hc,hd,(show Nat.choose 2 2=1 by decide),(show Nat.choose 3 2=3 by decide),
    Nat.cast_ofNat,Nat.cast_one] at h
  apply nat_left_cancel (by decide : 0<12)
  have hi : (6 : CutReal)*diagonal=1 := natInverse_cancel (by decide)
  calc
    (12 : CutReal)*completion A A=(3 : CutReal)*2*2*completion A A := by ring
    _ = 3*1-1*1 := h
    _ = 2*(6*diagonal) := by rw [hi]; ring
    _ = (12 : CutReal)*diagonal := by ring

theorem compatible_entries_iff_diagonal (M : ProperMatrix 3) :
    CompatibleEntries M ↔ ∀ i, M i i=diagonal := by
  constructor
  · intro h i
    exact (h i i ((compatible_iff_equal i i).mpr rfl)).trans
      (completion_diagonal (cluster i) (cluster_proper i))
  · intro h i j hij
    have he := (compatible_iff_equal i j).mp hij
    subst j
    exact (h i).trans (completion_diagonal (cluster i) (cluster_proper i)).symm

theorem admissible_single_support (em : ∀ P : Prop, P ∨ ¬P)
    (a : Fin (ProperClusterIndex.size 3) → CutReal) (ha : Admissible a) :
    ∃ i : Fin (ProperClusterIndex.size 3),
      a=(fun j => a i*(unitCoefficient i : Fin (ProperClusterIndex.size 3) → CutReal) j) := by
  rcases em (∃ i, a i≠0) with hs | hs
  · obtain ⟨i,hi⟩ := hs
    refine ⟨i,?_⟩
    funext j
    by_cases hj : j=i
    · subst j
      simp only [unitCoefficient,ite_true,mul_one]
    · have hz : a j=0 := by
        rcases em (a j=0) with hz | hz
        · exact hz
        · exact False.elim (hj ((compatible_iff_equal j i).mp (ha.2 j i hz hi)))
      simp only [unitCoefficient,if_neg hj,mul_zero,hz]
  · refine ⟨index 0,?_⟩
    have hz (i : Fin (ProperClusterIndex.size 3)) : a i=0 := by
      rcases em (a i=0) with h | h
      · exact h
      · exact False.elim (hs ⟨i,h⟩)
    funext j
    rw [hz j,hz (index 0),zero_mul]

theorem admissible_scaled_unit (i : Fin (ProperClusterIndex.size 3))
    (t : CutReal) (ht : 0≤t) :
    Admissible (fun j => t*(unitCoefficient i : Fin (ProperClusterIndex.size 3) → CutReal) j) := by
  constructor
  · intro j
    exact mul_nonneg ht ((TreeRayPoints.unit_admissible i).1 j)
  · intro j k hj hk
    have hji : j=i := by
      by_cases h : j=i
      · exact h
      · exact False.elim (hj (by simp only [unitCoefficient,if_neg h,mul_zero]))
    have hki : k=i := by
      by_cases h : k=i
      · exact h
      · exact False.elim (hk (by simp only [unitCoefficient,if_neg h,mul_zero]))
    exact (compatible_iff_equal j k).mpr (hji.trans hki.symm)

end PHI1Paper.TreeThreeLeafSource
