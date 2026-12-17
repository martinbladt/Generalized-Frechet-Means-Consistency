module

public import PHI1Paper.TreePairOrbits
public import PHI1Paper.StructuredGramBounds
public import PHI1Paper.TreePairIncidence

@[expose] public section

/-! # The actual scaled pair-ray Gram entries

Multiplying the normalized pair rays by N-1 removes their common
denominator. Their forced diagonal and disjoint entries become 1-1/N
and -1/N. Full leaf symmetry supplies their one common overlap entry.
-/

namespace PHI1Paper.TreePairGramSource

open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra MaskPermutations ClusterHeights SourceCentering
open NormalizedCompletion
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation
open PSDGram ProperTreeCoordinates GeneralTreeGram TreePairOrbits
open FiniteOrthogonalCongruence StructuredGramBounds

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

def pairScale (n : ℕ) : CutReal := ((n.choose 2-1 : ℕ) : CutReal)

def pairVector {n q : ℕ} (hn : 3≤n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (a b : Fin n) (hab : a≠b) : Fin q → CutReal :=
  fun i => pairScale n*v (pairIndex hn a b hab) i

def indexedPairVectors {n q : ℕ} (hn : 3≤n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal) :
    TreePairIncidence.PairIndex n → Fin q → CutReal := fun i =>
  pairVector hn v (TreePairIncidence.pairAt i).1 (TreePairIncidence.pairAt i).2
    (ne_of_lt (TreePairIncidence.pairAt_lt i))

theorem pairVector_congr {n q : ℕ} (hn : 3≤n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (a b c d : Fin n) (hab : a≠b) (hcd : c≠d)
    (ha : a=c) (hb : b=d) : pairVector hn v a b hab=pairVector hn v c d hcd := by
  subst c
  subst d
  rfl

theorem denominator_pairMask {n : ℕ} (a b : Fin n) (hab : a≠b) :
    denominator (pairMask a b)=n.choose 2-1 := by
  rw [denominator,card_pairMask a b hab]
  rfl

theorem pairVector_gram {n q : ℕ} (hn : 3≤n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (a b c d : Fin n) (hab : a≠b) (hcd : c≠d) :
    dot (pairVector hn v a b hab) (pairVector hn v c d hcd)=
      pairScale n*pairScale n*gram v (pairIndex hn a b hab) (pairIndex hn c d hcd) := by
  unfold pairVector
  rw [dot_scale_left,dot_scale_right_explicit]
  unfold gram
  ring

theorem compatible_pair_entry {n q : ℕ} (hn : 3≤n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hv : CompatibleEntries (gram v))
    (a b c d : Fin n) (hab : a≠b) (hcd : c≠d)
    (hCompat : Compat (pairMask a b) (pairMask c d)) :
    gram v (pairIndex hn a b hab) (pairIndex hn c d hcd)=
      completion (pairMask a b) (pairMask c d) := by
  have he := hv (pairIndex hn a b hab) (pairIndex hn c d hcd)
  rw [cluster_pairIndex,cluster_pairIndex] at he
  exact he hCompat

theorem pairVector_diagonal {n q : ℕ} (hn : 3≤n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hv : CompatibleEntries (gram v)) (a b : Fin n) (hab : a≠b) :
    dot (pairVector hn v a b hab) (pairVector hn v a b hab)=1-natInverse (n.choose 2) := by
  have hn2 : 2≤n := Nat.le_trans (by decide) hn
  have hN : 0<n.choose 2 := Nat.choose_pos hn2
  have hp := pairMask_proper hn a b hab
  have h := nested_entry_cleared hn2 hp hp (below_refl (pairMask a b))
  rw [denominator_pairMask a b hab,card_pairMask a b hab] at h
  rw [(show Nat.choose 2 2=1 by decide),Nat.cast_one] at h
  change (n.choose 2 : CutReal)*pairScale n*pairScale n*completion (pairMask a b) (pairMask a b)=
    (n.choose 2 : CutReal)*1-1*1 at h
  apply nat_left_cancel hN
  rw [pairVector_gram,compatible_pair_entry hn v hv a b a b hab hab
    (Or.inr (Or.inl (below_refl _)))]
  calc
    _ = (n.choose 2 : CutReal)*pairScale n*pairScale n*completion (pairMask a b) (pairMask a b) := by ring
    _ = (n.choose 2 : CutReal)*1-1*1 := h
    _ = (n.choose 2 : CutReal)*(1-natInverse (n.choose 2)) := by
      rw [mul_sub,natInverse_cancel hN]
      ring

theorem pairMasks_disjoint {n : ℕ} (a b c d : Fin n)
    (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) :
    Disjoint (pairMask a b) (pairMask c d) := by
  intro i hi hj
  rcases (member_pairMask_iff a b i).mp hi with hi | hi <;>
    rcases (member_pairMask_iff c d i).mp hj with hj | hj
  · exact hac (hi.symm.trans hj)
  · exact had (hi.symm.trans hj)
  · exact hbc (hi.symm.trans hj)
  · exact hbd (hi.symm.trans hj)

theorem pairVector_disjoint {n q : ℕ} (hn : 3≤n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hv : CompatibleEntries (gram v)) (a b c d : Fin n)
    (hab : a≠b) (hcd : c≠d)
    (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) :
    dot (pairVector hn v a b hab) (pairVector hn v c d hcd)=-natInverse (n.choose 2) := by
  have hn2 : 2≤n := Nat.le_trans (by decide) hn
  have hN : 0<n.choose 2 := Nat.choose_pos hn2
  have hdis := pairMasks_disjoint a b c d hac had hbc hbd
  have h := disjoint_entry_cleared hn2 (pairMask_proper hn a b hab)
    (pairMask_proper hn c d hcd) (fun i hi => hdis i hi.1 hi.2)
  rw [denominator_pairMask a b hab,denominator_pairMask c d hcd,
    card_pairMask a b hab,card_pairMask c d hcd] at h
  rw [(show Nat.choose 2 2=1 by decide),Nat.cast_one] at h
  change (n.choose 2 : CutReal)*pairScale n*pairScale n*completion (pairMask a b) (pairMask c d)=-1*1 at h
  apply nat_left_cancel hN
  rw [pairVector_gram,compatible_pair_entry hn v hv a b c d hab hcd (Or.inl hdis)]
  calc
    _ = (n.choose 2 : CutReal)*pairScale n*pairScale n*completion (pairMask a b) (pairMask c d) := by ring
    _ = -1*1 := h
    _ = (n.choose 2 : CutReal)*(-natInverse (n.choose 2)) := by
      calc
        -1*1 = -((n.choose 2 : CutReal)*natInverse (n.choose 2)) := by
          rw [natInverse_cancel hN]
          ring
        _ = (n.choose 2 : CutReal)*(-natInverse (n.choose 2)) := by ring

theorem pairVector_overlap {n q : ℕ} (hn : 3≤n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hInv : ∀ σ : Equiv.Perm (Fin n), PSDPermutations.Invariant (gram v) (ProperTreeSymmetry.indexPermutation σ))
    (a b c x y z : Fin n)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    dot (pairVector hn v a b hab) (pairVector hn v a c hac)=
      dot (pairVector hn v x y hxy) (pairVector hn v x z hxz) := by
  rw [pairVector_gram,pairVector_gram,
    fully_symmetric_overlap_entry hn (gram v) hInv a b c x y z hab hac hbc hxy hxz hyz]

end PHI1Paper.TreePairGramSource
