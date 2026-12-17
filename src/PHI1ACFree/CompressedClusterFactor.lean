module

public import PHI1ACFree.ProperClusterIndex
public import PHI1ACFree.ClusterFactor
public import PHI1ACFree.CutEuclideanGram

@[expose] public section

/-! # Removing the zero rows for empty, singleton, and full clusters

The resulting coordinate bound is exactly the number of proper clusters.
This is a construction at that bound, not a classification of all smaller
possible target dimensions.
-/

namespace PHI1ACFree.CompressedClusterFactor
open MaskAlgebra TreeAtoms PhiMeans.ChoiceFree PHI1Choice.FiniteGram

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

theorem gram_zero_of_card_zero {n : ℕ} (A : Mask n) (hA : card A=0) (B : Mask n) :
    (TreeAtoms.gram A B : CutReal) = 0 := by
  have hn (ω : Atom n) : ¬ Accepts A ω := by
    intro h
    have hr : bit A ω.1 = true := by
      rcases ω with ⟨i,U|k⟩ <;> exact h.1
    have he := card_erase_add_one A ω.1 hr
    omega
  unfold TreeAtoms.gram
  have he : (fun ω : Atom n => (weight ω : CutReal) * (feature A ω*feature B ω)) =
      (fun _ => 0) := by
    funext ω
    simp only [feature, if_neg (hn ω), hA, Nat.choose_zero_succ, Nat.cast_zero,
      mul_zero, sub_self, zero_mul]
  rw [he, atomSum_zero]

theorem completion_diagonal_zero_of_not_proper {n : ℕ} (hn : 2 ≤ n)
    (A : Mask n) (hA : ¬ Proper A) : NormalizedCompletion.completion A A = 0 := by
  by_cases hs : card A < 2
  · have hcases : card A=0 ∨ card A=1 := by omega
    rcases hcases with hc | hc
    · unfold NormalizedCompletion.completion scaledGram
      rw [gram_zero_of_card_zero A hc A, mul_zero]
    · have hg : (TreeAtoms.gram A A : CutReal)=0 := by
        rw [gram_nested (by omega) (by omega) (by omega) (below_refl A), hc]
        norm_num
      unfold NormalizedCompletion.completion scaledGram
      rw [hg, mul_zero]
  · have hc : card A=n := by
      have hge : n ≤ card A := Nat.le_of_not_gt
        (fun hlt => hA ⟨Nat.le_of_not_gt hs,hlt⟩)
      exact Nat.le_antisymm (card_le A) hge
    have hd : NormalizedCompletion.denominator A=0 := by
      unfold NormalizedCompletion.denominator
      rw [hc, Nat.sub_self]
    have hi : NormalizedCompletion.diagonalScale A=0 := by
      unfold NormalizedCompletion.diagonalScale NormalizedCompletion.natInverse
      rw [hd, Nat.cast_zero, inv_zero]
      rfl
    unfold NormalizedCompletion.completion scaledGram
    rw [hi, mul_zero, zero_mul]

theorem completion_zero_of_not_proper (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2 ≤ n) (A : Mask n) (hA : ¬ Proper A) (B : Mask n) :
    NormalizedCompletion.completion A B = 0 := by
  obtain ⟨v,hv⟩ := ClusterFactor.exists_cluster_factor em hn
  have ha : dot (v A) (v A)=0 :=
    (hv A A).trans (completion_diagonal_zero_of_not_proper hn A hA)
  have hz : v A=0 := (CutEuclideanGram.dot_self_zero_iff (v A)).mp ha
  rw [← hv A B, hz, dot_zero_left]

theorem exists_compressed_cluster_factor (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ v : Mask n → Fin (ProperClusterIndex.size n) → CutReal,
      ∀ A B, dot (v A) (v B) = NormalizedCompletion.completion A B := by
  let e := ProperClusterIndex.properEquivalence n
  let f : Fin (ProperClusterIndex.size n) → Mask n := fun i => (e i).val
  obtain ⟨w,hw⟩ := CutCoordinates.exists_gram_factor em (IndexedCompletion.familyMatrix f)
    (IndexedCompletion.familyMatrix_psd em hn f)
  let v : Mask n → Fin (ProperClusterIndex.size n) → CutReal :=
    fun A => if hA : Proper A then w (e.symm ⟨A,hA⟩) else 0
  refine ⟨v,?_⟩
  intro A B
  by_cases hA : Proper A
  · by_cases hB : Proper B
    · change dot (if h : Proper A then w (e.symm ⟨A,h⟩) else 0)
        (if h : Proper B then w (e.symm ⟨B,h⟩) else 0) = _
      rw [dif_pos hA, dif_pos hB]
      have heA : f (e.symm ⟨A,hA⟩)=A := congrArg Subtype.val (e.apply_symm_apply ⟨A,hA⟩)
      have heB : f (e.symm ⟨B,hB⟩)=B := congrArg Subtype.val (e.apply_symm_apply ⟨B,hB⟩)
      exact (hw (e.symm ⟨A,hA⟩) (e.symm ⟨B,hB⟩)).trans
        (by change NormalizedCompletion.completion (f _) (f _) = _; rw [heA,heB])
    · have hvB : v B=0 := dif_neg hB
      rw [hvB, dot_comm (v A) 0, dot_zero_left, NormalizedCompletion.completion_symmetric A B,
        completion_zero_of_not_proper em hn B hB A]
  · have hvA : v A=0 := dif_neg hA
    rw [hvA, dot_zero_left, completion_zero_of_not_proper em hn A hA B]

theorem exists_injective_proper_coefficient_map (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ v : Mask n → Fin (2^n-n-2) → CutReal,
      (∀ A B, dot (v A) (v B) = NormalizedCompletion.completion A B) ∧
      Function.Injective (fun a : {a : Mask n → CutReal // ProperSupport a} =>
        ClusterFactor.combineMasks v a.val) := by
  have hs := ProperClusterIndex.size_eq hn
  obtain ⟨v,hv⟩ := exists_compressed_cluster_factor em hn
  have hi : Function.Injective (fun a : {a : Mask n → CutReal // ProperSupport a} =>
      ClusterFactor.combineMasks v a.val) := by
    intro a b h
    apply Subtype.ext
    exact ClusterFactor.combineMasks_injective_on_proper em hn v hv a.val b.val
      a.property b.property h
  exact hs ▸ ⟨v,hv,hi⟩

end PHI1ACFree.CompressedClusterFactor
