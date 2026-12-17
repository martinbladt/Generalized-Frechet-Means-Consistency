module

public import PHI1ACFree.IndexedCompletion
public import PHI1ACFree.CutCoordinates

@[expose] public section

namespace PHI1ACFree.ClusterFactor
open MaskAlgebra TreeAtoms
open PHI1Choice.FiniteGram

section Algebra
variable {K : Type*} [CommRing K]

def combineMasks {n d : ℕ} (v : Mask n → Fin d → K) (a : Mask n → K) : Fin d → K :=
  fun j => sum (fun A => a A * v A j)

theorem combineMasks_sub {n d : ℕ} (v : Mask n → Fin d → K) (a b : Mask n → K) :
    combineMasks v (fun A => a A-b A) = combineMasks v a - combineMasks v b := by
  funext j
  change (sum (fun A => (a A-b A)*v A j)) = _
  simp only [sub_mul, sum_sub]
  rfl

theorem dot_combineMasks_left {n d : ℕ} (v : Mask n → Fin d → K)
    (a : Mask n → K) (y : Fin d → K) :
    dot (combineMasks v a) y = sum (fun A => a A * dot (v A) y) := by
  rw [IndexedCompletion.dot_eq_finSum]
  calc
    _ = finSum (fun j => sum (fun A => a A*(v A j*y j))) := by
      apply congrArg finSum
      funext j
      unfold combineMasks
      rw [← sum_mul_right]
      apply congrArg sum
      funext A
      ring
    _ = sum (fun A => finSum (fun j => a A*(v A j*y j))) := finSum_sum_swap _
    _ = _ := by simp only [finSum_mul_left, ← IndexedCompletion.dot_eq_finSum]

theorem dot_combineMasks_right {n d : ℕ} (v : Mask n → Fin d → K)
    (x : Fin d → K) (a : Mask n → K) :
    dot x (combineMasks v a) = sum (fun A => a A * dot x (v A)) := by
  rw [dot_comm x, dot_combineMasks_left]
  apply congrArg sum
  funext A
  rw [dot_comm (v A) x]

theorem dot_combineMasks {n d : ℕ} (v : Mask n → Fin d → K)
    (a b : Mask n → K) :
    dot (combineMasks v a) (combineMasks v b) =
      sum (fun A => a A*sum (fun B => b B*dot (v A) (v B))) := by
  rw [dot_combineMasks_left]
  apply congrArg sum
  funext A
  rw [dot_combineMasks_right]

end Algebra

open PhiMeans.ChoiceFree
local instance : IsOrderedRing CutReal := CutScalars.orderedRing

theorem exists_cluster_factor (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2 ≤ n) :
    ∃ v : Mask n → Fin (MaskIndex.size n) → CutReal,
      ∀ A B, dot (v A) (v B) = NormalizedCompletion.completion A B := by
  obtain ⟨w, hw⟩ := CutCoordinates.exists_gram_factor em (IndexedCompletion.matrix n)
    (IndexedCompletion.matrix_psd em hn)
  refine ⟨fun A => w (MaskIndex.encode A), ?_⟩
  intro A B
  exact (hw (MaskIndex.encode A) (MaskIndex.encode B)).trans (IndexedCompletion.matrix_on_masks A B)

theorem combineMasks_injective_on_proper (em : ∀ P : Prop, P ∨ ¬P)
    {n d : ℕ} (hn : 2 ≤ n) (v : Mask n → Fin d → CutReal)
    (hv : ∀ A B, dot (v A) (v B) = NormalizedCompletion.completion A B)
    (a b : Mask n → CutReal) (ha : ProperSupport a) (hb : ProperSupport b)
    (he : combineMasks v a = combineMasks v b) : a=b := by
  rcases em (a=b) with hab | hab
  · exact hab
  · have hd : ProperSupport (fun A => a A-b A) := by
      intro A hA
      change a A-b A=0
      rw [ha A hA, hb A hA, sub_self]
    have hdn : (fun A => a A-b A) ≠ 0 := by
      intro hz
      apply hab
      funext A
      exact sub_eq_zero.mp (congrFun hz A)
    have hp := NormalizedCompletion.completion_positive em hn (fun A => a A-b A) hd hdn
    have hq : quadratic NormalizedCompletion.completion (fun A => a A-b A) =
        dot (combineMasks v (fun A => a A-b A)) (combineMasks v (fun A => a A-b A)) := by
      rw [dot_combineMasks]
      simp only [hv]
      rfl
    rw [hq, combineMasks_sub, he, sub_self, dot_zero_left] at hp
    exact False.elim (lt_irrefl 0 hp)

theorem exists_injective_proper_coefficient_map (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ v : Mask n → Fin (MaskIndex.size n) → CutReal,
      (∀ A B, dot (v A) (v B) = NormalizedCompletion.completion A B) ∧
      Function.Injective (fun a : {a : Mask n → CutReal // ProperSupport a} =>
        combineMasks v a.val) := by
  obtain ⟨v, hv⟩ := exists_cluster_factor em hn
  refine ⟨v, hv, ?_⟩
  intro a b h
  apply Subtype.ext
  exact combineMasks_injective_on_proper em hn v hv a.val b.val a.property b.property h

end PHI1ACFree.ClusterFactor
