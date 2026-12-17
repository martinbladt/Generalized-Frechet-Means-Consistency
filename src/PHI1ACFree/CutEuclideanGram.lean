module

public import PHI1ACFree.CutCoordinates
public import PHI1ACFree.Native.Geometry.ChoiceFreeCutEuclideanMetric

@[expose] public section

/-! # The coordinate-factor theorem in the actual cut-valued Euclidean metric

The recursive finite dot product is proved equal to the native Euclidean
pairing. Consequently the factorization and collision results concern the
actual metric, including its proved triangle inequality.
-/

namespace PHI1ACFree.CutEuclideanGram

open PhiMeans.ChoiceFree
open PHI1Choice.FiniteGram
open PHI1ACFree.PSDGram

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

theorem native_dot_eq_recursive {d : ℕ} (x y : Fin d → CutReal) :
    CutEuclidean.dot x y = dot x y := by
  unfold CutEuclidean.dot
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
    change x 0*y 0 + ((List.finRange d).map
      (fun i => x i.succ*y i.succ)).sum = x 0*y 0 + dot
      (fun i : Fin d => x i.succ) (fun i => y i.succ)
    rw [ih]

theorem dot_self_nonnegative {d : ℕ} (x : Fin d → CutReal) : 0 ≤ dot x x := by
  rw [← native_dot_eq_recursive]
  exact CutEuclidean.normSq_nonnegative x

theorem dot_self_zero_iff {d : ℕ} (x : Fin d → CutReal) : dot x x=0 ↔ x=0 := by
  rw [← native_dot_eq_recursive]
  exact CutEuclidean.normSq_eq_zero_iff x

theorem positiveSemidefinite_of_factor {r d : ℕ}
    (M : Fin r → Fin r → CutReal) (v : Fin r → Fin d → CutReal)
    (hv : ∀ i j, gram v i j=M i j) : PositiveSemidefinite M := by
  refine ⟨?_, fun a => ?_⟩
  · intro i j
    rw [← hv i j, ← hv j i]
    exact dot_comm _ _
  · rw [CutCoordinates.form_eq_coordinate_pairing M v hv]
    exact dot_self_nonnegative _

/-- Positive semidefiniteness is exactly realizability as an actual finite
Euclidean coordinate Gram matrix over the native real numbers. -/
theorem positiveSemidefinite_iff_factor (em : ∀ P : Prop, P ∨ ¬P)
    {r : ℕ} (M : Fin r → Fin r → CutReal) :
    PositiveSemidefinite M ↔
      ∃ v : Fin r → Fin r → CutReal, ∀ i j, gram v i j=M i j := by
  constructor
  · exact CutCoordinates.exists_gram_factor em M
  · rintro ⟨v, hv⟩
    exact positiveSemidefinite_of_factor M v hv

theorem distance_squared_eq_form {r d : ℕ}
    (M : Fin r → Fin r → CutReal) (v : Fin r → Fin d → CutReal)
    (hv : ∀ i j, gram v i j=M i j) (a b : Fin r → CutReal) :
    CutEuclidean.distanceData.dist (combine v a) (combine v b) *
      CutEuclidean.distanceData.dist (combine v a) (combine v b) =
      form M (a-b) (a-b) := by
  rw [CutEuclidean.distance_mul_self]
  change CutEuclidean.dot (combine v a-combine v b)
    (combine v a-combine v b) = form M (a-b) (a-b)
  rw [native_dot_eq_recursive, ← combine_sub]
  exact (CutCoordinates.form_eq_coordinate_pairing M v hv (a-b) (a-b)).symm

theorem coordinate_collision_iff {r d : ℕ}
    (M : Fin r → Fin r → CutReal) (v : Fin r → Fin d → CutReal)
    (hv : ∀ i j, gram v i j=M i j) (a b : Fin r → CutReal) :
    combine v a = combine v b ↔ form M (a-b) (a-b)=0 := by
  rw [CutCoordinates.form_eq_coordinate_pairing M v hv, dot_self_zero_iff,
    combine_sub, sub_eq_zero]

/-- Equal Gram factors in any two target dimensions yield the same actual
Euclidean distances on all finite combinations. -/
theorem equal_gram_preserves_distances {r d e : ℕ}
    (v : Fin r → Fin d → CutReal) (w : Fin r → Fin e → CutReal)
    (h : ∀ i j, gram v i j=gram w i j) (a b : Fin r → CutReal) :
    CutEuclidean.distanceData.dist (combine v a) (combine v b) =
      CutEuclidean.distanceData.dist (combine w a) (combine w b) := by
  have hs : CutEuclidean.distanceData.dist (combine v a) (combine v b) *
      CutEuclidean.distanceData.dist (combine v a) (combine v b) =
      CutEuclidean.distanceData.dist (combine w a) (combine w b) *
      CutEuclidean.distanceData.dist (combine w a) (combine w b) := by
    rw [distance_squared_eq_form (gram w) v h,
      distance_squared_eq_form (gram w) w (fun _ _ => rfl)]
  exact le_antisymm
    (BracketedReal.le_of_cutMul_self_le_cutMul_self
      (CutEuclidean.distanceData.nonnegative _ _) hs.le)
    (BracketedReal.le_of_cutMul_self_le_cutMul_self
      (CutEuclidean.distanceData.nonnegative _ _) hs.ge)

end PHI1ACFree.CutEuclideanGram
