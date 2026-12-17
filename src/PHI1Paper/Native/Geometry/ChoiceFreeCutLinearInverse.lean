module

public import PHI1Paper.Native.Geometry.ChoiceFreeCutMetricMatrix
public import PHI1ACFree.Native.Geometry.ChoiceFreeCutEuclideanMetric
public import PHI1ACFree.Native.ChoiceFreeCutPowerRigidity
public import PHI1ACFree.Native.ChoiceFreeSimpleIntegral
@[expose] public section

/-! # Constructive inverses of finite-dimensional cut linear maps

A square cut linear map that preserves apartness has an inverse. Its Gram
matrix is positive definite, so Schur elimination computes a left inverse.
The complementary orthogonal projection has trace zero, which forces every
column to vanish. This supplies the other inverse identity without rank or
any choice of a particular nonsingular minor.
-/

namespace PhiMeans.ChoiceFree.CutEuclidean

open BracketedReal

local notation "C" => CutReal
local notation "Q" => ConstructiveRational
variable {n : ℕ}
local notation "V" => Point Q n
local notation "M" => MetricMatrix Q n
local notation "End" => V →ₗ[C] V

/-- The basis vector with coordinate one at the indicated index. -/
def cutCoordinateBasisVector (i : Fin n) : V := fun j => if i = j then 1 else 0

private theorem sumFin_single_cut {n : ℕ} (i : Fin n) (x : C) :
    sumFin (fun j => if i = j then x else 0) = x := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      change (if (0 : Fin (n + 1)) = 0 then x else 0) +
        sumFin (fun j : Fin n => if (0 : Fin (n + 1)) = j.succ then x else 0) = x
      have h (j : Fin n) : (0 : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simp only [ite_true, h, ite_false, sumFin_zero, _root_.add_zero]
    | succ i =>
      change (if i.succ = (0 : Fin (n + 1)) then x else 0) +
        sumFin (fun j : Fin n => if i.succ = j.succ then x else 0) = x
      simp only [Fin.succ_ne_zero, ite_false, Fin.succ_inj, _root_.zero_add]
      exact ih i

private theorem sumFin_apply_cut {m : ℕ} (x : Fin m → V) (i : Fin n) :
    sumFin x i = sumFin (fun j => x j i) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change x 0 i + sumFin (fun j : Fin m => x j.succ) i =
      x 0 i + sumFin (fun j : Fin m => x j.succ i)
    rw [ih]

private theorem coordinateExpansion (x : V) : sumFin (fun i => (x i) • cutCoordinateBasisVector i) = x := by
  funext j
  rw [sumFin_apply_cut, ← sumFin_single_cut j (x j)]
  apply sumFin_congr
  intro i
  change x i * (if i = j then 1 else 0) = if j = i then x j else 0
  by_cases h : i = j
  · subst i
    simp only [ite_true, mul_one]
  · simp only [if_neg h, if_neg (Ne.symm h), mul_zero]

private theorem linearMap_sumFin_cut {m : ℕ} (L : End) (x : Fin m → V) :
    L (sumFin x) = sumFin (fun i => L (x i)) := by
  induction m with
  | zero => exact L.map_zero
  | succ m ih =>
    change L (x 0 + sumFin (fun j : Fin m => x j.succ)) =
      L (x 0) + sumFin (fun j : Fin m => L (x j.succ))
    rw [L.map_add, ih]

private theorem map_coordinateExpansion (L : End) (x : V) :
    sumFin (fun i => (x i) • L (cutCoordinateBasisVector i)) = L x := by
  have h := linearMap_sumFin_cut L (fun i => (x i) • cutCoordinateBasisVector i)
  simpa only [coordinateExpansion, map_smul] using h.symm

private theorem linearMap_apply_coordinate (L : End) (x : V) (i : Fin n) :
    L x i = sumFin (fun j => x j * L (cutCoordinateBasisVector j) i) := by
  rw [← map_coordinateExpansion L x, sumFin_apply_cut]
  rfl

private theorem dot_eq_sumFin (x y : V) : dot x y = sumFin (fun i => x i * y i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold dot
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
    change x 0 * y 0 + dot (fun j : Fin n => x j.succ) (fun j : Fin n => y j.succ) = _
    rw [ih]
    rfl

/-- The coordinate columns of a linear map represent that map. -/
theorem matrixMap_coordinateColumns (L : End) :
    matrixMap (fun i j => L (cutCoordinateBasisVector j) i) = L := by
  apply LinearMap.ext
  intro x
  funext i
  rw [matrixMap_apply, dot_eq_sumFin, linearMap_apply_coordinate L]
  exact sumFin_congr (fun _ => _root_.mul_comm _ _)

/-- Pairing with a coordinate basis vector returns that coordinate. -/
theorem dot_cutCoordinateBasisVector (i : Fin n) (x : V) : dot (cutCoordinateBasisVector i) x = x i := by
  rw [dot_eq_sumFin, ← sumFin_single_cut i (x i)]
  apply sumFin_congr
  intro j
  by_cases h : i = j
  · subst j
    change (if i = i then (1 : C) else 0) * x i = if i = i then x i else 0
    simp only [ite_true, one_mul]
  · change (if i = j then (1 : C) else 0) * x j = if i = j then x i else 0
    simp only [if_neg h, zero_mul]

private theorem norm_cutCoordinateBasisVector (i : Fin n) : norm (cutCoordinateBasisVector i) = 1 := by
  have hs : normSq (cutCoordinateBasisVector i) = 1 := by
    rw [normSq, dot_cutCoordinateBasisVector]
    change (if i = i then (1 : C) else 0) = 1
    simp only [ite_true]
  exact cutSqrt_eq_of_mul_self _ (ofBase_le_iff.mpr (by decide : (0 : Q) ≤ 1))
    ((one_mul (1 : C)).trans hs.symm)

private theorem dot_sumFin_left {m : ℕ} (x : Fin m → V) (y : V) :
    dot (sumFin x) y = sumFin (fun i => dot (x i) y) := by
  induction m with
  | zero =>
    change dot 0 y = 0
    simp only [dot_eq_sumFin, Pi.zero_apply, zero_mul, sumFin_zero]
  | succ m ih =>
    change dot (x 0 + sumFin (fun j : Fin m => x j.succ)) y =
      dot (x 0) y + sumFin (fun j : Fin m => dot (x j.succ) y)
    rw [dot_add, ih]

/-- The Euclidean adjoint computed from the columns of a cut linear map. -/
def cutLinearAdjoint (L : End) : End := matrixMap (fun i => L (cutCoordinateBasisVector i))

/-- The coordinate adjoint satisfies the adjoint identity. -/
theorem dot_cutLinearAdjoint (L : End) (x y : V) : dot x (cutLinearAdjoint L y) = dot (L x) y := by
  rw [← map_coordinateExpansion L x, dot_sumFin_left, dot_eq_sumFin]
  apply sumFin_congr
  intro i
  rw [dot_smul]
  rfl

def cutGramMatrix (L : End) : M := fun i j => dot (L (cutCoordinateBasisVector i)) (L (cutCoordinateBasisVector j))

theorem cutGramMatrix_symmetric (L : End) : IsSymmetricMatrix (cutGramMatrix L) :=
  fun _ _ => dot_comm _ _

theorem cutGramMatrix_apply (L : End) (x : V) :
    matrixMap (cutGramMatrix L) x = cutLinearAdjoint L (L x) := by
  funext i
  change dot (cutGramMatrix L i) x = dot (L (cutCoordinateBasisVector i)) (L x)
  rw [dot_comm (L (cutCoordinateBasisVector i)), ← map_coordinateExpansion L x, dot_sumFin_left,
    dot_eq_sumFin]
  apply sumFin_congr
  intro j
  rw [dot_smul, dot_comm (L (cutCoordinateBasisVector j))]
  exact _root_.mul_comm _ _

def cutLinearTrace (L : End) : C := sumFin (fun i => L (cutCoordinateBasisVector i) i)

theorem cutLinearTrace_comp_comm (L B : End) : cutLinearTrace (L.comp B) = cutLinearTrace (B.comp L) := by
  calc
    _ = sumFin (fun i => sumFin (fun j => B (cutCoordinateBasisVector i) j * L (cutCoordinateBasisVector j) i)) :=
      sumFin_congr (fun i => linearMap_apply_coordinate L (B (cutCoordinateBasisVector i)) i)
    _ = sumFin (fun i => sumFin (fun j => B (cutCoordinateBasisVector j) i * L (cutCoordinateBasisVector i) j)) :=
      sumFin_swap _
    _ = sumFin (fun i => sumFin (fun j => L (cutCoordinateBasisVector i) j * B (cutCoordinateBasisVector j) i)) :=
      sumFin_congr (fun _ => sumFin_congr (fun _ => _root_.mul_comm _ _))
    _ = _ := sumFin_congr (fun i => (linearMap_apply_coordinate B (L (cutCoordinateBasisVector i)) i).symm)

theorem sumFin_sub_cut (f g : Fin n → C) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  apply eq_sub_of_add_eq
  rw [← sumFin_add]
  exact sumFin_congr (fun i => sub_add_cancel _ _)

private theorem coordinate_le_sum_of_nonneg (f : Fin n → C) (h : ∀ i, 0 ≤ f i) (i : Fin n) :
    f i ≤ sumFin f := by
  rw [← sumFin_single_cut i (f i)]
  apply sumFin_le_sumFin
  intro j
  by_cases he : i = j
  · subst j
    rw [if_pos rfl]
  · rw [if_neg he]
    exact h j

theorem selfAdjoint_projection_eq_zero (P : End)
    (hself : ∀ u v, dot (P u) v = dot u (P v)) (hidem : ∀ u, P (P u) = P u)
    (htrace : cutLinearTrace P = 0) : P = 0 := by
  have hdiag (i : Fin n) : normSq (P (cutCoordinateBasisVector i)) = P (cutCoordinateBasisVector i) i := by
    rw [normSq, hself, hidem, dot_eq_sumFin, ← sumFin_single_cut i (P (cutCoordinateBasisVector i) i)]
    apply sumFin_congr
    intro j
    by_cases h : i = j
    · subst j
      change (if i = i then (1 : C) else 0) * P (cutCoordinateBasisVector i) i = _
      simp only [ite_true, one_mul]
    · change (if i = j then (1 : C) else 0) * P (cutCoordinateBasisVector i) j = _
      simp only [if_neg h, zero_mul]
  have hsum : sumFin (fun i => normSq (P (cutCoordinateBasisVector i))) = 0 :=
    (sumFin_congr hdiag).trans htrace
  have hz (i : Fin n) : P (cutCoordinateBasisVector i) = 0 := by
    have hb := coordinate_le_sum_of_nonneg (fun i => normSq (P (cutCoordinateBasisVector i)))
      (fun i => normSq_nonnegative _) i
    rw [hsum] at hb
    exact (normSq_eq_zero_iff _).mp (BracketedReal.le_antisymm hb (normSq_nonnegative _))
  apply LinearMap.ext
  intro x
  funext i
  change P x i = 0
  rw [linearMap_apply_coordinate]
  simp only [hz, Pi.zero_apply, mul_zero, sumFin_zero]

theorem linearMap_sub_cut (L : End) (x y : V) : L (x - y) = L x - L y := by
  apply eq_sub_of_add_eq
  rw [← L.map_add, sub_add_cancel]

/-- A square cut linear map with witnessed positive squared norm on apart
vectors has an inverse computed from its Gram matrix. -/
def cutLinearEquivOfNormSqPositive (L : End)
    (hpos : ∀ x, IsApartFromZero x → HasPositiveLowerBound (normSq (L x))) : V ≃ₗ[C] V := by
  let G := cutGramMatrix L
  have hG : IsPositiveDefiniteMatrix G := by
    intro x hx
    change HasPositiveLowerBound (dot x (matrixMap (cutGramMatrix L) x))
    rw [cutGramMatrix_apply, dot_cutLinearAdjoint]
    exact hpos x hx
  let E := positiveDefiniteMatrixEquiv G (cutGramMatrix_symmetric L) hG
  let B : End := E.symm.toLinearMap.comp (cutLinearAdjoint L)
  have hgram (x : V) : cutLinearAdjoint L (L (B x)) = cutLinearAdjoint L x := by
    rw [← cutGramMatrix_apply]
    change E (E.symm (cutLinearAdjoint L x)) = cutLinearAdjoint L x
    exact E.apply_symm_apply _
  have hleft (x : V) : B (L x) = x := by
    change E.symm (cutLinearAdjoint L (L x)) = x
    rw [← cutGramMatrix_apply]
    exact E.symm_apply_apply x
  let P : End := LinearMap.id - L.comp B
  have hP (x : V) : P x = x - L (B x) := rfl
  have hLself (x y : V) : dot (L (B x)) y = dot x (L (B y)) := by
    calc
      _ = dot (B x) (cutLinearAdjoint L y) := (dot_cutLinearAdjoint L _ _).symm
      _ = dot (B x) (cutLinearAdjoint L (L (B y))) := congrArg (dot (B x)) (hgram y).symm
      _ = dot (L (B x)) (L (B y)) := dot_cutLinearAdjoint L _ _
      _ = dot (L (B y)) (L (B x)) := dot_comm _ _
      _ = dot (B y) (cutLinearAdjoint L (L (B x))) := (dot_cutLinearAdjoint L _ _).symm
      _ = dot (B y) (cutLinearAdjoint L x) := congrArg (dot (B y)) (hgram x)
      _ = dot (L (B y)) x := dot_cutLinearAdjoint L _ _
      _ = _ := dot_comm _ _
  have hself (x y : V) : dot (P x) y = dot x (P y) := by
    rw [hP, hP, dot_sub, dot_comm x (y - L (B y)), dot_sub, dot_comm y x, dot_comm (L (B y)) x, hLself]
  have hidem (x : V) : P (P x) = P x := by
    have hBx : B (P x) = 0 := by rw [hP, linearMap_sub_cut, hleft, sub_self]
    rw [hP (P x), hBx, L.map_zero, sub_zero]
  have htrace : cutLinearTrace P = 0 := by
    change sumFin (fun i => cutCoordinateBasisVector i i - L (B (cutCoordinateBasisVector i)) i) = 0
    rw [sumFin_sub_cut]
    change cutLinearTrace (LinearMap.id : End) - cutLinearTrace (L.comp B) = 0
    rw [cutLinearTrace_comp_comm]
    exact sub_eq_zero.mpr (sumFin_congr (fun i => (congrFun (hleft (cutCoordinateBasisVector i)) i).symm))
  have hp := selfAdjoint_projection_eq_zero P hself hidem htrace
  refine ⟨L, B, hleft, fun y => ?_⟩
  exact (sub_eq_zero.mp (show y - L (B y) = 0 by rw [← hP, hp]; rfl)).symm

@[simp] theorem cutLinearEquivOfNormSqPositive_apply (L : End) (hpos) (x : V) :
    cutLinearEquivOfNormSqPositive L hpos x = L x := rfl

/-- An apart coordinate gives a witnessed positive squared norm. -/
theorem normSq_hasPositiveLowerBound_of_apart {x : V} (hx : IsApartFromZero x) : HasPositiveLowerBound (normSq x) := by
  obtain ⟨i, hi⟩ := hx
  apply (hasPositiveLowerBound_mul hi hi).mono
  rw [cutAbs_mul_self, normSq, dot_eq_sumFin]
  exact coordinate_le_sum_of_nonneg (fun j => x j * x j) (fun j => cutMul_self_nonneg (x j)) i

/-- Each absolute coordinate is bounded by the Euclidean norm. -/
theorem cutAbs_coordinate_le_norm (x : V) (i : Fin n) : cutAbs (x i) ≤ norm x := by
  have h := abs_dot_le_norm_mul (cutCoordinateBasisVector i) x
  rwa [dot_cutCoordinateBasisVector, norm_cutCoordinateBasisVector, one_mul] at h

private theorem norm_sumFin_le {m : ℕ} (x : Fin m → V) : norm (sumFin x) ≤ sumFin (fun i => norm (x i)) := by
  induction m with
  | zero =>
    change norm (0 : V) ≤ 0
    rw [(norm_eq_zero_iff (0 : V)).mpr rfl]
  | succ m ih =>
    change norm (x 0 + sumFin (fun i : Fin m => x i.succ)) ≤
      norm (x 0) + sumFin (fun i : Fin m => norm (x i.succ))
    exact (norm_add_le _ _).trans (BracketedReal.add_le_add le_rfl (ih _))

/-- A bound on every absolute coordinate gives a Euclidean norm bound. -/
theorem norm_le_nsmul_of_cutAbs_coordinate_le (x : V) {D : C} (h : ∀ i, cutAbs (x i) ≤ D) :
    norm x ≤ n • D := by
  have hc : sumFin (fun _ : Fin n => D) = n • D := by
    clear h x
    induction n with
    | zero => rfl
    | succ m ih =>
      change D + sumFin (fun _ : Fin m => D) = (m + 1) • D
      rw [ih, succ_nsmul, _root_.add_comm]
  calc
    _ = norm (sumFin (fun i => (x i) • cutCoordinateBasisVector i)) := congrArg norm (coordinateExpansion x).symm
    _ ≤ sumFin (fun i => norm ((x i) • cutCoordinateBasisVector i)) := norm_sumFin_le _
    _ ≤ sumFin (fun _ : Fin n => D) := by
      apply sumFin_le_sumFin
      intro i
      rw [norm_smul, norm_cutCoordinateBasisVector, mul_one]
      exact h i
    _ = _ := hc

/-- Every square apartness-preserving cut linear map is a linear equivalence. -/
def cutLinearEquivOfApartnessPreserving (L : End) (hL : ∀ x, IsApartFromZero x → IsApartFromZero (L x)) :
    V ≃ₗ[C] V := cutLinearEquivOfNormSqPositive L (fun x hx => normSq_hasPositiveLowerBound_of_apart (hL x hx))

@[simp] theorem cutLinearEquivOfApartnessPreserving_apply (L : End) (hL) (x : V) :
    cutLinearEquivOfApartnessPreserving L hL x = L x := rfl

/-- A witnessed Euclidean lower bound gives a constructive inverse. -/
def cutLinearEquivOfNormSqLowerBound (L : End) {c : C} (hc : HasPositiveLowerBound c)
    (hL : ∀ x, c * normSq x ≤ normSq (L x)) : V ≃ₗ[C] V :=
  cutLinearEquivOfNormSqPositive L (fun x hx => (hasPositiveLowerBound_mul hc
    (normSq_hasPositiveLowerBound_of_apart hx)).mono (hL x))

@[simp] theorem cutLinearEquivOfNormSqLowerBound_apply (L : End) {c : C} (hc : HasPositiveLowerBound c) (hL) (x : V) :
    cutLinearEquivOfNormSqLowerBound L hc hL x = L x := rfl

end PhiMeans.ChoiceFree.CutEuclidean
