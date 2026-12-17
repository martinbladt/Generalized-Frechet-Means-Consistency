module

public import PHI1ACFree.Native.ChoiceFreeCutSqrt
public import PHI1ACFree.Native.Geometry.ChoiceFreeCutEuclidean
@[expose] public section

/-! # The cut-valued Euclidean metric

The square root of the positive definite coordinate pairing defines a
metric. The proof of Cauchy–Schwarz uses an identity between finite sums
of squares, without dividing by the norm of either vector.
-/

namespace PhiMeans.ChoiceFree.CutEuclidean

open BracketedReal

variable {Q : Type*} [Field Q] [LinearOrder Q] [IsStrictOrderedRing Q] [DenselyOrdered Q]

private local instance (priority := 2000) orderedAddMonoidOfStrictOrder : IsOrderedAddMonoid Q :=
  (IsStrictOrderedRing.toIsOrderedCancelAddMonoid (R := Q)).toIsOrderedAddMonoid

local notation "C" => BracketedReal Q

variable {n : ℕ}
local notation "V" => Point Q n

private theorem cut_mul_nonneg {a b : C} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  simpa only [mul_zero] using mul_le_mul_of_nonnegative ha (le_rfl : (0 : C) ≤ 0) le_rfl hb

private theorem cut_le_of_sub_nonnegative {a b : C} (h : 0 ≤ b - a) : a ≤ b := by
  have h' := BracketedReal.add_le_add h (le_rfl : a ≤ a)
  simpa only [_root_.zero_add, sub_add_cancel] using h'

private def listPair {ι : Type*} (s : List ι) (x y : ι → C) : C :=
  (s.map fun i => x i * y i).sum

private theorem sum_square_cross {ι : Type*} (s : List ι) (x y : ι → C) (a b : C) :
    listPair s (fun i => a * y i - b * x i) (fun i => a * y i - b * x i) =
      a * a * listPair s y y + b * b * listPair s x x - 2 * a * b * listPair s x y := by
  induction s with
  | nil => simp [listPair]
  | cons i s ih =>
    simp only [listPair, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

private theorem listPair_self_nonneg {ι : Type*} (s : List ι) (x : ι → C) :
    0 ≤ listPair s x x := by
  induction s with
  | nil => exact le_rfl
  | cons i s ih => exact BracketedReal.add_nonneg (cutMul_self_nonneg (x i)) ih

private theorem listPair_cauchy_schwarz {ι : Type*} (s : List ι) (x y : ι → C) :
    0 ≤ listPair s x x * listPair s y y - listPair s x y * listPair s x y := by
  induction s with
  | nil => simp [listPair]
  | cons i s ih =>
    let z j := x i * y j - y i * x j
    have h : listPair (i :: s) x x * listPair (i :: s) y y -
        listPair (i :: s) x y * listPair (i :: s) x y =
        listPair s z z + (listPair s x x * listPair s y y - listPair s x y * listPair s x y) := by
      rw [show listPair s z z = _ from sum_square_cross s x y (x i) (y i)]
      simp only [listPair, List.map_cons, List.sum_cons]
      ring
    rw [h]
    exact BracketedReal.add_nonneg (listPair_self_nonneg s z) ih

variable [Archimedean Q]

/-- The cut-valued Euclidean norm. -/
def norm (x : V) : C := cutSqrt (normSq x) (normSq_nonnegative x)

theorem norm_nonnegative (x : V) : 0 ≤ norm x := cutSqrt_nonnegative (normSq_nonnegative x)

theorem norm_mul_self (x : V) : norm x * norm x = normSq x := cutSqrt_mul_self (normSq_nonnegative x)

theorem norm_eq_zero_iff (x : V) : norm x = 0 ↔ x = 0 := by
  rw [← cutMul_self_eq_zero_iff (norm x), norm_mul_self, normSq_eq_zero_iff]

theorem abs_dot_le_norm_mul (x y : V) : cutAbs (dot x y) ≤ norm x * norm y := by
  apply le_of_cutMul_self_le_cutMul_self (cut_mul_nonneg (norm_nonnegative x) (norm_nonnegative y))
  rw [cutAbs_mul_self]
  have h : (norm x * norm y) * (norm x * norm y) = normSq x * normSq y := calc
    _ = (norm x * norm x) * (norm y * norm y) := by ring
    _ = _ := by rw [norm_mul_self, norm_mul_self]
  rw [h]
  exact cut_le_of_sub_nonnegative (listPair_cauchy_schwarz (List.finRange n) x y)

theorem norm_add_le (x y : V) : norm (x + y) ≤ norm x + norm y := by
  apply le_of_cutMul_self_le_cutMul_self (BracketedReal.add_nonneg (norm_nonnegative x) (norm_nonnegative y))
  have hd := (le_cutAbs (dot x y)).trans (abs_dot_le_norm_mul x y)
  have hdiag : normSq (x + y) = normSq x + normSq y + (dot x y + dot x y) := by
    change dot (x + y) (x + y) = _
    rw [dot_add, dot_comm x (x + y), dot_comm y (x + y), dot_add, dot_add, dot_comm y x]
    change (normSq x + dot x y) + (dot x y + normSq y) = _
    abel
  calc
    _ = normSq x + normSq y + (dot x y + dot x y) := (norm_mul_self (x + y)).trans hdiag
    _ ≤ normSq x + normSq y + (norm x * norm y + norm x * norm y) :=
      BracketedReal.add_le_add le_rfl (BracketedReal.add_le_add hd hd)
    _ = _ := by rw [← norm_mul_self x, ← norm_mul_self y]; ring

theorem norm_smul (t : C) (x : V) : norm (t • x) = cutAbs t * norm x := by
  have hdiag : normSq (t • x) = (t * t) * normSq x := by
    change dot (t • x) (t • x) = (t * t) * dot x x
    rw [dot_smul, dot_comm x (t • x), dot_smul, _root_.mul_assoc]
  apply cutSqrt_eq_of_mul_self _ (cut_mul_nonneg (cutAbs_nonneg t) (norm_nonnegative x))
  calc
    _ = (cutAbs t * cutAbs t) * (norm x * norm x) := by ring
    _ = _ := by rw [cutAbs_mul_self, norm_mul_self, hdiag]

theorem norm_neg (x : V) : norm (-x) = norm x := by
  have h : (-1 : C) • x = -x := neg_one_smul C x
  rw [← h, norm_smul, cutAbs_neg]
  have hone : (0 : C) ≤ 1 := ofBase_le_iff.mpr zero_le_one
  rw [show cutAbs (1 : C) = 1 from ?_, one_mul]
  have hn := BracketedReal.add_le_add hone (le_rfl : -(1 : C) ≤ -(1 : C))
  have hn' : -(1 : C) ≤ 0 := by simpa only [_root_.zero_add, add_neg_cancel] using hn
  simp only [cutAbs, posPart_of_nonneg hone, posPart_of_nonpos hn', _root_.add_zero]

/-- Euclidean distance satisfying all the cut-valued metric axioms. -/
def distanceData : DistanceData C V where
  dist x y := norm (x - y)
  nonnegative x y := norm_nonnegative (x - y)
  eq_zero_iff x y := (norm_eq_zero_iff (x - y)).trans sub_eq_zero
  symmetric x y := by rw [← neg_sub y x, norm_neg]
  triangle x y z := by
    have h : x - z = (x - y) + (y - z) := (sub_add_sub_cancel x y z).symm
    rw [h]
    exact norm_add_le _ _

theorem distance_mul_self (x y : V) :
    distanceData.dist x y * distanceData.dist x y = distanceSq x y := norm_mul_self (x - y)

/-- The metric bisector is the affine level set with normal `b - a`. -/
theorem distance_bisector_iff (x a b : V) :
    distanceData.dist x a = distanceData.dist x b ↔
      (2 : ℕ) • dot (b - a) x = normSq b - normSq a := by
  rw [← distanceSq_bisector_iff, ← distance_mul_self, ← distance_mul_self]
  constructor
  · intro h
    rw [h]
  · intro h
    exact BracketedReal.le_antisymm
      (le_of_cutMul_self_le_cutMul_self (distanceData.nonnegative x b) h.le)
      (le_of_cutMul_self_le_cutMul_self (distanceData.nonnegative x a) h.ge)

/-- Straight geodesics have constant speed in the actual Euclidean distance. -/
theorem distance_geodesic (p v : V) (s t : C) :
    distanceData.dist (geodesic p v s) (geodesic p v t) = cutAbs (s - t) * norm v := by
  change norm ((p + s • v) - (p + t • v)) = _
  rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul]

end PhiMeans.ChoiceFree.CutEuclidean
