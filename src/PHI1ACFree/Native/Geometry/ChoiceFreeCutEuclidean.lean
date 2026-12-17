module

public import PHI1ACFree.Native.ChoiceFreeCutNorm
public import PhiMeans.Geometry.BisectorChoiceFree
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Equiv.Defs

@[expose] public section

/-! # Flat Euclidean geometry over bracketed cuts

Finite coordinate sums give a positive definite pairing. The flat
exponential is translation and has the identity as its differential. Its
Gauss identity and the affine equation of a bisector use this same pairing.
-/

namespace PhiMeans.ChoiceFree.BracketedReal

variable {Q : Type*} [Field Q] [LinearOrder Q] [IsStrictOrderedRing Q] [DenselyOrdered Q]

private local instance (priority := 2000) orderedAddMonoidOfStrictOrder : IsOrderedAddMonoid Q :=
  (IsStrictOrderedRing.toIsOrderedCancelAddMonoid (R := Q)).toIsOrderedAddMonoid

attribute [local instance 2000] orderedRingOfStrictLinearOrder

local notation "C" => BracketedReal Q

private theorem posPart_mul_posPart_neg (x : C) : posPart x * posPart (-x) = 0 := by
  rw [signedMul_eq_mulNonneg (posPart_nonneg x) (posPart_nonneg (-x))]
  apply le_antisymm ?_ (mulNonneg_nonneg _ _ _ _)
  intro q hq
  obtain ⟨a, b, ha, hb, ha', hb', hq⟩ := mulNonneg_lower.mp hq
  change q < 0
  by_cases haz : a = 0
  · rwa [haz, zero_mul] at hq
  by_cases hbz : b = 0
  · rwa [hbz, mul_zero] at hq
  have ha_pos : 0 < a := lt_of_not_ge fun h => haz (_root_.le_antisymm h ha)
  have hb_pos : 0 < b := lt_of_not_ge fun h => hbz (_root_.le_antisymm h hb)
  obtain ⟨r, hr, hra⟩ := exists_between ha_pos
  obtain ⟨s, hs, hsb⟩ := exists_between hb_pos
  have hxr := (posPart_lower x r).mp (ha' r hra)
  have hxs := (posPart_lower (-x) s).mp (hb' s hsb)
  obtain ⟨u, hxu, hsu⟩ := neg_lower.mp (hxs.resolve_right (not_lt_of_ge hs.le))
  have hru := x.lt_of_lower_of_not_lower (hxr.resolve_right (not_lt_of_ge hr.le)) hxu
  exact False.elim ((not_lt_of_ge (neg_nonpos.mpr (hr.trans hru).le)) (hs.trans hsu))

/-- Squaring is unchanged by taking the cut absolute value. -/
theorem cutAbs_mul_self (x : C) : cutAbs x * cutAbs x = x * x := by
  have hx := posPart_add_neg_posPart_neg x
  have hz := posPart_mul_posPart_neg x
  calc
    cutAbs x * cutAbs x = (posPart x + posPart (-x)) * (posPart x + posPart (-x)) := rfl
    _ = (posPart x + -posPart (-x)) * (posPart x + -posPart (-x)) := by
      simp only [add_mul, mul_add, mul_neg, neg_mul, hz,
        _root_.mul_comm (posPart (-x)) (posPart x), neg_zero]
      abel
    _ = x * x := by rw [hx]

/-- Squares in the cut ring are nonnegative. -/
theorem cutMul_self_nonneg (x : C) : 0 ≤ x * x := by
  rw [← cutAbs_mul_self x, signedMul_eq_mulNonneg (cutAbs_nonneg x) (cutAbs_nonneg x)]
  exact mulNonneg_nonneg _ _ _ _

/-- A square is zero only at zero, even though cut comparison is not decidable. -/
theorem cutMul_self_eq_zero_iff (x : C) : x * x = 0 ↔ x = 0 := by
  refine ⟨fun h => (cutAbs_eq_zero_iff x).mp ?_, fun h => by rw [h, zero_mul]⟩
  apply le_antisymm ?_ (cutAbs_nonneg x)
  intro q hq
  change q < 0
  apply Decidable.byContradiction
  intro hq₀
  obtain ⟨r, hqr, hr⟩ := (cutAbs x).rounded hq
  have hr_pos := (le_of_not_gt hq₀).trans_lt hqr
  have hp : (cutAbs x * cutAbs x).lower 0 := by
    rw [signedMul_eq_mulNonneg (cutAbs_nonneg x) (cutAbs_nonneg x)]
    exact mulNonneg_lower.mpr ⟨r, r, hr_pos.le, hr_pos.le, ofBase_le_of_lower hr,
      ofBase_le_of_lower hr, mul_pos hr_pos hr_pos⟩
  rw [cutAbs_mul_self, h] at hp
  exact (lt_irrefl (0 : Q)) hp

end PhiMeans.ChoiceFree.BracketedReal

namespace PhiMeans.ChoiceFree.CutEuclidean

open BracketedReal

variable {Q : Type*} [Field Q] [LinearOrder Q] [IsStrictOrderedRing Q] [DenselyOrdered Q]

private local instance (priority := 2000) orderedAddMonoidOfStrictOrder : IsOrderedAddMonoid Q :=
  (IsStrictOrderedRing.toIsOrderedCancelAddMonoid (R := Q)).toIsOrderedAddMonoid

local notation "C" => BracketedReal Q

/-- Euclidean coordinates indexed by a finite ordinal. -/
abbrev Point (Q : Type*) [Field Q] [LinearOrder Q] [IsStrictOrderedRing Q] [DenselyOrdered Q]
    (n : ℕ) := Fin n → BracketedReal Q

variable {n : ℕ}
local notation "V" => Point Q n

/-- The constant Euclidean pairing in coordinates. -/
def dot (x y : V) : C := ((List.finRange n).map fun i => x i * y i).sum

theorem dot_comm (x y : V) : dot x y = dot y x := by
  simp only [dot, mul_comm (x _) (y _)]

theorem dot_add (x y z : V) : dot (x + y) z = dot x z + dot y z := by
  simp only [dot, Pi.add_apply, add_mul]
  generalize List.finRange n = s
  induction s with
  | nil => simp
  | cons i s ih => simp only [List.map_cons, List.sum_cons, ih]; abel

theorem dot_sub (x y z : V) : dot (x - y) z = dot x z - dot y z := by
  simp only [dot, Pi.sub_apply, sub_mul]
  generalize List.finRange n = s
  induction s with
  | nil => simp
  | cons i s ih => simp only [List.map_cons, List.sum_cons, ih]; abel

theorem dot_smul (t : C) (x y : V) : dot (t • x) y = t * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, _root_.mul_assoc]
  generalize List.finRange n = s
  induction s with
  | nil => simp
  | cons i s ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

/-- A squared Euclidean norm. -/
def normSq (x : V) : C := dot x x

private theorem sum_coordinate_squares_nonnegative (x : V) (s : List (Fin n)) :
    0 ≤ (s.map fun i => x i * x i).sum := by
  induction s with
  | nil => rw [List.map_nil, List.sum_nil]
  | cons j u hu =>
    rw [List.map_cons, List.sum_cons]
    exact BracketedReal.add_nonneg (cutMul_self_nonneg (x j)) hu

theorem normSq_nonnegative (x : V) : 0 ≤ normSq x :=
  sum_coordinate_squares_nonnegative x (List.finRange n)

private theorem coordinate_square_le_normSq (x : V) (i : Fin n) :
    x i * x i ≤ normSq x := by
  unfold normSq dot
  have h : ∀ s : List (Fin n), i ∈ s → x i * x i ≤ (s.map fun j => x j * x j).sum := by
    intro s
    induction s with
    | nil => intro hi; exact (List.not_mem_nil hi).elim
    | cons j s ih =>
      intro hi
      rw [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hi with rfl | hi
      · simpa only [_root_.add_zero] using BracketedReal.add_le_add (le_rfl : x i * x i ≤ _)
          (sum_coordinate_squares_nonnegative x s)
      · simpa only [_root_.zero_add] using BracketedReal.add_le_add (cutMul_self_nonneg (x j)) (ih hi)
  exact h _ (List.mem_finRange i)

theorem normSq_eq_zero_iff (x : V) : normSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have hi := coordinate_square_le_normSq x i
    rw [h] at hi
    exact (cutMul_self_eq_zero_iff _).mp (BracketedReal.le_antisymm hi (cutMul_self_nonneg _))
  · rintro rfl
    simp only [normSq, dot, Pi.zero_apply, zero_mul]
    generalize List.finRange n = s
    induction s with
    | nil => rfl
    | cons i s ih => rw [List.map_cons, List.sum_cons, ih, _root_.zero_add]

theorem dot_injective : Function.Injective (dot (Q := Q) (n := n)) :=
  PhiMeans.Geometry.injective_pairing_of_diagonal_ne_zero dot dot_sub
    fun x => (normSq_eq_zero_iff x).mp

/-- Squared Euclidean distance. -/
def distanceSq (x y : V) : C := normSq (x - y)

theorem distanceSq_eq_zero_iff (x y : V) : distanceSq x y = 0 ↔ x = y :=
  (normSq_eq_zero_iff (x - y)).trans sub_eq_zero

theorem distanceSq_polarization (x a : V) :
    distanceSq x a = normSq x + normSq a - (2 : ℕ) • dot a x := by
  have hr (u v w : V) : dot u (v - w) = dot u v - dot u w := by
    rw [dot_comm u (v - w), dot_sub, dot_comm v u, dot_comm w u]
  simp only [distanceSq, normSq, dot_sub, hr, dot_comm x a, two_nsmul]
  abel

/-- The squared-distance bisector is the level set of its normal covector. -/
theorem distanceSq_bisector_iff (x a b : V) :
    distanceSq x a = distanceSq x b ↔ (2 : ℕ) • dot (b - a) x = normSq b - normSq a :=
  PhiMeans.Geometry.squaredDistance_bisector_iff_of_polarization
    distanceSq normSq dot distanceSq_polarization dot_sub x a b

/-- Distinct centres give a nonzero normal covector. -/
theorem bisector_normal_ne_zero {a b : V} (hab : a ≠ b) : dot (b - a) ≠ 0 := by
  intro h
  have hdiag := congrFun h (b - a)
  exact hab (sub_eq_zero.mp ((normSq_eq_zero_iff _).mp hdiag)).symm

/-- The straight geodesic starting at `p` with initial velocity `v`. -/
def geodesic (p v : V) (t : C) : V := p + t • v

/-- Its time-one exponential, defined on the entire tangent space. -/
def exp (p : V) : V ≃ V where
  toFun v := p + v
  invFun x := x - p
  left_inv v := by
    change p + v - p = v
    rw [_root_.add_comm p v, add_sub_cancel_right]
  right_inv x := by
    change p + (x - p) = x
    rw [_root_.add_comm p (x - p), sub_add_cancel]

@[simp] theorem exp_apply (p v : V) : exp p v = p + v := rfl

@[simp] theorem exp_symm_apply (p x : V) : (exp p).symm x = x - p := rfl

theorem geodesic_one (p v : V) : geodesic p v 1 = exp p v := by
  simp [geodesic]

/-- The coordinate Fréchet differential of the flat exponential. -/
def expDifferential (_p _v : V) : V ≃ₗ[C] V := LinearEquiv.refl C V

/-- The differential gives the exact displacement, hence has zero first-order remainder.
The linear equivalence exhibits its inverse at every point. -/
theorem exp_eq_add_differential (p v h : V) :
    exp p (v + h) = exp p v + expDifferential p v h := by
  simp [expDifferential, _root_.add_assoc]

/-- Gauss's identity for the flat exponential on bracketed cut coordinates. -/
theorem gauss_exp (p v w : V) :
    dot (expDifferential p v v) (expDifferential p v w) = dot v w := rfl

/-- The flat Jacobi variation in the initial velocity is the exact affine term. -/
theorem geodesic_vary_velocity (p v w : V) (s t : C) :
    geodesic p (v + s • w) t = geodesic p v t + (t * s) • w := by
  simp [geodesic, smul_add, mul_smul, _root_.add_assoc]

end PhiMeans.ChoiceFree.CutEuclidean
