module

public import PHI1ACFree.Native.ChoiceFreeExpTaylorOrder
@[expose] public section

/-! # Powers of positive cut reals and normalized multiplicative losses -/

namespace PhiMeans.ChoiceFree

open BracketedReal

namespace CutExponential

theorem power_one (e : CutExponential) (x : PositiveCut) : e.power x 1 = x := by
  rw [power, one_mul, e.equiv.apply_symm_apply]

theorem power_mul_base (e : CutExponential) (x y : PositiveCut) (p : CutReal) :
    e.power (positiveCutMul x y) p = positiveCutMul (e.power x p) (e.power y p) := by
  rw [power, e.log_map_mul, mul_add, e.map_add]
  rfl

private theorem value_pos_one : HasPositiveLowerBound (1 : CutReal) :=
  ofBase_hasPositiveLowerBound (by decide : (0 : ConstructiveRational) < 1)

/-- The origin-to-point inequality supplied by convexity and vanishing at zero. -/
def ConvexFromZero (φ : CutReal → CutReal) : Prop :=
  ∀ a t : CutReal, 0 ≤ a → a ≤ 1 → 0 ≤ t → φ (a * t) ≤ a * φ t

private theorem one_le_convex_growth {φ : CutReal → CutReal} (hconv : ConvexFromZero φ)
    {x : CutReal} (hx : HasPositiveLowerBound x) (h1x : 1 ≤ x) :
    x * φ 1 ≤ φ x := by
  let r := reciprocalPositive x hx
  have hr : HasPositiveLowerBound r := reciprocalPositive_hasPositiveLowerBound hx
  have hrx : r * x = 1 := reciprocalPositive_signedMul hx
  have hr₁ := mul_le_mul_of_nonnegative hr.nonneg value_pos_one.nonneg
    (BracketedReal.le_refl r) h1x
  rw [mul_one, hrx] at hr₁
  have h := hconv r x hr.nonneg hr₁ hx.nonneg
  rw [hrx] at h
  -- Multiplication by a nonnegative cut preserves order also for signed values.
  have hm : x * φ 1 ≤ x * (r * φ x) := by
    have hh := BracketedReal.add_le_add (BracketedReal.le_refl (-(φ 1))) h
    have hc : 0 ≤ r * φ x - φ 1 := by
      rwa [BracketedReal.neg_add, show -(φ 1) + r * φ x = r * φ x - φ 1 by abel] at hh
    have hh' : 0 ≤ x * (r * φ x - φ 1) := by
      rw [signedMul_eq_mulNonneg hx.nonneg hc]
      exact mulNonneg_nonneg _ _ _ _
    rw [mul_sub] at hh'
    have hc' := BracketedReal.add_le_add (BracketedReal.le_refl (x * φ 1)) hh'
    have he : x * φ 1 + (x * (r * φ x) - x * φ 1) = x * (r * φ x) := by abel
    rwa [BracketedReal.add_zero, he] at hc'
  rwa [← mul_assoc, mul_comm x r, hrx, one_mul] at hm

/-- A positive monotone loss satisfying the origin-to-point convexity inequality
is a positive multiple of a power with exponent at least one exactly when its
value normalized at one is multiplicative. -/
theorem normalized_loss_mul_iff_power (e : CutExponential) (φ : CutReal → CutReal)
    (hp : ∀ x : PositiveCut, HasPositiveLowerBound (φ x.1))
    (hm : ∀ {x y : PositiveCut}, x.1 ≤ y.1 → φ x.1 ≤ φ y.1) (hconv : ConvexFromZero φ) :
    (∀ x y : PositiveCut, φ (positiveCutMul x y).1 * φ 1 = φ x.1 * φ y.1) ↔
      ∃ p : CutReal, 1 ≤ p ∧ ∀ x : PositiveCut, φ x.1 = φ 1 * (e.power x p).1 := by
  constructor
  · intro hmultiplicative
    let c := φ (1 : CutReal)
    have hc : HasPositiveLowerBound c := hp ⟨1, value_pos_one⟩
    let r := reciprocalPositive c hc
    have hr : HasPositiveLowerBound r := reciprocalPositive_hasPositiveLowerBound hc
    have hrc : r * c = 1 := reciprocalPositive_signedMul hc
    let f (x : PositiveCut) : PositiveCut := ⟨r * φ x.1, hasPositiveLowerBound_mul hr (hp x)⟩
    have hfmono {x y : PositiveCut} (hxy : x.1 ≤ y.1) : (f x).1 ≤ (f y).1 :=
      mul_le_mul_of_nonnegative hr.nonneg (hp x).nonneg (BracketedReal.le_refl _) (hm hxy)
    have hfmul (x y : PositiveCut) : f (positiveCutMul x y) = positiveCutMul (f x) (f y) := by
      apply Subtype.ext
      change r * φ (positiveCutMul x y).1 = (r * φ x.1) * (r * φ y.1)
      calc
        _ = (r * φ (positiveCutMul x y).1) * (r * c) := by rw [hrc, mul_one]
        _ = (r * r) * (φ (positiveCutMul x y).1 * c) := by ac_rfl
        _ = (r * r) * (φ x.1 * φ y.1) := by rw [show c = φ 1 from rfl, hmultiplicative]
        _ = _ := by ac_rfl
    obtain ⟨p, ⟨_, hpow⟩, _⟩ := e.monotone_multiplicative_is_power f (fun h => hfmono h) hfmul
    have hpow' (x : PositiveCut) : r * φ x.1 = (e.power x p).1 := congrArg Subtype.val (hpow x)
    have hc' : c * r = 1 := (mul_comm _ _).trans hrc
    refine ⟨p, ?_, fun x => ?_⟩
    · let u := e.equiv (1 : CutReal)
      have h1u : (1 : CutReal) ≤ u.1 := by
        have h01 : (0 : CutReal) ≤ 1 :=
          ofBase_le_iff.mpr (by decide : (0 : ConstructiveRational) ≤ 1)
        have h := e.monotone_exp h01
        rwa [e.exp_zero] at h
      have hg := one_le_convex_growth hconv u.2 h1u
      have hn := mul_le_mul_of_nonnegative hr.nonneg
        ((hasPositiveLowerBound_mul u.2 hc).nonneg) (BracketedReal.le_refl r) hg
      change r * (u.1 * c) ≤ r * φ u.1 at hn
      rw [mul_left_comm r u.1, hrc, mul_one, hpow' u] at hn
      have hpower : e.power u p = e.equiv p := by
        rw [power, show e.equiv.symm u = 1 from e.equiv.symm_apply_apply 1, mul_one]
      rw [hpower] at hn
      have h := e.monotone_log hn
      exact le_of_eq_of_le (e.equiv.symm_apply_apply 1).symm
        (h.trans_eq (e.equiv.symm_apply_apply p))
    · have h := congrArg (c * ·) (hpow' x)
      rwa [← mul_assoc, hc', one_mul] at h
  · rintro ⟨p, _, hpow⟩ x y
    rw [hpow (positiveCutMul x y), e.power_mul_base, hpow x, hpow y]
    change (φ 1 * ((e.power x p).1 * (e.power y p).1)) * φ 1 =
      (φ 1 * (e.power x p).1) * (φ 1 * (e.power y p).1)
    ac_rfl

end CutExponential

/-- The cut power function obtained from the exponential Taylor limit. -/
def cutPower (x : PositiveCut) (p : CutReal) : PositiveCut :=
  cutExponentialTaylor.power x p

/-- Characterization of normalized multiplicative cut losses with the
constructed exponential, without assuming exponential coordinates. -/
theorem normalized_cut_loss_mul_iff_power (φ : CutReal → CutReal)
    (hp : ∀ x : PositiveCut, HasPositiveLowerBound (φ x.1))
    (hm : ∀ {x y : PositiveCut}, x.1 ≤ y.1 → φ x.1 ≤ φ y.1)
    (hconv : CutExponential.ConvexFromZero φ) :
    (∀ x y : PositiveCut, φ (positiveCutMul x y).1 * φ 1 = φ x.1 * φ y.1) ↔
      ∃ p : CutReal, 1 ≤ p ∧ ∀ x : PositiveCut, φ x.1 = φ 1 * (cutPower x p).1 :=
  CutExponential.normalized_loss_mul_iff_power cutExponentialTaylor φ hp hm hconv

end PhiMeans.ChoiceFree
