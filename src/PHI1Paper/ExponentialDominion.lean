module

public import PHI1Paper.GrowthCharacteristic
public import PHI1Paper.IntervalScalarCalculus

@[expose] public section

/-! # The sharp exponential majorant for a convex loss

PHI1's exponential domination estimate is proved for the constructed Taylor
exponential and its logarithm. A finite induction on a natural upper bound
replaces the choice of a floor. The order tests occur under double negation
inside stable cut inequalities; even propositional EM is unnecessary.
-/

namespace PhiMeans.ChoiceFree

open BracketedReal CutEuclidean

set_option autoImplicit false

local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
local notation "ex" => jacobiExp

private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2000) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H

private theorem dominion_one_nonneg : (0 : C) ≤ 1 :=
  (ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one).nonneg

private theorem dominion_abs_nonneg {x : C} (h : 0 ≤ x) : cutAbs x = x := by
  rw [cutAbs, posPart_of_nonneg h, posPart_of_nonpos (neg_nonpos.mpr h), _root_.add_zero]

private theorem dominion_ex_nonneg (x : C) : 0 ≤ ex x := (cutExponentialTaylor.equiv x).2.nonneg

private theorem dominion_ex_add (x y : C) : ex (x + y) = ex x * ex y :=
  congrArg Subtype.val (cutExponentialTaylor.map_add x y)

private theorem dominion_small_scale (c : C) {ε : Q} (hε : 0 < ε) :
    ∃ η : Q, 0 < η ∧ c * q η ≤ q ε := by
  obtain ⟨η, hη, h⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance c hε
  exact ⟨η, hη, (cut_mul_le_mul_right (le_cutAbs _) (ofBase_le_iff.mpr hη.le)).trans h⟩

private theorem dominion_exp_uniformDerivative (a b : C) :
    HasUniformCutDerivativeOnInterval ex ex a b := by
  intro ε hε
  obtain ⟨η, hη, hScale⟩ := dominion_small_scale (ex b) hε
  obtain ⟨δ, hδ, hNear⟩ := jacobiExp_hasScalarCutDerivAt 0 η hη
  refine ⟨δ, hδ, fun x y _ hxy hyb hShort => ?_⟩
  let t := y - x
  have ht : 0 ≤ t := sub_nonneg.mpr hxy
  have hRemainder : cutAbs (ex t - 1 - t) ≤ q η * cutAbs t := by
    simpa only [_root_.zero_add, jacobiExp_zero, one_mul] using hNear t hShort
  have hExpBound : ex x ≤ ex b := cutExponentialTaylor.monotone_exp (hxy.trans hyb)
  change cutAbs (ex y - ex x - ex x * t) ≤ q ε * cutAbs t
  rw [show y = x + t by unfold t; ring, dominion_ex_add,
    show ex x * ex t - ex x - ex x * t = ex x * (ex t - 1 - t) by ring]
  calc
    _ ≤ cutAbs (ex x) * cutAbs (ex t - 1 - t) := cutAbs_mul_le _ _
    _ ≤ ex b * (q η * cutAbs t) := by
      rw [dominion_abs_nonneg (dominion_ex_nonneg x)]
      exact mul_le_mul_of_nonnegative (dominion_ex_nonneg x) (cutAbs_nonneg _)
        hExpBound hRemainder
    _ ≤ _ := by
      rw [← mul_assoc]
      exact cut_mul_le_mul_right hScale (cutAbs_nonneg t)

private theorem dominion_id_uniformDerivative (a b : C) :
    HasUniformCutDerivativeOnInterval (fun x => x) (fun _ => 1) a b := by
  intro ε hε
  refine ⟨ε, hε, fun x y _ _ _ _ => ?_⟩
  rw [one_mul, sub_self, dominion_abs_nonneg (le_rfl : (0 : C) ≤ 0)]
  exact mul_nonneg (ofBase_le_iff.mpr hε.le) (cutAbs_nonneg _)

private theorem dominion_endpoint_le_of_derivative {f df : C → C} {a b : C}
    (hab : a ≤ b) (h : HasUniformCutDerivativeOnInterval f df a b)
    (hs : ∀ t, a ≤ t → t ≤ b → 0 ≤ df t) : f a ≤ f b := by
  apply le_of_forall_le_add_ofBase
  intro ε hε
  obtain ⟨η, hη, hScale⟩ := dominion_small_scale (b - a) hε
  obtain ⟨δ, hδ, hLocal⟩ := h η hη
  have hEnd := cut_interval_induction_of_uniform_step hab hδ
    (P := fun t => f a ≤ f t.1 + q η * (t.1 - a))
    (by change f a ≤ f a + q η * (a - a); rw [sub_self, mul_zero, _root_.add_zero]) (by
      intro s t hst hShort hss
      let length := t.1 - s.1
      have hLength : 0 ≤ length := sub_nonneg.mpr hst
      have hDist : cutDistanceData.dist t.1 s.1 = length := dominion_abs_nonneg hLength
      have hR := hLocal s.1 t.1 s.2.1 hst t.2.2 (hDist.symm ▸ hShort)
      rw [hDist] at hR
      have hOne := (le_cutAbs (-(f t.1 - f s.1 - df s.1 * length))).trans
        ((cutAbs_neg _).trans_le hR)
      have hD : 0 ≤ df s.1 * length := mul_nonneg (hs _ s.2.1 s.2.2) hLength
      have hStep : f s.1 ≤ f t.1 + q η * length := by
        have hH := BracketedReal.add_le_add hOne (le_rfl : f t.1 ≤ f t.1)
        have hL : f s.1 ≤ -(f t.1 - f s.1 - df s.1 * length) + f t.1 :=
          (le_add_of_nonneg_right hD).trans_eq (by ring)
        exact (hL.trans hH).trans_eq (_root_.add_comm _ _)
      exact hss.trans ((BracketedReal.add_le_add hStep le_rfl).trans_eq (by
        change (f t.1 + q η * length) + q η * (s.1 - a) = f t.1 + q η * (t.1 - a)
        unfold length
        ring)))
  exact hEnd.trans (BracketedReal.add_le_add le_rfl ((_root_.mul_comm _ _).trans_le hScale))

/-- The Taylor exponential lies above its tangent at zero, at every
native cut argument. The proof uses finite interval induction. -/
theorem cutExp_one_add_le (x : C) : 1 + x ≤ ex x := by
  let f (t : C) := ex t - t
  let df (t : C) := ex t - 1
  have hD (a b : C) : HasUniformCutDerivativeOnInterval f df a b :=
    (dominion_exp_uniformDerivative a b).subPaths (dominion_id_uniformDerivative a b)
  have hMin : f 0 ≤ f x := by
    apply BracketedReal.le_of_not_not_le
    intro hNot
    apply cut_le_total_not_not 0 x
    intro hOrder
    rcases hOrder with hx | hx
    · apply hNot
      exact dominion_endpoint_le_of_derivative hx (hD 0 x) (fun t ht _ =>
        sub_nonneg.mpr ((jacobiExp_zero).symm.trans_le (cutExponentialTaylor.monotone_exp ht)))
    · have hNeg : -f x ≤ -f 0 :=
        dominion_endpoint_le_of_derivative (f := fun t => -f t) (df := fun t => -df t)
          (a := x) (b := 0) hx (hD x 0).negate (fun t _ ht => by
          apply neg_nonneg.mpr
          exact sub_nonpos.mpr ((cutExponentialTaylor.monotone_exp ht).trans_eq jacobiExp_zero))
      exact hNot (neg_le_neg_iff.mp hNeg)
  change ex 0 - 0 ≤ ex x - x at hMin
  rw [jacobiExp_zero, sub_zero] at hMin
  exact le_sub_iff_add_le.mp hMin

/-- The logarithm bound needed for the sharp growth coefficient,
written without an extra division: `g - 1 ≤ g log(g)`. -/
theorem cutLog_mul_lower (g : PositiveCut) :
    g.1 - 1 ≤ g.1 * cutExponentialTaylor.equiv.symm g := by
  let k := cutExponentialTaylor.equiv.symm g
  have hLog : ex k = g.1 := congrArg Subtype.val (cutExponentialTaylor.equiv.apply_symm_apply g)
  have hInverse : ex (-k) * g.1 = 1 := by
    rw [← hLog, ← dominion_ex_add, neg_add_cancel, jacobiExp_zero]
  have h := cut_mul_le_mul_right (cutExp_one_add_le (-k)) g.2.nonneg
  rw [hInverse] at h
  have hRearrange : g.1 - 1 ≤ g.1 * k := by
    have hAdd := BracketedReal.add_le_add h (le_rfl : g.1 * k - 1 ≤ g.1 * k - 1)
    convert hAdd using 1 <;> ring
  exact hRearrange

/-- `x (g-1) ≤ g (g^x-1)` for every nonnegative exponent. This is the
small-fraction estimate used in PHI1's sharp exponential majorant. -/
theorem cutPower_fraction_lower (g : PositiveCut) {x : C} (hx : 0 ≤ x) :
    x * (g.1 - 1) ≤ g.1 * ((cutExponentialTaylor.power g x).1 - 1) := by
  let k := cutExponentialTaylor.equiv.symm g
  have hLog := cut_mul_le_mul_left (cutLog_mul_lower g) hx
  have hExp := cut_mul_le_mul_left
    (sub_le_sub_right (cutExp_one_add_le (x * k)) 1) g.2.nonneg
  calc
    _ ≤ x * (g.1 * k) := hLog
    _ = g.1 * ((1 + x * k) - 1) := by ring
    _ ≤ g.1 * (ex (x * k) - 1) := hExp
    _ = _ := rfl

/-- The explicit native-cut expression for the exponential majorant. -/
def cutExponentialLossMajorant (g : PositiveCut)
    (hGamma : HasPositiveLowerBound (g.1 - 1)) (a x : C) : C :=
  cutRatio (g.1 * ((cutExponentialTaylor.power g x).1 - 1)) (g.1 - 1) hGamma * a

private theorem dominion_majorant_mul (g : PositiveCut)
    (hGamma : HasPositiveLowerBound (g.1 - 1)) (a x : C) :
    cutExponentialLossMajorant g hGamma a x * (g.1 - 1) =
      g.1 * ((cutExponentialTaylor.power g x).1 - 1) * a := by
  unfold cutExponentialLossMajorant
  rw [mul_right_comm, cutRatio_mul_cancel]

private theorem dominion_majorant_zero (g : PositiveCut)
    (hGamma : HasPositiveLowerBound (g.1 - 1)) (a : C) :
    cutExponentialLossMajorant g hGamma a 0 = 0 := by
  apply BracketedReal.le_antisymm
  · apply le_of_cut_mul_le_mul_right hGamma
    rw [dominion_majorant_mul, zero_mul]
    change g.1 * (ex (0 * cutExponentialTaylor.equiv.symm g) - 1) * a ≤ 0
    rw [zero_mul, jacobiExp_zero, sub_self, mul_zero, zero_mul]
  · apply le_of_cut_mul_le_mul_right hGamma
    rw [dominion_majorant_mul, zero_mul]
    change 0 ≤ g.1 * (ex (0 * cutExponentialTaylor.equiv.symm g) - 1) * a
    rw [zero_mul, jacobiExp_zero, sub_self, mul_zero, zero_mul]

private theorem dominion_majorant_succ (g : PositiveCut)
    (hGamma : HasPositiveLowerBound (g.1 - 1)) (a x : C) :
    cutExponentialLossMajorant g hGamma a (x + 1) =
      g.1 * (cutExponentialLossMajorant g hGamma a x + a) := by
  have hLog : ex (cutExponentialTaylor.equiv.symm g) = g.1 :=
    congrArg Subtype.val (cutExponentialTaylor.equiv.apply_symm_apply g)
  have hPower : (cutExponentialTaylor.power g (x + 1)).1 =
      (cutExponentialTaylor.power g x).1 * g.1 := by
    change ex ((x + 1) * cutExponentialTaylor.equiv.symm g) =
      ex (x * cutExponentialTaylor.equiv.symm g) * g.1
    rw [add_mul, one_mul, dominion_ex_add, hLog]
  have hEqual : cutExponentialLossMajorant g hGamma a (x + 1) * (g.1 - 1) =
      (g.1 * (cutExponentialLossMajorant g hGamma a x + a)) * (g.1 - 1) := by
    rw [dominion_majorant_mul, hPower,
      show (g.1 * (cutExponentialLossMajorant g hGamma a x + a)) * (g.1 - 1) =
        g.1 * (cutExponentialLossMajorant g hGamma a x * (g.1 - 1) + a * (g.1 - 1)) by ring,
      dominion_majorant_mul]
    ring
  exact BracketedReal.le_antisymm (le_of_cut_mul_le_mul_right hGamma hEqual.le)
    (le_of_cut_mul_le_mul_right hGamma hEqual.ge)

/-- PHI1, Lemma `dominion`, the exact `gamma > 1` estimate.

The exponential and logarithm are the previously constructed Taylor-cut
functions. No additional growth, differentiability, or numerical evaluation
hypothesis is placed on the convex loss. -/
theorem cutLoss_exponential_dominion {φ : C → C}
    (hConvex : HasNonnegativeCutChordConvexity φ) (hZero : φ 0 = 0)
    (hOne : 0 ≤ φ 1) (g : PositiveCut)
    (hGamma : HasPositiveLowerBound (g.1 - 1))
    (hGrowth : ∀ x, 0 ≤ x → φ (x + 1) ≤ g.1 * (φ x + φ 1)) :
    ∀ x, 0 ≤ x → φ x ≤ cutExponentialLossMajorant g hGamma (φ 1) x := by
  let E := cutExponentialLossMajorant g hGamma (φ 1)
  have hSmall (x : C) (hx : 0 ≤ x) (hxOne : x ≤ 1) : φ x ≤ E x := by
    have hChord := hConvex 0 1 x le_rfl dominion_one_nonneg hx hxOne
    rw [mul_zero, BracketedReal.zero_add, mul_one, hZero, mul_zero, BracketedReal.zero_add] at hChord
    have hBound : x * φ 1 ≤ E x := by
      apply le_of_cut_mul_le_mul_right hGamma
      rw [dominion_majorant_mul]
      exact (show (x * φ 1) * (g.1 - 1) = (x * (g.1 - 1)) * φ 1 by ring).trans_le
        (cut_mul_le_mul_right (cutPower_fraction_lower g hx) hOne)
    exact hChord.trans hBound
  have hNat : ∀ n : ℕ, ∀ x : C, 0 ≤ x → x ≤ q (n : Q) → φ x ≤ E x := by
    intro n
    induction n with
    | zero =>
        intro x hx hxN
        have hxZero : x = 0 := BracketedReal.le_antisymm hxN hx
        rw [hxZero, hZero, show E 0 = 0 from dominion_majorant_zero g hGamma (φ 1)]
    | succ n ih =>
        intro x hx hxN
        apply BracketedReal.le_of_not_not_le
        intro hNot
        apply cut_le_total_not_not x 1
        intro hOrder
        rcases hOrder with hxOne | hOneX
        · exact hNot (hSmall x hx hxOne)
        · have hy : 0 ≤ x - 1 := sub_nonneg.mpr hOneX
          have hyN : x - 1 ≤ q (n : Q) := by
            apply sub_le_iff_le_add.mpr
            have hCast : q (n.succ : Q) = q (n : Q) + 1 := by
              rw [Nat.cast_succ, ofBase_add]
              rfl
            rw [hCast] at hxN
            exact hxN
          have hPrevious := ih (x - 1) hy hyN
          have hStep := hGrowth (x - 1) hy
          rw [sub_add_cancel] at hStep
          have hFinal : φ x ≤ E x := by
            calc
              _ ≤ g.1 * (φ (x - 1) + φ 1) := hStep
              _ ≤ g.1 * (E (x - 1) + φ 1) :=
                cut_mul_le_mul_left (BracketedReal.add_le_add hPrevious le_rfl) g.2.nonneg
              _ = E x := by
                rw [← dominion_majorant_succ, sub_add_cancel]
          exact hNot hFinal
  intro x hx
  obtain ⟨r, _, hxr⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge x
  obtain ⟨n, hn⟩ := Archimedean.arch r (by decide : (0 : Q) < 1)
  exact hNat n x hx (hxr.trans (ofBase_le_iff.mpr (by simpa only [nsmul_one] using hn)))

/-- PHI1's sharp `dominion` bound with the actual supremum characteristic,
not an independently supplied upper coefficient. -/
theorem cutGrowthCharacteristic_exponential_dominion
    (em : ∀ P : Prop, P ∨ ¬ P) {φ : C → C}
    (hConvex : HasNonnegativeCutChordConvexity φ) (hZero : φ 0 = 0)
    (hNonnegative : ∀ t, 0 ≤ t → 0 ≤ φ t) (hLossOne : HasPositiveLowerBound (φ 1))
    (hGrowth : HasFiniteCutStepGrowth φ 1)
    (hGamma : HasPositiveLowerBound
      (cutGrowthCharacteristic em φ 1 hNonnegative hLossOne hGrowth - 1)) :
    let g : PositiveCut := ⟨cutGrowthCharacteristic em φ 1 hNonnegative hLossOne hGrowth,
      cutScaleBalance_onePositive.mono
        (cutGrowthCharacteristic_ge_one em hZero hNonnegative hLossOne hGrowth)⟩
    ∀ x, 0 ≤ x → φ x ≤ cutExponentialLossMajorant g hGamma (φ 1) x := by
  exact cutLoss_exponential_dominion hConvex hZero hLossOne.nonneg _ hGamma
    (cutGrowthCharacteristic_step em hNonnegative hLossOne hGrowth)


end PhiMeans.ChoiceFree
