module

public import PHI1ACFree.Native.ChoiceFreeCutPowerRigidity
public import PHI1ACFree.Native.ChoiceFreeSummableBounds
@[expose] public section

/-! # Scale-invariant two-point balance on constructive real cuts

Positive distances and interior weights have rational lower witnesses. These
witnesses allow the algebraic proof to use the cut reciprocal.
-/

namespace PhiMeans.ChoiceFree

open BracketedReal

private local instance (priority := 2000) cutAddLeftReflectLE : AddLeftReflectLE CutReal where
  le_of_add_le_add_left {a _ _} h := by
    have h' := IsOrderedAddMonoid.add_le_add_right _ _ h (-a)
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using h'

theorem cutScaleBalance_onePositive : HasPositiveLowerBound (1 : CutReal) :=
  ofBase_hasPositiveLowerBound (by decide : (0 : ConstructiveRational) < 1)

private theorem positive_of_le {x y : CutReal} (hx : HasPositiveLowerBound x) (hxy : x ≤ y) :
    HasPositiveLowerBound y := by
  obtain ⟨q, hq, hx⟩ := hx
  exact ⟨q, hq, hxy q hx⟩

private theorem cutProduct_nonneg {a b : CutReal} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a * b :=
  (signedMul_eq_mulNonneg ha hb).symm ▸ mulNonneg_nonneg a b ha hb

theorem cut_mul_le_mul_right {a b s : CutReal} (hab : a ≤ b) (hs : 0 ≤ s) :
    a * s ≤ b * s := by
  apply sub_nonneg.mp
  rw [← sub_mul]
  exact cutProduct_nonneg (sub_nonneg.mpr hab) hs

theorem cut_mul_le_mul_left {a b s : CutReal} (hab : a ≤ b) (hs : 0 ≤ s) :
    s * a ≤ s * b := by
  rw [mul_comm s a, mul_comm s b]
  exact cut_mul_le_mul_right hab hs

theorem le_of_cut_mul_le_mul_right {a b s : CutReal} (hs : HasPositiveLowerBound s)
    (h : a * s ≤ b * s) : a ≤ b := by
  have h' := cut_mul_le_mul_right h (reciprocalPositive_hasPositiveLowerBound hs).nonneg
  rwa [mul_assoc, mul_assoc, signedMul_reciprocalPositive hs, mul_one, mul_one] at h'

private theorem eq_of_cut_mul_eq_mul_right {a b s : CutReal} (hs : HasPositiveLowerBound s)
    (h : a * s = b * s) : a = b :=
  BracketedReal.le_antisymm (le_of_cut_mul_le_mul_right hs h.le)
    (le_of_cut_mul_le_mul_right hs h.ge)

/-- Division by a cut with a positive rational lower witness. -/
def cutRatio (a b : CutReal) (hb : HasPositiveLowerBound b) : CutReal :=
  a * reciprocalPositive b hb

theorem cutRatio_mul_cancel (a b : CutReal) (hb : HasPositiveLowerBound b) :
    cutRatio a b hb * b = a := by
  rw [cutRatio, mul_assoc, reciprocalPositive_signedMul hb, mul_one]

theorem cutRatio_positive {a b : CutReal} (ha : HasPositiveLowerBound a)
    (hb : HasPositiveLowerBound b) : HasPositiveLowerBound (cutRatio a b hb) :=
  hasPositiveLowerBound_mul ha (reciprocalPositive_hasPositiveLowerBound hb)

/-- For a cut-valued loss, the point at distance x from the first endpoint
minimizes the two-point objective on the segment of length x+y. -/
def IsCutTwoPointLocation (φ : CutReal → CutReal) (w x y : CutReal) : Prop :=
  ∀ t, 0 ≤ t → t ≤ x + y →
    w * φ x + (1 - w) * φ y ≤ w * φ t + (1 - w) * φ (x + y - t)

/-- Scaling both distances by a positive cut preserves two-point minimizers. -/
def IsCutTwoPointScaleInvariant (φ : CutReal → CutReal) : Prop :=
  ∀ w c x y, HasPositiveLowerBound w → HasPositiveLowerBound (1 - w) →
    HasPositiveLowerBound c → HasPositiveLowerBound x → HasPositiveLowerBound y →
    (IsCutTwoPointLocation φ w x y ↔ IsCutTwoPointLocation φ w (c * x) (c * y))

/-- The two inequalities from left and right slopes at a minimizing point. -/
def IsCutOneSidedBalance (left right : CutReal → CutReal) (w x y : CutReal) : Prop :=
  w * left x ≤ (1 - w) * right y ∧
    (1 - w) * left y ≤ w * right x

private theorem balanceWeight_spec {a b : CutReal}
    (ha : HasPositiveLowerBound a) (hb : HasPositiveLowerBound b) :
    ∃ w : CutReal, HasPositiveLowerBound w ∧ HasPositiveLowerBound (1 - w) ∧
      w * (a + b) = b ∧ (1 - w) * (a + b) = a := by
  have hs : HasPositiveLowerBound (a + b) :=
    positive_of_le ha (le_add_of_nonneg_right hb.nonneg)
  let w := cutRatio b (a + b) hs
  have hw : w * (a + b) = b := cutRatio_mul_cancel _ _ hs
  have hc : (1 - w) * (a + b) = a := by
    rw [sub_mul, one_mul, hw, add_sub_cancel_right]
  have hcomp : 1 - w = cutRatio a (a + b) hs :=
    eq_of_cut_mul_eq_mul_right hs (hc.trans (cutRatio_mul_cancel _ _ hs).symm)
  exact ⟨w, cutRatio_positive hb hs, hcomp.symm ▸ cutRatio_positive ha hs, hw, hc⟩

private theorem scale_cut_cross_le {φ left right : CutReal → CutReal}
    (hl : ∀ t, HasPositiveLowerBound t → HasPositiveLowerBound (left t))
    (hlr : ∀ t, HasPositiveLowerBound t → left t ≤ right t)
    (hopt : ∀ w x y, HasPositiveLowerBound w → HasPositiveLowerBound (1 - w) →
      HasPositiveLowerBound x → HasPositiveLowerBound y →
      (IsCutTwoPointLocation φ w x y ↔ IsCutOneSidedBalance left right w x y))
    (hscale : IsCutTwoPointScaleInvariant φ)
    {c x y : CutReal} (hc : HasPositiveLowerBound c)
    (hx : HasPositiveLowerBound x) (hy : HasPositiveLowerBound y) :
    right y * left (c * x) ≤ left x * right (c * y) := by
  have hL := hl x hx
  have hR := positive_of_le (hl y hy) (hlr y hy)
  have hs := positive_of_le hL (le_add_of_nonneg_right hR.nonneg)
  obtain ⟨w, hwp, hcp, hw, hwc⟩ := balanceWeight_spec hL hR
  have hbal₁ : w * left x ≤ (1 - w) * right y := by
    apply le_of_cut_mul_le_mul_right hs
    rw [mul_right_comm w, hw, mul_right_comm (1 - w), hwc, mul_comm (right y)]
  have hbal₂ : (1 - w) * left y ≤ w * right x := by
    apply le_of_cut_mul_le_mul_right hs
    rw [mul_right_comm (1 - w), hwc, mul_right_comm w, hw]
    calc
      left x * left y ≤ left x * right y := cut_mul_le_mul_left (hlr y hy) hL.nonneg
      _ = right y * left x := mul_comm _ _
      _ ≤ right y * right x := cut_mul_le_mul_left (hlr x hx) hR.nonneg
  have hmin := (hopt w x y hwp hcp hx hy).mpr ⟨hbal₁, hbal₂⟩
  have hscaled := (hscale w c x y hwp hcp hc hx hy).mp hmin
  have h := (hopt w (c * x) (c * y) hwp hcp
    (hasPositiveLowerBound_mul hc hx) (hasPositiveLowerBound_mul hc hy)).mp hscaled
  have hclear := cut_mul_le_mul_right h.1 hs.nonneg
  rwa [mul_right_comm w, hw, mul_right_comm (1 - w), hwc] at hclear

/-- Under two-point scale invariance, the one-sided slopes at two distances
preserve their cross-products. -/
theorem scaleInvariant_cutTwoPointLocation_oneSided_cross_mul {φ left right : CutReal → CutReal}
    (hl : ∀ t, HasPositiveLowerBound t → HasPositiveLowerBound (left t))
    (hlr : ∀ t, HasPositiveLowerBound t → left t ≤ right t)
    (hopt : ∀ w x y, HasPositiveLowerBound w → HasPositiveLowerBound (1 - w) →
      HasPositiveLowerBound x → HasPositiveLowerBound y →
      (IsCutTwoPointLocation φ w x y ↔ IsCutOneSidedBalance left right w x y))
    (hscale : IsCutTwoPointScaleInvariant φ)
    {c x y : CutReal} (hc : HasPositiveLowerBound c)
    (hx : HasPositiveLowerBound x) (hy : HasPositiveLowerBound y) :
    right y * left (c * x) = left x * right (c * y) := by
  apply BracketedReal.le_antisymm (scale_cut_cross_le hl hlr hopt hscale hc hx hy)
  let inv := reciprocalPositive c hc
  have h := scale_cut_cross_le hl hlr hopt hscale
    (reciprocalPositive_hasPositiveLowerBound hc)
    (hasPositiveLowerBound_mul hc hx) (hasPositiveLowerBound_mul hc hy)
  change right (c * y) * left (inv * (c * x)) ≤ left (c * x) * right (inv * (c * y)) at h
  have undo (t : CutReal) : inv * (c * t) = t := by
    rw [← mul_assoc, reciprocalPositive_signedMul hc, one_mul]
  rwa [undo x, undo y, mul_comm (right (c * y)), mul_comm (left (c * x))] at h

/-- Under the exact first-order balance criterion, the slope ratios stay
constant under positive dilations. -/
theorem scaleInvariant_cutTwoPointLocation_cross_mul {φ D : CutReal → CutReal}
    (hD : ∀ t, HasPositiveLowerBound t → HasPositiveLowerBound (D t))
    (hopt : ∀ w x y, HasPositiveLowerBound w → HasPositiveLowerBound (1 - w) →
      HasPositiveLowerBound x → HasPositiveLowerBound y →
      (IsCutTwoPointLocation φ w x y ↔ w * D x = (1 - w) * D y))
    (hscale : IsCutTwoPointScaleInvariant φ)
    {c x y : CutReal} (hc : HasPositiveLowerBound c)
    (hx : HasPositiveLowerBound x) (hy : HasPositiveLowerBound y) :
    D (c * x) * D y = D x * D (c * y) := by
  rw [mul_comm (D (c * x))]
  apply scaleInvariant_cutTwoPointLocation_oneSided_cross_mul hD (fun _ _ => le_rfl) _ hscale hc hx hy
  intro w u v hw hcomp hu hv
  rw [hopt w u v hw hcomp hu hv]
  exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => BracketedReal.le_antisymm h.1 h.2⟩

/-- Dividing the slope by its value at one defines a map on positive cuts. -/
def normalizedCutSlope (D : CutReal → CutReal)
    (hD : ∀ t, HasPositiveLowerBound t → HasPositiveLowerBound (D t))
    (x : PositiveCut) : PositiveCut :=
  ⟨cutRatio (D x.1) (D 1) (hD 1 cutScaleBalance_onePositive), cutRatio_positive (hD x.1 x.2) _⟩

theorem normalizedCutSlope_monotone {D : CutReal → CutReal}
    (hD : ∀ t, HasPositiveLowerBound t → HasPositiveLowerBound (D t))
    (hm : ∀ {x y : PositiveCut}, x.1 ≤ y.1 → D x.1 ≤ D y.1)
    {x y : PositiveCut} (hxy : x.1 ≤ y.1) :
    (normalizedCutSlope D hD x).1 ≤ (normalizedCutSlope D hD y).1 :=
  cut_mul_le_mul_right (hm hxy) (reciprocalPositive_hasPositiveLowerBound _).nonneg

/-- The slope normalized at one is multiplicative on positive cut reals. -/
theorem scaleInvariant_cutTwoPointLocation_normalized_mul {φ D : CutReal → CutReal}
    (hD : ∀ t, HasPositiveLowerBound t → HasPositiveLowerBound (D t))
    (hopt : ∀ w x y, HasPositiveLowerBound w → HasPositiveLowerBound (1 - w) →
      HasPositiveLowerBound x → HasPositiveLowerBound y →
      (IsCutTwoPointLocation φ w x y ↔ w * D x = (1 - w) * D y))
    (hscale : IsCutTwoPointScaleInvariant φ) (c x : PositiveCut) :
    normalizedCutSlope D hD (positiveCutMul c x) =
      positiveCutMul (normalizedCutSlope D hD c) (normalizedCutSlope D hD x) := by
  have h := scaleInvariant_cutTwoPointLocation_cross_mul hD hopt hscale c.2 x.2 cutScaleBalance_onePositive
  rw [mul_one] at h
  apply Subtype.ext
  change cutRatio (D (c.1 * x.1)) (D 1) _ = cutRatio (D c.1) (D 1) _ * cutRatio (D x.1) (D 1) _
  apply eq_of_cut_mul_eq_mul_right (hD 1 cutScaleBalance_onePositive)
  rw [cutRatio_mul_cancel, mul_assoc, cutRatio_mul_cancel]
  apply eq_of_cut_mul_eq_mul_right (hD 1 cutScaleBalance_onePositive)
  rw [mul_right_comm (cutRatio (D c.1) (D 1) _), cutRatio_mul_cancel]
  exact h.trans (mul_comm _ _)

local notation "Q" => ConstructiveRational

attribute [local instance 2000] BracketedReal.orderedRingOfStrictLinearOrder

private local instance (priority := 2000) : IsOrderedAddMonoid Q :=
  ConstructiveRational.instIsOrderedAddMonoid

/-- If a cut has no strictly positive rational lower witness, it is nonpositive. -/
theorem cut_le_zero_of_not_hasPositiveLowerBound {x : CutReal}
    (hx : ¬ HasPositiveLowerBound x) : x ≤ 0 := by
  intro q hq
  change q < 0
  obtain ⟨r, hqr, hr⟩ := x.rounded hq
  exact lt_of_not_ge fun h => hx ⟨r, h.trans_lt hqr, hr⟩

private theorem eq_of_nonpositive_cut_discrepancy {a b : CutReal} (h : a ≤ b)
    (hgap : ¬ HasPositiveLowerBound (b - a)) : a = b :=
  BracketedReal.le_antisymm h (sub_nonpos.mp (cut_le_zero_of_not_hasPositiveLowerBound hgap))

private theorem rational_cast_nonneg (n : ℕ) : (0 : Q) ≤ n := by
  induction n with
  | zero => rw [Nat.cast_zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    exact add_nonneg ih ConstructiveRational.zero_lt_fraction_one.le

private theorem ofBase_nsmul_q (n : ℕ) (q : Q) : ofBase (n • q) = n • ofBase q := by
  induction n with
  | zero => rfl
  | succ n ih => rw [succ_nsmul, ofBase_add, ih, succ_nsmul]

private theorem exists_nat_nsmul_ge_cut (x : CutReal) {r : Q} (hr : 0 < r) :
    ∃ n : ℕ, x + 1 ≤ n • ofBase r := by
  obtain ⟨_, u, _, hu, _⟩ := x.bracket ConstructiveRational.zero_lt_fraction_one
  obtain ⟨n, hn⟩ := Archimedean.arch (u + 1) hr
  refine ⟨n, ?_⟩
  rw [← ofBase_nsmul_q]
  calc
    x + 1 ≤ ofBase u + 1 := _root_.add_le_add (le_ofBase_of_not_lower hu) le_rfl
    _ = ofBase (u + 1) := (ofBase_add _ _).symm
    _ ≤ _ := ofBase_le_iff.mpr hn

/-- When the one-sided slopes are ordered and separated by a secant at
distinct arguments, scale invariance forces the one-sided slopes to agree. -/
theorem scaleInvariant_cutTwoPointLocation_oneSided_eq {φ left right : CutReal → CutReal}
    (hl : ∀ t, HasPositiveLowerBound t → HasPositiveLowerBound (left t))
    (hlr : ∀ t, HasPositiveLowerBound t → left t ≤ right t)
    (hsep : ∀ x y, HasPositiveLowerBound x → HasPositiveLowerBound (y - x) → right x ≤ left y)
    (hopt : ∀ w x y, HasPositiveLowerBound w → HasPositiveLowerBound (1 - w) →
      HasPositiveLowerBound x → HasPositiveLowerBound y →
      (IsCutTwoPointLocation φ w x y ↔ IsCutOneSidedBalance left right w x y))
    (hscale : IsCutTwoPointScaleInvariant φ)
    {t : CutReal} (ht : HasPositiveLowerBound t) :
    left t = right t := by
  have cross {u : CutReal} (hu : HasPositiveLowerBound u) :
      right 1 * left u = left 1 * right u := by
    simpa only [mul_one] using scaleInvariant_cutTwoPointLocation_oneSided_cross_mul
      hl hlr hopt hscale hu cutScaleBalance_onePositive cutScaleBalance_onePositive
  have hatOne : left 1 = right 1 := by
    apply eq_of_nonpositive_cut_discrepancy (hlr 1 cutScaleBalance_onePositive)
    intro hgap
    let gap := right 1 - left 1
    have hgapMin {u : CutReal} (hu : HasPositiveLowerBound u) (hL : left 1 ≤ left u) :
        gap ≤ right u - left u := by
      apply le_of_cut_mul_le_mul_right (hl 1 cutScaleBalance_onePositive)
      calc
        gap * left 1 ≤ gap * left u := cut_mul_le_mul_left hL hgap.nonneg
        _ = (right u - left u) * left 1 := by
          rw [show gap = right 1 - left 1 from rfl, sub_mul, sub_mul, cross hu,
            mul_comm (right u), mul_comm (left u)]
    obtain ⟨r, hr, hrg⟩ := hgap
    have hrg' : ofBase r ≤ gap := ofBase_le_of_lower hrg
    let two : CutReal := ofBase (1 + 1 : Q)
    obtain ⟨N, hN⟩ := exists_nat_nsmul_ge_cut (right two - left 1) hr
    let d := natReciprocal N
    have hd : 0 < d := natReciprocal_pos N
    let x (i : ℕ) : CutReal := ofBase (1 + (i : Q) * d)
    have hx (i : ℕ) : HasPositiveLowerBound (x i) :=
      positive_of_le cutScaleBalance_onePositive (ofBase_le_iff.mpr
        (le_add_of_nonneg_right (mul_nonneg (rational_cast_nonneg i) hd.le)))
    have hxZero : x 0 = 1 := by simp only [x, Nat.cast_zero, zero_mul, _root_.add_zero]; rfl
    have hxStep (i : ℕ) : x (i + 1) = x i + ofBase d := by
      rw [← ofBase_add]
      unfold x
      rw [Nat.cast_succ, add_mul, one_mul, _root_.add_assoc]
    have hsubdiv (i : ℕ) : left 1 + i • ofBase r ≤ left (x i) := by
      induction i with
      | zero => rw [hxZero, zero_nsmul, _root_.add_zero]
      | succ i ih =>
        have hdist : HasPositiveLowerBound (x (i + 1) - x i) := by
          rw [hxStep, add_sub_cancel_left]
          exact ofBase_hasPositiveLowerBound hd
        have hL : left 1 ≤ left (x i) := by
          have hr0 : (0 : CutReal) ≤ ofBase r := ofBase_le_iff.mpr hr.le
          exact (le_add_of_nonneg_right (nsmul_nonneg hr0 i)).trans ih
        have hslope : left (x i) + ofBase r ≤ right (x i) := by
          have h := le_sub_iff_add_le.mp (hrg'.trans (hgapMin (hx i) hL))
          rwa [_root_.add_comm (ofBase r)] at h
        rw [succ_nsmul, ← _root_.add_assoc]
        exact (_root_.add_le_add ih le_rfl).trans
          (hslope.trans (hsep _ _ (hx i) hdist))
    have hxN : HasPositiveLowerBound (two - x N) := by
      have hdN : (N : Q) * d + d = 1 := calc
        _ = ((N : Q) + 1) * d := by rw [add_mul, one_mul]
        _ = 1 := by rw [← Nat.cast_succ, mul_comm]; exact natReciprocal_mul_cast N
      have he : two - x N = ofBase d := by
        unfold two x
        simp only [sub_eq_add_neg, ← ofBase_neg, ← ofBase_add]
        congr 1
        rw [← hdN]
        abel
      rw [he]
      exact ofBase_hasPositiveLowerBound hd
    have hupper : left (x N) ≤ right two := by
      have htwo : HasPositiveLowerBound two :=
        positive_of_le cutScaleBalance_onePositive (ofBase_le_iff.mpr
          (le_add_of_nonneg_right ConstructiveRational.zero_lt_fraction_one.le))
      exact (hlr (x N) (hx N)).trans ((hsep (x N) two (hx N) hxN).trans (hlr two htwo))
    have hupper' : N • ofBase r ≤ right two - left 1 := by
      apply le_sub_iff_add_le.mpr
      exact (_root_.add_comm _ _).le.trans ((hsubdiv N).trans hupper)
    have himposs : (1 : CutReal) ≤ 0 := by
      have h := hN.trans hupper'
      apply le_of_add_le_add_left (a := right two - left 1)
      simpa only [_root_.add_zero] using h
    exact (not_le_of_gt ConstructiveRational.zero_lt_fraction_one) (ofBase_le_iff.mp himposs)
  apply eq_of_cut_mul_eq_mul_right (hl 1 cutScaleBalance_onePositive)
  have h := cross ht
  rwa [← hatOne, mul_comm (left 1) (left t), mul_comm (left 1) (right t)] at h

/-- The normalized common slope is multiplicative when minimization is
expressed by the two one-sided balance inequalities. -/
theorem scaleInvariant_cutTwoPointLocation_oneSided_normalized_mul {φ left right : CutReal → CutReal}
    (hl : ∀ t, HasPositiveLowerBound t → HasPositiveLowerBound (left t))
    (hlr : ∀ t, HasPositiveLowerBound t → left t ≤ right t)
    (hsep : ∀ x y, HasPositiveLowerBound x → HasPositiveLowerBound (y - x) → right x ≤ left y)
    (hopt : ∀ w x y, HasPositiveLowerBound w → HasPositiveLowerBound (1 - w) →
      HasPositiveLowerBound x → HasPositiveLowerBound y →
      (IsCutTwoPointLocation φ w x y ↔ IsCutOneSidedBalance left right w x y))
    (hscale : IsCutTwoPointScaleInvariant φ) (c x : PositiveCut) :
    normalizedCutSlope left hl (positiveCutMul c x) =
      positiveCutMul (normalizedCutSlope left hl c) (normalizedCutSlope left hl x) := by
  apply scaleInvariant_cutTwoPointLocation_normalized_mul hl _ hscale c x
  intro w a b hw hw' ha hb
  rw [hopt w a b hw hw' ha hb]
  unfold IsCutOneSidedBalance
  rw [← scaleInvariant_cutTwoPointLocation_oneSided_eq hl hlr hsep hopt hscale ha,
    ← scaleInvariant_cutTwoPointLocation_oneSided_eq hl hlr hsep hopt hscale hb]
  exact ⟨fun h => BracketedReal.le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

end PhiMeans.ChoiceFree
