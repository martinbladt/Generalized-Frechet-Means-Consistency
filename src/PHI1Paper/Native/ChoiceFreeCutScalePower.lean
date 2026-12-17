module

public import PHI1ACFree.Native.ChoiceFreeCutPowerLoss
public import PHI1Paper.Native.ChoiceFreeCutSecantRigidity
public import PHI1Paper.Native.ChoiceFreeCutConvexBalance
@[expose] public section

/-! # Cut powers and scale-invariant two-point minima -/

namespace PhiMeans.ChoiceFree

open BracketedReal

private local instance (priority := 2000) : AddLeftReflectLE CutReal where
  le_of_add_le_add_left {a _ _} h := by
    have h' := BracketedReal.add_le_add (BracketedReal.le_refl (-a)) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using h'

private local instance (priority := 2000) : AddRightReflectLE CutReal where
  le_of_add_le_add_right {a _ _} h := by
    have h' := BracketedReal.add_le_add h (BracketedReal.le_refl (-a))
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using h'

private theorem cutLoss_homogeneous_of_power {φ : CutReal → CutReal} {p : CutReal}
    (hφ0 : φ 0 = 0) (hpow : ∀ x : PositiveCut, φ x.1 = φ 1 * (cutPower x p).1)
    (c : PositiveCut) {t : CutReal} (ht : 0 ≤ t) :
    φ (c.1 * t) = (cutPower c p).1 * φ t := by
  apply BracketedReal.eq_of_not_not_eq
  intro hne
  have hpos : HasPositiveLowerBound t → False := by
    intro hp
    let b : PositiveCut := ⟨t, hp⟩
    have h := hpow (positiveCutMul c b)
    change φ (c.1 * t) = φ 1 * (cutExponentialTaylor.power (positiveCutMul c b) p).1 at h
    rw [cutExponentialTaylor.power_mul_base] at h
    have h' := hpow b
    change φ t = φ 1 * (cutPower b p).1 at h'
    apply hne
    rw [h, h']
    change φ 1 * ((cutPower c p).1 * (cutPower b p).1) =
      (cutPower c p).1 * (φ 1 * (cutPower b p).1)
    ac_rfl
  have ht0 : t = 0 := BracketedReal.le_antisymm (cut_le_zero_of_not_hasPositiveLowerBound hpos) ht
  apply hne
  rw [ht0, mul_zero, hφ0, mul_zero]

/-- For a power loss, dilation preserves every optimal interval split,
including the endpoints. -/
theorem isCutTwoPointLocation_scale_iff_of_power {φ : CutReal → CutReal} {p : CutReal}
    (hφ0 : φ 0 = 0) (hpow : ∀ x : PositiveCut, φ x.1 = φ 1 * (cutPower x p).1)
    {w c x y : CutReal} (hc : HasPositiveLowerBound c) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IsCutTwoPointLocation φ w x y ↔ IsCutTwoPointLocation φ w (c * x) (c * y) := by
  let d : PositiveCut := ⟨c, hc⟩
  let a := (cutPower d p).1
  have ha : HasPositiveLowerBound a := (cutPower d p).2
  have hhom {t : CutReal} (ht : 0 ≤ t) : φ (c * t) = a * φ t :=
    cutLoss_homogeneous_of_power hφ0 hpow d ht
  let F (t : CutReal) := w * φ t + (1 - w) * φ (x + y - t)
  let G (t : CutReal) := w * φ t + (1 - w) * φ (c * x + c * y - t)
  have hF {t : CutReal} (ht : 0 ≤ t) (ht' : t ≤ x + y) : G (c * t) = a * F t := by
    dsimp [G, F]
    rw [← mul_add, ← mul_sub, hhom ht, hhom (sub_nonneg.mpr ht'), mul_add]
    ac_rfl
  have hx' : x ≤ x + y := le_add_of_nonneg_right hy
  have hFx := hF hx hx'
  have hGx : G (c * x) = w * φ (c * x) + (1 - w) * φ (c * y) := by
    dsimp [G]
    rw [add_sub_cancel_left]
  have hFx' : F x = w * φ x + (1 - w) * φ y := by
    dsimp [F]
    rw [add_sub_cancel_left]
  constructor
  · intro hm u hu hu'
    let r := reciprocalPositive c hc
    let t := r * u
    have hr : HasPositiveLowerBound r := reciprocalPositive_hasPositiveLowerBound hc
    have hrc : r * c = 1 := reciprocalPositive_signedMul hc
    have hcr : c * r = 1 := (mul_comm _ _).trans hrc
    have ht : 0 ≤ t := (mul_zero r).symm.le.trans (cut_mul_le_mul_left hu hr.nonneg)
    have ht' : t ≤ x + y := by
      have h := cut_mul_le_mul_left hu' hr.nonneg
      rwa [← mul_add, ← mul_assoc, hrc, one_mul] at h
    have hct : c * t = u := by dsimp [t]; rw [← mul_assoc, hcr, one_mul]
    have hmin : F x ≤ F t := hFx'.symm ▸ hm t ht ht'
    have h := cut_mul_le_mul_left hmin ha.nonneg
    rwa [← hFx, ← hF ht ht', hct, hGx] at h
  · intro hm t ht ht'
    have hct : 0 ≤ c * t := (mul_zero c).symm.le.trans (cut_mul_le_mul_left ht hc.nonneg)
    have hct' : c * t ≤ c * x + c * y := by
      rw [← mul_add]
      exact cut_mul_le_mul_left ht' hc.nonneg
    have hmin : G (c * x) ≤ G (c * t) := hGx.symm ▸ hm (c * t) hct hct'
    rw [hFx, hF ht ht'] at hmin
    have h := le_of_cut_mul_le_mul_right ha
      (by simpa only [mul_comm (F x) a, mul_comm (F t) a] using hmin :
        F x * a ≤ F t * a)
    exact hFx' ▸ h

/-- Scale invariance for all normalized splits of a positive length,
including the two endpoint splits. -/
def IsCutIntervalScaleInvariant (φ : CutReal → CutReal) : Prop :=
  ∀ w c x y, HasPositiveLowerBound w → HasPositiveLowerBound (1 - w) →
    HasPositiveLowerBound c → 0 ≤ x → 0 ≤ y → HasPositiveLowerBound (x + y) →
    (IsCutTwoPointLocation φ w x y ↔ IsCutTwoPointLocation φ w (c * x) (c * y))

/-- Every power loss on the positive cuts, with value zero at the origin,
has scale-invariant normalized two-point minima. -/
theorem isCutIntervalScaleInvariant_of_power {φ : CutReal → CutReal} {p : CutReal}
    (hφ0 : φ 0 = 0) (hpow : ∀ x : PositiveCut, φ x.1 = φ 1 * (cutPower x p).1) :
    IsCutIntervalScaleInvariant φ :=
  fun _ _ _ _ _ _ hc hx hy _ => isCutTwoPointLocation_scale_iff_of_power hφ0 hpow hc hx hy

theorem IsCutIntervalScaleInvariant.onInterior {φ : CutReal → CutReal}
    (h : IsCutIntervalScaleInvariant φ) : IsCutTwoPointScaleInvariant φ :=
  fun w c x y hw hw' hc hx hy => h w c x y hw hw' hc hx.nonneg hy.nonneg
    (hx.mono (le_add_of_nonneg_right hy.nonneg))

theorem isCutTwoPointScaleInvariant_of_power {φ : CutReal → CutReal} {p : CutReal}
    (hφ0 : φ 0 = 0) (hpow : ∀ x : PositiveCut, φ x.1 = φ 1 * (cutPower x p).1) :
    IsCutTwoPointScaleInvariant φ :=
  (isCutIntervalScaleInvariant_of_power hφ0 hpow).onInterior

/-- The scale characterization on constructive cuts, given common secant
bounds and the first-order minimizing criterion. -/
theorem cutTwoPointScaleInvariant_iff_power_of_balance {φ D : CutReal → CutReal}
    (hφ0 : φ 0 = 0)
    (hp : ∀ x : PositiveCut, HasPositiveLowerBound (φ x.1))
    (hm : ∀ {x y : PositiveCut}, x.1 ≤ y.1 → φ x.1 ≤ φ y.1)
    (hconv : CutExponential.ConvexFromZero φ)
    (hD : ∀ t, HasPositiveLowerBound t → HasPositiveLowerBound (D t))
    (hsec : HasCutSecantBounds φ D)
    (hopt : ∀ w x y, HasPositiveLowerBound w → HasPositiveLowerBound (1 - w) →
      HasPositiveLowerBound x → HasPositiveLowerBound y →
      (IsCutTwoPointLocation φ w x y ↔ w * D x = (1 - w) * D y)) :
    IsCutTwoPointScaleInvariant φ ↔
      ∃ p : CutReal, 1 ≤ p ∧ ∀ x : PositiveCut, φ x.1 = φ 1 * (cutPower x p).1 := by
  constructor
  · intro hscale
    have hone : HasPositiveLowerBound (1 : CutReal) :=
      ofBase_hasPositiveLowerBound (by decide : (0 : ConstructiveRational) < 1)
    have hmul (c x : CutReal) (hc : HasPositiveLowerBound c) (hx : HasPositiveLowerBound x) :
        D (c * x) * D 1 = D c * D x := by
      simpa only [mul_one, mul_comm (D x)] using
        scaleInvariant_cutTwoPointLocation_cross_mul hD hopt hscale hc hx hone
    apply (normalized_cut_loss_mul_iff_power φ hp hm hconv).mp
    intro c x
    exact cutLoss_mul_of_slope_mul hφ0 (hD 1 hone) hD hsec hmul c.2 x.2
  · rintro ⟨p, _, hpow⟩
    exact isCutTwoPointScaleInvariant_of_power hφ0 hpow

private theorem mono_on_nonnegative_of_origin_convex {φ : CutReal → CutReal}
    (hp : ∀ x : PositiveCut, HasPositiveLowerBound (φ x.1))
    (hconv : CutExponential.ConvexFromZero φ) {a b : CutReal} (ha : 0 ≤ a) (hab : a ≤ b) :
    φ a ≤ φ b := by
  apply BracketedReal.le_of_not_not_le
  intro hn
  have hnonpos : ¬ HasPositiveLowerBound b := by
    intro hb
    let t := cutRatio a b hb
    have ht : t * b = a := cutRatio_mul_cancel _ _ hb
    have ht₀ : 0 ≤ t := by
      apply le_of_cut_mul_le_mul_right hb
      rwa [zero_mul, ht]
    have ht₁ : t ≤ 1 := by
      apply le_of_cut_mul_le_mul_right hb
      rwa [one_mul, ht]
    have h := hconv t b ht₀ ht₁ hb.nonneg
    rw [ht] at h
    exact hn (h.trans ((cut_mul_le_mul_right ht₁ (hp ⟨b, hb⟩).nonneg).trans_eq (one_mul _)))
  have hb : b = 0 := BracketedReal.le_antisymm (cut_le_zero_of_not_hasPositiveLowerBound hnonpos)
    (ha.trans hab)
  have hab' : a = b := BracketedReal.le_antisymm hab (hb ▸ ha)
  exact hn (congrArg φ hab').le

private theorem hasCutSecantBounds_of_extrema {φ D : CutReal → CutReal}
    (hmono : ∀ {a b}, 0 ≤ a → a ≤ b → φ a ≤ φ b)
    (hleft : ∀ x, HasPositiveLowerBound x → IsLUB (cutLeftSecantSlopes φ x) (D x))
    (hright : ∀ x, HasPositiveLowerBound x → IsGLB (cutRightSecantSlopes φ x) (D x)) :
    HasCutSecantBounds φ D := by
  have upper {a b : CutReal} (ha : 0 ≤ a) (hb : HasPositiveLowerBound b)
      (hab : HasPositiveLowerBound (b - a)) : φ b - φ a ≤ (b - a) * D b := by
    have h := (hleft b hb).1 (show cutSecantSlope φ a b hab ∈ cutLeftSecantSlopes φ b from
      ⟨a, ha, hab, rfl⟩)
    have hh := cut_mul_le_mul_right h hab.nonneg
    rwa [cutSecantSlope_mul, mul_comm (D b)] at hh
  constructor
  · intro b hb
    have hstep : HasPositiveLowerBound (b - 0) := by rwa [sub_zero]
    refine ⟨sub_nonneg.mpr (hmono (BracketedReal.le_refl _) hb.nonneg), ?_⟩
    simpa only [sub_zero] using upper (BracketedReal.le_refl (0 : CutReal)) hb hstep
  · intro a b ha hab
    have hb : HasPositiveLowerBound b := by
      obtain ⟨q, hq, hh⟩ := hab
      have h := sub_le_self b ha.nonneg
      exact ⟨q, hq, h _ hh⟩
    have h := (hright a ha).1 (show cutSecantSlope φ a b hab ∈ cutRightSecantSlopes φ a from
      ⟨b, hab, rfl⟩)
    refine ⟨?_, upper ha.nonneg hb hab⟩
    have hh := cut_mul_le_mul_right h hab.nonneg
    rwa [cutSecantSlope_mul, mul_comm (D a)] at hh

/-- For a convex loss vanishing at zero and positive on positive cuts,
scale invariance characterizes powers whenever the one-sided secant extrema
are given on the positive ray. -/
theorem cutTwoPointScaleInvariant_iff_power_of_secantExtrema {φ left right : CutReal → CutReal}
    (hφ0 : φ 0 = 0) (hp : ∀ x : PositiveCut, HasPositiveLowerBound (φ x.1))
    (hconv : HasNonnegativeCutChordConvexity φ)
    (hleft : ∀ x, HasPositiveLowerBound x → IsLUB (cutLeftSecantSlopes φ x) (left x))
    (hright : ∀ x, HasPositiveLowerBound x → IsGLB (cutRightSecantSlopes φ x) (right x)) :
    IsCutTwoPointScaleInvariant φ ↔
      ∃ p : CutReal, 1 ≤ p ∧ ∀ x : PositiveCut, φ x.1 = φ 1 * (cutPower x p).1 := by
  constructor
  · intro hscale
    have hconv0 : CutExponential.ConvexFromZero φ := by
      intro a t ha ha' ht
      simpa only [mul_zero, BracketedReal.zero_add, hφ0] using
        hconv 0 t a (BracketedReal.le_refl _) ht ha ha'
    have hs := hconv.hasMonotoneCutSecants
    have hl (t : CutReal) (ht : HasPositiveLowerBound t) : HasPositiveLowerBound (left t) := by
      apply cutLeftSecantSup_positive_of_loss_discrepancy ht _ (hleft t ht)
      rw [hφ0, sub_zero]
      exact hp ⟨t, ht⟩
    have hlr (t : CutReal) (ht : HasPositiveLowerBound t) : left t ≤ right t :=
      cutLeftSecantSup_le_rightSecantInf hs (hleft t ht) (hright t ht)
    have hsep (x y : CutReal) (hx : HasPositiveLowerBound x) (hxy : HasPositiveLowerBound (y - x)) :
        right x ≤ left y := by
      obtain ⟨q, hq, hh⟩ := hxy
      have hy : HasPositiveLowerBound y := ⟨q, hq, sub_le_self y hx.nonneg _ hh⟩
      exact cutRightSecantInf_le_leftSecantSup hx.nonneg ⟨q, hq, hh⟩ (hright x hx) (hleft y hy)
    have hopt (w x y : CutReal) (hw : HasPositiveLowerBound w) (hw' : HasPositiveLowerBound (1 - w))
        (hx : HasPositiveLowerBound x) (hy : HasPositiveLowerBound y) :
        IsCutTwoPointLocation φ w x y ↔ IsCutOneSidedBalance left right w x y :=
      isCutTwoPointLocation_iff_isCutOneSidedBalance hs hleft hright hw hw' hx hy
    have heq (t : CutReal) (ht : HasPositiveLowerBound t) : left t = right t :=
      scaleInvariant_cutTwoPointLocation_oneSided_eq hl hlr hsep hopt hscale ht
    have hb (w x y : CutReal) (hw : HasPositiveLowerBound w) (hw' : HasPositiveLowerBound (1 - w))
        (hx : HasPositiveLowerBound x) (hy : HasPositiveLowerBound y) :
        IsCutTwoPointLocation φ w x y ↔ w * left x = (1 - w) * left y := by
      rw [hopt w x y hw hw' hx hy]
      unfold IsCutOneSidedBalance
      rw [← heq x hx, ← heq y hy]
      exact ⟨fun h => BracketedReal.le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
    have hmono {a b : CutReal} (ha : 0 ≤ a) (hab : a ≤ b) : φ a ≤ φ b :=
      mono_on_nonnegative_of_origin_convex hp hconv0 ha hab
    have hsec : HasCutSecantBounds φ left := by
      apply hasCutSecantBounds_of_extrema (fun ha hab => hmono ha hab) hleft
      intro t ht
      rw [heq t ht]
      exact hright t ht
    exact (cutTwoPointScaleInvariant_iff_power_of_balance hφ0 hp
      (fun {x _} h => hmono x.2.nonneg h) hconv0 hl hsec hb).mp hscale
  · rintro ⟨p, _, hpow⟩
    exact isCutTwoPointScaleInvariant_of_power hφ0 hpow

/-- Scale invariance of the entire normalized minimizer sets characterizes
powers under the same pointwise secant hypotheses as the interior test. -/
theorem cutIntervalScaleInvariant_iff_power_of_secantExtrema {φ left right : CutReal → CutReal}
    (hφ0 : φ 0 = 0) (hp : ∀ x : PositiveCut, HasPositiveLowerBound (φ x.1))
    (hconv : HasNonnegativeCutChordConvexity φ)
    (hleft : ∀ x, HasPositiveLowerBound x → IsLUB (cutLeftSecantSlopes φ x) (left x))
    (hright : ∀ x, HasPositiveLowerBound x → IsGLB (cutRightSecantSlopes φ x) (right x)) :
    IsCutIntervalScaleInvariant φ ↔
      ∃ p : CutReal, 1 ≤ p ∧ ∀ x : PositiveCut, φ x.1 = φ 1 * (cutPower x p).1 := by
  constructor
  · intro h
    exact (cutTwoPointScaleInvariant_iff_power_of_secantExtrema hφ0 hp hconv hleft hright).mp h.onInterior
  · rintro ⟨p, _, hpow⟩
    exact isCutIntervalScaleInvariant_of_power hφ0 hpow

end PhiMeans.ChoiceFree
