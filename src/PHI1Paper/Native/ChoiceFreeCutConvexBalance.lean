module

public import PHI1Paper.Native.ChoiceFreeCutScaleBalance
public import PHI1ACFree.Native.ChoiceFreeCutDistance
public import Mathlib.Order.Bounds.Defs

@[expose] public section

/-! # Cut-valued two-point optimality from one-sided secant extrema -/

open Set

namespace PhiMeans.ChoiceFree

open BracketedReal

private local instance (priority := 2000) cutAddLeftReflectLE : AddLeftReflectLE CutReal where
  le_of_add_le_add_left {a _ _} h := by
    have h' := IsOrderedAddMonoid.add_le_add_right _ _ h (-a)
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using h'

private local instance (priority := 2000) cutAddRightReflectLE : AddRightReflectLE CutReal where
  le_of_add_le_add_right {a _ _} h := by
    have h' := IsOrderedAddMonoid.add_le_add_left _ _ h (-a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using h'

/-- The slope of a secant with a positive rational witness on its length. -/
def cutSecantSlope (φ : CutReal → CutReal) (a b : CutReal) (h : HasPositiveLowerBound (b - a)) :
    CutReal := cutRatio (φ b - φ a) (b - a) h

theorem cutSecantSlope_mul (φ : CutReal → CutReal) {a b : CutReal}
    (h : HasPositiveLowerBound (b - a)) : cutSecantSlope φ a b h * (b - a) = φ b - φ a :=
  cutRatio_mul_cancel _ _ h

/-- Left secants approaching the interior argument from the nonnegative ray. -/
def cutLeftSecantSlopes (φ : CutReal → CutReal) (x : CutReal) : Set CutReal :=
  {s | ∃ t, 0 ≤ t ∧ ∃ h : HasPositiveLowerBound (x - t), s = cutSecantSlope φ t x h}

/-- Right secants leaving the interior argument toward the right. -/
def cutRightSecantSlopes (φ : CutReal → CutReal) (x : CutReal) : Set CutReal :=
  {s | ∃ t, ∃ h : HasPositiveLowerBound (t - x), s = cutSecantSlope φ x t h}

/-- Moving either endpoint of a secant to the right increases its slope. -/
structure HasMonotoneCutSecants (φ : CutReal → CutReal) : Prop where
  left : ∀ a b c, 0 ≤ a → a ≤ b →
    ∀ (hac : HasPositiveLowerBound (c - a)) (hbc : HasPositiveLowerBound (c - b)),
      cutSecantSlope φ a c hac ≤ cutSecantSlope φ b c hbc
  right : ∀ a b c, 0 ≤ a → b ≤ c →
    ∀ (hab : HasPositiveLowerBound (b - a)) (hac : HasPositiveLowerBound (c - a)),
      cutSecantSlope φ a b hab ≤ cutSecantSlope φ a c hac

private theorem objective_le_iff_weighted_cutSecant_le (φ : CutReal → CutReal) {w x y t : CutReal}
    (ht : HasPositiveLowerBound (x - t))
    (hy : HasPositiveLowerBound (x + y - t - y)) :
    (w * φ x + (1 - w) * φ y ≤ w * φ t + (1 - w) * φ (x + y - t)) ↔
      w * cutSecantSlope φ t x ht ≤ (1 - w) * cutSecantSlope φ y (x + y - t) hy := by
  let d := x - t
  have hd : HasPositiveLowerBound d := ht
  have hlen : x + y - t - y = d := by dsimp [d]; ring
  have h₁ : (w * cutSecantSlope φ t x ht) * d = w * (φ x - φ t) := by
    rw [mul_assoc, show d = x - t from rfl, cutSecantSlope_mul]
  have h₂ : ((1 - w) * cutSecantSlope φ y (x + y - t) hy) * d =
      (1 - w) * (φ (x + y - t) - φ y) := by
    rw [mul_assoc, ← hlen, cutSecantSlope_mul]
  constructor
  · intro h
    apply le_of_cut_mul_le_mul_right hd
    rw [h₁, h₂]
    have h' := _root_.add_le_add_right h (-(w * φ t + (1 - w) * φ y))
    convert h' using 1 <;> ring
  · intro h
    have h' := cut_mul_le_mul_right h hd.nonneg
    rw [h₁, h₂] at h'
    have h'' := _root_.add_le_add_right h' (w * φ t + (1 - w) * φ y)
    convert h'' using 1 <;> ring

private theorem isCutTwoPointLocation_swap {φ : CutReal → CutReal} {w x y : CutReal}
    (h : IsCutTwoPointLocation φ w x y) : IsCutTwoPointLocation φ (1 - w) y x := by
  intro t ht₀ htL
  let u := x + y - t
  have hu₀ : 0 ≤ u := sub_nonneg.mpr (by simpa only [_root_.add_comm y x] using htL)
  have huL : u ≤ x + y := sub_le_self _ ht₀
  have hu := h u hu₀ huL
  dsimp only [u] at hu
  convert hu using 1 <;> ring_nf

private theorem weighted_cutSecants_le_of_optimality {φ : CutReal → CutReal}
    (hφ : HasMonotoneCutSecants φ) {w x y : CutReal} (hw : HasPositiveLowerBound w)
    (hw' : HasPositiveLowerBound (1 - w)) (hy : HasPositiveLowerBound y)
    (hmin : IsCutTwoPointLocation φ w x y) {a b : CutReal}
    (ha₀ : 0 ≤ a) (ha : HasPositiveLowerBound (x - a)) (hb : HasPositiveLowerBound (b - y)) :
    w * cutSecantSlope φ a x ha ≤ (1 - w) * cutSecantSlope φ y b hb := by
  obtain ⟨r, hr, hrx⟩ := ha
  obtain ⟨s, hs, hsy⟩ := hb
  have ha : HasPositiveLowerBound (x - a) := ⟨r, hr, hrx⟩
  have hb : HasPositiveLowerBound (b - y) := ⟨s, hs, hsy⟩
  let d : CutReal := ofBase (min r s)
  let t := x - d
  have hd : HasPositiveLowerBound d := ofBase_hasPositiveLowerBound (lt_min hr hs)
  have hda : d ≤ x - a := (ofBase_le_iff.mpr (min_le_left r s)).trans (ofBase_le_of_lower hrx)
  have hdb : d ≤ b - y := (ofBase_le_iff.mpr (min_le_right r s)).trans (ofBase_le_of_lower hsy)
  have hat : a ≤ t := by
    apply sub_nonneg.mp
    rw [show t - a = x - a - d by unfold t; ring]
    exact sub_nonneg.mpr hda
  have htx : HasPositiveLowerBound (x - t) := by
    rw [show x - t = d by unfold t; ring]
    exact hd
  have hty : HasPositiveLowerBound (x + y - t - y) := by
    rw [show x + y - t - y = d by unfold t; ring]
    exact hd
  have htb : x + y - t ≤ b := by
    apply sub_nonneg.mp
    rw [show b - (x + y - t) = b - y - d by unfold t; ring]
    exact sub_nonneg.mpr hdb
  have htL : t ≤ x + y :=
    (sub_nonneg.mp htx.nonneg).trans (le_add_of_nonneg_right hy.nonneg)
  have hstep := (objective_le_iff_weighted_cutSecant_le φ htx hty).mp
    (hmin t (ha₀.trans hat) htL)
  exact (cut_mul_le_mul_left (hφ.left a t x ha₀ hat ha htx) hw.nonneg).trans
    (hstep.trans (cut_mul_le_mul_left (hφ.right y (x + y - t) b hy.nonneg htb hty hb) hw'.nonneg))

private theorem weighted_cutExtrema_le {S T : Set CutReal} {w v l r : CutReal}
    (hw : HasPositiveLowerBound w) (hv : HasPositiveLowerBound v)
    (hl : IsLUB S l) (hr : IsGLB T r)
    (hsec : ∀ a ∈ S, ∀ b ∈ T, w * a ≤ v * b) : w * l ≤ v * r := by
  have hright : ∀ b ∈ T, w * l ≤ v * b := by
    intro b hb
    let m := cutRatio (v * b) w hw
    have hm : w * m = v * b := (mul_comm _ _).trans (cutRatio_mul_cancel _ _ hw)
    have hupper : m ∈ upperBounds S := by
      intro a ha
      apply le_of_cut_mul_le_mul_right hw
      rw [mul_comm a w, mul_comm m w, hm]
      exact hsec a ha b hb
    exact (cut_mul_le_mul_left (hl.2 hupper) hw.nonneg).trans_eq hm
  let m := cutRatio (w * l) v hv
  have hm : m * v = w * l := cutRatio_mul_cancel _ _ hv
  have hlower : m ∈ lowerBounds T := by
    intro b hb
    apply le_of_cut_mul_le_mul_right hv
    rw [hm, mul_comm b v]
    exact hright b hb
  exact hm.symm.trans_le ((cut_mul_le_mul_right (hr.2 hlower) hv.nonneg).trans_eq (mul_comm _ _))

private theorem objective_le_of_left_cutBalance {φ : CutReal → CutReal}
    {w x y t l r : CutReal} (hw : HasPositiveLowerBound w) (hw' : HasPositiveLowerBound (1 - w))
    (ht₀ : 0 ≤ t) (htx : HasPositiveLowerBound (x - t))
    (hl : IsLUB (cutLeftSecantSlopes φ x) l)
    (hr : IsGLB (cutRightSecantSlopes φ y) r)
    (hbal : w * l ≤ (1 - w) * r) :
    w * φ x + (1 - w) * φ y ≤ w * φ t + (1 - w) * φ (x + y - t) := by
  have hy : HasPositiveLowerBound (x + y - t - y) := by
    rw [show x + y - t - y = x - t by ring]
    exact htx
  apply (objective_le_iff_weighted_cutSecant_le φ htx hy).mpr
  have hleft := hl.1 (show cutSecantSlope φ t x htx ∈ cutLeftSecantSlopes φ x from
    ⟨t, ht₀, htx, rfl⟩)
  have hright := hr.1 (show cutSecantSlope φ y (x + y - t) hy ∈ cutRightSecantSlopes φ y from
    ⟨x + y - t, hy, rfl⟩)
  exact (cut_mul_le_mul_left hleft hw.nonneg).trans (hbal.trans (cut_mul_le_mul_left hright hw'.nonneg))

/-- The one-sided optimality criterion uses only the secant extrema at
the two proposed distances. -/
theorem isCutTwoPointLocation_iff_cutEndpointBalance {φ : CutReal → CutReal}
    (hφ : HasMonotoneCutSecants φ)
    {w x y lx ly rx ry : CutReal}
    (hlx : IsLUB (cutLeftSecantSlopes φ x) lx)
    (hly : IsLUB (cutLeftSecantSlopes φ y) ly)
    (hrx : IsGLB (cutRightSecantSlopes φ x) rx)
    (hry : IsGLB (cutRightSecantSlopes φ y) ry)
    (hw : HasPositiveLowerBound w) (hw' : HasPositiveLowerBound (1 - w))
    (hx : HasPositiveLowerBound x) (hy : HasPositiveLowerBound y) :
    IsCutTwoPointLocation φ w x y ↔ w * lx ≤ (1 - w) * ry ∧ (1 - w) * ly ≤ w * rx := by
  have hww : 1 - (1 - w) = w := by ring
  have hcomp : HasPositiveLowerBound (1 - (1 - w)) := hww.symm ▸ hw
  have hForward {v a b la rb : CutReal} (hv : HasPositiveLowerBound v)
      (hv' : HasPositiveLowerBound (1 - v)) (hb : HasPositiveLowerBound b)
      (hla : IsLUB (cutLeftSecantSlopes φ a) la)
      (hrb : IsGLB (cutRightSecantSlopes φ b) rb)
      (h : IsCutTwoPointLocation φ v a b) :
      v * la ≤ (1 - v) * rb := by
    apply weighted_cutExtrema_le hv hv' hla hrb
    rintro _ ⟨s, hs₀, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    exact weighted_cutSecants_le_of_optimality hφ hv hv' hb h hs₀ hs ht
  constructor
  · intro h
    refine ⟨hForward hw hw' hy hlx hry h, ?_⟩
    have h' := hForward hw' hcomp hx hly hrx (isCutTwoPointLocation_swap h)
    rwa [hww] at h'
  · rintro ⟨hbal₁, hbal₂⟩ t ht₀ htL
    apply sub_nonpos.mp
    apply cut_le_zero_of_not_hasPositiveLowerBound
    intro hbad
    have contradicts (h : w * φ x + (1 - w) * φ y ≤
        w * φ t + (1 - w) * φ (x + y - t)) : False := by
      obtain ⟨q, hq, hb⟩ := hbad
      have hb' := (sub_nonpos.mpr h) q hb
      exact (not_lt_of_ge hq.le) hb'
    have hnotleft : ¬ HasPositiveLowerBound (x - t) := fun h =>
      contradicts (objective_le_of_left_cutBalance hw hw' ht₀ h hlx hry hbal₁)
    have hnotright : ¬ HasPositiveLowerBound (t - x) := by
      intro hg
      let u := x + y - t
      have hu₀ : 0 ≤ u := sub_nonneg.mpr htL
      have huy : HasPositiveLowerBound (y - u) := by
        rw [show y - u = t - x by dsimp [u]; ring]
        exact hg
      have hbal : (1 - w) * ly ≤ (1 - (1 - w)) * rx := by rwa [hww]
      have h' := objective_le_of_left_cutBalance hw' hcomp hu₀ huy
        hly hrx hbal
      rw [hww, show y + x - u = t by dsimp [u]; ring] at h'
      apply contradicts
      simpa only [_root_.add_comm] using h'
    have he : t = x := BracketedReal.le_antisymm
      (sub_nonpos.mp (cut_le_zero_of_not_hasPositiveLowerBound hnotright))
      (sub_nonpos.mp (cut_le_zero_of_not_hasPositiveLowerBound hnotleft))
    apply contradicts
    rw [he, show x + y - x = y by ring]

/-- The two inequalities from the one-sided secant extrema characterize
interior two-point minimizers on a cut interval. -/
theorem isCutTwoPointLocation_iff_isCutOneSidedBalance {φ left right : CutReal → CutReal}
    (hφ : HasMonotoneCutSecants φ)
    (hleft : ∀ x, HasPositiveLowerBound x → IsLUB (cutLeftSecantSlopes φ x) (left x))
    (hright : ∀ x, HasPositiveLowerBound x → IsGLB (cutRightSecantSlopes φ x) (right x))
    {w x y : CutReal} (hw : HasPositiveLowerBound w) (hw' : HasPositiveLowerBound (1 - w))
    (hx : HasPositiveLowerBound x) (hy : HasPositiveLowerBound y) :
    IsCutTwoPointLocation φ w x y ↔ IsCutOneSidedBalance left right w x y :=
  isCutTwoPointLocation_iff_cutEndpointBalance hφ (hleft x hx) (hleft y hy)
    (hright x hx) (hright y hy) hw hw' hx hy

/-- Convexity on the nonnegative ray in the order of the constructive cuts. -/
def HasNonnegativeCutChordConvexity (φ : CutReal → CutReal) : Prop :=
  ∀ a b t, 0 ≤ a → 0 ≤ b → 0 ≤ t → t ≤ 1 →
    φ ((1 - t) * a + t * b) ≤ (1 - t) * φ a + t * φ b

private theorem cut_chord_bound_of_convexity {φ : CutReal → CutReal}
    (hφ : HasNonnegativeCutChordConvexity φ) {a b c : CutReal}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hac : HasPositiveLowerBound (c - a)) :
    φ b ≤ φ a + (b - a) * cutSecantSlope φ a c hac := by
  let t := cutRatio (b - a) (c - a) hac
  have htCa : t * (c - a) = b - a := cutRatio_mul_cancel _ _ hac
  have ht₀ : 0 ≤ t := by
    apply le_of_cut_mul_le_mul_right hac
    rw [zero_mul, htCa]
    exact sub_nonneg.mpr hab
  have ht₁ : t ≤ 1 := by
    apply le_of_cut_mul_le_mul_right hac
    rw [one_mul, htCa]
    exact sub_le_sub_right hbc a
  have harg : (1 - t) * a + t * c = b := by
    calc
      _ = a + t * (c - a) := by ring
      _ = b := by rw [htCa]; ring
  have h := hφ a c t ha (ha.trans (sub_nonneg.mp hac.nonneg)) ht₀ ht₁
  rw [harg] at h
  refine h.trans_eq ?_
  unfold t cutSecantSlope cutRatio
  ring

/-- Chord convexity implies both endpoint monotonicity laws for cut secants. -/
theorem HasNonnegativeCutChordConvexity.hasMonotoneCutSecants {φ : CutReal → CutReal}
    (hφ : HasNonnegativeCutChordConvexity φ) : HasMonotoneCutSecants φ where
  left a b c ha hab hac hbc := by
    have h := cut_chord_bound_of_convexity hφ ha hab (sub_nonneg.mp hbc.nonneg) hac
    apply le_of_cut_mul_le_mul_right hbc
    rw [cutSecantSlope_mul]
    calc
      cutSecantSlope φ a c hac * (c - b) =
          φ b + (-φ b + cutSecantSlope φ a c hac * (c - b)) := by ring
      _ ≤ (φ a + (b - a) * cutSecantSlope φ a c hac) +
          (-φ b + cutSecantSlope φ a c hac * (c - b))  := _root_.add_le_add_left h _
      _ = φ a + cutSecantSlope φ a c hac * (c - a) - φ b := by ring
      _ = φ c - φ b := by rw [cutSecantSlope_mul]; ring
  right a b c ha hbc hab hac := by
    have h := cut_chord_bound_of_convexity hφ ha (sub_nonneg.mp hab.nonneg) hbc hac
    apply le_of_cut_mul_le_mul_right hab
    rw [cutSecantSlope_mul]
    have h' := _root_.add_le_add_right h (-φ a)
    convert h' using 1 <;> ring

/-- A positive increment from the origin makes the left extremal slope
positive, as witnessed by the secant from the origin. -/
theorem cutLeftSecantSup_positive_of_loss_discrepancy {φ : CutReal → CutReal}
    {x l : CutReal} (hx : HasPositiveLowerBound x) (hφx : HasPositiveLowerBound (φ x - φ 0))
    (hl : IsLUB (cutLeftSecantSlopes φ x) l) : HasPositiveLowerBound l := by
  have hx' : HasPositiveLowerBound (x - 0) := by rwa [sub_zero]
  have hs : HasPositiveLowerBound (cutSecantSlope φ 0 x hx') :=
    cutRatio_positive hφx hx'
  obtain ⟨q, hq, hlq⟩ := hs
  exact ⟨q, hq, hl.1 ⟨0, le_rfl, hx', rfl⟩ q hlq⟩

/-- A strictly increasing loss gives the left extremal slope a positive
rational lower witness. -/
theorem cutLeftSecantSup_positive {φ : CutReal → CutReal}
    (hinc : ∀ a b, 0 ≤ a → HasPositiveLowerBound (b - a) → HasPositiveLowerBound (φ b - φ a))
    {x l : CutReal} (hx : HasPositiveLowerBound x) (hl : IsLUB (cutLeftSecantSlopes φ x) l) :
    HasPositiveLowerBound l :=
  cutLeftSecantSup_positive_of_loss_discrepancy hx (hinc 0 x le_rfl (by rwa [sub_zero])) hl

/-- For convex secants, the left extremal slope is below the right one. -/
theorem cutLeftSecantSup_le_rightSecantInf {φ : CutReal → CutReal}
    (hφ : HasMonotoneCutSecants φ) {x l r : CutReal}
    (hl : IsLUB (cutLeftSecantSlopes φ x) l) (hr : IsGLB (cutRightSecantSlopes φ x) r) :
    l ≤ r := by
  apply hr.2
  rintro s ⟨b, hb, rfl⟩
  apply hl.2
  rintro t ⟨a, ha₀, ha, rfl⟩
  have hba : HasPositiveLowerBound (b - a) := by
    obtain ⟨q, hq, hlq⟩ := ha
    have h : x - a ≤ b - a := sub_le_sub_right (sub_nonneg.mp hb.nonneg) a
    exact ⟨q, hq, h q hlq⟩
  exact (hφ.right a x b ha₀ (sub_nonneg.mp hb.nonneg) ha hba).trans
    (hφ.left a x b ha₀ (sub_nonneg.mp ha.nonneg) hba hb)

/-- The secant between two apart arguments separates their one-sided slopes. -/
theorem cutRightSecantInf_le_leftSecantSup {φ : CutReal → CutReal} {x y r l : CutReal}
    (hx : 0 ≤ x) (hxy : HasPositiveLowerBound (y - x))
    (hr : IsGLB (cutRightSecantSlopes φ x) r) (hl : IsLUB (cutLeftSecantSlopes φ y) l) :
    r ≤ l :=
  (hr.1 (show cutSecantSlope φ x y hxy ∈ cutRightSecantSlopes φ x from ⟨y, hxy, rfl⟩)).trans
    (hl.1 (show cutSecantSlope φ x y hxy ∈ cutLeftSecantSlopes φ y from ⟨x, hx, hxy, rfl⟩))

/-- The left extremal slope is monotone on the interior domain. -/
theorem cutLeftSecantSup_monotone {φ left right : CutReal → CutReal}
    (hφ : HasMonotoneCutSecants φ)
    (hleft : ∀ x, HasPositiveLowerBound x → IsLUB (cutLeftSecantSlopes φ x) (left x))
    (hright : ∀ x, HasPositiveLowerBound x → IsGLB (cutRightSecantSlopes φ x) (right x))
    {x y : PositiveCut} (hxy : x.1 ≤ y.1) : left x.1 ≤ left y.1 := by
  apply sub_nonpos.mp
  apply cut_le_zero_of_not_hasPositiveLowerBound
  intro hbad
  have contradicts (h : left x.1 ≤ left y.1) : False := by
    obtain ⟨q, hq, hlq⟩ := hbad
    exact (not_lt_of_ge hq.le) (sub_nonpos.mpr h q hlq)
  have hn : ¬ HasPositiveLowerBound (y.1 - x.1) := by
    intro hg
    apply contradicts
    exact (cutLeftSecantSup_le_rightSecantInf hφ (hleft x.1 x.2) (hright x.1 x.2)).trans
      (cutRightSecantInf_le_leftSecantSup x.2.nonneg hg (hright x.1 x.2) (hleft y.1 y.2))
  have he : x.1 = y.1 := BracketedReal.le_antisymm hxy
    (sub_nonpos.mp (cut_le_zero_of_not_hasPositiveLowerBound hn))
  apply contradicts
  rw [he]

/-- On a bounded nonnegative interval, every nonnegative increasing convex
loss dominated by an increasing envelope has the same Lipschitz bound.
The proof uses finite secants and needs no one-sided derivative. -/
theorem cutAbs_loss_sub_le_of_convex_domination {φ ψ : CutReal → CutReal}
    (hφ : HasNonnegativeCutChordConvexity φ)
    (hnonneg : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hmono : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    (hψ : ∀ s t, 0 ≤ s → s ≤ t → ψ s ≤ ψ t)
    (hdom : ∀ t, 0 ≤ t → φ t ≤ ψ t)
    {a s t : CutReal} (hs : 0 ≤ s) (ht : 0 ≤ t) (hsa : s ≤ a) (hta : t ≤ a) :
    cutAbs (φ t - φ s) ≤ ψ (a + 1) * cutAbs (t - s) := by
  have hone : HasPositiveLowerBound (1 : CutReal) :=
    ofBase_hasPositiveLowerBound (by decide : (0 : ConstructiveRational) < 1)
  have ha : 0 ≤ a + 1 :=
    (hs.trans hsa).trans (le_add_of_nonneg_right hone.nonneg)
  have hM : 0 ≤ ψ (a + 1) := (hnonneg _ ha).trans (hdom _ ha)
  have hnonnegative (d : CutReal) : 0 ≤ ψ (a + 1) * cutAbs d := by
    rw [signedMul_eq_mulNonneg hM (cutAbs_nonneg _)]
    exact mulNonneg_nonneg _ _ _ _
  have direct (x y : CutReal) (hx : 0 ≤ x) (hy : 0 ≤ y) (hya : y ≤ a) :
      φ y - φ x ≤ ψ (a + 1) * cutAbs (y - x) := by
    apply BracketedReal.le_of_not_not_le
    intro hbad
    have hdiff : ¬ HasPositiveLowerBound (y - x) := by
      intro hpos
      have hxy : x ≤ y := sub_nonneg.mp hpos.nonneg
      have hy1 : y ≤ y + 1 := le_add_of_nonneg_right hone.nonneg
      have hwide : HasPositiveLowerBound (y + 1 - x) := by
        rw [show y + 1 - x = (y - x) + 1 by abel]
        exact hpos.mono (le_add_of_nonneg_right hone.nonneg)
      have hstep : HasPositiveLowerBound (y + 1 - y) := by
        rwa [add_sub_cancel_left]
      have hsec : cutSecantSlope φ x y hpos ≤ cutSecantSlope φ y (y + 1) hstep :=
        (hφ.hasMonotoneCutSecants.right _ _ _ hx hy1 hpos hwide).trans
          (hφ.hasMonotoneCutSecants.left _ _ _ hx hxy hwide hstep)
      have hend := cutSecantSlope_mul φ hstep
      rw [add_sub_cancel_left, mul_one] at hend
      have hbound : cutSecantSlope φ x y hpos ≤ ψ (a + 1) := calc
        _ ≤ _ := hsec
        _ = φ (y + 1) - φ y := hend
        _ ≤ φ (y + 1) := sub_le_self _ (hnonneg _ hy)
        _ ≤ ψ (y + 1) := hdom _ (hy.trans hy1)
        _ ≤ ψ (a + 1) := hψ _ _ (hy.trans hy1)
          (BracketedReal.add_le_add hya (BracketedReal.le_refl _))
      apply hbad
      calc
        φ y - φ x = cutSecantSlope φ x y hpos * (y - x) := (cutSecantSlope_mul φ hpos).symm
        _ ≤ ψ (a + 1) * (y - x) := cut_mul_le_mul_right hbound hpos.nonneg
        _ ≤ _ := cut_mul_le_mul_left (le_cutAbs _) hM
    have hyx : y ≤ x := sub_nonpos.mp (cut_le_zero_of_not_hasPositiveLowerBound hdiff)
    exact hbad ((sub_nonpos.mpr (hmono y x hy hyx)).trans (hnonnegative _))
  apply (cutAbs_le_iff (hnonnegative _)).mpr
  refine ⟨direct s t hs ht hta, ?_⟩
  rw [neg_sub]
  have h := direct t s ht hs hsa
  rwa [← neg_sub t s, cutAbs_neg] at h

end PhiMeans.ChoiceFree
