module

public import PHI1Paper.LossElementary
public import PHI1ACFree.Native.ChoiceFreeUniformIntegral

@[expose] public section

namespace PhiMeans.ChoiceFree

open BracketedReal

set_option autoImplicit false

local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)

private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have h' := IsOrderedAddMonoid.add_le_add_right _ _ h (-a)
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using h'
private local instance (priority := 2000) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have h' := IsOrderedAddMonoid.add_le_add_left _ _ h (-a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using h'

private theorem lossGrowth_one_pos : HasPositiveLowerBound (1 : C) :=
  ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one

private theorem lossGrowth_nat_nonneg (n : ℕ) : (0 : C) ≤ q (n : Q) := by
  apply ofBase_le_iff.mpr
  induction n with
  | zero => rw [Nat.cast_zero]
  | succ n ih =>
      rw [Nat.cast_succ]
      exact add_nonneg ih (by decide : (0 : Q) ≤ 1)

private theorem lossGrowth_exists_nat_upper (x : C) : ∃ n : ℕ, x ≤ q (n : Q) := by
  obtain ⟨r, _, hxr⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge x
  obtain ⟨n, hn⟩ := Archimedean.arch r (by decide : (0 : Q) < 1)
  exact ⟨n, hxr.trans (ofBase_le_iff.mpr (by simpa only [nsmul_one] using hn))⟩

/-- PHI1, Lemma `lemDifferences` (i), allowing the endpoint `h = 0`.
The coefficient may be any finite unit-growth upper bound. -/
theorem cutLoss_increment_le_of_unitGrowth {φ : C → C}
    (hConvex : HasNonnegativeCutChordConvexity φ) {γ x h : C}
    (hGrowth : ∀ t, 0 ≤ t → φ (t + 1) ≤ γ * (φ t + φ 1))
    (hx : 0 ≤ x) (hh : 0 ≤ h) (hhOne : h ≤ 1) :
    φ (x + h) - φ x ≤ h * (γ * φ 1 + (γ - 1) * φ x) := by
  have hChord := hConvex x (x + 1) h hx
    (BracketedReal.add_nonneg hx lossGrowth_one_pos.nonneg) hh hhOne
  have hArg : (1 - h) * x + h * (x + 1) = x + h := by ring
  rw [hArg] at hChord
  have hStep : φ (x + 1) - φ x ≤ γ * φ 1 + (γ - 1) * φ x := by
    exact (sub_le_sub_right (hGrowth x hx) (φ x)).trans_eq (by ring)
  calc
    _ ≤ ((1 - h) * φ x + h * φ (x + 1)) - φ x := sub_le_sub_right hChord _
    _ = h * (φ (x + 1) - φ x) := by ring
    _ ≤ _ := cut_mul_le_mul_left hStep hh

/-- The midpoint estimate from convexity, without cases on the order
of the two arguments. -/
theorem cutLoss_twice_midpoint_le {φ : C → C}
    (hConvex : HasNonnegativeCutChordConvexity φ) {b c : C}
    (hb : 0 ≤ b) (hc : 0 ≤ c) :
    φ (cutHalf * (b + c)) + φ (cutHalf * (b + c)) ≤ φ b + φ c := by
  have hComplement : (1 : C) - cutHalf = cutHalf :=
    sub_eq_of_eq_add cutHalf_add_self.symm
  have hHalfOne : cutHalf ≤ (1 : C) :=
    sub_nonneg.mp (hComplement.symm ▸ cutHalf_nonnegative)
  have h := hConvex b c cutHalf hb hc cutHalf_nonnegative hHalfOne
  rw [hComplement, ← mul_add] at h
  have hTwice := BracketedReal.add_le_add h h
  calc
    _ ≤ (cutHalf * φ b + cutHalf * φ c) +
        (cutHalf * φ b + cutHalf * φ c) := hTwice
    _ = (cutHalf * φ b + cutHalf * φ b) +
        (cutHalf * φ c + cutHalf * φ c) := by ring
    _ = _ := by rw [cutHalf_mul_add_self, cutHalf_mul_add_self]

/-- PHI1, Lemma `lemDifferences` (ii). The argument uses the single
midpoint of `b,c`; it does not select between order cases. -/
theorem cutLoss_midpoint_le_of_triangle {φ : C → C}
    (hConvex : HasNonnegativeCutChordConvexity φ)
    (hMon : ∀ u v, 0 ≤ u → u ≤ v → φ u ≤ φ v)
    {a b c : C} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hTriangle : a ≤ b + c) :
    φ (cutHalf * a) + φ (cutHalf * a) ≤ φ b + φ c := by
  have hHalf := hMon _ _ (mul_nonneg cutHalf_nonnegative ha)
    (cut_mul_le_mul_left hTriangle cutHalf_nonnegative)
  exact (BracketedReal.add_le_add hHalf hHalf).trans
    (cutLoss_twice_midpoint_le hConvex hb hc)

private theorem lossGrowth_nat_linear_upper {φ : C → C} (hZero : φ 0 = 0)
    (hGrowth : ∀ x, 0 ≤ x → φ (x + 1) ≤ φ x + φ 1) (n : ℕ) :
    φ (q (n : Q)) ≤ q (n : Q) * φ 1 := by
  induction n with
  | zero =>
      change φ 0 ≤ 0 * φ 1
      rw [hZero, zero_mul]
  | succ n ih =>
      have hCast : q (n.succ : Q) = q (n : Q) + 1 := by
        rw [Nat.cast_succ, ofBase_add]
        rfl
      rw [hCast, add_mul, one_mul]
      exact (hGrowth _ (lossGrowth_nat_nonneg n)).trans
        (BracketedReal.add_le_add ih le_rfl)

/-- PHI1, Lemma `dominion`, the growth-one branch.

An upper chord from zero to one sufficiently large integer gives the
upper linear bound. The lower bound is the usual convex lower bound at
`x+1`, followed by the assumed unit increment bound. -/
theorem cutLoss_linear_of_unitShiftOne {φ : C → C}
    (hConvex : HasNonnegativeCutChordConvexity φ) (hZero : φ 0 = 0)
    (hGrowth : ∀ x, 0 ≤ x → φ (x + 1) ≤ φ x + φ 1) :
    ∀ x, 0 ≤ x → φ x = x * φ 1 := by
  intro x hx
  apply BracketedReal.le_antisymm
  · obtain ⟨n, hn⟩ := lossGrowth_exists_nat_upper (x + 1)
    have hN : HasPositiveLowerBound (q (n : Q)) :=
      lossGrowth_one_pos.mono ((le_add_of_nonneg_left hx).trans hn)
    let t := cutRatio x (q (n : Q)) hN
    have hMul : t * q (n : Q) = x := cutRatio_mul_cancel _ _ hN
    have ht : 0 ≤ t := by
      apply le_of_cut_mul_le_mul_right hN
      rwa [zero_mul, hMul]
    have htOne : t ≤ 1 := by
      apply le_of_cut_mul_le_mul_right hN
      rw [hMul, one_mul]
      exact (le_add_of_nonneg_right lossGrowth_one_pos.nonneg).trans hn
    have h := hConvex 0 (q (n : Q)) t le_rfl hN.nonneg ht htOne
    rw [mul_zero, BracketedReal.zero_add, hMul, hZero, mul_zero,
      BracketedReal.zero_add] at h
    calc
      _ ≤ t * φ (q (n : Q)) := h
      _ ≤ t * (q (n : Q) * φ 1) :=
        cut_mul_le_mul_left (lossGrowth_nat_linear_upper hZero hGrowth n) ht
      _ = _ := by rw [← mul_assoc, hMul]
  · have hLower := cutLoss_linear_lower hConvex hZero (le_add_of_nonneg_left hx)
    have h := hLower.trans (hGrowth x hx)
    have h' := sub_le_sub_right h (φ 1)
    exact (show x * φ 1 = (x + 1) * φ 1 - φ 1 by ring).trans_le
      (h'.trans_eq (by ring))

/-- Unit growth at most one is equivalent to linearity, as asserted in
the definition of the growth characteristic in Appendix A. -/
theorem cutLoss_unitShiftOne_iff_linear {φ : C → C}
    (hConvex : HasNonnegativeCutChordConvexity φ) (hZero : φ 0 = 0) :
    (∀ x, 0 ≤ x → φ (x + 1) ≤ φ x + φ 1) ↔
      (∀ x, 0 ≤ x → φ x = x * φ 1) := by
  constructor
  · exact cutLoss_linear_of_unitShiftOne hConvex hZero
  · intro h x hx
    rw [h (x + 1) (BracketedReal.add_nonneg hx lossGrowth_one_pos.nonneg), h x hx]
    exact le_of_eq (by ring)

/-- Finite growth at a prescribed step, expressed directly by a real
upper bound. This avoids selecting a supremum of all the ratios. -/
def HasFiniteCutStepGrowth (φ : C → C) (s : C) : Prop :=
  ∃ G : C, 1 ≤ G ∧ ∀ x, 0 ≤ x → φ (x + s) ≤ G * (φ x + φ s)

private theorem lossGrowth_pow_ge_one {G : C} (hG : 1 ≤ G) (n : ℕ) : 1 ≤ G ^ n := by
  induction n with
  | zero => rw [pow_zero]
  | succ n ih =>
      rw [pow_succ]
      exact ih.trans (le_mul_of_one_le_right (lossGrowth_one_pos.nonneg.trans ih) hG)

/-- Iterating a finite-step upper bound only uses finite induction.
The coefficients remain actual cuts, not an externally supplied numerical
evaluation of the loss. -/
theorem cutLoss_natStepGrowth {φ : C → C} {s G : C}
    (hs : 0 ≤ s) (hG : 1 ≤ G) (hLossStep : 0 ≤ φ s)
    (hGrowth : ∀ x, 0 ≤ x → φ (x + s) ≤ G * (φ x + φ s))
    {x : C} (hx : 0 ≤ x) (n : ℕ) :
    φ (x + q (n : Q) * s) ≤ G ^ n * (φ x + q (n : Q) * φ s) := by
  have hGZero : 0 ≤ G := lossGrowth_one_pos.nonneg.trans hG
  induction n with
  | zero =>
      change φ (x + 0 * s) ≤ G ^ 0 * (φ x + 0 * φ s)
      rw [zero_mul, _root_.add_zero, zero_mul, _root_.add_zero, pow_zero, one_mul]
  | succ n ih =>
      have hCast : q (n.succ : Q) = q (n : Q) + 1 := by
        rw [Nat.cast_succ, ofBase_add]
        rfl
      have hPoint : 0 ≤ x + q (n : Q) * s :=
        BracketedReal.add_nonneg hx (mul_nonneg (lossGrowth_nat_nonneg n) hs)
      have hB : φ s ≤ G ^ n * φ s :=
        (one_mul (φ s)).symm.trans_le
          (cut_mul_le_mul_right (lossGrowth_pow_ge_one hG n) hLossStep)
      calc
        _ = φ ((x + q (n : Q) * s) + s) := by rw [hCast]; congr 1; ring
        _ ≤ G * (φ (x + q (n : Q) * s) + φ s) := hGrowth _ hPoint
        _ ≤ G * (G ^ n * (φ x + q (n : Q) * φ s) + G ^ n * φ s) :=
          cut_mul_le_mul_left (BracketedReal.add_le_add ih hB) hGZero
        _ = _ := by rw [hCast, pow_succ]; ring

/-- Positive-step invariance of finite growth: the first equality of
PHI1's Lemma `powergamma`, at the pointwise bounded-ratio interface.
All witnesses are existential within a proposition. -/
theorem HasFiniteCutStepGrowth.changeStep {φ : C → C}
    (hNonnegative : ∀ x, 0 ≤ x → 0 ≤ φ x)
    (hMon : ∀ x y, 0 ≤ x → x ≤ y → φ x ≤ φ y)
    {s t : C} (hs : HasPositiveLowerBound s) (ht : 0 ≤ t)
    (hLossT : HasPositiveLowerBound (φ t))
    (hGrowth : HasFiniteCutStepGrowth φ s) : HasFiniteCutStepGrowth φ t := by
  obtain ⟨G, hG, hStep⟩ := hGrowth
  obtain ⟨n, hn⟩ := lossGrowth_exists_nat_upper (cutRatio t s hs)
  have hBound : t ≤ q (n : Q) * s := by
    have h := cut_mul_le_mul_right hn hs.nonneg
    rwa [cutRatio_mul_cancel] at h
  let A := G ^ n
  let B := A * q (n : Q) * φ s
  let b := cutRatio B (φ t) hLossT
  have hAOne : 1 ≤ A := lossGrowth_pow_ge_one hG n
  have hA : 0 ≤ A := lossGrowth_one_pos.nonneg.trans hAOne
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hA (lossGrowth_nat_nonneg n))
    (hNonnegative s hs.nonneg)
  have hb : 0 ≤ b := by
    apply le_of_cut_mul_le_mul_right hLossT
    rw [zero_mul]
    exact (show 0 ≤ B from hB).trans_eq (cutRatio_mul_cancel _ _ hLossT).symm
  have hbMul : b * φ t = B := cutRatio_mul_cancel _ _ hLossT
  refine ⟨A + b, hAOne.trans (le_add_of_nonneg_right hb), fun x hx => ?_⟩
  have hAffine : φ (x + t) ≤ A * φ x + B := by
    calc
      _ ≤ φ (x + q (n : Q) * s) :=
        hMon _ _ (BracketedReal.add_nonneg hx ht) (BracketedReal.add_le_add le_rfl hBound)
      _ ≤ G ^ n * (φ x + q (n : Q) * φ s) :=
        cutLoss_natStepGrowth hs.nonneg hG (hNonnegative s hs.nonneg) hStep hx n
      _ = _ := by dsimp [A, B]; ring
  have hCross : 0 ≤ A * φ t + b * φ x :=
    BracketedReal.add_nonneg (mul_nonneg hA hLossT.nonneg) (mul_nonneg hb (hNonnegative x hx))
  calc
    _ ≤ A * φ x + B := hAffine
    _ ≤ (A * φ x + B) + (A * φ t + b * φ x) := le_add_of_nonneg_right hCross
    _ = (A + b) * (φ x + φ t) := by rw [← hbMul]; ring

/-- The choice of any strictly positive step has no effect on finite
growth, provided the loss is positive at the two steps. -/
theorem hasFiniteCutStepGrowth_iff {φ : C → C}
    (hNonnegative : ∀ x, 0 ≤ x → 0 ≤ φ x)
    (hMon : ∀ x y, 0 ≤ x → x ≤ y → φ x ≤ φ y)
    {s t : C} (hs : HasPositiveLowerBound s) (ht : HasPositiveLowerBound t)
    (hLossS : HasPositiveLowerBound (φ s)) (hLossT : HasPositiveLowerBound (φ t)) :
    HasFiniteCutStepGrowth φ s ↔ HasFiniteCutStepGrowth φ t :=
  ⟨HasFiniteCutStepGrowth.changeStep hNonnegative hMon hs ht.nonneg hLossT,
    HasFiniteCutStepGrowth.changeStep hNonnegative hMon ht hs.nonneg hLossS⟩

/-- Finite eventual growth of the ratio `φ(x+s)/φ(x)`, stated without
forming an extended limsup or dividing by a possibly zero initial value. -/
def HasEventuallyBoundedCutStepRatio (φ : C → C) (s : C) : Prop :=
  ∃ R B : C, 0 ≤ R ∧ 0 ≤ B ∧ ∀ x, R ≤ x → φ (x + s) ≤ B * φ x

/-- A finite global step characteristic supplies the eventual ratio
bound `2G` as soon as the argument exceeds the step. -/
theorem HasFiniteCutStepGrowth.eventuallyBoundedRatio {φ : C → C}
    (hMon : ∀ x y, 0 ≤ x → x ≤ y → φ x ≤ φ y)
    {s : C} (hs : 0 ≤ s) (h : HasFiniteCutStepGrowth φ s) :
    HasEventuallyBoundedCutStepRatio φ s := by
  obtain ⟨G, hG, hStep⟩ := h
  have hGZero := lossGrowth_one_pos.nonneg.trans hG
  refine ⟨s, G + G, hs, BracketedReal.add_nonneg hGZero hGZero, fun x hx => ?_⟩
  calc
    _ ≤ G * (φ x + φ s) := hStep x (hs.trans hx)
    _ ≤ G * (φ x + φ x) := cut_mul_le_mul_left
      (BracketedReal.add_le_add le_rfl (hMon s x hs hx)) hGZero
    _ = _ := by ring

/-- On the nonnegative ray, an eventual ratio bound extends over the
initial compact interval by monotonicity and positivity at the step.
Only this dichotomy uses explicit propositional excluded middle. -/
theorem HasEventuallyBoundedCutStepRatio.finiteGrowth_of_em {φ : C → C}
    (em : ∀ P : Prop, P ∨ ¬ P)
    (hNonnegative : ∀ x, 0 ≤ x → 0 ≤ φ x)
    (hMon : ∀ x y, 0 ≤ x → x ≤ y → φ x ≤ φ y)
    {s : C} (hs : 0 ≤ s) (hLossS : HasPositiveLowerBound (φ s))
    (h : HasEventuallyBoundedCutStepRatio φ s) : HasFiniteCutStepGrowth φ s := by
  obtain ⟨R, B, hR, hB, hTail⟩ := h
  let b := cutRatio (φ (R + s)) (φ s) hLossS
  have hbMul : b * φ s = φ (R + s) := cutRatio_mul_cancel _ _ hLossS
  have hb : 0 ≤ b := by
    apply le_of_cut_mul_le_mul_right hLossS
    rw [zero_mul, hbMul]
    exact hNonnegative _ (BracketedReal.add_nonneg hR hs)
  let G := 1 + B + b
  have hGOne : 1 ≤ G :=
    (le_add_of_nonneg_right hB).trans (le_add_of_nonneg_right hb)
  have hGB : B ≤ G :=
    (le_add_of_nonneg_left lossGrowth_one_pos.nonneg).trans (le_add_of_nonneg_right hb)
  have hGb : b ≤ G := le_add_of_nonneg_left (BracketedReal.add_nonneg lossGrowth_one_pos.nonneg hB)
  have hGZero : 0 ≤ G := lossGrowth_one_pos.nonneg.trans hGOne
  refine ⟨G, hGOne, fun x hx => ?_⟩
  rcases em (HasPositiveLowerBound (x - R)) with hFar | hNear
  · have hRx : R ≤ x := sub_nonneg.mp hFar.nonneg
    calc
      _ ≤ B * φ x := hTail x hRx
      _ ≤ G * φ x := cut_mul_le_mul_right hGB (hNonnegative x hx)
      _ ≤ G * (φ x + φ s) := cut_mul_le_mul_left
        (le_add_of_nonneg_right hLossS.nonneg) hGZero
  · have hxR : x ≤ R := sub_nonpos.mp (cut_le_zero_of_not_hasPositiveLowerBound hNear)
    calc
      _ ≤ φ (R + s) := hMon _ _ (BracketedReal.add_nonneg hx hs)
        (BracketedReal.add_le_add hxR le_rfl)
      _ = b * φ s := hbMul.symm
      _ ≤ G * φ s := cut_mul_le_mul_right hGb hLossS.nonneg
      _ ≤ G * (φ x + φ s) := cut_mul_le_mul_left
        (le_add_of_nonneg_left (hNonnegative x hx)) hGZero

/-- The bounded-characteristic and eventual-ratio formulations of
growth agree, without constructing a supremum or selecting tail witnesses. -/
theorem hasFiniteCutStepGrowth_iff_eventuallyBoundedRatio_of_em {φ : C → C}
    (em : ∀ P : Prop, P ∨ ¬ P)
    (hNonnegative : ∀ x, 0 ≤ x → 0 ≤ φ x)
    (hMon : ∀ x y, 0 ≤ x → x ≤ y → φ x ≤ φ y)
    {s : C} (hs : 0 ≤ s) (hLossS : HasPositiveLowerBound (φ s)) :
    HasFiniteCutStepGrowth φ s ↔ HasEventuallyBoundedCutStepRatio φ s :=
  ⟨HasFiniteCutStepGrowth.eventuallyBoundedRatio hMon hs,
    HasEventuallyBoundedCutStepRatio.finiteGrowth_of_em em hNonnegative hMon hs hLossS⟩

/-- Nonnegative scaling preserves the actual step bound. -/
theorem HasFiniteCutStepGrowth.smul {φ : C → C} {s c : C}
    (hc : 0 ≤ c) (h : HasFiniteCutStepGrowth φ s) :
    HasFiniteCutStepGrowth (fun x => c * φ x) s := by
  obtain ⟨G, hG, hStep⟩ := h
  refine ⟨G, hG, fun x hx => ?_⟩
  exact (cut_mul_le_mul_left (hStep x hx) hc).trans_eq (by ring)

/-- A positive scalar does not change whether a step characteristic is finite. -/
theorem hasFiniteCutStepGrowth_smul_iff {φ : C → C} {s c : C}
    (hc : HasPositiveLowerBound c) :
    HasFiniteCutStepGrowth (fun x => c * φ x) s ↔ HasFiniteCutStepGrowth φ s := by
  constructor
  · rintro ⟨G, hG, hStep⟩
    refine ⟨G, hG, fun x hx => ?_⟩
    apply le_of_cut_mul_le_mul_right hc
    exact (show φ (x + s) * c = c * φ (x + s) by ring).trans_le
      ((hStep x hx).trans_eq (by ring))
  · exact HasFiniteCutStepGrowth.smul hc.nonneg

/-- Sums preserve finite growth, with the lattice maximum of the two
upper constants. This is the upper-bound form of the sum characteristic
estimate in PHI1's Appendix A. -/
theorem HasFiniteCutStepGrowth.add {φ ψ : C → C} {s : C}
    (hs : 0 ≤ s) (hφ : ∀ x, 0 ≤ x → 0 ≤ φ x) (hψ : ∀ x, 0 ≤ x → 0 ≤ ψ x)
    (hφGrowth : HasFiniteCutStepGrowth φ s) (hψGrowth : HasFiniteCutStepGrowth ψ s) :
    HasFiniteCutStepGrowth (fun x => φ x + ψ x) s := by
  obtain ⟨G, hG, hφStep⟩ := hφGrowth
  obtain ⟨H, hH, hψStep⟩ := hψGrowth
  refine ⟨G ⊔ H, hG.trans le_sup_left, fun x hx => ?_⟩
  have h₁ := cut_mul_le_mul_right (show G ≤ G ⊔ H from le_sup_left)
    (BracketedReal.add_nonneg (hφ x hx) (hφ s hs))
  have h₂ := cut_mul_le_mul_right (show H ≤ G ⊔ H from le_sup_right)
    (BracketedReal.add_nonneg (hψ x hx) (hψ s hs))
  exact (BracketedReal.add_le_add (hφStep x hx) (hψStep x hx)).trans
    ((BracketedReal.add_le_add h₁ h₂).trans_eq (by ring))

private theorem lossGrowth_cross_le_diagonal {φ ψ : C → C}
    (em : ∀ P : Prop, P ∨ ¬ P)
    (hφMon : ∀ x y, 0 ≤ x → x ≤ y → φ x ≤ φ y)
    (hψMon : ∀ x y, 0 ≤ x → x ≤ y → ψ x ≤ ψ y)
    {x s : C} (hx : 0 ≤ x) (hs : 0 ≤ s) :
    φ x * ψ s + φ s * ψ x ≤ φ x * ψ x + φ s * ψ s := by
  apply sub_nonneg.mp
  rcases em (HasPositiveLowerBound (x - s)) with h | h
  · have hsx : s ≤ x := sub_nonneg.mp h.nonneg
    have hProduct := mul_nonneg (sub_nonneg.mpr (hφMon s x hs hsx))
      (sub_nonneg.mpr (hψMon s x hs hsx))
    exact hProduct.trans_eq (by ring)
  · have hxs : x ≤ s := sub_nonpos.mp (cut_le_zero_of_not_hasPositiveLowerBound h)
    have hProduct := mul_nonneg (sub_nonneg.mpr (hφMon x s hx hxs))
      (sub_nonneg.mpr (hψMon x s hx hxs))
    exact hProduct.trans_eq (by ring)

/-- Products preserve finite growth with the stated constant `2GH`.
The order split is propositional; no order-deciding function is constructed. -/
theorem HasFiniteCutStepGrowth.mul_of_em {φ ψ : C → C} {s : C}
    (em : ∀ P : Prop, P ∨ ¬ P) (hs : 0 ≤ s)
    (hφ : ∀ x, 0 ≤ x → 0 ≤ φ x) (hψ : ∀ x, 0 ≤ x → 0 ≤ ψ x)
    (hφMon : ∀ x y, 0 ≤ x → x ≤ y → φ x ≤ φ y)
    (hψMon : ∀ x y, 0 ≤ x → x ≤ y → ψ x ≤ ψ y)
    (hφGrowth : HasFiniteCutStepGrowth φ s) (hψGrowth : HasFiniteCutStepGrowth ψ s) :
    HasFiniteCutStepGrowth (fun x => φ x * ψ x) s := by
  obtain ⟨G, hG, hφStep⟩ := hφGrowth
  obtain ⟨H, hH, hψStep⟩ := hψGrowth
  have hGZero := lossGrowth_one_pos.nonneg.trans hG
  have hHZero := lossGrowth_one_pos.nonneg.trans hH
  have hGHZero := mul_nonneg hGZero hHZero
  have hGHOne : 1 ≤ G * H := hG.trans (le_mul_of_one_le_right hGZero hH)
  refine ⟨G * H + G * H, hGHOne.trans (le_add_of_nonneg_right hGHZero), fun x hx => ?_⟩
  have hxs := BracketedReal.add_nonneg hx hs
  have hProduct := mul_le_mul_of_nonnegative (hφ _ hxs) (hψ _ hxs)
    (hφStep x hx) (hψStep x hx)
  have hCross := lossGrowth_cross_le_diagonal em hφMon hψMon hx hs
  calc
    _ ≤ (G * (φ x + φ s)) * (H * (ψ x + ψ s)) := hProduct
    _ = (G * H) * ((φ x * ψ x + φ s * ψ s) + (φ x * ψ s + φ s * ψ x)) := by ring
    _ ≤ (G * H) * ((φ x * ψ x + φ s * ψ s) + (φ x * ψ x + φ s * ψ s)) :=
      cut_mul_le_mul_left (BracketedReal.add_le_add le_rfl hCross) hGHZero
    _ = _ := by ring

/-- Convexity is preserved by nonnegative scaling on the native ray. -/
theorem HasNonnegativeCutChordConvexity.smul {φ : C → C} {c : C}
    (h : HasNonnegativeCutChordConvexity φ) (hc : 0 ≤ c) :
    HasNonnegativeCutChordConvexity (fun x => c * φ x) := by
  intro a b t ha hb ht htOne
  exact (cut_mul_le_mul_left (h a b t ha hb ht htOne) hc).trans_eq (by ring)

/-- Convexity is preserved by addition on the native ray. -/
theorem HasNonnegativeCutChordConvexity.add {φ ψ : C → C}
    (hφ : HasNonnegativeCutChordConvexity φ) (hψ : HasNonnegativeCutChordConvexity ψ) :
    HasNonnegativeCutChordConvexity (fun x => φ x + ψ x) := by
  intro a b t ha hb ht htOne
  exact (BracketedReal.add_le_add (hφ a b t ha hb ht htOne)
    (hψ a b t ha hb ht htOne)).trans_eq (by ring)

/-- The product of nonnegative nondecreasing convex losses is convex.
The proof works at every chord weight directly; no midpoint-continuity
or derivative theorem is assumed. -/
theorem HasNonnegativeCutChordConvexity.mul_of_em {φ ψ : C → C}
    (em : ∀ P : Prop, P ∨ ¬ P)
    (hφConvex : HasNonnegativeCutChordConvexity φ)
    (hψConvex : HasNonnegativeCutChordConvexity ψ)
    (hφ : ∀ x, 0 ≤ x → 0 ≤ φ x) (hψ : ∀ x, 0 ≤ x → 0 ≤ ψ x)
    (hφMon : ∀ x y, 0 ≤ x → x ≤ y → φ x ≤ φ y)
    (hψMon : ∀ x y, 0 ≤ x → x ≤ y → ψ x ≤ ψ y) :
    HasNonnegativeCutChordConvexity (fun x => φ x * ψ x) := by
  intro a b t ha hb ht htOne
  have hComp : 0 ≤ 1 - t := sub_nonneg.mpr htOne
  have hArg : 0 ≤ (1 - t) * a + t * b :=
    BracketedReal.add_nonneg (mul_nonneg hComp ha) (mul_nonneg ht hb)
  have hProduct := mul_le_mul_of_nonnegative (hφ _ hArg) (hψ _ hArg)
    (hφConvex a b t ha hb ht htOne) (hψConvex a b t ha hb ht htOne)
  have hCross := lossGrowth_cross_le_diagonal em hφMon hψMon ha hb
  have hScale := cut_mul_le_mul_left hCross (mul_nonneg ht hComp)
  have hGap : ((1 - t) * φ a + t * φ b) * ((1 - t) * ψ a + t * ψ b) ≤
      (1 - t) * (φ a * ψ a) + t * (φ b * ψ b) := by
    have h := BracketedReal.add_le_add hScale
      (le_rfl : (1 - t) * (1 - t) * (φ a * ψ a) + t * t * (φ b * ψ b) ≤
        (1 - t) * (1 - t) * (φ a * ψ a) + t * t * (φ b * ψ b))
    convert h using 1 <;> ring
  exact hProduct.trans hGap


end PhiMeans.ChoiceFree
