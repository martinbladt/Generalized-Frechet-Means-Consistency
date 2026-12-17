module

public import PHI1ACFree.Native.ChoiceFreeCutPowerLoss
public import PHI1ACFree.Native.ChoiceFreeSimpleIntegralBounds
@[expose] public section

/-! # Real powers of nonnegative cut reals

For the exponents at least one, a cut with no positive lower witness can
still be raised to a power. Positive arguments below it determine the
lower cut of the result, with zero included. -/

namespace PhiMeans.ChoiceFree

open BracketedReal Set

local notation "C" => CutReal
local notation "Q" => ConstructiveRational

private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder

private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h

private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h

private theorem cutOne_nonnegative : (0 : C) ≤ 1 :=
  ofBase_le_iff.mpr (by decide : (0 : Q) ≤ 1)

theorem cutPower_monotone_base {x y : PositiveCut} {p : C} (hp : 0 ≤ p) (hxy : x.1 ≤ y.1) :
    (cutPower x p).1 ≤ (cutPower y p).1 :=
  cutExponentialTaylor.monotone_exp
    (mul_le_mul_of_nonneg_left (cutExponentialTaylor.monotone_log hxy) hp)

theorem cutPower_add_exponent (x : PositiveCut) (p q : C) :
    (cutPower x (p+q)).1 = (cutPower x p).1*(cutPower x q).1 := by
  unfold cutPower CutExponential.power
  rw [add_mul, cutExponentialTaylor.map_add]
  rfl

theorem cutPower_natCast_eq (x : PositiveCut) (n : ℕ) :
    (cutPower x n).1 = x.1^n :=
  cutExponentialTaylor.power_natCast x n

private theorem cutPower_le_self_of_le_one {x : PositiveCut} {p : C} (hx : x.1 ≤ 1)
    (hp : 1 ≤ p) : (cutPower x p).1 ≤ x.1 := by
  let e := cutExponentialTaylor
  have he : x.1 ≤ (e.equiv 0).1 := (e.exp_zero).symm ▸ hx
  have hl : e.equiv.symm x ≤ 0 := (e.monotone_log he).trans_eq (e.equiv.symm_apply_apply 0)
  have h : p * e.equiv.symm x ≤ 1 * e.equiv.symm x := by
    have H := mul_le_mul_of_nonneg_right hp (neg_nonneg.mpr hl)
    have h₁ : (1 : C) * (-e.equiv.symm x) = -(1 * e.equiv.symm x) := by ring
    have hp' : p * (-e.equiv.symm x) = -(p * e.equiv.symm x) := by ring
    rw [h₁,hp'] at H
    exact neg_le_neg_iff.mp H
  change (e.equiv (p * e.equiv.symm x)).1 ≤ x.1
  exact (e.monotone_exp (h.trans_eq (one_mul _))).trans_eq
    (congrArg Subtype.val (e.equiv.apply_symm_apply x))

private def powerCandidates (p x : C) (y : C) : Prop :=
  y = 0 ∨ ∃ a : PositiveCut, a.1 ≤ x ∧ y = (cutPower a p).1

theorem nonnegativePowerCandidatesBrackets {p : C} (hp : 1 ≤ p) (x : C) (ε : Q) (hε : 0 < ε) :
    ∃ (l u : Q) (y : C), powerCandidates p x y ∧ y.lower l ∧
      (∀ z, powerCandidates p x z → ¬ z.lower u) ∧ u-l < ε := by
  obtain ⟨η,hη,hηε⟩ := exists_between hε
  obtain ⟨l,hl,hl'⟩ := exists_between (neg_lt_zero.mpr (sub_pos.mpr hηε))
  let u := min 1 η
  have hu : 0 < u := lt_min (by decide : (0 : Q) < 1) hη
  obtain ⟨t,ht,htu⟩ := exists_between hu
  rcases x.located htu with hx | hx
  · let a : PositiveCut := ⟨x,⟨t,ht,hx⟩⟩
    obtain ⟨l,u,hl,hu2,hwidth⟩ := (cutPower a p).1.bracket hε
    refine ⟨l,u,(cutPower a p).1,Or.inr ⟨a,BracketedReal.le_refl _,rfl⟩,hl,?_,hwidth⟩
    rintro z (rfl | ⟨b,hb,rfl⟩)
    · exact fun hz => hu2 ((cutPower a p).2.nonneg u hz)
    · exact fun hz => hu2 (cutPower_monotone_base (cutOne_nonnegative.trans hp) hb u hz)
  · have hxU : x ≤ ofBase u := le_ofBase_of_not_lower hx
    refine ⟨l,u,0,Or.inl rfl, (show l < 0 from hl'),?_,?_⟩
    · have h0 : ¬ (0 : C).lower u := not_lt_of_ge hu.le
      rintro z (rfl | ⟨b,hb,rfl⟩)
      · exact h0
      · have hb₁ : b.1 ≤ 1 := (hb.trans hxU).trans (ofBase_le_iff.mpr (min_le_left _ _))
        have hPow := (cutPower_le_self_of_le_one hb₁ hp).trans (hb.trans hxU)
        exact fun hz => (lt_irrefl u) (hPow u hz)
    · apply (sub_lt_iff_lt_add).mpr
      exact (min_le_right (1 : Q) η).trans_lt
        ((lt_add_of_pos_right _ (sub_pos.mpr hl)).trans_eq (by ring))

/-- Real exponentiation for exponents at least one, defined on all cut
bases. On the nonpositive half-line the result is zero. -/
def cutNonnegativePower (p : C) (hp : 1 ≤ p) (x : C) : C :=
  supOfBrackets (powerCandidates p x) (nonnegativePowerCandidatesBrackets hp x)

private theorem cutNonnegativePower_isLUB (p : C) (hp : 1 ≤ p) (x : C) :
    IsLUB {y | powerCandidates p x y} (cutNonnegativePower p hp x) :=
  supOfBrackets_isLeastUpperBound (nonnegativePowerCandidatesBrackets hp x)

theorem cutNonnegativePower_nonneg (p : C) (hp : 1 ≤ p) (x : C) : 0 ≤ cutNonnegativePower p hp x :=
  (cutNonnegativePower_isLUB p hp x).1 (Or.inl rfl)

theorem cutNonnegativePower_monotone (p : C) (hp : 1 ≤ p) : Monotone (cutNonnegativePower p hp) := by
  intro x y hxy
  apply (cutNonnegativePower_isLUB p hp x).2
  rintro _ (rfl | ⟨a,ha,rfl⟩)
  · exact cutNonnegativePower_nonneg p hp y
  · exact (cutNonnegativePower_isLUB p hp y).1 (Or.inr ⟨a,ha.trans hxy,rfl⟩)

theorem cutNonnegativePower_eq_of_positive (p : C) (hp : 1 ≤ p) (x : PositiveCut) :
    cutNonnegativePower p hp x.1 = (cutPower x p).1 := by
  apply BracketedReal.le_antisymm
  · apply (cutNonnegativePower_isLUB p hp x.1).2
    rintro _ (rfl | ⟨a,ha,rfl⟩)
    · exact (cutPower x p).2.nonneg
    · exact cutPower_monotone_base (cutOne_nonnegative.trans hp) ha
  · exact (cutNonnegativePower_isLUB p hp x.1).1 (Or.inr ⟨x,BracketedReal.le_refl _,rfl⟩)

theorem cutNonnegativePower_eq_zero {p x : C} (hp : 1 ≤ p) (hx : x ≤ 0) :
    cutNonnegativePower p hp x = 0 := by
  apply BracketedReal.le_antisymm _ (cutNonnegativePower_nonneg p hp x)
  apply (cutNonnegativePower_isLUB p hp x).2
  rintro _ (rfl | ⟨a,ha,rfl⟩)
  · exact BracketedReal.le_refl _
  · obtain ⟨q,hq,hqa⟩ := a.2
    exact (not_lt_of_ge hq.le ((ha.trans hx) q hqa)).elim

end PhiMeans.ChoiceFree
