module

public import PHI1Paper.PowerTangent
public import PHI1Paper.Native.ChoiceFreeCutTwoPointPower

@[expose] public section

/-! # Exact minimization for the two-point power mean -/

namespace PhiMeans.ChoiceFree

open BracketedReal

set_option autoImplicit false

local notation "C" => CutReal
local notation "Q" => ConstructiveRational

/-- For positively witnessed complementary weights and exponent greater
than one, the displayed power split is the unique minimizer on the entire
interval. The odds-ratio identity and exponent limits apply to this point. -/
theorem cutTwoPointPowerMinimizer_iff_explicit
    (L a : PositiveCut) (hb : HasPositiveLowerBound (1-a.1))
    (p : C) (hp : 1 ≤ p) (hExp : HasPositiveLowerBound (p-1)) (t : C) :
    IsCutTwoPointPowerMinimizer L.1 a.1 (1-a.1) p hp t ↔
      t = (cutTwoPointPowerPart L a ⟨1-a.1,hb⟩ ⟨p-1,hExp⟩).1 := by
  let b : PositiveCut := ⟨1-a.1,hb⟩
  let σ : PositiveCut := ⟨p-1,hExp⟩
  let x := cutTwoPointPowerPart L a b σ
  let y := cutTwoPointPowerPart L b a σ
  have hL : x.1+y.1 = L.1 := cutTwoPointPowerPart_add_swap L a b σ
  have hbal : a.1*(cutPower x (p-1)).1 = (1-a.1)*(cutPower y (p-1)).1 :=
    cutTwoPointPowerPart_satisfies_balance L a b σ
  have hxL : x.1 ≤ L.1 := (le_add_of_nonneg_right y.2.nonneg).trans_eq hL
  have hCompl : L.1-x.1 = y.1 := by rw [← hL,add_sub_cancel_left]
  constructor
  · rintro ⟨ht,htL,hMin⟩
    have H := hMin x.1 x.2.nonneg hxL
    rw [hCompl,← hL] at H
    exact eq_of_le_power_balance p hp hExp a.2 hb x y hbal ht (hL.symm ▸ htL) H
  · intro ht
    change t = x.1 at ht
    subst t
    refine ⟨x.2.nonneg,hxL,fun s hs hsL => ?_⟩
    rw [hCompl,← hL]
    exact isCutTwoPointLocation_of_power_balance p hp a.1 a.2.nonneg hb.nonneg x y hbal
      s hs (hL.symm ▸ hsL)

end PhiMeans.ChoiceFree
