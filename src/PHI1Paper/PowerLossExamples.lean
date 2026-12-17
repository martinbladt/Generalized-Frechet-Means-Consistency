module

public import PHI1Paper.IncrementMoments

@[expose] public section

/-! # Admissible real powers and their exact growth characteristic -/
namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral PHI1ACFree.CompactAnalysis
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

theorem cutPower_one_base (p : C) :
    (cutPower ⟨1,momentPower_one_positive⟩ p).1 = 1 := by
  let e := cutExponentialTaylor
  have he : e.equiv 0 = (⟨1,momentPower_one_positive⟩ : PositiveCut) := Subtype.ext e.exp_zero
  change (e.equiv (p*e.equiv.symm ⟨1,momentPower_one_positive⟩)).1 = 1
  rw [← he,e.equiv.symm_apply_apply,mul_zero]
  exact e.exp_zero

theorem cutNonnegativePower_one (p : C) (hp : 1 ≤ p) :
    cutNonnegativePower p hp 1 = 1 := by
  rw [cutNonnegativePower_eq_of_positive p hp ⟨1,momentPower_one_positive⟩,cutPower_one_base]

/-- Every real power p≥1 is an actual admissible loss on the nonnegative ray. -/
theorem cutNonnegativePower_admissible (em : ∀ P : Prop, P ∨ ¬ P)
    (p : C) (hp : 1 ≤ p) : AdmissibleLoss (cutNonnegativePower p hp) where
  convex := by
    intro a b t ha hb ht ht1
    let m := (1-t)*a+t*b
    have hm : 0 ≤ m := _root_.add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) ha) (mul_nonneg ht hb)
    rcases em (HasPositiveLowerBound m) with hmPos | hmPos
    · let c : PositiveCut := ⟨m,hmPos⟩
      have hA := mul_le_mul_of_nonneg_left (cutNonnegativePower_tangent_le p hp c ha) (sub_nonneg.mpr ht1)
      have hB := mul_le_mul_of_nonneg_left (cutNonnegativePower_tangent_le p hp c hb) ht
      rw [← cutNonnegativePower_eq_of_positive p hp c] at hA hB
      exact (show cutNonnegativePower p hp m =
        (1-t)*(cutNonnegativePower p hp c.1+p*(cutPower c (p-1)).1*(a-c.1))+
        t*(cutNonnegativePower p hp c.1+p*(cutPower c (p-1)).1*(b-c.1)) by dsimp [c,m]; ring).trans_le
        (BracketedReal.add_le_add hA hB)
    · have hZero : m = 0 := BracketedReal.le_antisymm (cut_le_zero_of_not_hasPositiveLowerBound hmPos) hm
      change cutNonnegativePower p hp m ≤ _
      rw [hZero,cutNonnegativePower_eq_zero hp le_rfl]
      exact _root_.add_nonneg
        (mul_nonneg (sub_nonneg.mpr ht1) (cutNonnegativePower_nonneg p hp a))
        (mul_nonneg ht (cutNonnegativePower_nonneg p hp b))
  zero := cutNonnegativePower_eq_zero hp le_rfl
  nonnegative := fun t _ => cutNonnegativePower_nonneg p hp t
  strictlyIncreasing := by
    intro a b ha hab
    have hb : HasPositiveLowerBound b := hab.mono (sub_le_self b ha)
    rcases em (HasPositiveLowerBound a) with haPos | haPos
    · let c : PositiveCut := ⟨a,haPos⟩
      have H := cutNonnegativePower_tangent_le p hp c hb.nonneg
      rw [← cutNonnegativePower_eq_of_positive p hp c] at H
      have hSlope : HasPositiveLowerBound (p*(cutPower c (p-1)).1*(b-a)) :=
        hasPositiveLowerBound_mul
          (hasPositiveLowerBound_mul (momentPower_one_positive.mono hp) (cutPower c (p-1)).2) hab
      apply hSlope.mono
      have H' := BracketedReal.add_le_add H
        (le_rfl : -cutNonnegativePower p hp a ≤ -cutNonnegativePower p hp a)
      exact (show p*(cutPower c (p-1)).1*(b-a) =
        (cutNonnegativePower p hp c.1+p*(cutPower c (p-1)).1*(b-c.1))+
          (-cutNonnegativePower p hp a) by dsimp [c]; ring).trans_le (H'.trans_eq (by ring))
    · have hZero : a = 0 := BracketedReal.le_antisymm (cut_le_zero_of_not_hasPositiveLowerBound haPos) ha
      rw [hZero,cutNonnegativePower_eq_zero hp le_rfl,sub_zero,
        cutNonnegativePower_eq_of_positive p hp ⟨b,hb⟩]
      exact (cutPower ⟨b,hb⟩ p).2

theorem cutNonnegativePower_positive_scale (em : ∀ P : Prop, P ∨ ¬ P)
    (p : C) (hp : 1 ≤ p) (a : PositiveCut) {t : C} (ht : 0 ≤ t) :
    cutNonnegativePower p hp (a.1*t) = (cutPower a p).1*cutNonnegativePower p hp t := by
  rcases em (HasPositiveLowerBound t) with htPos | htPos
  · let b : PositiveCut := ⟨t,htPos⟩
    change cutNonnegativePower p hp (positiveCutMul a b).1 =
      (cutPower a p).1*cutNonnegativePower p hp b.1
    rw [cutNonnegativePower_eq_of_positive p hp (positiveCutMul a b),
      cutNonnegativePower_eq_of_positive p hp b]
    exact congrArg Subtype.val (cutExponentialTaylor.power_mul_base a b p)
  · have hZero : t = 0 := BracketedReal.le_antisymm (cut_le_zero_of_not_hasPositiveLowerBound htPos) ht
    rw [hZero,mul_zero,cutNonnegativePower_eq_zero hp le_rfl,mul_zero]

theorem power_two_exponent_split (p : C) :
    (cutPower ⟨1+1,momentPower_two_positive⟩ p).1 =
      (cutPower ⟨1+1,momentPower_two_positive⟩ (p-1)).1*(1+1) := by
  have H := cutPower_add_exponent (⟨1+1,momentPower_two_positive⟩ : PositiveCut) (p-1) 1
  rw [sub_add_cancel,show cutPower (⟨1+1,momentPower_two_positive⟩ : PositiveCut) 1 =
    ⟨1+1,momentPower_two_positive⟩ from cutExponentialTaylor.power_one _] at H
  exact H

theorem power_unit_growth_bound (em : ∀ P : Prop, P ∨ ¬ P)
    (p : C) (hp : 1 ≤ p) {x : C} (hx : 0 ≤ x) :
    cutNonnegativePower p hp (x+1) ≤
      (cutPower ⟨1+1,momentPower_two_positive⟩ (p-1)).1 *
        (cutNonnegativePower p hp x+cutNonnegativePower p hp 1) := by
  let g := (cutPower ⟨1+1,momentPower_two_positive⟩ (p-1)).1
  let z := cutHalf*(x+1)
  have hz : 0 ≤ z := mul_nonneg cutHalf_nonnegative (_root_.add_nonneg hx momentPower_one_positive.nonneg)
  have H := cutNonnegativePower_positive_scale em p hp ⟨1+1,momentPower_two_positive⟩ hz
  have he : (1+1)*z = x+1 := by
    change (1+1)*(cutHalf*(x+1)) = x+1
    calc
      _ = cutHalf*(x+1)+cutHalf*(x+1) := by ring
      _ = _ := cutHalf_mul_add_self _
  rw [he,power_two_exponent_split] at H
  have hMid := cutLoss_twice_midpoint_le (cutNonnegativePower_admissible em p hp).convex hx momentPower_one_positive.nonneg
  exact H.trans_le ((show g*(1+1)*cutNonnegativePower p hp z =
    g*(cutNonnegativePower p hp z+cutNonnegativePower p hp z) by ring).trans_le
    (mul_le_mul_of_nonneg_left hMid (cutPower ⟨1+1,momentPower_two_positive⟩ (p-1)).2.nonneg))

theorem power_finiteGrowthLoss (em : ∀ P : Prop, P ∨ ¬ P) (p : C) (hp : 1 ≤ p) :
    FiniteGrowthLoss (cutNonnegativePower p hp) := by
  refine ⟨cutNonnegativePower_admissible em p hp,⟨_,?_,fun x hx => power_unit_growth_bound em p hp hx⟩⟩
  have H := cutPower_monotone_base
    (x := (⟨1,momentPower_one_positive⟩ : PositiveCut))
    (y := (⟨1+1,momentPower_two_positive⟩ : PositiveCut))
    (sub_nonneg.mpr hp) (le_add_of_nonneg_right momentPower_one_positive.nonneg)
  rwa [cutPower_one_base] at H

/-- The exact manuscript equality gamma_(t^p)=2^(p-1), for every real p≥1. -/
theorem power_growthCharacteristic_exact (em : ∀ P : Prop, P ∨ ¬ P)
    (p : C) (hp : 1 ≤ p) :
    growthCharacteristic em (cutNonnegativePower p hp) (power_finiteGrowthLoss em p hp) =
      (cutPower ⟨1+1,momentPower_two_positive⟩ (p-1)).1 := by
  apply BracketedReal.le_antisymm
  · exact cutGrowthCharacteristic_le em
      (power_finiteGrowthLoss em p hp).admissible.nonnegative
      (power_finiteGrowthLoss em p hp).admissible.positiveAtOne
      (power_finiteGrowthLoss em p hp).growth (fun x hx => power_unit_growth_bound em p hp hx)
  · have H := cutGrowthCharacteristic_step em
      (power_finiteGrowthLoss em p hp).admissible.nonnegative
      (power_finiteGrowthLoss em p hp).admissible.positiveAtOne
      (power_finiteGrowthLoss em p hp).growth 1 momentPower_one_positive.nonneg
    rw [cutNonnegativePower_eq_of_positive p hp ⟨1+1,momentPower_two_positive⟩,
      cutNonnegativePower_one,power_two_exponent_split] at H
    exact le_of_cut_mul_le_mul_right momentPower_two_positive H

end PhiMeans.ChoiceFree.PHI1
