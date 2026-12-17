module

public import PHI1Paper.FiniteIntegralCore
public import PHI1Paper.LossElementary
public import PHI1Paper.Native.ChoiceFreeCutBorelRadialObservables

@[expose] public section

namespace PhiMeans.ChoiceFree

open Set BracketedReal
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q := BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

/-- The midpoint inequality used before integration in the manuscript.
It applies whenever the first argument is at most the sum of the others. -/
theorem cutLoss_midpoint_triangle_bound {φ : C → C}
    (hConvex : HasNonnegativeCutChordConvexity φ)
    (hMonotone : ∀ a b, 0 ≤ a → a ≤ b → φ a ≤ φ b)
    {a b c : C} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (habc : a ≤ b+c) :
    φ (cutPopulationHalf a) + φ (cutPopulationHalf a) ≤ φ b + φ c := by
  let t : C := q (natReciprocal 1)
  have ht : 0 ≤ t := ofBase_le_iff.mpr (natReciprocal_pos 1).le
  have htt : t+t = 1 := by
    change q (natReciprocal 1)+q (natReciprocal 1) = 1
    rw [← ofBase_add, show natReciprocal 1 + natReciprocal 1 = (1 : Q) by decide]
    rfl
  have ht1 : t ≤ 1 := (le_add_of_nonneg_right ht).trans_eq htt
  have hComp : 1-t = t := by rw [← htt, add_sub_cancel_right]
  have hHalf : cutPopulationHalf a ≤ (1-t)*b+t*c := by
    change t*a ≤ _
    rw [hComp, ← mul_add]
    exact mul_le_mul_of_nonneg_left habc ht
  have hφ : φ (cutPopulationHalf a) ≤ t*φ b+t*φ c := by
    exact (hMonotone _ _ (cutPopulationHalf_nonnegative ha) hHalf).trans
      ((hConvex b c t hb hc ht ht1).trans_eq (by rw [hComp]))
  calc
    φ (cutPopulationHalf a) + φ (cutPopulationHalf a) ≤
        (t*φ b+t*φ c)+(t*φ b+t*φ c) := BracketedReal.add_le_add hφ hφ
    _ = (t+t)*(φ b+φ c) := by ring
    _ = φ b+φ c := by rw [htt, one_mul]

namespace ExtendedCutIntegral
variable {X : Type*} [MeasurableSpace X]

/-- The integrated midpoint estimate uses actual finite extended values,
not separate represented-integral hypotheses for the two centres. -/
theorem radial_finiteValue_pair_bound (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : ∀ U : Set X, @IsOpen X (cutDistanceTopology d) U → MeasurableSet U)
    (φ : C → C) (hc : HasNonnegativeCutChordConvexity φ)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hm : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    (y z : X) (hY : HasFiniteValue μ (fun x => φ (d.dist y x)))
    (hZ : HasFiniteValue μ (fun x => φ (d.dist z x))) :
    φ (cutPopulationHalf (d.dist y z))+φ (cutPopulationHalf (d.dist y z)) ≤
      finiteValue em μ (fun x => φ (d.dist y x)) (fun x => hn _ (d.nonnegative y x)) hY+
      finiteValue em μ (fun x => φ (d.dist z x)) (fun x => hn _ (d.nonnegative z x)) hZ := by
  let f := fun x => φ (d.dist y x)
  let g := fun x => φ (d.dist z x)
  have hf : ∀ x, 0 ≤ f x := fun x => hn _ (d.nonnegative y x)
  have hg : ∀ x, 0 ≤ g x := fun x => hn _ (d.nonnegative z x)
  have hmf : HasMeasurableCutThresholds f :=
    HasMeasurableCutLowerRays.thresholds em (measurableCutLowerRays_radial_convexLoss d hBorel y hc hn hm)
  have hmg : HasMeasurableCutThresholds g :=
    HasMeasurableCutLowerRays.thresholds em (measurableCutLowerRays_radial_convexLoss d hBorel z hc hn hm)
  let hSum := hasFiniteValue_add em μ hf hg hmf hmg hY hZ
  let v := φ (cutPopulationHalf (d.dist y z))+φ (cutPopulationHalf (d.dist y z))
  have hs : Minorant (fun x => f x+g x) (CutSimpleFunction.const v) := by
    intro x
    refine ⟨BracketedReal.add_nonneg (hn _ (cutPopulationHalf_nonnegative (d.nonnegative y z)))
      (hn _ (cutPopulationHalf_nonnegative (d.nonnegative y z))),?_⟩
    exact cutLoss_midpoint_triangle_bound hc hm (d.nonnegative y z) (d.nonnegative y x)
      (d.nonnegative z x) ((d.triangle y x z).trans_eq (by rw [d.symmetric x z]))
  have H := (finiteValue_spec em μ (fun x => BracketedReal.add_nonneg (hf x) (hg x)) hSum).1 _ hs
  rw [CutSimpleFunction.integral_const,hProb,mul_one,
    finiteValue_add em μ hf hg hmf hmg hY hZ hSum] at H
  exact H

end ExtendedCutIntegral
end PhiMeans.ChoiceFree
