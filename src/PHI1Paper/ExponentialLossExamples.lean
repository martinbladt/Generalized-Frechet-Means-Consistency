module

public import PHI1Paper.PowerLossExamples
public import PHI1Paper.ExponentialDominion

@[expose] public section

/-! # The actual normalized exponential loss and its exact characteristic

For every positive native base a>1, the loss (a^t-1)/(a-1) is constructed
from the Taylor exponential and the explicit positive reciprocal. Its
admissibility and exact supremum growth characteristic are derived.
-/
namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal CutEuclidean PHI1ACFree.CompactAnalysis
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
local notation "ex" => jacobiExp
local notation "lg" => cutExponentialTaylor.equiv.symm
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

theorem exponential_support_line (u v : C) : ex u+ex u*(v-u) ≤ ex v := by
  have H := mul_le_mul_of_nonneg_left (cutExp_one_add_le (v-u))
    (cutExponentialTaylor.equiv u).2.nonneg
  calc
    _ = ex u*(1+(v-u)) := by ring
    _ ≤ ex u*ex (v-u) := H
    _ = ex (u+(v-u)) := (congrArg Subtype.val (cutExponentialTaylor.map_add u (v-u))).symm
    _ = ex v := by congr 1; ring

theorem exponential_chord (a b t : C) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ex ((1-t)*a+t*b) ≤ (1-t)*ex a+t*ex b := by
  let m := (1-t)*a+t*b
  have H₁ := mul_le_mul_of_nonneg_left (exponential_support_line m a) (sub_nonneg.mpr ht1)
  have H₂ := mul_le_mul_of_nonneg_left (exponential_support_line m b) ht
  exact (show ex m = (1-t)*(ex m+ex m*(a-m))+t*(ex m+ex m*(b-m)) by dsimp [m]; ring).trans_le
    (BracketedReal.add_le_add H₁ H₂)

theorem logarithm_positive_of_above_one (a : PositiveCut)
    (ha : HasPositiveLowerBound (a.1-1)) : HasPositiveLowerBound (lg a) := by
  apply (cutRatio_positive ha a.2).mono
  apply le_of_cut_mul_le_mul_right a.2
  rw [cutRatio_mul_cancel,mul_comm (lg a) a.1]
  exact cutLog_mul_lower a

def normalizedExponentialLoss (a : PositiveCut)
    (ha : HasPositiveLowerBound (a.1-1)) (t : C) : C :=
  cutRatio ((cutPower a t).1-1) (a.1-1) ha

theorem normalizedExponentialLoss_admissible (a : PositiveCut)
    (ha : HasPositiveLowerBound (a.1-1)) : AdmissibleLoss (normalizedExponentialLoss a ha) := by
  let k := lg a
  let c := reciprocalPositive (a.1-1) ha
  have hk : HasPositiveLowerBound k := logarithm_positive_of_above_one a ha
  have hc : HasPositiveLowerBound c := reciprocalPositive_hasPositiveLowerBound ha
  refine ⟨?_,?_,?_,?_⟩
  · intro x y t _ _ ht ht1
    have H := mul_le_mul_of_nonneg_right (sub_le_sub_right
      (exponential_chord (x*k) (y*k) t ht ht1) 1) hc.nonneg
    change (ex (((1-t)*x+t*y)*k)-1)*c ≤ (1-t)*((ex (x*k)-1)*c)+t*((ex (y*k)-1)*c)
    rw [show ((1-t)*x+t*y)*k = (1-t)*(x*k)+t*(y*k) by ring]
    exact H.trans_eq (by ring)
  · change (ex (0*k)-1)*c = 0
    rw [zero_mul,jacobiExp_zero,sub_self,zero_mul]
  · intro t ht
    change 0 ≤ (ex (t*k)-1)*c
    apply mul_nonneg _ hc.nonneg
    exact sub_nonneg.mpr (jacobiExp_zero.symm.trans_le
      (cutExponentialTaylor.monotone_exp (mul_nonneg ht hk.nonneg)))
  · intro s t _ hst
    have hGap := hasPositiveLowerBound_mul (cutExponentialTaylor.equiv (s*k)).2
      (hasPositiveLowerBound_mul hst hk)
    have H := exponential_support_line (s*k) (t*k)
    have hExp : HasPositiveLowerBound (ex (t*k)-ex (s*k)) := by
      apply hGap.mono
      have H' := BracketedReal.add_le_add H (le_rfl : -ex (s*k) ≤ -ex (s*k))
      exact (show ex (s*k)*((t-s)*k) =
        (ex (s*k)+ex (s*k)*(t*k-s*k))+(-ex (s*k)) by ring).trans_le
        (H'.trans_eq (by ring))
    change HasPositiveLowerBound ((ex (t*k)-1)*c-(ex (s*k)-1)*c)
    exact (show (ex (t*k)-ex (s*k))*c = (ex (t*k)-1)*c-(ex (s*k)-1)*c by ring) ▸
      hasPositiveLowerBound_mul hExp hc

theorem normalizedExponentialLoss_one (a : PositiveCut)
    (ha : HasPositiveLowerBound (a.1-1)) : normalizedExponentialLoss a ha 1 = 1 := by
  unfold normalizedExponentialLoss
  rw [show cutPower a 1 = a from cutExponentialTaylor.power_one a]
  exact signedMul_reciprocalPositive ha

theorem normalizedExponentialLoss_unitShift (a : PositiveCut)
    (ha : HasPositiveLowerBound (a.1-1)) (t : C) :
    normalizedExponentialLoss a ha (t+1) = a.1*normalizedExponentialLoss a ha t+1 := by
  unfold normalizedExponentialLoss
  rw [cutPower_add_exponent,show cutPower a 1 = a from cutExponentialTaylor.power_one a]
  unfold cutRatio
  calc
    _ = a.1*(((cutPower a t).1-1)*reciprocalPositive (a.1-1) ha)+
      (a.1-1)*reciprocalPositive (a.1-1) ha := by ring
    _ = _ := by rw [signedMul_reciprocalPositive ha]

theorem normalizedExponentialLoss_finiteGrowthLoss (a : PositiveCut)
    (ha : HasPositiveLowerBound (a.1-1)) : FiniteGrowthLoss (normalizedExponentialLoss a ha) := by
  have hA : 1 ≤ a.1 := sub_nonneg.mp ha.nonneg
  refine ⟨normalizedExponentialLoss_admissible a ha,⟨a.1,hA,fun t _ => ?_⟩⟩
  rw [normalizedExponentialLoss_unitShift,normalizedExponentialLoss_one]
  exact (BracketedReal.add_le_add le_rfl hA).trans_eq (by ring)

/-- A normalized affine unit-shift law identifies the actual characteristic.
Surjectivity of the already proved admissible loss supplies one test value;
no sequence of points approaching infinity is selected. -/
theorem growthCharacteristic_eq_of_affine_unitShift
    (em : ∀ P : Prop, P ∨ ¬ P) {φ : C → C} (hφ : FiniteGrowthLoss φ)
    {a : C} (ha : 1 ≤ a) (hOne : φ 1 = 1)
    (hShift : ∀ t, 0 ≤ t → φ (t+1) = a*φ t+1) :
    growthCharacteristic em φ hφ = a := by
  let G := growthCharacteristic em φ hφ
  apply BracketedReal.le_antisymm
  · apply cutGrowthCharacteristic_le em hφ.admissible.nonnegative hφ.admissible.positiveAtOne hφ.growth
    intro t ht
    rw [hShift t ht,hOne]
    exact (BracketedReal.add_le_add le_rfl ha).trans_eq (by ring)
  · rcases em (HasPositiveLowerBound (a-G)) with hGap | hGap
    · have hG1 : 1 ≤ G := cutGrowthCharacteristic_ge_one em hφ.admissible.zero
        hφ.admissible.nonnegative hφ.admissible.positiveAtOne hφ.growth
      have hG : HasPositiveLowerBound G := momentPower_one_positive.mono hG1
      let M := cutRatio G (a-G) hGap
      obtain ⟨t,ht,hValue⟩ := hφ.admissible.surjectiveNonnegative em M
        (cutRatio_positive hG hGap).nonneg
      have H := cutGrowthCharacteristic_step em hφ.admissible.nonnegative
        hφ.admissible.positiveAtOne hφ.growth t ht
      rw [hShift t ht,hOne,hValue] at H
      have hCancel : (a-G)*M = G := (_root_.mul_comm _ _).trans (cutRatio_mul_cancel G (a-G) hGap)
      have H' := BracketedReal.add_le_add H (le_rfl : -(G*M) ≤ -(G*M))
      have hBad : G+1 ≤ G := by
        calc
          _ = (a-G)*M+1 := congrArg (fun x : C => x+1) hCancel.symm
          _ = (a*M+1)+(-(G*M)) := by ring
          _ ≤ G*(M+1)+(-(G*M)) := H'
          _ = G := by ring
      have hZero : (1 : C) ≤ 0 := by
        calc
          1 = (G+1)-G := by ring
          _ ≤ G-G := sub_le_sub_right hBad G
          _ = 0 := sub_self G
      exact ((not_le_of_gt ConstructiveRational.zero_lt_fraction_one)
        (ofBase_le_iff.mp hZero)).elim
    · exact sub_nonpos.mp (cut_le_zero_of_not_hasPositiveLowerBound hGap)

/-- Exact manuscript equality gamma_((a^t-1)/(a-1))=a for every real a>1. -/
theorem normalizedExponentialLoss_growthCharacteristic_exact
    (em : ∀ P : Prop, P ∨ ¬ P) (a : PositiveCut)
    (ha : HasPositiveLowerBound (a.1-1)) :
    growthCharacteristic em (normalizedExponentialLoss a ha)
      (normalizedExponentialLoss_finiteGrowthLoss a ha) = a.1 :=
  growthCharacteristic_eq_of_affine_unitShift em
    (normalizedExponentialLoss_finiteGrowthLoss a ha) (sub_nonneg.mp ha.nonneg)
    (normalizedExponentialLoss_one a ha) (fun t _ => normalizedExponentialLoss_unitShift a ha t)

end PhiMeans.ChoiceFree.PHI1
