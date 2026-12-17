module

public import PHI1Paper.LossSequenceCompact
public import PHI1Paper.ExponentialLossExamples

@[expose] public section

/-! # A compact dominated family with unbounded growth characteristics

The actual manuscript sequence is indexed from j=n+1:
φ_j(t)=t+exp(j) max(t-j,0).  Its compactness, finite growth, common
finite-growth envelope and lower characteristic bound are derived here.
-/
namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal CutEuclidean PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
local notation "ex" => jacobiExp
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

def hingeIndex (n : ℕ) : C := q ((n+1 : ℕ) : Q)

theorem hingeIndex_ge_one (n : ℕ) : 1 ≤ hingeIndex n := by
  change q (1 : Q) ≤ q ((n+1 : ℕ) : Q)
  exact ofBase_le_iff.mpr (example_natCast_mono (Nat.succ_le_succ (Nat.zero_le n)))

theorem hingeIndex_nonnegative (n : ℕ) : 0 ≤ hingeIndex n :=
  momentPower_one_positive.nonneg.trans (hingeIndex_ge_one n)

def hingeLoss (n : ℕ) (t : C) : C :=
  t+ex (hingeIndex n)*posPart (t-hingeIndex n)

theorem posPart_chord (a b t : C) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    posPart ((1-t)*a+t*b) ≤ (1-t)*posPart a+t*posPart b := by
  apply posPart_le_iff.mpr
  exact ⟨BracketedReal.add_le_add
    (mul_le_mul_of_nonneg_left (le_posPart a) (sub_nonneg.mpr ht1))
    (mul_le_mul_of_nonneg_left (le_posPart b) ht),
    _root_.add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (posPart_nonneg a))
      (mul_nonneg ht (posPart_nonneg b))⟩

theorem hingeLoss_admissible (n : ℕ) : AdmissibleLoss (hingeLoss n) := by
  let j := hingeIndex n
  have hExp : 0 ≤ ex j := (cutExponentialTaylor.equiv j).2.nonneg
  refine ⟨?_,?_,?_,?_⟩
  · intro a b t _ _ ht ht1
    have H := mul_le_mul_of_nonneg_left (posPart_chord (a-j) (b-j) t ht ht1) hExp
    change (1-t)*a+t*b+ex j*posPart ((1-t)*a+t*b-j) ≤
      (1-t)*(a+ex j*posPart (a-j))+t*(b+ex j*posPart (b-j))
    rw [show (1-t)*a+t*b-j = (1-t)*(a-j)+t*(b-j) by ring]
    exact (BracketedReal.add_le_add le_rfl H).trans_eq (by ring)
  · change 0+ex j*posPart (0-j) = 0
    rw [posPart_of_nonpos (sub_nonpos.mpr (hingeIndex_nonnegative n)),mul_zero,_root_.add_zero]
  · intro t ht
    exact _root_.add_nonneg ht (mul_nonneg hExp (posPart_nonneg _))
  · intro s t _ hst
    have H := mul_le_mul_of_nonneg_left (posPart_mono (sub_le_sub_right (sub_nonneg.mp hst.nonneg) j)) hExp
    apply hst.mono
    change t-s ≤ (t+ex j*posPart (t-j))-(s+ex j*posPart (s-j))
    exact (le_add_of_nonneg_right (sub_nonneg.mpr H)).trans_eq (by ring)

theorem posPart_unit_increment (t : C) : posPart (t+1)-posPart t ≤ 1 := by
  apply sub_le_iff_le_add.mpr
  apply posPart_le_iff.mpr
  constructor
  · exact (BracketedReal.add_le_add (le_posPart t) (le_rfl : (1 : C) ≤ 1)).trans_eq (_root_.add_comm _ _)
  · exact _root_.add_nonneg momentPower_one_positive.nonneg (posPart_nonneg t)

theorem hingeLoss_unit_increment (n : ℕ) (t : C) :
    hingeLoss n (t+1)-hingeLoss n t ≤ 1+ex (hingeIndex n) := by
  have H := mul_le_mul_of_nonneg_left (posPart_unit_increment (t-hingeIndex n))
    (cutExponentialTaylor.equiv (hingeIndex n)).2.nonneg
  change ex (hingeIndex n)*(posPart ((t-hingeIndex n)+1)-posPart (t-hingeIndex n)) ≤
    ex (hingeIndex n)*1 at H
  change (t+1+ex (hingeIndex n)*posPart (t+1-hingeIndex n))-
    (t+ex (hingeIndex n)*posPart (t-hingeIndex n)) ≤ _
  rw [show t+1-hingeIndex n = (t-hingeIndex n)+1 by ring]
  exact (show _ = 1+ex (hingeIndex n)*(posPart ((t-hingeIndex n)+1)-posPart (t-hingeIndex n)) by ring).trans_le
    ((BracketedReal.add_le_add le_rfl H).trans_eq (by ring))

theorem hingeLoss_finiteGrowthLoss (n : ℕ) : FiniteGrowthLoss (hingeLoss n) :=
  finiteGrowthLoss_of_bounded_unit_increment (hingeLoss_admissible n)
    (_root_.add_nonneg momentPower_one_positive.nonneg (cutExponentialTaylor.equiv _).2.nonneg)
    (fun t _ => hingeLoss_unit_increment n t)

theorem hingeLoss_eq_linear_below (n : ℕ) (t : C) (ht : t ≤ hingeIndex n) :
    hingeLoss n t = t := by
  rw [hingeLoss,posPart_of_nonpos (sub_nonpos.mpr ht),mul_zero,_root_.add_zero]

theorem hingeLoss_one (n : ℕ) : hingeLoss n 1 = 1 :=
  hingeLoss_eq_linear_below n 1 (hingeIndex_ge_one n)

theorem hingeLoss_at_index (n : ℕ) : hingeLoss n (hingeIndex n) = hingeIndex n :=
  hingeLoss_eq_linear_below n _ le_rfl

theorem hingeLoss_above_index (n : ℕ) :
    hingeLoss n (hingeIndex n+1) = hingeIndex n+1+ex (hingeIndex n) := by
  unfold hingeLoss
  rw [show hingeIndex n+1-hingeIndex n = 1 by ring,
    posPart_of_nonneg momentPower_one_positive.nonneg,mul_one]

theorem hingeLoss_growthCharacteristic_lower (em : ∀ P : Prop, P ∨ ¬ P) (n : ℕ) :
    1+cutRatio (ex (hingeIndex n)) (hingeIndex n+1)
      (momentPower_one_positive.mono (le_add_of_nonneg_left (hingeIndex_nonnegative n))) ≤
      growthCharacteristic em (hingeLoss n) (hingeLoss_finiteGrowthLoss n) := by
  have hD : HasPositiveLowerBound (hingeIndex n+1) :=
    momentPower_one_positive.mono (le_add_of_nonneg_left (hingeIndex_nonnegative n))
  apply le_of_cut_mul_le_mul_right hD
  have H := cutGrowthCharacteristic_step em (hingeLoss_admissible n).nonnegative
    (hingeLoss_admissible n).positiveAtOne (hingeLoss_finiteGrowthLoss n).growth
    (hingeIndex n) (hingeIndex_nonnegative n)
  rw [hingeLoss_above_index,hingeLoss_at_index,hingeLoss_one] at H
  calc
    _ = hingeIndex n+1+cutRatio (ex (hingeIndex n)) (hingeIndex n+1) hD*(hingeIndex n+1) := by ring
    _ = hingeIndex n+1+ex (hingeIndex n) := by rw [cutRatio_mul_cancel]
    _ ≤ _ := H

theorem hingeLoss_converges_linear : LossWindowConverges hingeLoss linearLoss := by
  intro B _ r hr
  obtain ⟨N,hN⟩ := example_exists_nat_bound B
  refine ⟨N,fun n hn t _ ht => ?_⟩
  have hIndex : B ≤ hingeIndex n := hN.trans (ofBase_le_iff.mpr
    (example_natCast_mono (hn.trans (Nat.le_succ n))))
  rw [hingeLoss_eq_linear_below n t (ht.trans hIndex)]
  change cutDistanceData.dist t t ≤ q r
  change cutAbs (t-t) ≤ q r
  rw [sub_self,(cutAbs_eq_zero_iff (0 : C)).mpr rfl]
  exact ofBase_le_iff.mpr hr.le

theorem hingeFamily_compact :
    HasLossOpenSubcovers.{u} (insert linearLoss (Set.range hingeLoss)) :=
  lossSequence_with_limit_compact hingeLoss linearLoss hingeLoss_converges_linear

def exponentialMinusOneLoss (t : C) : C := ex t-1

theorem exponentialMinusOneLoss_admissible : AdmissibleLoss exponentialMinusOneLoss := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a b t _ _ ht ht1
    exact (sub_le_sub_right (exponential_chord a b t ht ht1) 1).trans_eq (by
      dsimp [exponentialMinusOneLoss]; ring)
  · rw [exponentialMinusOneLoss,jacobiExp_zero,sub_self]
  · intro t ht
    exact sub_nonneg.mpr (jacobiExp_zero.symm.trans_le (cutExponentialTaylor.monotone_exp ht))
  · intro s t _ hst
    have H := hasPositiveLowerBound_mul (cutExponentialTaylor.equiv s).2 hst
    change HasPositiveLowerBound (ex s*(t-s)) at H
    apply H.mono
    change ex s*(t-s) ≤ (ex t-1)-(ex s-1)
    exact (le_sub_iff_add_le.mpr ((_root_.add_comm _ _).trans_le (exponential_support_line s t))).trans_eq (by ring)

theorem exponentialMinusOneLoss_finiteGrowthLoss : FiniteGrowthLoss exponentialMinusOneLoss := by
  have he : 1 ≤ ex 1 := jacobiExp_zero.symm.trans_le
    (cutExponentialTaylor.monotone_exp momentPower_one_positive.nonneg)
  refine ⟨exponentialMinusOneLoss_admissible,⟨ex 1,he,fun t _ => ?_⟩⟩
  have hShift := congrArg Subtype.val (cutExponentialTaylor.map_add t 1)
  change ex (t+1) = ex t*ex 1 at hShift
  change ex (t+1)-1 ≤ ex 1*((ex t-1)+(ex 1-1))
  rw [hShift]
  have H := mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr he)
  exact (le_add_of_nonneg_right H).trans_eq (by ring)

def hingeEnvelope (t : C) : C := t+exponentialMinusOneLoss t

theorem hingeEnvelope_formula (t : C) : hingeEnvelope t = t+ex t-1 := by
  dsimp [hingeEnvelope,exponentialMinusOneLoss]
  ring

theorem hingeEnvelope_finiteGrowthLoss : FiniteGrowthLoss hingeEnvelope :=
  linearLoss_finiteGrowthLoss.add exponentialMinusOneLoss_finiteGrowthLoss

theorem hingeLoss_le_envelope (em : ∀ P : Prop, P ∨ ¬ P) (n : ℕ) (t : C) (ht : 0 ≤ t) :
    hingeLoss n t ≤ hingeEnvelope t := by
  rcases cut_le_total_of_em em t (hingeIndex n) with h | h
  · rw [hingeLoss_eq_linear_below n t h]
    exact le_add_of_nonneg_right (exponentialMinusOneLoss_admissible.nonnegative t ht)
  · change t+ex (hingeIndex n)*posPart (t-hingeIndex n) ≤ t+(ex t-1)
    rw [posPart_of_nonneg (sub_nonneg.mpr h)]
    apply BracketedReal.add_le_add le_rfl
    have H := exponential_support_line (hingeIndex n) t
    have hExp : 1 ≤ ex (hingeIndex n) := jacobiExp_zero.symm.trans_le
      (cutExponentialTaylor.monotone_exp (hingeIndex_nonnegative n))
    exact (le_sub_iff_add_le.mpr ((_root_.add_comm _ _).trans_le H)).trans
      (sub_le_sub_left hExp (ex t))

theorem hingeFamily_dominated (em : ∀ P : Prop, P ∨ ¬ P) :
    ∀ φ ∈ insert linearLoss (Set.range hingeLoss), ∀ t, 0 ≤ t → φ t ≤ hingeEnvelope t := by
  intro φ hφ t ht
  rcases mem_insert_iff.mp hφ with rfl | ⟨n,rfl⟩
  · exact le_add_of_nonneg_right (exponentialMinusOneLoss_admissible.nonnegative t ht)
  · exact hingeLoss_le_envelope em n t ht

theorem exponential_quadratic_lower {t : C} (ht : 0 ≤ t) :
    1+t+(cutHalf*cutHalf)*(t*t) ≤ ex t := by
  let z := cutHalf*t
  have hz : 0 ≤ z := mul_nonneg cutHalf_nonnegative ht
  have hBase : 0 ≤ 1+z := _root_.add_nonneg momentPower_one_positive.nonneg hz
  have H := mul_le_mul (cutExp_one_add_le z) (cutExp_one_add_le z)
    hBase (cutExponentialTaylor.equiv z).2.nonneg
  change (1+z)*(1+z) ≤ ex z*ex z at H
  have hDouble : z+z=t := cutHalf_mul_add_self t
  have hExp : ex z*ex z=ex t := by
    have HE := congrArg Subtype.val (cutExponentialTaylor.map_add z z)
    change ex (z+z)=ex z*ex z at HE
    exact HE.symm.trans (congrArg ex hDouble)
  calc
    _ = 1+(z+z)+z*z := by rw [hDouble]; dsimp [z]; ring
    _ = (1+z)*(1+z) := by ring
    _ ≤ ex z*ex z := H
    _ = ex t := hExp

/-- A quantitative lower bound makes the absence of a common growth
characteristic explicit; it is stronger than merely recording the ratio. -/
theorem hingeLoss_growthCharacteristic_linear_lower
    (em : ∀ P : Prop, P ∨ ¬ P) (n : ℕ) :
    1+(cutHalf*cutHalf)*hingeIndex n ≤
      growthCharacteristic em (hingeLoss n) (hingeLoss_finiteGrowthLoss n) := by
  let j := hingeIndex n
  let c := cutHalf*cutHalf
  have hHalf : cutHalf ≤ 1 :=
    (le_add_of_nonneg_right cutHalf_nonnegative).trans_eq cutHalf_add_self
  have hc : c ≤ 1 := (mul_le_mul hHalf hHalf cutHalf_nonnegative
    momentPower_one_positive.nonneg).trans_eq (one_mul _)
  have hExp : c*j*(j+1) ≤ ex j := by
    have hExtra : 0 ≤ 1+(1-c)*j := _root_.add_nonneg momentPower_one_positive.nonneg
      (mul_nonneg (sub_nonneg.mpr hc) (hingeIndex_nonnegative n))
    exact ((le_add_of_nonneg_right hExtra).trans_eq (by dsimp [c]; ring)).trans
      (exponential_quadratic_lower (hingeIndex_nonnegative n))
  apply le_of_cut_mul_le_mul_right
    (momentPower_one_positive.mono (le_add_of_nonneg_left (hingeIndex_nonnegative n)))
  have H := cutGrowthCharacteristic_step em (hingeLoss_admissible n).nonnegative
    (hingeLoss_admissible n).positiveAtOne (hingeLoss_finiteGrowthLoss n).growth j
    (hingeIndex_nonnegative n)
  change hingeLoss n (hingeIndex n+1) ≤
    growthCharacteristic em (hingeLoss n) (hingeLoss_finiteGrowthLoss n)*
      (hingeLoss n (hingeIndex n)+hingeLoss n 1) at H
  rw [hingeLoss_above_index,hingeLoss_at_index,hingeLoss_one] at H
  calc
    _ = (j+1)+c*j*(j+1) := by dsimp [c,j]; ring
    _ ≤ (j+1)+ex j := BracketedReal.add_le_add le_rfl hExp
    _ ≤ _ := H

theorem hingeFamily_growthCharacteristics_unbounded
    (em : ∀ P : Prop, P ∨ ¬ P) (M : C) :
    ∃ n : ℕ, M+1 ≤ growthCharacteristic em (hingeLoss n) (hingeLoss_finiteGrowthLoss n) := by
  let c := cutHalf*cutHalf
  have hHalf : HasPositiveLowerBound cutHalf := ofBase_hasPositiveLowerBound (natReciprocal_pos 1)
  have hc : HasPositiveLowerBound c := hasPositiveLowerBound_mul hHalf hHalf
  obtain ⟨N,hN⟩ := example_exists_nat_bound (cutRatio M c hc)
  have hIndex : q (N : Q) ≤ hingeIndex N :=
    ofBase_le_iff.mpr (example_natCast_mono (Nat.le_succ N))
  have hM : M ≤ c*hingeIndex N := by
    calc
      M = c*cutRatio M c hc := (_root_.mul_comm _ _).trans (cutRatio_mul_cancel M c hc) |>.symm
      _ ≤ c*hingeIndex N := mul_le_mul_of_nonneg_left (hN.trans hIndex) hc.nonneg
  exact ⟨N,((BracketedReal.add_le_add hM le_rfl).trans_eq (_root_.add_comm _ _)).trans
    (hingeLoss_growthCharacteristic_linear_lower em N)⟩

end PhiMeans.ChoiceFree.PHI1
