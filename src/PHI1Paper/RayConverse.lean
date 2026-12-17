module

public import PHI1Paper.RelationalMeasure
public import PHI1Paper.Population
public import PHI1Paper.RayGrowth
public import PHI1Paper.BorelSingleton
public import PHI1Paper.Native.ChoiceFreeRationalEnumeration

@[expose] public section

/-! # The finite-growth converse on a supplied rational unit ray
Candidate continuation 12. The least successful rational code is used as
an existential relation, never as a data-valued selection. The finite
measure determined by that relation is constructed event by event. -/
namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2500) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2500) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2500) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2500) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H

/-- The least hit exists propositionally under EM. This lemma returns no
natural-number data and assumes no decision procedure for the predicate. -/
theorem existsUnique_leastHit (em : ∀ P : Prop, P ∨ ¬ P)
    (P : ℕ → Prop) (h : ∃ n, P n) : ∃! n, P n ∧ ∀ j < n, ¬ P j := by
  have aux (N : ℕ) : (∃ j, j ≤ N ∧ P j) → ∃ i, i ≤ N ∧ P i ∧ ∀ j < i, ¬ P j := by
    induction N with
    | zero =>
      rintro ⟨j,hj,hP⟩
      have he : j = 0 := Nat.eq_zero_of_le_zero hj
      subst j
      exact ⟨0,le_rfl,hP,fun k hk => (Nat.not_lt_zero k hk).elim⟩
    | succ N ih =>
      intro hN
      rcases em (∃ j, j ≤ N ∧ P j) with hPrev | hPrev
      · obtain ⟨i,hi,hPi,hLeast⟩ := ih hPrev
        exact ⟨i,hi.trans (Nat.le_succ N),hPi,hLeast⟩
      · obtain ⟨j,hj,hP⟩ := hN
        have he : j = N+1 := Nat.le_antisymm hj
          (Nat.le_of_not_gt (fun hl => hPrev ⟨j,Nat.le_of_lt_succ hl,hP⟩))
        exact ⟨N+1,le_rfl,he ▸ hP,fun k hk hPk =>
          hPrev ⟨k,Nat.le_of_lt_succ hk,hPk⟩⟩
  obtain ⟨n,hn⟩ := h
  obtain ⟨i,_,hi,hLeast⟩ := aux n ⟨n,le_rfl,hn⟩
  refine ⟨i,⟨hi,hLeast⟩,?_⟩
  rintro j ⟨hj,hLj⟩
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun hij => hLj i hij hi))
    (Nat.le_of_not_gt (fun hji => hLeast j hji hj))

/-- Remove the supplied rational evaluation and binary Markov tests from
rational unbounded growth. Convexity supplies local Lipschitz bounds, and
EM is used only propositionally. -/
theorem unboundedRationalGrowth_of_not_finite (em : ∀ P : Prop, P ∨ ¬ P)
    {φ : C → C} (hφ : AdmissibleLoss φ) (hNo : ¬ HasFiniteCutStepGrowth φ 1) :
    HasCutUnboundedRationalUnitGrowth φ := by
  intro k hk
  rcases em (∃ t : Q, 0 ≤ t ∧ q k*(φ 1+φ (q t)) ≤ φ (q (t+1))) with h | h
  · exact h
  · exfalso
    apply hNo
    have hRat : ∀ t : Q, 0 ≤ t → φ (q (t+1)) ≤ q k*(φ 1+φ (q t)) := by
      intro t ht
      rcases PHI1ACFree.CompactAnalysis.cut_le_total_of_em em (φ (q (t+1))) (q k*(φ 1+φ (q t))) with H | H
      · exact H
      · exact (h ⟨t,ht,H⟩).elim
    have hLip := hasCutNonnegativeLocalLipschitz_of_convex hφ.convex hφ.nonnegative (hφ.monotone em)
    have hb := cutUnitGrowthBound_of_rationals hk.le (hφ.monotone em) hLip hRat
    have hk₀ : (0 : C) ≤ q k := ofBase_le_iff.mpr hk.le
    refine ⟨1+q k,le_add_of_nonneg_right hk₀,fun x hx => ?_⟩
    have hD : 0 ≤ φ 1+φ x := BracketedReal.add_nonneg hφ.positiveAtOne.nonneg (hφ.nonnegative x hx)
    calc
      _ ≤ q k*(φ 1+φ x) := hb x hx
      _ ≤ (1+q k)*(φ 1+φ x) := cut_mul_le_mul_right (le_add_of_nonneg_left
        (ofBase_le_iff.mpr (by decide : (0 : Q) ≤ 1))) hD
      _ = _ := by ring

private def allocation12 (n : ℕ) : Q := natReciprocal n - natReciprocal (n+1)
theorem rayAllocation12_pos (n : ℕ) : 0 < allocation12 n := by
  unfold allocation12
  rw [natReciprocal_succ_sub]
  exact mul_pos (natReciprocal_pos n) (natReciprocal_pos (n+1))

private theorem ofBase_sub12 (a b : Q) : q (a-b) = q a-q b := by
  rw [sub_eq_add_neg,ofBase_add,ofBase_neg,sub_eq_add_neg]

private theorem allocation12_prefix (n : ℕ) :
    partialSum (fun j => q (allocation12 j)) n = 1-q (natReciprocal n) := by
  induction n with
  | zero =>
    change (0 : C) = 1-q (natReciprocal 0)
    rw [show natReciprocal 0 = (1 : Q) by decide]
    exact (sub_self (1 : C)).symm
  | succ n ih =>
    rw [partialSum,ih]
    unfold allocation12
    rw [ofBase_sub12]
    ring

/-- A fixed telescoping probability budget. No summation modulus is
chosen from a sequence of propositions. -/
def rayBudget12 : CutPositiveSeries where
  term n := q (allocation12 n)
  nonnegative n := ofBase_le_iff.mpr (rayAllocation12_pos n).le
  cutoff k := k
  tail k n _ := by
    rw [allocation12_prefix,allocation12_prefix]
    have h : (0 : C) ≤ q (natReciprocal n) := ofBase_le_iff.mpr (natReciprocal_pos n).le
    have he : (1-q (natReciprocal n))-(1-q (natReciprocal k)) =
        q (natReciprocal k)-q (natReciprocal n) := by ring
    rw [he]
    exact sub_le_self _ h

theorem rayBudget12_sum : rayBudget12.sum = 1 := by
  apply BracketedReal.le_antisymm
  · apply rayBudget12.sum_le_of_prefix_bound
    intro n
    change partialSum (fun j => q (allocation12 j)) n ≤ 1
    rw [allocation12_prefix]
    exact sub_le_self _ (ofBase_le_iff.mpr (natReciprocal_pos n).le)
  · intro r hr
    change r < (1 : Q) at hr
    obtain ⟨N,hN⟩ := exists_mul_natReciprocal_lt 1 (sub_pos.mpr hr)
    have hRec : natReciprocal N < 1-r := by simpa only [one_mul] using hN N le_rfl
    have hR : r < 1-natReciprocal N := by
      apply lt_sub_iff_add_lt.mpr
      calc
        r+natReciprocal N = natReciprocal N+r := _root_.add_comm _ _
        _ < (1-r)+r := by simpa only [_root_.add_comm] using (_root_.add_lt_add_right hRec r)
        _ = 1 := sub_add_cancel _ _
    apply rayBudget12.prefix_le_sum N r
    change (partialSum (fun j => q (allocation12 j)) N).lower r
    rw [allocation12_prefix]
    change (q (1 : Q)-q (natReciprocal N)).lower r
    rw [← ofBase_sub12]
    exact hR

variable {X : Type*} [MeasurableSpace X]

section Row
variable (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X)
  (ray : {t : Q // 0 ≤ t} → X) (φ : C → C) (hφ : AdmissibleLoss φ)
  (α : Q) (hα : 0 < α) (hαφ : q α ≤ φ 1)

private def rzero : X := ray ⟨0,le_rfl⟩
private def rone : X := ray ⟨1,by decide⟩
private def farPoint (t : Q) (ht : 0 ≤ t) : X := ray ⟨t+1,add_nonneg ht (by decide)⟩
private def denominator (t : Q) : C := φ 1+φ (q t)
include hφ in
private theorem denominator_pos (t : Q) (ht : 0 ≤ t) : HasPositiveLowerBound (denominator φ t) :=
  hφ.positiveAtOne.mono (le_add_of_nonneg_right (hφ.nonnegative _ (ofBase_le_iff.mpr ht)))
private def rowWeight (n : ℕ) (t : Q) (ht : 0 ≤ t) : C :=
  cutRatio (q (allocation12 n)*q α) (denominator φ t) (denominator_pos φ hφ t ht)
private theorem rowWeight_mul (n : ℕ) (t : Q) (ht : 0 ≤ t) :
    rowWeight φ hφ α n t ht * denominator φ t = q (allocation12 n)*q α :=
  cutRatio_mul_cancel _ _ _
include hα in
private theorem rowWeight_nonneg (n : ℕ) (t : Q) (ht : 0 ≤ t) :
    0 ≤ rowWeight φ hφ α n t ht := by
  apply le_of_cut_mul_le_mul_right (denominator_pos φ hφ t ht)
  rw [zero_mul,rowWeight_mul]
  exact mul_nonneg (ofBase_le_iff.mpr (rayAllocation12_pos n).le) (ofBase_le_iff.mpr hα.le)
include hαφ in
private theorem rowWeight_le (n : ℕ) (t : Q) (ht : 0 ≤ t) :
    rowWeight φ hφ α n t ht ≤ q (allocation12 n) := by
  apply le_of_cut_mul_le_mul_right (denominator_pos φ hφ t ht)
  rw [rowWeight_mul]
  exact cut_mul_le_mul_left (hαφ.trans (le_add_of_nonneg_right
    (hφ.nonnegative _ (ofBase_le_iff.mpr ht)))) (ofBase_le_iff.mpr (rayAllocation12_pos n).le)

private def rowAtoms (n : ℕ) (t : Q) (ht : 0 ≤ t) : List (CutNonnegativeAtom X) :=
  [(farPoint ray t ht,⟨rowWeight φ hφ α n t ht,rowWeight_nonneg φ hφ α hα n t ht⟩),
   (rone ray,⟨q (allocation12 n)-rowWeight φ hφ α n t ht,
     sub_nonneg.mpr (rowWeight_le φ hφ α hαφ n t ht)⟩)]

private def rowMeasure (n : ℕ) (t : Q) (ht : 0 ≤ t) : CutMeasure X :=
  cutFiniteAtomicMeasure em (rowAtoms ray φ hφ α hα hαφ n t ht)

private theorem rowMeasure_total (n : ℕ) (t : Q) (ht : 0 ≤ t) :
    (rowMeasure em ray φ hφ α hα hαφ n t ht).total = q (allocation12 n) := by
  rw [rowMeasure,cutFiniteAtomicMeasure_total]
  change rowWeight φ hφ α n t ht+(q (allocation12 n)-rowWeight φ hφ α n t ht+0) = _
  ring

private def target12 (n : ℕ) : Q := fieldRatio ((n+1 : ℕ) : Q) (allocation12 n*α)
include hα in
private theorem target12_pos (n : ℕ) : 0 < target12 α n := by
  unfold target12
  apply fieldRatio_pos _ (mul_pos (rayAllocation12_pos n) hα)
  rw [Nat.cast_add,Nat.cast_one]
  exact add_pos_of_nonneg_of_pos (by
    induction n with
    | zero => rw [Nat.cast_zero]
    | succ k ih =>
      rw [Nat.cast_succ]
      exact add_nonneg ih ConstructiveRational.zero_lt_fraction_one.le) (by decide)

private def goodCode (n j : ℕ) : Prop :=
  0 ≤ cutRayRational j ∧ q (target12 α n)*denominator φ (cutRayRational j) ≤
    φ (q (cutRayRational j+1))
private def firstGoodCode (n j : ℕ) : Prop := goodCode φ α n j ∧ ∀ i < j, ¬ goodCode φ α n i

include em hα in
private theorem firstGoodCode_unique (hunbounded : HasCutUnboundedRationalUnitGrowth φ) (n : ℕ) :
    ∃! j, firstGoodCode φ α n j := by
  apply existsUnique_leastHit em (goodCode φ α n)
  obtain ⟨t,ht,hG⟩ := hunbounded (target12 α n) (target12_pos α hα n)
  obtain ⟨j,hj⟩ := cutRayRational_surjective t
  exact ⟨j,by unfold goodCode denominator; rw [hj]; exact ⟨ht,hG⟩⟩

private def rowSpec (n : ℕ) (ν : CutMeasure X) : Prop :=
  ∃ (j : ℕ) (hj : firstGoodCode φ α n j),
    ν = rowMeasure em ray φ hφ α hα hαφ n (cutRayRational j) hj.1.1

private theorem rowSpec_unique (hunbounded : HasCutUnboundedRationalUnitGrowth φ) (n : ℕ) :
    ∃! ν, rowSpec em ray φ hφ α hα hαφ n ν := by
  obtain ⟨j,hj,hu⟩ := firstGoodCode_unique em φ α hα hunbounded n
  refine ⟨_,⟨j,hj,rfl⟩,?_⟩
  rintro ν ⟨i,hi,rfl⟩
  have he : i = j := hu i hi
  subst i
  rfl

/-- Each row measure is determined by the least rational growth witness.
Its definition never produces that witness as Nat-valued data. -/
private def row (hunbounded : HasCutUnboundedRationalUnitGrowth φ) (n : ℕ) : CutMeasure X :=
  CutMeasure.ofUnique (rowSpec em ray φ hφ α hα hαφ n)
    (rowSpec_unique em ray φ hφ α hα hαφ hunbounded n)

private theorem row_eq (hunbounded : HasCutUnboundedRationalUnitGrowth φ) (n j : ℕ)
    (hj : firstGoodCode φ α n j) :
    row em ray φ hφ α hα hαφ hunbounded n =
      rowMeasure em ray φ hφ α hα hαφ n (cutRayRational j) hj.1.1 :=
  CutMeasure.ofUnique_eq _ _ ⟨j,hj,rfl⟩

private theorem row_total (hunbounded : HasCutUnboundedRationalUnitGrowth φ) (n : ℕ) :
    (row em ray φ hφ α hα hαφ hunbounded n).total = rayBudget12.term n := by
  obtain ⟨j,hj,_⟩ := firstGoodCode_unique em φ α hα hunbounded n
  rw [row_eq em ray φ hφ α hα hαφ hunbounded n j hj,rowMeasure_total]
  rfl

private theorem row_bound (hunbounded : HasCutUnboundedRationalUnitGrowth φ)
    (n : ℕ) (E : Set X) (hE : MeasurableSet E) :
    (row em ray φ hφ α hα hαφ hunbounded n).value E hE ≤ rayBudget12.term n := by
  rw [← row_total em ray φ hφ α hα hαφ hunbounded n]
  exact CutMeasure.value_le_subset_of_em em _ hE measurableSet_univ (fun _ _ => trivial)

private def rayCounterMeasure (hunbounded : HasCutUnboundedRationalUnitGrowth φ) : CutMeasure X :=
  CutMeasure.budgetedSum rayBudget12 (row em ray φ hφ α hα hαφ hunbounded)
    (row_bound em ray φ hφ α hα hαφ hunbounded)

private theorem rayCounterMeasure_total (hunbounded : HasCutUnboundedRationalUnitGrowth φ) :
    (rayCounterMeasure em ray φ hφ α hα hαφ hunbounded).total = 1 := by
  rw [rayCounterMeasure,CutMeasure.budgetedSum_total _ _ _
    (row_total em ray φ hφ α hα hαφ hunbounded),rayBudget12_sum]

variable (hRay : IsCutUnitRationalRay d ray)

include hRay in
private theorem nearDist (t : Q) (ht : 0 ≤ t) : d.dist (rone ray) (farPoint ray t ht) = q t := by
  change d.dist (ray ⟨1,by decide⟩) (ray ⟨t+1,add_nonneg ht (by decide)⟩) = _
  rw [hRay _ _ (show (1 : Q) ≤ t+1 from le_add_of_nonneg_left ht)]
  change q (t+1-1) = q t
  rw [add_sub_cancel_right]
include hRay in
private theorem farDist (t : Q) (ht : 0 ≤ t) : d.dist (rzero ray) (farPoint ray t ht) = q (t+1) := by
  change d.dist (ray ⟨0,le_rfl⟩) (ray ⟨t+1,add_nonneg ht (by decide)⟩) = _
  rw [hRay _ _ (show (0 : Q) ≤ t+1 from add_nonneg ht (by decide))]
  change q (t+1-0) = _
  rw [sub_zero]

include hRay in
private theorem row_near_bound (hunbounded : HasCutUnboundedRationalUnitGrowth φ)
    (n : ℕ) (s : CutSimpleFunction X) (hs : Minorant (fun y => φ (d.dist (rone ray) y)) s) :
    s.integral (row em ray φ hφ α hα hαφ hunbounded n) ≤ q (allocation12 n)*q α := by
  obtain ⟨j,hj,_⟩ := firstGoodCode_unique em φ α hα hunbounded n
  let t := cutRayRational j
  let ht : 0 ≤ t := hj.1.1
  rw [row_eq em ray φ hφ α hα hαφ hunbounded n j hj,rowMeasure,s.integral_cutFiniteAtomicMeasure]
  have hMono := cutFiniteAtomicExpectation_mono (rowAtoms ray φ hφ α hα hαφ n t ht)
    (fun y => (hs y).2)
  apply hMono.trans
  change rowWeight φ hφ α n t ht*φ (d.dist (rone ray) (farPoint ray t ht))+
    ((q (allocation12 n)-rowWeight φ hφ α n t ht)*φ (d.dist (rone ray) (rone ray))+0) ≤ _
  simp only [nearDist d ray hRay t ht,(d.eq_zero_iff (rone ray) (rone ray)).mpr rfl,hφ.zero,mul_zero,_root_.add_zero]
  calc
    _ ≤ rowWeight φ hφ α n t ht*denominator φ t := cut_mul_le_mul_left
      (le_add_of_nonneg_left hφ.positiveAtOne.nonneg) (rowWeight_nonneg φ hφ α hα n t ht)
    _ = _ := rowWeight_mul φ hφ α n t ht

include hRay in
private theorem rayCounterMeasure_finite (hunbounded : HasCutUnboundedRationalUnitGrowth φ) :
    FiniteAt (rayCounterMeasure em ray φ hφ α hα hαφ hunbounded) d φ (rone ray) := by
  let μ := row em ray φ hφ α hα hαφ hunbounded
  apply hasFiniteValue_budgetedSum_of_prefix rayBudget12 μ
    (row_bound em ray φ hφ α hα hαφ hunbounded) (B := q α)
  intro n s hs
  rw [s.integral_seriesPrefix]
  have hb (j : ℕ) : s.integral (μ j) ≤ q α*q (allocation12 j) := by
    rw [mul_comm]
    exact row_near_bound em d ray φ hφ α hα hαφ hRay hunbounded j s hs
  have hSum (n : ℕ) : partialSum (fun j => q α*q (allocation12 j)) n =
      q α*partialSum (fun j => q (allocation12 j)) n := by
    induction n with
    | zero => exact (mul_zero _).symm
    | succ n ih => rw [partialSum,partialSum,ih,mul_add]
  calc
    _ ≤ partialSum (fun j => q α*q (allocation12 j)) n := CutPositiveSeries.partialSum_le_of_pointwise hb n
    _ = q α*partialSum (fun j => q (allocation12 j)) n := hSum n
    _ ≤ q α*1 := cut_mul_le_mul_left (by
      rw [allocation12_prefix]
      exact sub_le_self _ (ofBase_le_iff.mpr (natReciprocal_pos n).le)) (ofBase_le_iff.mpr hα.le)
    _ = _ := mul_one _

include hRay in
private theorem rayCounterMeasure_infinite (hunbounded : HasCutUnboundedRationalUnitGrowth φ)
    (hSingle : ∀ x : X, MeasurableSet ({x} : Set X)) :
    ¬ FiniteAt (rayCounterMeasure em ray φ hφ α hα hαφ hunbounded) d φ (rzero ray) := by
  rintro ⟨B,hB⟩
  obtain ⟨b,hb,hBb⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge B
  obtain ⟨n,hn⟩ := Archimedean.arch (b+1) (by decide : (0 : Q) < 1)
  have hbn : b+1 ≤ (n : Q) := by simpa only [nsmul_one] using hn
  obtain ⟨j,hj,_⟩ := firstGoodCode_unique em φ α hα hunbounded n
  let t := cutRayRational j
  let ht : 0 ≤ t := hj.1.1
  let x := farPoint ray t ht
  let g (y : X) := φ (d.dist (rzero ray) y)
  have hg (y : X) : 0 ≤ g y := hφ.nonnegative _ (d.nonnegative _ _)
  let s := CutSimpleFunction.relationalIndicator em ({x} : Set X) (hSingle x) (g x)
  have hs : Minorant g s := by
    intro y
    rcases em (y = x) with h | h
    · subst y
      have he : s.toFun x = g x := CutSimpleFunction.relationalIndicator_mem em _ _ _ rfl
      rw [he]
      exact ⟨hg x,le_rfl⟩
    · have he : s.toFun y = 0 := CutSimpleFunction.relationalIndicator_not_mem em _ _ _ h
      rw [he]
      exact ⟨le_rfl,hg y⟩
  let μ := row em ray φ hφ α hα hαφ hunbounded
  have hComp : s.integral (μ n) ≤ s.integral (rayCounterMeasure em ray φ hφ α hα hαφ hunbounded) := by
    have H := s.integral_seriesPrefix_le_budgetedSum rayBudget12 μ
      (row_bound em ray φ hφ α hα hαφ hunbounded) (fun y => (hs y).1) (n+1)
    rw [s.integral_seriesPrefix,partialSum] at H
    have h0 := CutPositiveSeries.partialSum_mono_of_nonnegative
      (fun i => s.integral_nonnegative12 (μ i) (fun y => (hs y).1)) (Nat.zero_le n)
    exact (le_add_of_nonneg_left h0).trans H
  have hG : q (target12 α n)*denominator φ t ≤ φ (q (t+1)) := hj.1.2
  have hW : q (((n+1 : ℕ) : Q)) ≤ rowWeight φ hφ α n t ht*g x := by
    have hMul := cut_mul_le_mul_left hG (rowWeight_nonneg φ hφ α hα n t ht)
    have he : rowWeight φ hφ α n t ht*(q (target12 α n)*denominator φ t) = q (((n+1 : ℕ) : Q)) := by
      calc
        _ = q (target12 α n)*(rowWeight φ hφ α n t ht*denominator φ t) := by ring
        _ = q (target12 α n)*(q (allocation12 n)*q α) := by rw [rowWeight_mul]
        _ = _ := by
          rw [← ofBase_mul,← ofBase_mul,target12,
            fieldRatio_mul_cancel _ _ (mul_pos (rayAllocation12_pos n) hα).ne']
    rw [he] at hMul
    change _ ≤ rowWeight φ hφ α n t ht*φ (d.dist (rzero ray) (farPoint ray t ht))
    rw [farDist d ray hRay t ht]
    exact hMul
  have hLower : rowWeight φ hφ α n t ht*g x ≤ s.integral (μ n) := by
    change _ ≤ s.integral (row em ray φ hφ α hα hαφ hunbounded n)
    rw [row_eq em ray φ hφ α hα hαφ hunbounded n j hj,rowMeasure,s.integral_cutFiniteAtomicMeasure]
    change _ ≤ rowWeight φ hφ α n t ht*s.toFun x+
      ((q (allocation12 n)-rowWeight φ hφ α n t ht)*s.toFun (rone ray)+0)
    rw [show s.toFun x = g x from CutSimpleFunction.relationalIndicator_mem em _ _ _ rfl,_root_.add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr
      (rowWeight_le φ hφ α hαφ n t ht)) (hs _).1)
  have hContr := hW.trans (hLower.trans (hComp.trans (hB s hs)))
  have hQ : ((n+1 : ℕ) : Q) ≤ b := ofBase_le_iff.mp (hContr.trans hBb)
  have hn' : (n : Q) ≤ ((n+1 : ℕ) : Q) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact le_add_of_nonneg_right (by decide)
  exact (not_le_of_gt (lt_add_of_pos_right b ConstructiveRational.zero_lt_fraction_one))
    (hbn.trans (hn'.trans hQ))

end Row

/-- The counterexample uses an actual countably additive probability, not
an abstract atomic lower moment. The supplied ray remains essential to
this statement; its unrestricted geometric construction is not assumed. -/
theorem exists_probability_finite_not_everywhere_on_ray
    (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X)
    (ray : {t : Q // 0 ≤ t} → X) (hRay : IsCutUnitRationalRay d ray)
    (hSingle : ∀ x : X, MeasurableSet ({x} : Set X))
    (φ : C → C) (hφ : AdmissibleLoss φ) (hNo : ¬ HasFiniteCutStepGrowth φ 1) :
    ∃ μ : CutMeasure X, μ.total = 1 ∧ FiniteSomewhere μ d φ ∧ ¬ (∀ x, FiniteAt μ d φ x) := by
  obtain ⟨α,hα,hLower⟩ := hφ.positiveAtOne
  have hαφ := ofBase_le_of_lower hLower
  have hunbounded := unboundedRationalGrowth_of_not_finite em hφ hNo
  let μ := rayCounterMeasure em ray φ hφ α hα hαφ hunbounded
  exact ⟨μ,rayCounterMeasure_total em ray φ hφ α hα hαφ hunbounded,
    ⟨rone ray,rayCounterMeasure_finite em d ray φ hφ α hα hαφ hRay hunbounded⟩,
    fun h => rayCounterMeasure_infinite em d ray φ hφ α hα hαφ hRay hunbounded hSingle (h (rzero ray))⟩

/-- Necessity of finite growth on any native metric space with a supplied
unit rational ray and measurable singletons. -/
theorem lemFinite_converse_on_ray
    (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X)
    (ray : {t : Q // 0 ≤ t} → X) (hRay : IsCutUnitRationalRay d ray)
    (hSingle : ∀ x : X, MeasurableSet ({x} : Set X))
    (φ : C → C) (hφ : AdmissibleLoss φ)
    (hAll : ∀ μ : CutMeasure X, μ.total = 1 → FiniteSomewhere μ d φ → ∀ x, FiniteAt μ d φ x) :
    FiniteGrowthLoss φ := by
  refine ⟨hφ,?_⟩
  rcases em (HasFiniteCutStepGrowth φ 1) with h | h
  · exact h
  · obtain ⟨μ,hμ,hSome,hNot⟩ := exists_probability_finite_not_everywhere_on_ray em d ray hRay hSingle φ hφ h
    exact (hNot (hAll μ hμ hSome)).elim

/-- On the generated Borel sigma algebra the singleton premise is derived. -/
theorem lemFinite_converse_on_Borel_ray (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (ray : {t : Q // 0 ≤ t} → X) (hRay : IsCutUnitRationalRay d ray)
    (φ : C → C) (hφ : AdmissibleLoss φ) :
    letI : MeasurableSpace X := cutBorelSpace d
    (∀ μ : CutMeasure X, μ.total = 1 → FiniteSomewhere μ d φ → ∀ x, FiniteAt μ d φ x) →
      FiniteGrowthLoss φ := by
  letI : MeasurableSpace X := cutBorelSpace d
  exact lemFinite_converse_on_ray em d ray hRay (cutBorel_measurable_singleton d em) φ hφ

end PhiMeans.ChoiceFree.PHI1
