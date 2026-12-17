module

public import PHI1Paper.ChebyshevIntegral

@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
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

variable {X : Type u} [MeasurableSpace X]

private theorem one_pos : HasPositiveLowerBound (1 : C) :=
  ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one

private theorem positive_nat_upper (a : C) : ∃ n : ℕ, a ≤ q ((n+1 : ℕ) : Q) := by
  obtain ⟨b,_,hab⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge a
  obtain ⟨n,hn⟩ := Archimedean.arch b ConstructiveRational.zero_lt_fraction_one
  change b ≤ n • (1 : Q) at hn
  refine ⟨n,hab.trans (ofBase_le_iff.mpr ?_)⟩
  calc
    b ≤ (n : Q) := by simpa only [nsmul_one] using hn
    _ ≤ ((n+1 : ℕ) : Q) := by
      rw [Nat.cast_succ]
      exact le_add_of_nonneg_right ConstructiveRational.zero_lt_fraction_one.le

private theorem natSucc_nonneg (n : ℕ) : (0 : C) ≤ q ((n+1 : ℕ) : Q) := by
  apply ofBase_le_iff.mpr
  have h : ∀ k : ℕ, (0 : Q) ≤ (k : Q) := by
    intro k
    induction k with
    | zero => rw [Nat.cast_zero]
    | succ k ih => rw [Nat.cast_succ]; exact _root_.add_nonneg ih ConstructiveRational.zero_lt_fraction_one.le
  exact h _

/-- All population support-radius functions have the same unit modulus. -/
theorem chebyshev_radius_modulus (d : DistanceData C X) {K A : Set X}
    (hK : K.Nonempty) (hNet : HasFiniteDistanceNets d K) :
    CutUniformScalarModulus d A (supportRadius d hK hNet) := by
  intro ε hε
  exact ⟨ε,hε,fun x _ y _ hxy => (supportRadius_le_add_dist d hK hNet x y).trans
    (BracketedReal.add_le_add le_rfl hxy)⟩

/-- On any compact domain the actual power objectives have a uniform
modulus in their centre. The exponent is fixed in this lemma. -/
theorem chebyshev_power_modulus (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    {K A : Set X} (hK : K.Nonempty) (hNet : HasFiniteDistanceNets d K)
    (hKc : HasFiniteCutOpenSubcovers.{u,u} d K)
    (hAc : HasFiniteCutOpenSubcovers.{u,u} d A)
    (hMeas : MeasurableSet K) (hNull : μ.value Kᶜ hMeas.compl = 0)
    (p : C) (hp : 1 ≤ p) :
    CutUniformScalarModulus d A (chebyshev_powerObjective em μ d hK hNet hMeas hNull p hp) := by
  have hKne := hK
  obtain ⟨z,hz⟩ := hKne
  obtain ⟨m,hm⟩ := compact_exists_integer_bound d hKc z
  obtain ⟨n,hn⟩ := compact_exists_integer_bound d hAc z
  let B := q (m : Q)+q (n : Q)
  have hB (x : X) (hx : x ∈ A) (y : X) (hy : y ∈ K) : d.dist x y ≤ B := by
    calc
      d.dist x y ≤ d.dist x z+d.dist z y := d.triangle x z y
      _ ≤ q (n : Q)+q (m : Q) := BracketedReal.add_le_add
        ((d.symmetric x z).trans_le (hn x hx)) (hm y hy)
      _ = B := _root_.add_comm _ _
  have hNat : ∀ k : ℕ, (0 : Q) ≤ (k : Q) := by
    intro k
    induction k with
    | zero => rw [Nat.cast_zero]
    | succ k ih => rw [Nat.cast_succ]; exact _root_.add_nonneg ih ConstructiveRational.zero_lt_fraction_one.le
  have hB0 : 0 ≤ B := _root_.add_nonneg (ofBase_le_iff.mpr (hNat m)) (ofBase_le_iff.mpr (hNat n))
  obtain ⟨L,hL,hLip⟩ := chebyshev_power_localLipschitz p hp B hB0
  intro ε hε
  obtain ⟨δ,hδ,hTol⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance L hε
  refine ⟨δ,hδ,fun x hx x' hx' hxx' => ?_⟩
  have hDom (y : X) (hy : y ∈ K) :
      cutNonnegativePower p hp (d.dist x y) ≤ cutNonnegativePower p hp (d.dist x' y)+q ε := by
    have hD : cutDistanceData.dist (d.dist x y) (d.dist x' y) ≤ q δ := by
      apply (cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hδ.le)).mpr
      constructor
      · exact (d.triangle x x' y).trans
          ((BracketedReal.add_le_add hxx' le_rfl).trans_eq (_root_.add_comm _ _))
      · exact (d.triangle x' x y).trans
          ((BracketedReal.add_le_add ((d.symmetric x' x).trans_le hxx') le_rfl).trans_eq (_root_.add_comm _ _))
    have hF := (hLip (d.dist x y) (d.dist x' y) (d.nonnegative _ _) (hB x hx y hy)
      (d.nonnegative _ _) (hB x' hx' y hy)).trans
      ((mul_le_mul_of_nonneg_left hD hL).trans
        ((mul_le_mul_of_nonneg_right (le_cutAbs L) (ofBase_le_iff.mpr hδ.le)).trans hTol))
    exact ((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mp hF).1
  have H := support_finiteValue_le_add em μ hMeas hNull
    (fun y => cutNonnegativePower_nonneg p hp (d.dist x y))
    (fun y => cutNonnegativePower_nonneg p hp (d.dist x' y))
    (chebyshev_power_finite em μ d hK hNet hMeas hNull p hp x)
    (chebyshev_power_finite em μ d hK hNet hMeas hNull p hp x')
    (ofBase_le_iff.mpr hε.le) hDom
  rw [hProb,mul_one] at H
  exact H

/-- Positive exponents reflect order of positive rational bases. -/
private theorem rational_power_reflect (p : C) (hp : 1 ≤ p) {a b : Q}
    (ha : 0 < a) (hb : 0 < b)
    (h : cutNonnegativePower p hp (q a) ≤ cutNonnegativePower p hp (q b)) : a ≤ b := by
  let A : PositiveCut := ⟨q a,ofBase_hasPositiveLowerBound ha⟩
  let B : PositiveCut := ⟨q b,ofBase_hasPositiveLowerBound hb⟩
  have h' : (cutPower A p).1 ≤ (cutPower B p).1 := by
    rw [← cutNonnegativePower_eq_of_positive p hp A,← cutNonnegativePower_eq_of_positive p hp B]
    exact h
  exact ofBase_le_iff.mp (le_of_cutPower_le_of_positive_exp (one_pos.mono hp) h')

/-- A common compact ball contains both the radius sublevel and every
power sublevel at the supplied anchor, even at small real exponents. -/
theorem chebyshev_common_trap (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    {K : Set X} (hK : K.Nonempty) (hNet : HasFiniteDistanceNets d K)
    (hMeas : MeasurableSet K) (hNull : μ.value Kᶜ hMeas.compl = 0) (z : X) :
    ∃ n : ℕ, z ∈ cutIntegerClosedBall d z n ∧
      (∀ x, supportRadius d hK hNet x ≤ supportRadius d hK hNet z →
        x ∈ cutIntegerClosedBall d z n) ∧
      ∀ p : C, ∀ hp : 1 ≤ p, ∀ x,
        chebyshev_powerObjective em μ d hK hNet hMeas hNull p hp x ≤
        chebyshev_powerObjective em μ d hK hNet hMeas hNull p hp z →
        x ∈ cutIntegerClosedBall d z n := by
  obtain ⟨B,hB,hR⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge (supportRadius d hK hNet z)
  obtain ⟨n,hn⟩ := positive_nat_upper (q B+q B)
  have hz : z ∈ cutIntegerClosedBall d z n := by
    change d.dist z z ≤ q ((n+1 : ℕ) : Q)
    rw [(d.eq_zero_iff z z).mpr rfl]
    exact natSucc_nonneg n
  refine ⟨n,hz,?_,?_⟩
  · intro x hx
    have hKne := hK
    obtain ⟨y,hy⟩ := hKne
    change d.dist z x ≤ q ((n+1 : ℕ) : Q)
    exact (d.triangle z y x).trans ((BracketedReal.add_le_add
      (((supportRadius_isLUB d hK hNet z).1 ⟨y,hy,rfl⟩).trans hR)
      ((d.symmetric y x).trans_le (((supportRadius_isLUB d hK hNet x).1 ⟨y,hy,rfl⟩).trans (hx.trans hR)))).trans hn)
  · intro p hp x hx
    change d.dist z x ≤ q ((n+1 : ℕ) : Q)
    apply BracketedReal.le_of_not_not_le
    intro hFar
    have hNot : ¬ d.dist z x ≤ q B+q B := fun h => hFar (h.trans hn)
    obtain ⟨δ,hδ,hGap⟩ := exists_positive_cut_gap_of_not_le_of_em em hNot
    have hLow (y : X) (hy : y ∈ K) : q (B+δ) ≤ d.dist x y := by
      have hyz := ((supportRadius_isLUB d hK hNet z).1 ⟨y,hy,rfl⟩).trans hR
      have h := hGap.trans ((d.triangle z y x).trans
        (BracketedReal.add_le_add hyz ((d.symmetric y x).le)))
      apply le_of_add_le_add_left (a := q B)
      rw [ofBase_add]
      calc
        q B+(q B+q δ) = q B+q B+q δ := by ring
        _ ≤ q B+d.dist x y := h
    have hMass := μ.value_add_compl hMeas (fun y => em (y ∈ K))
    rw [hNull,_root_.add_zero,hProb] at hMass
    have hL := chebyshev_powerObjective_lower em μ d hK hNet hMeas hNull p hp x K hMeas hLow
    rw [hMass,mul_one] at hL
    have hU := chebyshev_powerObjective_upper em μ hProb d hK hNet hMeas hNull p hp z hR
    have h := rational_power_reflect p hp (add_pos hB hδ) hB (hL.trans (hx.trans hU))
    exact (not_le_of_gt (lt_add_of_pos_right B hδ)) h

/-- Global radius and power minimizers are nonempty compact sets. -/
theorem chebyshev_argmin_attainment (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X) (hProper : ProperMetric d)
    {K : Set X} (hK : K.Nonempty) (hNet : HasFiniteDistanceNets d K)
    (hKc : HasFiniteCutOpenSubcovers.{u,u} d K)
    (hMeas : MeasurableSet K) (hNull : μ.value Kᶜ hMeas.compl = 0) :
    (cutArgminSet (supportRadius d hK hNet) univ).Nonempty ∧
    HasFiniteCutOpenSubcovers.{u,u} d (cutArgminSet (supportRadius d hK hNet) univ) ∧
    ∀ p : C, ∀ hp : 1 ≤ p,
      (radialMinimizers μ d (cutNonnegativePower p hp)).Nonempty ∧
      HasFiniteCutOpenSubcovers.{u,u} d (radialMinimizers μ d (cutNonnegativePower p hp)) := by
  have hKne := hK
  obtain ⟨z,_⟩ := hKne
  obtain ⟨n,hz,hTrapR,hTrapP⟩ := chebyshev_common_trap em μ hProb d hK hNet hMeas hNull z
  have hR := cutArgminSet_univ_nonempty_compact_of_sublevelTrap_of_em d (hProper z n)
    (chebyshev_radius_modulus d hK hNet) em z hz hTrapR
  refine ⟨hR.1,hR.2,fun p hp => ?_⟩
  rw [radialMinimizers_eq_finiteArgmin em μ d (cutNonnegativePower p hp)
    (fun t _ => cutNonnegativePower_nonneg p hp t)
    (chebyshev_power_finite em μ d hK hNet hMeas hNull p hp)]
  exact cutArgminSet_univ_nonempty_compact_of_sublevelTrap_of_em d (hProper z n)
    (chebyshev_power_modulus em μ hProb d hK hNet hKc (hProper z n) hMeas hNull p hp)
    em z hz (hTrapP p hp)

/-- The actual native Chebyshev centre set of the metric support. -/
def chebyshevMeanSet (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : CutBorelMeasurable d) (hProper : ProperMetric d)
    (hKc : HasFiniteCutOpenSubcovers.{u,u} d (cutMeasureSupport d μ)) : Set X :=
  cutArgminSet (supportRadius d (chebyshev_support_facts em μ hProb d hBorel hProper).1
    (chebyshev_finiteNets d hKc)) univ

/-- Quantified convergence for every real exponent beyond one integer threshold.
No sequence of minimizers is formed. -/
theorem chebyshev_near (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : CutBorelMeasurable d) (hProper : ProperMetric d)
    (hKc : HasFiniteCutOpenSubcovers.{u,u} d (cutMeasureSupport d μ))
    (ε : Q) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ p : C, ∀ hp : 1 ≤ p, (N : C) ≤ p →
      ∀ x ∈ radialMinimizers μ d (cutNonnegativePower p hp),
        ∃ y ∈ chebyshevMeanSet em μ hProb d hBorel hProper hKc, d.dist x y ≤ q ε := by
  let hK := (chebyshev_support_facts em μ hProb d hBorel hProper).1
  let hNull := (chebyshev_support_facts em μ hProb d hBorel hProper).2
  let hNet := chebyshev_finiteNets d hKc
  let hMeas := measurableSet_cutMeasureSupport d μ hBorel
  let R := supportRadius d hK hNet
  have hKne := hK
  obtain ⟨z,_⟩ := hKne
  obtain ⟨n,hz,hTrapR,hTrapP⟩ := chebyshev_common_trap em μ hProb d hK hNet hMeas hNull z
  let A := cutIntegerClosedBall d z n
  have hAc := hProper z n
  have hMod := chebyshev_radius_modulus (A := A) d hK hNet
  obtain ⟨m,hm⟩ := cutArgminSet_nonempty_of_compact_of_em d hAc ⟨z,hz⟩ hMod em
  have hEq : cutArgminSet R univ = cutArgminSet R A :=
    cutArgminSet_univ_eq_of_sublevelTrap em z hz hTrapR
  obtain ⟨δ,hδ,hSep⟩ := cutArgmin_uniform_separation_of_compact_of_em d hAc ⟨z,hz⟩ hMod em ε hε
  obtain ⟨t,ht,htδ⟩ := UniformSimpleApproximation.exists_rational_half hδ
  obtain ⟨N,hN⟩ := chebyshev_eventually_radius_compare em μ hProb d hBorel hK hNet hNull m ht
  refine ⟨N,fun p hp hpN x hx => ?_⟩
  have hx' : x ∈ cutArgminSet (chebyshev_powerObjective em μ d hK hNet hMeas hNull p hp) univ := by
    unfold chebyshev_powerObjective
    rw [← radialMinimizers_eq_finiteArgmin em μ d (cutNonnegativePower p hp)
      (fun t _ => cutNonnegativePower_nonneg p hp t)
      (chebyshev_power_finite em μ d hK hNet hMeas hNull p hp)]
    exact hx
  have hxA : x ∈ A := hTrapP p hp x (hx'.2 z trivial)
  have hClose := hN p hp hpN x (hx'.2 m trivial)
  apply (em (∃ y ∈ chebyshevMeanSet em μ hProb d hBorel hProper hKc, d.dist x y ≤ q ε)).elim id
  intro hNo
  have hAway (y : X) (hy : y ∈ cutArgminSet R A) : q ε ≤ d.dist x y := by
    apply FiniteMeasurablePartition.cut_le_of_not_ge
    intro hxy
    exact hNo ⟨y,by change y ∈ cutArgminSet R univ; rw [hEq]; exact hy,hxy⟩
  have hGap := (hSep m hm x hxA hAway).trans hClose
  have hGap' : R m+q (t+t) ≤ R m+q t := by rw [htδ]; exact hGap
  rw [ofBase_add,← _root_.add_assoc] at hGap'
  exact (cut_positive_gap_irrefl ht hGap').elim

/-- Actual Hausdorff distance at every p >= 1, with all compactness
witnesses proved from the original support hypotheses. -/
def chebyshevHausdorff (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : CutBorelMeasurable d) (hProper : ProperMetric d)
    (hKc : HasFiniteCutOpenSubcovers.{u,u} d (cutMeasureSupport d μ)) (p : C) (hp : 1 ≤ p) : C :=
  let hK := (chebyshev_support_facts em μ hProb d hBorel hProper).1
  let hNull := (chebyshev_support_facts em μ hProb d hBorel hProper).2
  let hAtt := chebyshev_argmin_attainment em μ hProb d hProper hK (chebyshev_finiteNets d hKc)
    hKc (measurableSet_cutMeasureSupport d μ hBorel) hNull
  oneSidedHausdorff em d (radialMinimizers μ d (cutNonnegativePower p hp))
    (chebyshevMeanSet em μ hProb d hBorel hProper hKc)
    (hAtt.2.2 p hp).1 (hAtt.2.2 p hp).2 hAtt.1

/-- PHI1 `chebyshev`: actual finite one-sided Hausdorff convergence,
quantified over all real p >= 1 rather than over a sequence of exponents. -/
theorem chebyshev (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : CutBorelMeasurable d) (hProper : ProperMetric d)
    (hKc : HasFiniteCutOpenSubcovers.{u,u} d (cutMeasureSupport d μ)) :
    ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ p : C, ∀ hp : 1 ≤ p, (N : C) ≤ p →
      0 ≤ chebyshevHausdorff em μ hProb d hBorel hProper hKc p hp ∧
      chebyshevHausdorff em μ hProb d hBorel hProper hKc p hp ≤ q ε := by
  intro ε hε
  obtain ⟨N,hN⟩ := chebyshev_near em μ hProb d hBorel hProper hKc ε hε
  refine ⟨N,fun p hp hpN => ?_⟩
  unfold chebyshevHausdorff
  dsimp only
  exact ⟨oneSidedHausdorff_nonnegative em d _ _ _ _ _,
    oneSidedHausdorff_le_of_near em d _ _ _ _ _ (hN p hp hpN)⟩

end PhiMeans.ChoiceFree.PHI1
