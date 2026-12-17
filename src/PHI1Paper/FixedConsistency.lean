module

public import PHI1Paper.ArticleSamplingCore
public import PHI1Paper.UniformRadial
public import PHI1Paper.RadialConsistency

@[expose] public section

/-! # PHI1 continuation 06: fixed-loss uniform convergence and consistency

Source candidate; kernel replay and strict axiom audit required.
The supplied complete sampling measure is the convention stated in the
choice-free manuscript (paragraph preceding the main results). Compact
nets are existential at one accuracy only. All other assumptions are
those of the article's native finite-integral setting. In particular no
net sequence, selection of minimizers, common modulus, common localization
radius, or unbounded integral representation is supplied.
-/

namespace PhiMeans.ChoiceFree.PHI1

open Set BracketedReal ExtendedCutIntegral PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u v
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

private theorem fixed_one_nonnegative : (0 : C) ≤ 1 :=
  ofBase_le_iff.mpr ConstructiveRational.zero_lt_fraction_one.le

private theorem fixed_nat_nonnegative (n : ℕ) : (0 : C) ≤ q (n : Q) := by
  apply ofBase_le_iff.mpr
  induction n with
  | zero => rw [Nat.cast_zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    exact _root_.add_nonneg ih ConstructiveRational.zero_lt_fraction_one.le

private theorem fixed_natCast_mono : Monotone (fun n : ℕ => (n : Q)) := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step k _ ih =>
    apply ih.trans
    change (k : Q) ≤ (k.succ : Q)
    rw [Nat.cast_succ]
    exact le_add_of_nonneg_right ConstructiveRational.zero_lt_fraction_one.le

private theorem fixed_exists_nat_bound (a : C) : ∃ n : ℕ, a ≤ q (n : Q) := by
  obtain ⟨b, _, hab⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge a
  obtain ⟨n, hn⟩ := Archimedean.arch b ConstructiveRational.zero_lt_fraction_one
  change b ≤ n • (1 : Q) at hn
  change b ≤ n • (1 : Q) at hn
  exact ⟨n, hab.trans (ofBase_le_iff.mpr (by simpa only [nsmul_one] using hn))⟩

variable {X : Type u} {Ω : Type v} [MeasurableSpace X] [MeasurableSpace Ω]

private theorem fixed_eventually_anchor_bound {a : ℕ → C} {m : C} (h : CutConvergesTo a m) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < n ∧ a n ≤ m+1 := by
  obtain ⟨N,hN⟩ := cutConvergesTo_iff_dist.mp h 1 ConstructiveRational.zero_lt_fraction_one
  refine ⟨max N 1,fun n hn => ⟨(le_max_right _ _).trans hn,?_⟩⟩
  exact ((cutDistanceData_dist_le_iff fixed_one_nonnegative).mp (hN n ((le_max_left _ _).trans hn))).1

/-- The anchor law gives an eventual empirical oscillation bound uniform in
the entire bounded set of centres. The radius is chosen before the outcome
and the sample size. -/
theorem eventual_empirical_modulus (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (hBorel : BorelCompatible d)
    (φ : C → C) (hφ : FiniteGrowthLoss φ) (T : ℕ → Ω → X)
    (z : X) {K : Set X} (R : ℕ) (hK : ∀ x ∈ K, d.dist z x ≤ q (R : Q))
    (M : C) (hM : 0 ≤ M) {E : Set Ω}
    (hAnchor : ∀ ω ∉ E, ∃ N : ℕ, ∀ n ≥ N, 0 < n ∧
      cutEmpiricalRadialCost d φ (fun i => T i ω) n z ≤ M) :
    ∀ η : Q, 0 < η → ∃ r : Q, 0 < r ∧ ∀ ω ∉ E, ∃ N : ℕ,
      ∀ n ≥ N, ∀ x ∈ K, ∀ y ∈ K, d.dist x y ≤ q r →
        cutDistanceData.dist (cutEmpiricalRadialCost d φ (fun i => T i ω) n x)
          (cutEmpiricalRadialCost d φ (fun i => T i ω) n y) ≤ q η := by
  obtain ⟨G,hG,hStep⟩ := hφ.growth
  have hG₀ : 0 ≤ G := fixed_one_nonnegative.trans hG
  have hφ₁ : 0 ≤ φ 1 := hφ.admissible.nonnegative 1 fixed_one_nonnegative
  let B := G^R*(M+q (R : Q)*φ 1)
  let L := G*φ 1+(G-1)*B
  have hB : 0 ≤ B := mul_nonneg (pow_nonneg hG₀ R)
    (_root_.add_nonneg hM (mul_nonneg (fixed_nat_nonnegative R) hφ₁))
  have hL : 0 ≤ L := _root_.add_nonneg (mul_nonneg hG₀ hφ₁)
    (mul_nonneg (sub_nonneg.mpr hG) hB)
  intro η hη
  obtain ⟨δ,hδ,hTol⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance L hη
  let r := min δ 1
  refine ⟨r,lt_min hδ ConstructiveRational.zero_lt_fraction_one,fun ω hω => ?_⟩
  obtain ⟨N,hN⟩ := hAnchor ω hω
  let S := fun i => T i ω
  have hBound (n : ℕ) (hn : N ≤ n) (x : X) (hx : x ∈ K) :
      cutEmpiricalRadialCost d φ S n x ≤ B :=
    (empirical_growth_bound em d hBorel φ hφ.admissible hG hStep S (hN n hn).1
      z x R (hK x hx)).trans
      (mul_le_mul_of_nonneg_left (BracketedReal.add_le_add (hN n hn).2 le_rfl) (pow_nonneg hG₀ R))
  refine ⟨N,fun n hn x hx y hy hxy => ?_⟩
  have hOne : d.dist x y ≤ 1 := hxy.trans (ofBase_le_iff.mpr (min_le_right δ 1))
  have hD : d.dist x y ≤ q δ := hxy.trans (ofBase_le_iff.mpr (min_le_left δ 1))
  exact (empirical_dist_le_of_upperBound em d hBorel φ hφ.admissible hG hStep S (hN n hn).1
    x y (hBound n hn x hx) (hBound n hn y hy) hOne).trans (by
      change d.dist x y*L ≤ q η
      rw [mul_comm (d.dist x y) L]
      exact (mul_le_mul_of_nonneg_left hD hL).trans
        ((mul_le_mul_of_nonneg_right (le_cutAbs L) (ofBase_le_iff.mpr hδ.le)).trans hTol))

/-- The manuscript's compactGC, using the supplied complete sample space
convention. It holds for arbitrary compact K, not just integer balls, and
uses only the actual finite lower integrals and pointwise strong law. -/
theorem compactGC_of_complete (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (hComplete : MeasureUniqueness.IsCompleteCutMeasure ν)
    (d : DistanceData C X) (hBorel : BorelCompatible d)
    (φ : C → C) (hφ : FiniteGrowthLoss φ) (hFin : ∀ x, FiniteAt μ d φ x)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j))
    {K : Set X} (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) (z : X) :
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, CutUniformConvergenceOn K
        (fun n => cutEmpiricalRadialCost d φ (fun i => T i ω) n)
        (finiteObjective em μ d φ hφ.admissible hFin) := by
  let F := finiteObjective em μ d φ hφ.admissible hFin
  let G (n : ℕ) (ω : Ω) := cutEmpiricalRadialCost d φ (fun i => T i ω) n
  have hpoint (x : X) (_ : x ∈ K) := radial_pointLaw em μ ν hProb d hBorel
    φ hφ.admissible hFin T hT hMap hind x
  obtain ⟨R,hR⟩ := compact_exists_integer_bound d hCompact z
  obtain ⟨E,hE,hZero,hGood⟩ := radial_pointLaw em μ ν hProb d hBorel
    φ hφ.admissible hFin T hT hMap hind z
  let M := F z+1
  have hM : 0 ≤ M := _root_.add_nonneg
    (finiteRadialObjective_nonnegative em μ d φ hφ.admissible.nonnegative hFin z) fixed_one_nonnegative
  have hAnchor (ω : Ω) (hω : ω ∉ E) :
      ∃ N : ℕ, ∀ n ≥ N, 0 < n ∧ G n ω z ≤ M := fixed_eventually_anchor_bound (hGood ω hω)
  have hEmpMod := eventual_empirical_modulus em d hBorel φ hφ T z R hR M hM hAnchor
  obtain ⟨a,ha,hStep⟩ := hφ.growth
  have hPopMod : CutUniformScalarModulus d K F :=
    finiteRadialObjective_uniformScalarModulus_of_bounded em μ d φ hφ.admissible.convex
      hφ.admissible.nonnegative (hφ.admissible.monotone em) ha hStep hFin z R hR
  apply MeasureUniqueness.uniform_cut_limit_of_finiteApproximation_of_complete
    em ν hComplete (active := K) (F := G) (limit := F) hpoint
  intro η hη
  obtain ⟨r,hr,hEmp⟩ := hEmpMod η hη
  obtain ⟨s,hs,hPop⟩ := hPopMod η hη
  obtain ⟨L,hL⟩ := compact_exists_finite_net d hCompact (lt_min hr hs)
  refine ⟨L,E,hE,hZero,fun ω hω => ?_⟩
  obtain ⟨N,hN⟩ := hEmp ω hω
  refine ⟨N,fun n hn x hx => ?_⟩
  obtain ⟨t,ht,hxt⟩ := hL x hx
  have hxr := hxt.trans (ofBase_le_iff.mpr (min_le_left r s))
  have hxs := hxt.trans (ofBase_le_iff.mpr (min_le_right r s))
  refine ⟨t,ht,hN n hn x hx t.val t.property hxr,?_⟩
  exact (cutDistanceData.symmetric _ _).trans_le
    (compact_modulus_dist hη.le hPop hx t.property hxs)

/-- The exact endpoint from finiteness somewhere, with no supplied all-centre
finiteness proof. This proof argument is produced by `lemFinite_forward`. -/
theorem compactGC (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (hComplete : MeasureUniqueness.IsCompleteCutMeasure ν)
    (d : DistanceData C X) (hBorel : BorelCompatible d)
    (φ : C → C) (hφ : FiniteGrowthLoss φ) (hSome : FiniteSomewhere μ d φ)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j))
    {K : Set X} (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) :
    ∃ hFin : ∀ x, FiniteAt μ d φ x,
      ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, CutUniformConvergenceOn K
        (fun n => cutEmpiricalRadialCost d φ (fun i => T i ω) n)
        (finiteObjective em μ d φ hφ.admissible hFin) := by
  obtain ⟨z,hz⟩ := hSome
  let hFin := lemFinite_forward em μ d φ hφ ⟨z,hz⟩
  exact ⟨hFin,compactGC_of_complete em μ ν hProb hComplete d hBorel φ hφ hFin
    T hT hMap hind hCompact z⟩

/-- One bound on two objective values, combined with the integrated midpoint
inequality, traps the centre in the inverse-loss radius. -/
theorem distance_le_of_pair_upper (em : ∀ P : Prop, P ∨ ¬ P)
    (φ : C → C) (hφ : AdmissibleLoss φ) {a b c U : C} (hU : 0 ≤ U)
    (hMid : φ (cutPopulationHalf a)+φ (cutPopulationHalf a) ≤ b+c)
    (hb : b ≤ U) (hc : c ≤ U) :
    a ≤ lossInverse em φ hφ U hU + lossInverse em φ hφ U hU := by
  let r := lossInverse em φ hφ U hU
  have hInv := lossInverse_spec em φ hφ U hU
  have hTwo : HasPositiveLowerBound (1+1 : C) := by
    have Hpos := ofBase_hasPositiveLowerBound (by decide : (0 : Q) < 1+1)
    rwa [ofBase_add] at Hpos
  have hLoss : φ (cutPopulationHalf a) ≤ U := by
    apply le_of_cut_mul_le_mul_right hTwo
    simpa only [mul_add,mul_one] using hMid.trans (BracketedReal.add_le_add hb hc)
  have hHalf : cutPopulationHalf a ≤ r := by
    apply sub_nonpos.mp
    apply cut_le_zero_of_not_hasPositiveLowerBound
    intro hp
    have hp' := hφ.strictlyIncreasing r (cutPopulationHalf a) hInv.1 hp
    have hr : φ r = U := hInv.2
    rw [hr] at hp'
    obtain ⟨e,he,hLower⟩ := hp'
    exact (not_le_of_gt he) (ofBase_le_iff.mp
      ((ofBase_le_of_lower hLower).trans (sub_nonpos.mpr hLoss)))
  exact (cutPopulationHalf_add_self a).symm.trans_le (BracketedReal.add_le_add hHalf hHalf)

/-- Arbitrary fixed-height population and eventual empirical sublevels lie
in one deterministic integer ball. This is stronger than trapping only
exact minimizers, and uses the same scalar anchor strong law. -/
theorem compactTight_level (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (d : DistanceData C X) (hBorel : BorelCompatible d)
    (φ : C → C) (hφ : AdmissibleLoss φ) (hFin : ∀ x, FiniteAt μ d φ x)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j))
    (z : X) (L : C) :
    let F := finiteObjective em μ d φ hφ hFin
    let G (ω : Ω) (n : ℕ) := cutEmpiricalRadialCost d φ (fun i => T i ω) n
    ∃ R : ℕ, (∀ x, F x ≤ L → x ∈ cutIntegerClosedBall d z R) ∧
      ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, ∃ N : ℕ, ∀ n ≥ N,
        0 < n ∧ G ω n z ≤ F z+1 ∧
        ∀ x, G ω n x ≤ L → x ∈ cutIntegerClosedBall d z R := by
  let F := finiteObjective em μ d φ hφ hFin
  let M := F z+1
  let U := M ⊔ L
  have hF0 : 0 ≤ F z := finiteRadialObjective_nonnegative em μ d φ hφ.nonnegative hFin z
  have hM : 0 ≤ M := _root_.add_nonneg hF0 fixed_one_nonnegative
  have hU : 0 ≤ U := hM.trans le_sup_left
  have hFU : F z ≤ U := (le_add_of_nonneg_right fixed_one_nonnegative).trans le_sup_left
  let r := lossInverse em φ hφ U hU
  obtain ⟨R,hR⟩ := fixed_exists_nat_bound (r+r)
  have hR' : r+r ≤ q ((R+1 : ℕ) : Q) := hR.trans
    (ofBase_le_iff.mpr (fixed_natCast_mono (Nat.le_succ R)))
  obtain ⟨E,hE,hZero,hGood⟩ := radial_pointLaw em μ ν hProb d hBorel
    φ hφ hFin T hT hMap hind z
  refine ⟨R,?_,E,hE,hZero,fun ω hω => ?_⟩
  · intro x hx
    have hMid := radial_finiteValue_pair_bound em μ hProb d hBorel φ hφ.convex
      hφ.nonnegative (hφ.monotone em) x z (hFin x) (hFin z)
    change _ ≤ F x+F z at hMid
    change d.dist z x ≤ q ((R+1 : ℕ) : Q)
    rw [d.symmetric z x]
    exact (distance_le_of_pair_upper em φ hφ hU hMid (hx.trans le_sup_right) hFU).trans hR'
  · obtain ⟨N,hN⟩ := fixed_eventually_anchor_bound (hGood ω hω)
    refine ⟨N,fun n hn => ⟨(hN n hn).1,(hN n hn).2,fun x hx => ?_⟩⟩
    have hMid := empirical_midpoint em d hBorel φ hφ (fun i => T i ω) (hN n hn).1 x z
    change d.dist z x ≤ q ((R+1 : ℕ) : Q)
    rw [d.symmetric z x]
    exact (distance_le_of_pair_upper em φ hφ hU hMid (hx.trans le_sup_right)
      ((hN n hn).2.trans le_sup_left)).trans hR'

/-- Article `Cons`, strengthened to every approximate global minimizer
with a deterministic vanishing error. The population target is the complete
extended-integral mean set. The one-sided Hausdorff convergence is expressed
as simultaneous rational neighbourhood containment, without choosing points.
The supplied complete sample law is exactly the manuscript convention. -/
theorem Cons_approx_of_complete (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (hComplete : MeasureUniqueness.IsCompleteCutMeasure ν)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (φ : C → C) (hφ : FiniteGrowthLoss φ) (hSome : FiniteSomewhere μ d φ)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j))
    (err : ℕ → C) (hErr : ∀ η : Q, 0 < η → ∃ N : ℕ, ∀ n ≥ N, err n ≤ q η) :
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧ ∀ ω ∉ E,
      ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x : X,
        IsCutApproximateMinOn (cutEmpiricalRadialCost d φ (fun i => T i ω) n) univ x (err n) →
        ∃ m ∈ meanSet μ d φ, d.dist x m ≤ q ε := by
  exact PHI1Paper.FiniteValueLaw.radial_global_approximateMin_consistency
    em ν hComplete hProb d hBorel hProper φ hφ hSome T hT hMap hind hErr

/-- Exact minimizer-set consistency. No measurable minimizer selector is
assumed; the result quantifies over every empirical minimizer at once. -/
theorem Cons_of_complete (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (hComplete : MeasureUniqueness.IsCompleteCutMeasure ν)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (φ : C → C) (hφ : FiniteGrowthLoss φ) (hSome : FiniteSomewhere μ d φ)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧ ∀ ω ∉ E,
      ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈
        cutArgminSet (cutEmpiricalRadialCost d φ (fun i => T i ω) n) univ,
        ∃ m ∈ meanSet μ d φ, d.dist x m ≤ q ε := by
  obtain ⟨E,hE,h0,hNear⟩ := Cons_approx_of_complete em μ ν hProb hComplete d hBorel
    hProper φ hφ hSome T hT hMap hind (fun _ => 0)
    (fun η hη => ⟨0,fun _ _ => ofBase_le_iff.mpr hη.le⟩)
  refine ⟨E,hE,h0,fun ω hω ε hε => ?_⟩
  obtain ⟨N,hN⟩ := hNear ω hω ε hε
  refine ⟨N,fun n hn x hx => hN n hn x ⟨hx.1,fun y hy => ?_⟩⟩
  rw [_root_.add_zero]
  exact hx.2 y hy

end PhiMeans.ChoiceFree.PHI1
