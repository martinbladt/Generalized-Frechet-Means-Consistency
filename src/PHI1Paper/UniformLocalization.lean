module

public import PHI1Paper.UniformRadial

@[expose] public section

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

private theorem one_pos : HasPositiveLowerBound (1 : C) :=
  ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one

private theorem exists_nat_ball_bound (a : C) : ∃ n : ℕ, a ≤ q ((n+1 : ℕ) : Q) := by
  obtain ⟨b, _, hab⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge a
  obtain ⟨n, hn⟩ := Archimedean.arch b ConstructiveRational.zero_lt_fraction_one
  change b ≤ n • (1 : Q) at hn
  refine ⟨n, hab.trans (ofBase_le_iff.mpr ?_)⟩
  calc
    b ≤ (n : Q) := by simpa only [nsmul_one] using hn
    _ ≤ ((n+1 : ℕ) : Q) := by
      rw [Nat.cast_succ]
      exact le_add_of_nonneg_right ConstructiveRational.zero_lt_fraction_one.le

/-- The uniform inverse radius uses only a positive common lower slope.
It is independent of the growth characteristic of each individual loss. -/
theorem common_radius_of_midpoint (em : ∀ P : Prop, P ∨ ¬ P)
    {φ : C → C} (hφ : AdmissibleLoss φ) {a U D p z : C}
    (ha : HasPositiveLowerBound a) (haφ : a ≤ φ 1) (hU : 0 ≤ U) (hD : 0 ≤ D)
    (hMid : φ (cutPopulationHalf D)+φ (cutPopulationHalf D) ≤ p+z)
    (hp : p ≤ U) (hz : z ≤ U) :
    D ≤ (1+cutRatio U a ha)+(1+cutRatio U a ha) := by
  have hTwo : HasPositiveLowerBound (1+1 : C) := by
    have Hpos := ofBase_hasPositiveLowerBound (by decide : (0 : Q) < 1+1)
    rwa [ofBase_add] at Hpos
  have hLoss : φ (cutPopulationHalf D) ≤ U := by
    apply le_of_cut_mul_le_mul_right hTwo
    simpa only [mul_add,mul_one] using hMid.trans (BracketedReal.add_le_add hp hz)
  have hHalf := argument_le_of_loss_le em hφ ha haφ hU (cutPopulationHalf_nonnegative hD) hLoss
  exact (cutPopulationHalf_add_self D).symm.trans_le (BracketedReal.add_le_add hHalf hHalf)

variable {X : Type u} {Ω : Type v} [MeasurableSpace X] [MeasurableSpace Ω]

/-- Uniform domination of the actual finite population objectives. -/
theorem familyObjective_le_envelope (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (d : DistanceData C X) {φ ψ : C → C}
    (hφ : AdmissibleLoss φ) (hψ : AdmissibleLoss ψ)
    (hFinφ : ∀ x, FiniteAt μ d φ x) (hFinψ : ∀ x, FiniteAt μ d ψ x)
    (hDom : ∀ t, 0 ≤ t → φ t ≤ ψ t) (x : X) :
    finiteObjective em μ d φ hφ hFinφ x ≤ finiteObjective em μ d ψ hψ hFinψ x :=
  finiteValue_mono em μ (fun y => hφ.nonnegative _ (d.nonnegative x y))
    (fun y => hψ.nonnegative _ (d.nonnegative x y)) (hFinφ x) (hFinψ x)
    (fun y => hDom _ (d.nonnegative x y))

/-- Uniform domination of the actual empirical objectives, including all
positive sample sizes. -/
theorem familyEmpirical_le_envelope (d : DistanceData C X) {φ ψ : C → C}
    (hDom : ∀ t, 0 ≤ t → φ t ≤ ψ t) (sample : ℕ → X) (n : ℕ) (x : X) :
    cutEmpiricalRadialCost d φ sample n x ≤ cutEmpiricalRadialCost d ψ sample n x :=
  cutAverage_mono (fun i => hDom _ (d.nonnegative x (sample i))) n

/-- A common integer ball contains every fixed-height sublevel of the
population and all eventual empirical objectives. The same exceptional
set works for every member of the family. -/
theorem compactTightUnif_level (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (d : DistanceData C X) (hBorel : BorelCompatible d)
    (Ψ : Set (C → C)) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) {a : C} (ha : HasPositiveLowerBound a)
    (haΨ : ∀ φ ∈ Ψ, a ≤ φ 1) (z : X) (L : C)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    let hFin := family_finiteAt em μ d Ψ ψ hψ hSome hDom
    let F (φ : Ψ) := finiteObjective em μ d φ.val (hΨ φ.val φ.property) (hFin φ)
    let G (ω : Ω) (n : ℕ) (φ : Ψ) := cutEmpiricalRadialCost d φ.val (fun i => T i ω) n
    let A := finiteObjective em μ d ψ hψ.admissible (lemFinite_forward em μ d ψ hψ hSome) z
    ∃ R : ℕ, (∀ φ x, F φ x ≤ L → x ∈ cutIntegerClosedBall d z R) ∧
      ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
        ∀ ω ∉ E, ∃ N : ℕ, ∀ n ≥ N, 0 < n ∧
          (∀ φ, G ω n φ z ≤ A+1) ∧
          (∀ φ x, G ω n φ x ≤ L → x ∈ cutIntegerClosedBall d z R) := by
  let hFin := family_finiteAt em μ d Ψ ψ hψ hSome hDom
  let F (φ : Ψ) := finiteObjective em μ d φ.val (hΨ φ.val φ.property) (hFin φ)
  let G (ω : Ω) (n : ℕ) (φ : Ψ) := cutEmpiricalRadialCost d φ.val (fun i => T i ω) n
  let hFinψ := lemFinite_forward em μ d ψ hψ hSome
  let A := finiteObjective em μ d ψ hψ.admissible hFinψ z
  let U := (A+1) ⊔ L
  have hA : 0 ≤ A := finiteRadialObjective_nonnegative em μ d ψ hψ.admissible.nonnegative hFinψ z
  have hU : 0 ≤ U := (_root_.add_nonneg hA one_pos.nonneg).trans le_sup_left
  have hAU : A ≤ U := (le_add_of_nonneg_right one_pos.nonneg).trans le_sup_left
  let r := 1+cutRatio U a ha
  obtain ⟨R,hR⟩ := exists_nat_ball_bound (r+r)
  obtain ⟨E,hE,h0E,hLaw⟩ := radial_pointLaw em μ ν hProb d hBorel ψ hψ.admissible hFinψ
    T hT hMap hind z
  refine ⟨R,?_,E,hE,h0E,fun ω hω => ?_⟩
  · intro φ x hx
    have hφ := hΨ φ.val φ.property
    have hMid := radial_finiteValue_pair_bound em μ hProb d hBorel φ.val hφ.convex
      hφ.nonnegative (hφ.monotone em) x z (hFin φ x) (hFin φ z)
    change _ ≤ F φ x+F φ z at hMid
    have hAnchor : F φ z ≤ A := familyObjective_le_envelope em μ d hφ hψ.admissible
      (hFin φ) hFinψ (hDom φ.val φ.property) z
    change d.dist z x ≤ q ((R+1 : ℕ) : Q)
    rw [d.symmetric z x]
    exact (common_radius_of_midpoint em hφ ha (haΨ φ.val φ.property) hU (d.nonnegative x z)
      hMid (hx.trans le_sup_right) (hAnchor.trans hAU)).trans hR
  · obtain ⟨N,hN⟩ := cutConvergesTo_iff_dist.mp (hLaw ω hω) 1 ConstructiveRational.zero_lt_fraction_one
    refine ⟨max N 1,fun n hn => ?_⟩
    have hn' : 0 < n := (le_max_right _ _).trans hn
    have hAnchor : cutEmpiricalRadialCost d ψ (fun i => T i ω) n z ≤ A+1 :=
      ((cutDistanceData_dist_le_iff one_pos.nonneg).mp (hN n ((le_max_left _ _).trans hn))).1
    have hGAnchor (φ : Ψ) : G ω n φ z ≤ A+1 :=
      (familyEmpirical_le_envelope d (hDom φ.val φ.property) (fun i => T i ω) n z).trans hAnchor
    refine ⟨hn',hGAnchor,fun φ x hx => ?_⟩
    have hφ := hΨ φ.val φ.property
    have hMid := empirical_midpoint em d hBorel φ.val hφ (fun i => T i ω) hn' x z
    change d.dist z x ≤ q ((R+1 : ℕ) : Q)
    rw [d.symmetric z x]
    exact (common_radius_of_midpoint em hφ ha (haΨ φ.val φ.property) hU (d.nonnegative x z)
      hMid (hx.trans le_sup_right) ((hGAnchor φ).trans le_sup_left)).trans hR

/-- Article `compactTightUnif`, in relational form: the envelope minimum
is attained, all population mean sets are trapped, and outside one compact
set both objectives are bounded below by the envelope minimum plus one.
We retain the stronger sublevel-trap conclusion for empirical minima. -/
theorem compactTightUnif (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) {a : C} (ha : HasPositiveLowerBound a)
    (haΨ : ∀ φ ∈ Ψ, a ≤ φ 1)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    let hFin := family_finiteAt em μ d Ψ ψ hψ hSome hDom
    let F (φ : Ψ) := finiteObjective em μ d φ.val (hΨ φ.val φ.property) (hFin φ)
    let G (ω : Ω) (n : ℕ) (φ : Ψ) := cutEmpiricalRadialCost d φ.val (fun i => T i ω) n
    let P := finiteObjective em μ d ψ hψ.admissible (lemFinite_forward em μ d ψ hψ hSome)
    ∃ z ∈ meanSet μ d ψ, IsGLB (Set.range P) (P z) ∧ ∃ K : Set X,
      HasFiniteCutOpenSubcovers.{u,u} d K ∧ (∀ φ : Ψ, meanSet μ d φ.val ⊆ K) ∧
      (∀ φ : Ψ, ∀ x ∉ K, P z+1 ≤ F φ x) ∧
      ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
        ∀ ω ∉ E, ∃ N : ℕ, ∀ n ≥ N, 0 < n ∧
          (∀ φ : Ψ, ∀ x ∉ K, P z+1 ≤ G ω n φ x) ∧
          (∀ φ : Ψ, cutArgminSet (G ω n φ) univ ⊆ K) := by
  let hFin := family_finiteAt em μ d Ψ ψ hψ hSome hDom
  let F (φ : Ψ) := finiteObjective em μ d φ.val (hΨ φ.val φ.property) (hFin φ)
  let G (ω : Ω) (n : ℕ) (φ : Ψ) := cutEmpiricalRadialCost d φ.val (fun i => T i ω) n
  let hFinψ := lemFinite_forward em μ d ψ hψ hSome
  let P := finiteObjective em μ d ψ hψ.admissible hFinψ
  obtain ⟨_,_,z,hz,_,_,_,hGLB,_⟩ := diametro em μ hProb d hBorel hProper ψ hψ hSome
  obtain ⟨R,hPop,E,hE,h0E,hEmp⟩ := compactTightUnif_level em μ ν hProb d hBorel Ψ ψ hψ hΨ hDom
    hSome ha haΨ z (P z+1) T hT hMap hind
  let K := cutIntegerClosedBall d z R
  refine ⟨z,hz,hGLB,K,hProper z R,?_,?_,E,hE,h0E,fun ω hω => ?_⟩
  · intro φ x hx
    have hφ := hΨ φ.val φ.property
    change x ∈ radialMinimizers μ d φ.val at hx
    rw [radialMinimizers_eq_finiteArgmin em μ d φ.val hφ.nonnegative (hFin φ)] at hx
    have hAnchor : F φ z ≤ P z := familyObjective_le_envelope em μ d hφ hψ.admissible
      (hFin φ) hFinψ (hDom φ.val φ.property) z
    exact hPop φ x ((hx.2 z trivial).trans (hAnchor.trans (le_add_of_nonneg_right one_pos.nonneg)))
  · intro φ x hx
    rcases cut_le_total_of_em em (P z+1) (F φ x) with h | h
    · exact h
    · exact (hx (hPop φ x h)).elim
  · obtain ⟨N,hN⟩ := hEmp ω hω
    refine ⟨N,fun n hn => ⟨(hN n hn).1,?_,?_⟩⟩
    · intro φ x hx
      rcases cut_le_total_of_em em (P z+1) (G ω n φ x) with h | h
      · exact h
      · exact (hx ((hN n hn).2.2 φ x h)).elim
    · intro φ x hx
      exact (hN n hn).2.2 φ x ((hx.2 z trivial).trans ((hN n hn).2.1 φ))

end PhiMeans.ChoiceFree.PHI1
