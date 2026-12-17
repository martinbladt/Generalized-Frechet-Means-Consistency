module

public import PHI1Paper.AdmissibleLoss
public import PHI1Paper.FiniteObjectiveAttainment

@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1

open Set BracketedReal ExtendedCutIntegral PHI1ACFree.CompactAnalysis
set_option autoImplicit false

universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)

private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

private theorem one_positive : HasPositiveLowerBound (1 : C) :=
  ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one

/-- The finite-growth subclass Φ_ex, expressed by its equivalent
finite unit-step bound. The actual characteristic is constructed below. -/
structure FiniteGrowthLoss (φ : C → C) : Prop where
  admissible : AdmissibleLoss φ
  growth : HasFiniteCutStepGrowth φ 1

/-- Two-sided local continuity on the actual nonnegative scalar ray,
derived from the finite convex secant estimate. -/
theorem AdmissibleLoss.localModulus {φ : C → C} (hφ : AdmissibleLoss φ)
    (em : ∀ P : Prop, P ∨ ¬ P) (s : C) (hs : 0 ≤ s) {η : Q} (hη : 0 < η) :
    ∃ r : Q, 0 < r ∧ ∀ t, 0 ≤ t → cutDistanceData.dist s t ≤ q r →
      cutDistanceData.dist (φ s) (φ t) ≤ q η := by
  have hm := hφ.monotone em
  let a := s+1
  let L := φ (a+1)
  have hsa : s ≤ a := le_add_of_nonneg_right one_positive.nonneg
  have hL : 0 ≤ L := hφ.nonnegative _ (_root_.add_nonneg (hs.trans hsa) one_positive.nonneg)
  obtain ⟨δ,hδ,hTol⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance L hη
  refine ⟨min δ 1,lt_min hδ ConstructiveRational.zero_lt_fraction_one,fun t ht hst => ?_⟩
  have hst₁ : cutDistanceData.dist s t ≤ 1 :=
    hst.trans (ofBase_le_iff.mpr (min_le_right δ 1))
  have hta : t ≤ a := ((cutDistanceData_dist_le_iff one_positive.nonneg).mp hst₁).2
  have hstδ : cutDistanceData.dist s t ≤ q δ :=
    hst.trans (ofBase_le_iff.mpr (min_le_left δ 1))
  exact (cutAbs_loss_sub_le_of_convex_domination hφ.convex hφ.nonnegative hm hm
    (fun _ _ => le_rfl) ht hs hta hsa).trans
    ((mul_le_mul_of_nonneg_left hstδ hL).trans
      ((mul_le_mul_of_nonneg_right (le_cutAbs L) (ofBase_le_iff.mpr hδ.le)).trans hTol))

/-- Admissibility implies surjectivity on the nonnegative ray; the
witness is the explicitly constructed cut inverse. -/
theorem AdmissibleLoss.surjectiveNonnegative {φ : C → C} (hφ : AdmissibleLoss φ)
    (em : ∀ P : Prop, P ∨ ¬ P) (m : C) (hm : 0 ≤ m) :
    ∃ r : C, 0 ≤ r ∧ φ r = m := by
  exact ⟨cutLossInverse em φ hφ.convex hφ.zero (hφ.monotone em) hφ.positiveAtOne m hm,
    cutLossInverse_spec em φ hφ.convex hφ.zero hφ.nonnegative
      (hφ.monotone em) hφ.positiveAtOne m hm⟩

theorem AdmissibleLoss.injectiveNonnegative {φ : C → C} (hφ : AdmissibleLoss φ)
    {a b : C} (ha : 0 ≤ a) (hb : 0 ≤ b) (hEq : φ a = φ b) : a = b :=
  cutLoss_inverse_unique hφ.strictlyIncreasing ha hb hEq

/-- The unique nonnegative inverse is constructed by a supremum of
the loss sublevel, never extracted from surjectivity by choice. -/
def lossInverse (em : ∀ P : Prop, P ∨ ¬ P) (φ : C → C) (hφ : AdmissibleLoss φ)
    (m : C) (hm : 0 ≤ m) : C :=
  cutLossInverse em φ hφ.convex hφ.zero (hφ.monotone em) hφ.positiveAtOne m hm

theorem lossInverse_spec (em : ∀ P : Prop, P ∨ ¬ P) (φ : C → C)
    (hφ : AdmissibleLoss φ) (m : C) (hm : 0 ≤ m) :
    0 ≤ lossInverse em φ hφ m hm ∧ φ (lossInverse em φ hφ m hm) = m :=
  cutLossInverse_spec em φ hφ.convex hφ.zero hφ.nonnegative
    (hφ.monotone em) hφ.positiveAtOne m hm

/-- The actual bounded supremum of the unit-step ratios. -/
def growthCharacteristic (em : ∀ P : Prop, P ∨ ¬ P) (φ : C → C)
    (hφ : FiniteGrowthLoss φ) : C :=
  cutGrowthCharacteristic em φ 1 hφ.admissible.nonnegative hφ.admissible.positiveAtOne hφ.growth

theorem growthCharacteristic_ge_one (em : ∀ P : Prop, P ∨ ¬ P)
    (φ : C → C) (hφ : FiniteGrowthLoss φ) : 1 ≤ growthCharacteristic em φ hφ :=
  cutGrowthCharacteristic_ge_one em hφ.admissible.zero hφ.admissible.nonnegative
    hφ.admissible.positiveAtOne hφ.growth

variable {X : Type u}

/-- Properness is stated by finite open subcovers of every canonical
integer closed ball. No dense sequence or selected nets are supplied. -/
def ProperMetric (d : DistanceData C X) : Prop :=
  ∀ anchor : X, ∀ n, HasFiniteCutOpenSubcovers.{u,u} d (cutIntegerClosedBall d anchor n)

variable [MeasurableSpace X]

/-- The supplied sigma algebra contains the native metric Borel sets.
This permits the Borel algebra itself or a supplied larger algebra. -/
def BorelCompatible (d : DistanceData C X) : Prop :=
  ∀ U : Set X, @IsOpen X (cutDistanceTopology d) U → MeasurableSet U

abbrev FiniteAt (μ : CutMeasure X) (d : DistanceData C X) (φ : C → C) (p : X) : Prop :=
  HasFiniteValue μ (fun y => φ (d.dist p y))

abbrev FiniteSomewhere (μ : CutMeasure X) (d : DistanceData C X) (φ : C → C) : Prop :=
  ∃ p, FiniteAt μ d φ p

abbrev meanSet (μ : CutMeasure X) (d : DistanceData C X) (φ : C → C) : Set X :=
  radialMinimizers μ d φ

abbrev finiteObjective (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    (d : DistanceData C X) (φ : C → C) (hφ : AdmissibleLoss φ)
    (hFin : ∀ x, FiniteAt μ d φ x) : X → C :=
  finiteRadialObjective em μ d φ hφ.nonnegative hFin

/-- A supplied probability measure rules out the empty carrier. This
proves `Nonempty X` in `Prop`; it defines no base-point selector. -/
theorem probability_nonempty (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) : Nonempty X := by
  rcases em (Nonempty X) with h | h
  · exact h
  · have hEmpty : (univ : Set X) = ∅ := by
      apply Set.ext
      intro x
      exact ⟨fun _ => (h ⟨x⟩).elim,fun _ => trivial⟩
    have hMass : μ.total = 0 := by
      calc
        _ = μ.value ∅ MeasurableSet.empty := μ.value_congr hEmpty measurableSet_univ MeasurableSet.empty
        _ = 0 := μ.value_empty
    have h10 : (1 : C) = 0 := hProb.symm.trans hMass
    have hq : (1 : Q) = 0 := ofBase_injective h10
    exact (ne_of_gt ConstructiveRational.zero_lt_fraction_one hq).elim

/-- PHI1 `lemFinite`, forward implication only. This theorem does not
claim the article's converse characterization on unbounded ray spaces. -/
theorem lemFinite_forward (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    (d : DistanceData C X) (φ : C → C) (hφ : FiniteGrowthLoss φ)
    (hSome : FiniteSomewhere μ d φ) : ∀ x, FiniteAt μ d φ x := by
  obtain ⟨p,hp⟩ := hSome
  obtain ⟨G,hG,hStep⟩ := hφ.growth
  exact radial_finiteValue_everywhere_of_growth μ d φ hφ.admissible.nonnegative
    (hφ.admissible.monotone em) hG hStep p hp

/-- For a finite-growth loss on a supplied probability space, finite
somewhere is equivalent to finite everywhere. The necessity of finite
growth from the dichotomy on ray spaces is a separate assertion. -/
theorem lemFinite_iff (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    (hProb : μ.total = 1) (d : DistanceData C X) (φ : C → C)
    (hφ : FiniteGrowthLoss φ) :
    FiniteSomewhere μ d φ ↔ ∀ x, FiniteAt μ d φ x := by
  constructor
  · exact lemFinite_forward em μ d φ hφ
  · intro hFin
    obtain ⟨p⟩ := probability_nonempty em μ hProb
    exact ⟨p,hFin p⟩

/-- The literal finite/infinite dichotomy in `lemFinite`: in the
infinite branch every extended lower cut is the whole rational line.
The converse necessity of finite growth remains separate. -/
theorem lemFinite_dichotomy (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    (d : DistanceData C X) (φ : C → C) (hφ : FiniteGrowthLoss φ) :
    (∀ x, FiniteAt μ d φ x) ∨
      ∀ x, lowerIntegral μ (fun y => φ (d.dist x y)) = univ := by
  rcases em (FiniteSomewhere μ d φ) with h | h
  · exact Or.inl (lemFinite_forward em μ d φ hφ h)
  · refine Or.inr (fun x => ?_)
    exact (lowerIntegral_eq_univ_iff_not_hasFiniteValue em μ _).mpr (fun hx => h ⟨x,hx⟩)

/-- PHI1 `Lipschitz`: the actual finite extended objective is finite
everywhere and locally Lipschitz from precisely the finite-growth and
finite-somewhere assumptions. This part needs no properness hypothesis. -/
theorem lipschitz (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    (d : DistanceData C X) (φ : C → C) (hφ : FiniteGrowthLoss φ)
    (hSome : FiniteSomewhere μ d φ) :
    ∃ hFin : ∀ x, FiniteAt μ d φ x,
      ∀ p₀, ∃ L : C, 0 ≤ L ∧ ∀ p z,
        d.dist p₀ p ≤ cutPopulationHalf 1 → d.dist p₀ z ≤ cutPopulationHalf 1 →
        cutDistanceData.dist (finiteObjective em μ d φ hφ.admissible hFin p)
          (finiteObjective em μ d φ hφ.admissible hFin z) ≤ L*d.dist p z :=
  finiteRadialObjective_locallyLipschitz_of_finite_somewhere em μ d φ
    hφ.admissible.convex hφ.admissible.zero hφ.admissible.nonnegative hφ.growth hSome

/-- The exact numerical estimate in the proof of `Lipschitz`. -/
theorem lipschitz_estimate (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (φ : C → C) (hφ : FiniteGrowthLoss φ) (hFin : ∀ x, FiniteAt μ d φ x)
    (p z : X) (hDist : d.dist p z ≤ 1) :
    let F := finiteObjective em μ d φ hφ.admissible hFin
    let γ := growthCharacteristic em φ hφ
    cutDistanceData.dist (F p) (F z) ≤
      d.dist p z*(γ*φ 1+(γ-1)*finiteObjectiveMin (F p) (F z)) :=
  finiteRadialObjective_dist_le_characteristic_probability em μ hProb d φ
    hφ.admissible.convex hφ.admissible.zero hφ.admissible.nonnegative
    hφ.admissible.positiveAtOne hφ.growth hFin p z hDist

/-- PHI1 `diametro`: compactness and nonemptiness of the entire mean
set, an attained greatest lower bound of the objective, an inverse at
that value, and the least upper bound of all pairwise distances. -/
theorem diametro (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (φ : C → C) (hφ : FiniteGrowthLoss φ) (hSome : FiniteSomewhere μ d φ) :
    HasFiniteCutOpenSubcovers.{u,u} d (meanSet μ d φ) ∧
      ∃ hFin : ∀ x, FiniteAt μ d φ x,
        ∃ m ∈ meanSet μ d φ, ∃ r : C, 0 ≤ r ∧
          φ r = finiteObjective em μ d φ hφ.admissible hFin m ∧
          IsGLB (Set.range (finiteObjective em μ d φ hφ.admissible hFin))
            (finiteObjective em μ d φ hφ.admissible hFin m) ∧
          ∃ D : C, IsLUB (cutPairDistances d (meanSet μ d φ)) D ∧ D ≤ r+r :=
  radialMinimizers_population_of_finite_somewhere em μ hProb d hBorel hProper φ
    hφ.admissible.convex hφ.admissible.zero hφ.admissible.nonnegative
    hφ.admissible.strictlyIncreasing hφ.growth hSome

/-- The literal inverse form of the article's diameter bound. The
objective minimum is an attained greatest lower bound, `D` is the
least upper bound of all pairwise distances, and the inverse is the
canonical function defined above. -/
theorem diametro_inverse (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (φ : C → C) (hφ : FiniteGrowthLoss φ) (hSome : FiniteSomewhere μ d φ) :
    HasFiniteCutOpenSubcovers.{u,u} d (meanSet μ d φ) ∧
      ∃ hFin : ∀ x, FiniteAt μ d φ x,
        ∃ m ∈ meanSet μ d φ,
          let F := finiteObjective em μ d φ hφ.admissible hFin
          let r := lossInverse em φ hφ.admissible (F m)
            (finiteRadialObjective_nonnegative em μ d φ hφ.admissible.nonnegative hFin m)
          IsGLB (Set.range F) (F m) ∧
            ∃ D : C, IsLUB (cutPairDistances d (meanSet μ d φ)) D ∧ D ≤ r+r := by
  obtain ⟨hCompact,hFin,m,hm,r,hr,hInv,hGLB,D,hLUB,hD⟩ :=
    diametro em μ hProb d hBorel hProper φ hφ hSome
  let F := finiteObjective em μ d φ hφ.admissible hFin
  have hF0 : 0 ≤ F m := finiteRadialObjective_nonnegative em μ d φ hφ.admissible.nonnegative hFin m
  have hInverse := lossInverse_spec em φ hφ.admissible (F m) hF0
  have hRoot : r = lossInverse em φ hφ.admissible (F m) hF0 :=
    hφ.admissible.injectiveNonnegative hr hInverse.1 (hInv.trans hInverse.2.symm)
  refine ⟨hCompact,hFin,m,hm,hGLB,D,hLUB,?_⟩
  simpa only [hRoot] using hD

end PhiMeans.ChoiceFree.PHI1
