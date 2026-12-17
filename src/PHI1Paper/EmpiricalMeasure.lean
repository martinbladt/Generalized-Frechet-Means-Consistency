module

public import PHI1Paper.Population
public import PHI1Paper.EmpiricalCost
public import PHI1Paper.BorelDistanceTools
public import PHI1Paper.Native.ChoiceFreeCutFiniteAtomicIntegral
public import PHI1Paper.Native.ChoiceFreeCutRationalAveragePresentation

@[expose] public section

/-! # PHI1 continuation 06: empirical measures and finite objectives

Source candidate; replay and transitive axiom audit required. The finite atomic
measure machinery is reused instead of duplicating the population estimates
for finite sums. A nonempty empirical prefix is a genuine probability measure.
No decisions about coincidences of observations are needed.
-/

namespace PhiMeans.ChoiceFree.PHI1

open Set BracketedReal ExtendedCutIntegral PHI1ACFree.CompactAnalysis
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

universe u
variable {X : Type u}

/-- The order of the atoms is immaterial: we use reverse prefix order to
make its recursion exactly follow `partialSum`. Repeated atoms are retained. -/
def prefixAtoms (sample : ℕ → X) (w : {c : C // 0 ≤ c}) :
    ℕ → List (CutNonnegativeAtom X)
  | 0 => []
  | n+1 => (sample n, w) :: prefixAtoms sample w n

theorem prefixAtoms_expectation (sample : ℕ → X) (w : {c : C // 0 ≤ c})
    (f : X → C) (n : ℕ) :
    cutFiniteAtomicExpectation (prefixAtoms sample w n) f =
      partialSum (fun i => f (sample i)) n * w.val := by
  induction n with
  | zero => change (0 : C) = 0 * w.val; rw [zero_mul]
  | succ n ih =>
    change w.val * f (sample n) + cutFiniteAtomicExpectation (prefixAtoms sample w n) f =
      (partialSum (fun i => f (sample i)) n + f (sample n)) * w.val
    rw [ih, add_mul]
    ac_rfl

theorem prefixAtoms_weight_sum (sample : ℕ → X) (w : {c : C // 0 ≤ c}) (n : ℕ) :
    ((prefixAtoms sample w n).map (fun a => a.2.1)).sum =
      cutFiniteAtomicExpectation (prefixAtoms sample w n) (fun _ => 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change w.val + ((prefixAtoms sample w n).map (fun a => a.2.1)).sum =
      w.val * 1 + cutFiniteAtomicExpectation (prefixAtoms sample w n) (fun _ => 1)
    rw [ih, mul_one]

/-- Weights of a nonempty prefix; the empty list needs no weight convention. -/
def empiricalAtoms (sample : ℕ → X) : ℕ → List (CutNonnegativeAtom X)
  | 0 => []
  | k+1 => prefixAtoms sample ⟨q (natReciprocal k), ofBase_le_iff.mpr (natReciprocal_pos k).le⟩ (k+1)

theorem empiricalAtoms_expectation (sample : ℕ → X) (f : X → C) (n : ℕ) :
    cutFiniteAtomicExpectation (empiricalAtoms sample n) f =
      cutAverage (fun i => f (sample i)) n := by
  cases n with
  | zero => change (0 : C) = 0 * q (fieldInverse (0 : Q)); rw [zero_mul]
  | succ k =>
    exact prefixAtoms_expectation sample
      ⟨q (natReciprocal k), ofBase_le_iff.mpr (natReciprocal_pos k).le⟩ f (k+1)

variable [MeasurableSpace X]

/-- An actual supplied-space measure, not just a finite average functional. -/
def empiricalMeasure (em : ∀ P : Prop, P ∨ ¬ P) (sample : ℕ → X) (n : ℕ) : CutMeasure X :=
  cutFiniteAtomicMeasure em (empiricalAtoms sample n)

theorem empiricalMeasure_total (em : ∀ P : Prop, P ∨ ¬ P) (sample : ℕ → X)
    {n : ℕ} (hn : 0 < n) : (empiricalMeasure em sample n).total = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [empiricalMeasure, cutFiniteAtomicMeasure_total]
  change ((prefixAtoms sample ⟨q (natReciprocal k), ofBase_le_iff.mpr (natReciprocal_pos k).le⟩
    (k+1)).map (fun a => a.2.1)).sum = 1
  rw [prefixAtoms_weight_sum]
  change cutFiniteAtomicExpectation (empiricalAtoms sample (k+1)) (fun _ => 1) = 1
  rw [empiricalAtoms_expectation]
  exact cutAverage_const_of_pos 1 (Nat.succ_pos k)

/-- Finiteness of a nonnegative observable under every finite prefix follows
from the explicit upper bound on the integral of each simple minorant. -/
theorem empiricalMeasure_finiteValue (em : ∀ P : Prop, P ∨ ¬ P)
    (sample : ℕ → X) (n : ℕ) (f : X → C) :
    HasFiniteValue (empiricalMeasure em sample n) f := by
  refine ⟨cutFiniteAtomicExpectation (empiricalAtoms sample n) f, fun s hs => ?_⟩
  rw [empiricalMeasure, s.integral_cutFiniteAtomicMeasure]
  exact cutFiniteAtomicExpectation_mono _ (fun x => (hs x).2)

/-- The manuscript permits the Borel sigma algebra or a larger one. Its
singleton measurability is derived directly from a zero-radius closed ball. -/
theorem borelCompatible_singleton (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (z : X) :
    MeasurableSet ({z} : Set X) := by
  have hBorel' : CutBorelMeasurable d := by
    intro U hU
    apply hBorel U
    intro x hx
    obtain ⟨r, hr, h⟩ := hU x (mem_univ x) hx
    exact ⟨r, hr, fun y hy => h y (mem_univ y) hy⟩
  have h := measurableSet_cutClosedBall_of_borel d em hBorel' z 0
  have he : {x : X | d.dist z x ≤ q (0 : Q)} = {z} := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      have hz : d.dist z x = 0 := BracketedReal.le_antisymm hx (d.nonnegative z x)
      exact ((d.eq_zero_iff z x).mp hz).symm
    · intro hx
      change x = z at hx
      subst x
      change d.dist z z ≤ q (0 : Q)
      rw [(d.eq_zero_iff z z).mpr rfl]
      exact le_rfl
  rw [he] at h
  exact h

/-- The actual finite lower integral equals the empirical average. The
identity holds for every nonnegative observable, including unbounded ones. -/
theorem empiricalMeasure_finiteValue_eq_average (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (hBorel : BorelCompatible d)
    (sample : ℕ → X) (n : ℕ) (f : X → C) (hf : ∀ x, 0 ≤ f x) :
    finiteValue em (empiricalMeasure em sample n) f hf
      (empiricalMeasure_finiteValue em sample n f) = cutAverage (fun i => f (sample i)) n := by
  have h := lowerIntegral_cutFiniteAtomicMeasure em (empiricalAtoms sample n)
    (fun a _ => borelCompatible_singleton em d hBorel a.1) f hf
  change lowerIntegral (empiricalMeasure em sample n) f =
    {r : Q | (cutFiniteAtomicExpectation (empiricalAtoms sample n) f).lower r} at h
  rw [finiteValue_lower em _ hf (empiricalMeasure_finiteValue em sample n f),
    empiricalAtoms_expectation] at h
  apply BracketedReal.ext
  intro r
  change r ∈ {t : Q | (finiteValue em (empiricalMeasure em sample n) f hf
    (empiricalMeasure_finiteValue em sample n f)).lower t} ↔
      r ∈ {t : Q | (cutAverage (fun i => f (sample i)) n).lower t}
  rw [h]

/-- In particular, all radial empirical criteria have finite integral values. -/
theorem empiricalMeasure_radialFinite (em : ∀ P : Prop, P ∨ ¬ P)
    (sample : ℕ → X) (n : ℕ) (d : DistanceData C X) (φ : C → C) :
    ∀ x, FiniteAt (empiricalMeasure em sample n) d φ x :=
  fun x => empiricalMeasure_finiteValue em sample n (fun y => φ (d.dist x y))

theorem empiricalMeasure_objective_eq (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (φ : C → C)
    (hφ : AdmissibleLoss φ) (sample : ℕ → X) (n : ℕ) :
    finiteObjective em (empiricalMeasure em sample n) d φ hφ
      (empiricalMeasure_radialFinite em sample n d φ) =
        cutEmpiricalRadialCost d φ sample n := by
  funext x
  exact empiricalMeasure_finiteValue_eq_average em d hBorel sample n
    (fun y => φ (d.dist x y)) (fun y => hφ.nonnegative _ (d.nonnegative x y))

/-- The inherited population midpoint inequality transfers verbatim to every
nonempty empirical prefix. -/
theorem empirical_midpoint (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (φ : C → C) (hφ : AdmissibleLoss φ)
    (sample : ℕ → X) {n : ℕ} (hn : 0 < n) (x z : X) :
    φ (cutPopulationHalf (d.dist x z)) + φ (cutPopulationHalf (d.dist x z)) ≤
      cutEmpiricalRadialCost d φ sample n x + cutEmpiricalRadialCost d φ sample n z := by
  let ν := empiricalMeasure em sample n
  let hf := empiricalMeasure_radialFinite em sample n d φ
  have h := radial_finiteValue_pair_bound em ν (empiricalMeasure_total em sample hn) d hBorel
    φ hφ.convex hφ.nonnegative (hφ.monotone em) x z (hf x) (hf z)
  change _ ≤ finiteObjective em ν d φ hφ hf x + finiteObjective em ν d φ hφ hf z at h
  rw [empiricalMeasure_objective_eq em d hBorel φ hφ sample n] at h
  exact h

/-- Positive-prefix growth bound, obtained from the population theorem. -/
theorem empirical_growth_bound (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (φ : C → C) (hφ : AdmissibleLoss φ)
    {G : C} (hG : 1 ≤ G) (hStep : ∀ t, 0 ≤ t → φ (t+1) ≤ G*(φ t+φ 1))
    (sample : ℕ → X) {n : ℕ} (hn : 0 < n) (z x : X) (R : ℕ)
    (hDist : d.dist z x ≤ q (R : Q)) :
    cutEmpiricalRadialCost d φ sample n x ≤
      G^R * (cutEmpiricalRadialCost d φ sample n z + q (R : Q)*φ 1) := by
  let ν := empiricalMeasure em sample n
  let hf := empiricalMeasure_radialFinite em sample n d φ
  have h := finiteRadialObjective_le_growth_bound em ν d φ hφ.nonnegative
    (hφ.monotone em) hG hStep hf z x R hDist
  change finiteObjective em ν d φ hφ hf x ≤
    G^R*finiteObjective em ν d φ hφ hf z+G^R*(q (R : Q)*φ 1)*ν.total at h
  rw [empiricalMeasure_objective_eq em d hBorel φ hφ sample n,
    show ν.total = 1 from empiricalMeasure_total em sample hn, mul_one] at h
  exact h.trans_eq (by ring)

/-- The same uniform local oscillation estimate holds for every nonempty
empirical prefix, with its actual anchor-controlled objective bound. -/
theorem empirical_dist_le_of_upperBound (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (φ : C → C)
    (hφ : AdmissibleLoss φ) {G : C} (hG : 1 ≤ G)
    (hStep : ∀ t, 0 ≤ t → φ (t+1) ≤ G*(φ t+φ 1))
    (sample : ℕ → X) {n : ℕ} (hn : 0 < n) {B : C} (x y : X)
    (hx : cutEmpiricalRadialCost d φ sample n x ≤ B)
    (hy : cutEmpiricalRadialCost d φ sample n y ≤ B) (hd : d.dist x y ≤ 1) :
    cutDistanceData.dist (cutEmpiricalRadialCost d φ sample n x)
      (cutEmpiricalRadialCost d φ sample n y) ≤ d.dist x y*(G*φ 1+(G-1)*B) := by
  let ν := empiricalMeasure em sample n
  let hf := empiricalMeasure_radialFinite em sample n d φ
  have he := empiricalMeasure_objective_eq em d hBorel φ hφ sample n
  have hx' : finiteObjective em ν d φ hφ hf x ≤ B := by rw [he]; exact hx
  have hy' : finiteObjective em ν d φ hφ hf y ≤ B := by rw [he]; exact hy
  have h := finiteRadialObjective_dist_le_of_upperBound em ν d φ hφ.convex
    hφ.nonnegative (hφ.monotone em) hG hStep hf x y hx' hy' hd
  change cutDistanceData.dist (finiteObjective em ν d φ hφ hf x)
    (finiteObjective em ν d φ hφ hf y) ≤ d.dist x y*(G*φ 1*ν.total+(G-1)*B) at h
  rw [he, show ν.total = 1 from empiricalMeasure_total em sample hn, mul_one] at h
  exact h

/-- Full empirical argmin attainment and compactness for every positive n.
No selected sequence of empirical minimizers is used. -/
theorem empirical_argmin_nonempty_compact (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (φ : C → C) (hφ : FiniteGrowthLoss φ) (sample : ℕ → X)
    {n : ℕ} (hn : 0 < n) :
    (cutArgminSet (cutEmpiricalRadialCost d φ sample n) univ).Nonempty ∧
      HasFiniteCutOpenSubcovers.{u,u} d (cutArgminSet (cutEmpiricalRadialCost d φ sample n) univ) := by
  let ν := empiricalMeasure em sample n
  let hf := empiricalMeasure_radialFinite em sample n d φ
  have h := radialMinimizers_nonempty_compact_of_onePoint_finite em ν
    (empiricalMeasure_total em sample hn) d hBorel φ hφ.admissible.convex
    hφ.admissible.zero hφ.admissible.nonnegative (hφ.admissible.monotone em)
    hφ.admissible.strictlyIncreasing hφ.admissible.positiveAtOne hφ.growth
    (sample 0) (hf (sample 0)) (hProper (sample 0))
  rw [radialMinimizers_eq_finiteArgmin em ν d φ hφ.admissible.nonnegative hf] at h
  change (cutArgminSet (finiteObjective em ν d φ hφ.admissible hf) univ).Nonempty ∧
    HasFiniteCutOpenSubcovers.{u,u} d (cutArgminSet (finiteObjective em ν d φ hφ.admissible hf) univ) at h
  rw [empiricalMeasure_objective_eq em d hBorel φ hφ.admissible sample n] at h
  exact h

end PhiMeans.ChoiceFree.PHI1
