module

public import PHI1Paper.CompactEmpirical
public import PHI1Paper.CenteredConsistency
public import PHI1Paper.HausdorffDistance

@[expose] public section

/-! # Actual Hausdorff supremum sequence for centred consistency

A bounded nonempty family of one-sided Hausdorff distances has a canonical
cut supremum. Finite-sample coercivity supplies the required boundedness
at every positive sample size, not only eventually. The final theorem
retains both the singleton and unique-population-minimum alternatives.
-/
namespace PhiMeans.ChoiceFree.PHI1

open Set BracketedReal PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u v w
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

variable {X : Type u} {I : Type w}

/-- Canonical actual supremum of a bounded nonempty family of actual
one-sided Hausdorff distances. Boundedness is only a proposition. -/
def familyHausdorffSup (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X)
    (A B : I → Set X)
    (hA : ∀ i, (A i).Nonempty ∧ HasFiniteCutOpenSubcovers.{u,u} d (A i))
    (hB : ∀ i, (B i).Nonempty) (hI : Nonempty I)
    (hBound : ∃ M : C, ∀ i, oneSidedHausdorff em d (A i) (B i) (hA i).1 (hA i).2 (hB i) ≤ M) : C :=
  cutSupOfBoundedEM em
    (fun t => ∃ i, oneSidedHausdorff em d (A i) (B i) (hA i).1 (hA i).2 (hB i) = t)
    (by obtain ⟨i⟩ := hI; exact ⟨_,i,rfl⟩)
    (by obtain ⟨M,hM⟩ := hBound; exact ⟨M,fun t ht => by obtain ⟨i,rfl⟩ := ht; exact hM i⟩)

theorem familyHausdorffSup_isLUB (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X)
    (A B : I → Set X)
    (hA : ∀ i, (A i).Nonempty ∧ HasFiniteCutOpenSubcovers.{u,u} d (A i))
    (hB : ∀ i, (B i).Nonempty) (hI : Nonempty I)
    (hBound : ∃ M : C, ∀ i, oneSidedHausdorff em d (A i) (B i) (hA i).1 (hA i).2 (hB i) ≤ M) :
    IsLUB (Set.range (fun i => oneSidedHausdorff em d (A i) (B i) (hA i).1 (hA i).2 (hB i)))
      (familyHausdorffSup em d A B hA hB hI hBound) := by
  have H := cutSupOfBoundedEM_spec em
    (fun t => ∃ i, oneSidedHausdorff em d (A i) (B i) (hA i).1 (hA i).2 (hB i) = t)
    (by obtain ⟨i⟩ := hI; exact ⟨_,i,rfl⟩)
    (by obtain ⟨M,hM⟩ := hBound; exact ⟨M,fun t ht => by obtain ⟨i,rfl⟩ := ht; exact hM i⟩)
  exact ⟨fun _ ht => H.1 _ ht,fun _ h => H.2 _ (fun _ ht => h ht)⟩

theorem familyHausdorffSup_nonnegative (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X)
    (A B : I → Set X)
    (hA : ∀ i, (A i).Nonempty ∧ HasFiniteCutOpenSubcovers.{u,u} d (A i))
    (hB : ∀ i, (B i).Nonempty) (hI : Nonempty I)
    (hBound : ∃ M : C, ∀ i, oneSidedHausdorff em d (A i) (B i) (hA i).1 (hA i).2 (hB i) ≤ M) :
    0 ≤ familyHausdorffSup em d A B hA hB hI hBound := by
  obtain ⟨i⟩ := hI
  exact (oneSidedHausdorff_nonnegative em d (A i) (B i) (hA i).1 (hA i).2 (hB i)).trans
    ((familyHausdorffSup_isLUB em d A B hA hB ⟨i⟩ hBound).1 ⟨i,rfl⟩)

theorem familyHausdorffSup_le_of_near (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X)
    (A B : I → Set X)
    (hA : ∀ i, (A i).Nonempty ∧ HasFiniteCutOpenSubcovers.{u,u} d (A i))
    (hB : ∀ i, (B i).Nonempty) (hI : Nonempty I)
    (hBound : ∃ M : C, ∀ i, oneSidedHausdorff em d (A i) (B i) (hA i).1 (hA i).2 (hB i) ≤ M)
    {r : C} (hNear : ∀ i, ∀ x ∈ A i, ∃ y ∈ B i, d.dist x y ≤ r) :
    familyHausdorffSup em d A B hA hB hI hBound ≤ r := by
  apply (familyHausdorffSup_isLUB em d A B hA hB hI hBound).2
  intro t ht
  obtain ⟨i,rfl⟩ := ht
  exact oneSidedHausdorff_le_of_near em d (A i) (B i) (hA i).1 (hA i).2 (hB i) (hNear i)

/-- Common ball bounds imply boundedness of the entire Hausdorff family.
Only one target witness at a time is eliminated inside a proposition. -/
theorem familyHausdorff_bounded_of_commonBalls (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (A B : I → Set X)
    (hA : ∀ i, (A i).Nonempty ∧ HasFiniteCutOpenSubcovers.{u,u} d (A i))
    (hB : ∀ i, (B i).Nonempty) (z : X) (a b : C)
    (hABound : ∀ i, ∀ x ∈ A i, d.dist z x ≤ a)
    (hBBound : ∀ i, ∀ y ∈ B i, d.dist z y ≤ b) :
    ∃ M : C, ∀ i, oneSidedHausdorff em d (A i) (B i) (hA i).1 (hA i).2 (hB i) ≤ M := by
  refine ⟨a+b,fun i => oneSidedHausdorff_le_of_near em d (A i) (B i) (hA i).1 (hA i).2 (hB i) ?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := hB i
  refine ⟨y,hy,(d.triangle x z y).trans ?_⟩
  rw [d.symmetric x z]
  exact BracketedReal.add_le_add (hABound i x hx) (hBBound i y hy)

variable [MeasurableSpace X]

/-- Boundedness at every positive prefix, combining one common population
sublevel bound with the finite-sample uniform empirical bound. -/
theorem centeredHausdorff_familyBound (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z) (sample : ℕ → X) (n : ℕ) :
    let A (φ : Ψ) := cutArgminSet (cutEmpiricalRadialCost d φ.val sample (n+1)) univ
    let B (φ : Ψ) := cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ
    let hA (φ : Ψ) := empirical_argmin_nonempty_compact_of_admissible em d hProper φ.val (hΨ φ.val φ.property) sample (Nat.succ_pos n)
    let hB (φ : Ψ) := (centered_populationMin_nonempty_compact em μ hProb d hBorel hProper Ψ hne hΨ hCompact z hMoment φ).1
    ∃ M : C, ∀ φ, oneSidedHausdorff em d (A φ) (B φ) (hA φ).1 (hA φ).2 (hB φ) ≤ M := by
  let A (φ : Ψ) := cutArgminSet (cutEmpiricalRadialCost d φ.val sample (n+1)) univ
  let B (φ : Ψ) := cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ
  let hA (φ : Ψ) := empirical_argmin_nonempty_compact_of_admissible em d hProper φ.val (hΨ φ.val φ.property) sample (Nat.succ_pos n)
  let hB (φ : Ψ) := (centered_populationMin_nonempty_compact em μ hProb d hBorel hProper Ψ hne hΨ hCompact z hMoment φ).1
  obtain ⟨R,hR⟩ := centered_populationSublevels_bounded em μ hProb d hBorel Ψ hne hΨ hCompact z hMoment 0
  obtain ⟨S,hS⟩ := compactFamily_empirical_argmin_bounded em d Ψ hΨ hCompact z sample (Nat.succ_pos n)
  apply familyHausdorff_bounded_of_commonBalls em d A B hA hB z (q ((S+1 : ℕ) : Q)) (q ((R+1 : ℕ) : Q)) hS
  intro φ y hy
  exact hR φ y ((hy.2 z trivial).trans_eq (centeredObjective_anchor_zero em μ d Ψ hne hΨ hCompact z hMoment φ))

/-- The actual supremum in the centred theorem for prefix length `n+1`.
Every positive prefix is defined, including before the eventual trap. -/
def centeredHausdorffSup (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z) (sample : ℕ → X) (n : ℕ) : C :=
  familyHausdorffSup em d
    (fun φ : Ψ => cutArgminSet (cutEmpiricalRadialCost d φ.val sample (n+1)) univ)
    (fun φ : Ψ => cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ)
    (fun φ => empirical_argmin_nonempty_compact_of_admissible em d hProper φ.val (hΨ φ.val φ.property) sample (Nat.succ_pos n))
    (fun φ => (centered_populationMin_nonempty_compact em μ hProb d hBorel hProper Ψ hne hΨ hCompact z hMoment φ).1)
    (by obtain ⟨φ,hφ⟩ := hne; exact ⟨⟨φ,hφ⟩⟩)
    (centeredHausdorff_familyBound em μ hProb d hBorel hProper Ψ hne hΨ hCompact z hMoment sample n)

theorem centeredHausdorffSup_isLUB (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z) (sample : ℕ → X) (n : ℕ) :
    let A (φ : Ψ) := cutArgminSet (cutEmpiricalRadialCost d φ.val sample (n+1)) univ
    let B (φ : Ψ) := cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ
    let hA (φ : Ψ) := empirical_argmin_nonempty_compact_of_admissible em d hProper φ.val (hΨ φ.val φ.property) sample (Nat.succ_pos n)
    let hB (φ : Ψ) := (centered_populationMin_nonempty_compact em μ hProb d hBorel hProper Ψ hne hΨ hCompact z hMoment φ).1
    IsLUB (Set.range (fun φ => oneSidedHausdorff em d (A φ) (B φ) (hA φ).1 (hA φ).2 (hB φ)))
      (centeredHausdorffSup em μ hProb d hBorel hProper Ψ hne hΨ hCompact z hMoment sample n) := by
  apply familyHausdorffSup_isLUB

variable {Ω : Type v} [MeasurableSpace Ω]

/-- Literal supremum-distance convergence from the article, under its
choice-free complete supplied sampling-space convention. Both the
singleton/nonunique and compact/unique branches are included. -/
theorem centered_consistency_Hausdorff (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (hComplete : MeasureUniqueness.IsCompleteCutMeasure ν)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z)
    (hRegular : Ψ.Subsingleton ∨ (∀ φ : Ψ,
      ∀ x ∈ cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ,
      ∀ y ∈ cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ, x = y))
    (T : ℕ → Ω → X) (hT : ∀ i, Measurable (T i))
    (hMap : ∀ i, ν.map (T i) (hT i) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, CutConvergesTo
        (fun n => centeredHausdorffSup em μ hProb d hBorel hProper Ψ hne hΨ hCompact z hMoment (fun i => T i ω) n) 0 := by
  obtain ⟨E,hE,h0E,hNear⟩ := centered_consistency_relational em μ ν hProb hComplete d hBorel hProper
    Ψ hne hΨ hCompact z hMoment hRegular T hT hMap hind
  refine ⟨E,hE,h0E,fun ω hω => ?_⟩
  apply cutConvergesTo_iff_dist.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := hNear ω hω ε hε
  refine ⟨N,fun n hn => ?_⟩
  let A (φ : Ψ) := cutArgminSet (cutEmpiricalRadialCost d φ.val (fun i => T i ω) (n+1)) univ
  let B (φ : Ψ) := cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ
  let hA (φ : Ψ) := empirical_argmin_nonempty_compact_of_admissible em d hProper φ.val (hΨ φ.val φ.property) (fun i => T i ω) (Nat.succ_pos n)
  let hB (φ : Ψ) := (centered_populationMin_nonempty_compact em μ hProb d hBorel hProper Ψ hne hΨ hCompact z hMoment φ).1
  have hI : Nonempty Ψ := by obtain ⟨φ,hφ⟩ := hne; exact ⟨⟨φ,hφ⟩⟩
  let hBound := centeredHausdorff_familyBound em μ hProb d hBorel hProper Ψ hne hΨ hCompact z hMoment (fun i => T i ω) n
  have hNonnegative := familyHausdorffSup_nonnegative em d A B hA hB hI hBound
  have hSmall := familyHausdorffSup_le_of_near em d A B hA hB hI hBound
    (hN (n+1) (hn.trans (Nat.le_succ n)))
  apply (cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mpr
  refine ⟨?_,?_⟩
  · rw [_root_.zero_add]
    exact hSmall
  · exact hNonnegative.trans (le_add_of_nonneg_right (ofBase_le_iff.mpr hε.le))

end PhiMeans.ChoiceFree.PHI1
