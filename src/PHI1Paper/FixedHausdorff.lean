module

public import PHI1Paper.HausdorffDistance
public import PHI1Paper.FixedConsistency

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
variable {X : Type u} {Ω : Type v} [MeasurableSpace X] [MeasurableSpace Ω]

/-- The literal compactTight threshold `m+1` in the manuscript. A universal
lower bound off the ball expresses the displayed infimum inequality,
including the empty-complement convention. Completeness is not needed. -/
theorem compactTight (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (φ : C → C) (hφ : FiniteGrowthLoss φ) (hSome : FiniteSomewhere μ d φ)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    ∃ hFin : ∀ x, FiniteAt μ d φ x,
    ∃ z ∈ meanSet μ d φ,
      let F := finiteObjective em μ d φ hφ.admissible hFin
      IsGLB (Set.range F) (F z) ∧
      ∃ R : ℕ, meanSet μ d φ ⊆ cutIntegerClosedBall d z R ∧
        HasFiniteCutOpenSubcovers.{u,u} d (cutIntegerClosedBall d z R) ∧
        ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
          ∀ ω ∉ E, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∉ cutIntegerClosedBall d z R,
            F z+1 ≤ F x ∧ F z+1 ≤ cutEmpiricalRadialCost d φ (fun i => T i ω) n x := by
  obtain ⟨_,hFin,z,hz,_,_,_,hGLB,_,_,_⟩ := diametro em μ hProb d hBorel hProper φ hφ hSome
  let F := finiteObjective em μ d φ hφ.admissible hFin
  let L := F z+1
  obtain ⟨R,hPop,E,hE,hZero,hEmp⟩ := compactTight_level em μ ν hProb d hBorel
    φ hφ.admissible hFin T hT hMap hind z L
  have hEq : meanSet μ d φ = cutArgminSet F univ :=
    radialMinimizers_eq_finiteArgmin em μ d φ hφ.admissible.nonnegative hFin
  refine ⟨hFin,z,hz,hGLB,R,?_,hProper z R,E,hE,hZero,?_⟩
  · intro x hx
    have hmin : x ∈ cutArgminSet F univ := by
      rw [← hEq]
      exact hx
    exact hPop x ((hmin.2 z trivial).trans
      (le_add_of_nonneg_right (ofBase_le_iff.mpr ConstructiveRational.zero_lt_fraction_one.le)))
  · intro ω hω
    obtain ⟨N,hN⟩ := hEmp ω hω
    refine ⟨N,fun n hn x hx => ⟨?_,?_⟩⟩
    · exact FiniteMeasurablePartition.cut_le_of_not_ge (fun h => hx (hPop x h))
    · exact FiniteMeasurablePartition.cut_le_of_not_ge (fun h => hx ((hN n hn).2.2 x h))

/-- Article `Cons` with a literal cut-valued one-sided Hausdorff distance.
The positive sample sizes are indexed as `n+1`. The population and every
positive-prefix empirical mean set are nonempty and compact, proved rather
than assumed. The proof fields used in the distance are propositions. -/
theorem Cons_Hausdorff_of_complete (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (hComplete : MeasureUniqueness.IsCompleteCutMeasure ν)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (φ : C → C) (hφ : FiniteGrowthLoss φ) (hSome : FiniteSomewhere μ d φ)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    let A (ω : Ω) (n : ℕ) := cutArgminSet (cutEmpiricalRadialCost d φ (fun i => T i ω) (n+1)) univ
    let B := meanSet μ d φ
    ∃ hB : B.Nonempty, ∃ hBc : HasFiniteCutOpenSubcovers.{u,u} d B,
    ∃ hA : ∀ ω n, (A ω n).Nonempty ∧ HasFiniteCutOpenSubcovers.{u,u} d (A ω n),
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧ ∀ ω ∉ E,
      CutConvergesTo (fun n => oneSidedHausdorff em d (A ω n) B (hA ω n).1 (hA ω n).2 hB) 0 := by
  let A (ω : Ω) (n : ℕ) := cutArgminSet (cutEmpiricalRadialCost d φ (fun i => T i ω) (n+1)) univ
  let B := meanSet μ d φ
  obtain ⟨hBc,hFin,z,hz,_,_,_,_,_,_,_⟩ := diametro em μ hProb d hBorel hProper φ hφ hSome
  have hB : B.Nonempty := ⟨z,hz⟩
  have hA (ω : Ω) (n : ℕ) : (A ω n).Nonempty ∧ HasFiniteCutOpenSubcovers.{u,u} d (A ω n) :=
    empirical_argmin_nonempty_compact em d hBorel hProper φ hφ (fun i => T i ω) (Nat.succ_pos n)
  obtain ⟨E,hE,h0,hNear⟩ := Cons_of_complete em μ ν hProb hComplete d hBorel
    hProper φ hφ hSome T hT hMap hind
  refine ⟨hB,hBc,hA,E,hE,h0,fun ω hω => ?_⟩
  apply cutConvergesTo_iff_dist.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := hNear ω hω ε hε
  refine ⟨N,fun n hn => ?_⟩
  let D := oneSidedHausdorff em d (A ω n) B (hA ω n).1 (hA ω n).2 hB
  have hD : D ≤ q ε := oneSidedHausdorff_le_of_near em d (A ω n) B (hA ω n).1 (hA ω n).2 hB
    (fun x hx => hN (n+1) (hn.trans (Nat.le_succ n)) x hx)
  have hD0 : 0 ≤ D := oneSidedHausdorff_nonnegative em d (A ω n) B (hA ω n).1 (hA ω n).2 hB
  apply (cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mpr
  refine ⟨?_,hD0.trans (le_add_of_nonneg_right (ofBase_le_iff.mpr hε.le))⟩
  rw [_root_.zero_add]
  exact hD

end PhiMeans.ChoiceFree.PHI1
