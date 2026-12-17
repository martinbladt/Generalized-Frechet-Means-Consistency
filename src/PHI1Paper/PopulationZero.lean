module

public import PHI1Paper.Population
public import PHI1Paper.FiniteIntegralZero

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

theorem populationZero_one_positive : HasPositiveLowerBound (1 : C) :=
  ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one

variable {X : Type u} [MeasurableSpace X]

/-- The zero minimum/Dirac characterization at an arbitrary finite
centre. No growth assumption is needed for this implication. -/
theorem zero_value_iff_dirac (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (φ : C → C) (hφ : AdmissibleLoss φ)
    (p : X) (hAt : FiniteAt μ d φ p) :
    finiteValue em μ (fun y => φ (d.dist p y))
      (fun y => hφ.nonnegative _ (d.nonnegative p y)) hAt = 0 ↔
      μ = cutWeightedDirac em p 1 populationZero_one_positive.nonneg :=
  radial_finiteValue_zero_iff_dirac em μ hProb d hBorel φ hφ.convex hφ.zero
    hφ.nonnegative (hφ.monotone em) hφ.strictlyIncreasing p hAt

/-- The literal zero-infimum characterization following PHI1's
diameter theorem. Global finiteness is derived from finite somewhere,
and the forward direction uses the proved attained minimum. -/
theorem infimum_zero_iff_dirac (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (φ : C → C) (hφ : FiniteGrowthLoss φ) (hSome : FiniteSomewhere μ d φ) :
    ∃ hFin : ∀ x, FiniteAt μ d φ x,
      IsGLB (Set.range (finiteObjective em μ d φ hφ.admissible hFin)) 0 ↔
        ∃ p : X, μ = cutWeightedDirac em p 1 populationZero_one_positive.nonneg := by
  let hFin := lemFinite_forward em μ d φ hφ hSome
  let F := finiteObjective em μ d φ hφ.admissible hFin
  refine ⟨hFin,?_⟩
  constructor
  · intro hZero
    obtain ⟨_,hFin',m,hm,r,hr,hInv,hMinGLB,_⟩ :=
      diametro em μ hProb d hBorel hProper φ hφ hSome
    have hGLB : IsGLB (Set.range F) (F m) := hMinGLB
    have hFm : F m = 0 := BracketedReal.le_antisymm (hZero.2 hGLB.1) (hGLB.2 hZero.1)
    exact ⟨m,(zero_value_iff_dirac em μ hProb d hBorel φ hφ.admissible m (hFin m)).mp hFm⟩
  · rintro ⟨p,hDirac⟩
    have hFp : F p = 0 :=
      (zero_value_iff_dirac em μ hProb d hBorel φ hφ.admissible p (hFin p)).mpr hDirac
    constructor
    · rintro v ⟨x,rfl⟩
      exact finiteRadialObjective_nonnegative em μ d φ hφ.admissible.nonnegative hFin x
    · intro b hb
      exact (hb ⟨p,rfl⟩).trans_eq hFp

end PhiMeans.ChoiceFree.PHI1
