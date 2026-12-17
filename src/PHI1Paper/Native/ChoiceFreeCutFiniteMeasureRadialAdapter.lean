module

public import PHI1Paper.Native.ChoiceFreeCutRepresentedPositiveIntegral
@[expose] public section

/-! # Bounded radial objectives for a supplied finite measure

Candidate source, not kernel checked. Threshold measurability (not a decision
procedure), geometric exchanges and positive local masses are explicit.
-/
namespace PhiMeans.ChoiceFree
open Set BracketedReal

local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

variable {X : Type*} [MeasurableSpace X]

/-- Nonnegative bounded observables have a bounded cut absolute value. -/
theorem cutAbs_le_of_nonnegative_le {a B : C} (ha : 0 ≤ a) (hB : a ≤ B) :
    cutAbs a ≤ B :=
  (cutAbs_le_iff (ha.trans hB)).mpr ⟨hB,(neg_nonpos.mpr ha).trans (ha.trans hB)⟩

/-- The weighted objective has an actual L¹ representation for every competitor.
The product is formed from two represented bounded factors. -/
def cutBoundedRadialWeightedL1 (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (d : DistanceData C X) (p y : X) (cap : C)
    (density loss : C → C) (hBound : ∀ x z, d.dist x z ≤ cap)
    (hDen : AntitoneOn density (Icc 0 cap)) (hLoss : MonotoneOn loss (Icc 0 cap))
    (hDen0 : ∀ t ∈ Icc 0 cap, 0 ≤ density t) (hLoss0 : ∀ t ∈ Icc 0 cap, 0 ≤ loss t)
    (hmDen : HasMeasurableCutThresholds (fun x => density (d.dist x p)))
    (hmLoss : HasMeasurableCutThresholds (fun x => loss (d.dist x y))) :
    SimpleL1Representation μ (cutWeightedLoss density loss (fun x => d.dist x p) (fun x => d.dist x y)) := by
  have hCap : 0 ≤ cap := (d.nonnegative p p).trans (hBound p p)
  have hr (x z : X) : d.dist x z ∈ Icc 0 cap := ⟨d.nonnegative x z,hBound x z⟩
  have hA0 (x : X) : 0 ≤ density (d.dist x p) := hDen0 _ (hr x p)
  have hB0 (x : X) : 0 ≤ loss (d.dist x y) := hLoss0 _ (hr x y)
  have hA (x : X) : density (d.dist x p) ≤ density 0 :=
    hDen ⟨le_rfl,hCap⟩ (hr x p) (d.nonnegative x p)
  have hB (x : X) : loss (d.dist x y) ≤ loss cap :=
    hLoss (hr x y) ⟨hCap,le_rfl⟩ (hBound x y)
  let A := HasMeasurableCutThresholds.boundedL1 em hmDen μ hA0 hA
  let B := HasMeasurableCutThresholds.boundedL1 em hmLoss μ hB0 hB
  exact A.mulBounded B (hDen0 0 ⟨le_rfl,hCap⟩) (hLoss0 cap ⟨hCap,le_rfl⟩)
    (fun x => cutAbs_le_of_nonnegative_le (hA0 x) (hA x))
    (fun x => cutAbs_le_of_nonnegative_le (hB0 x) (hB x))

/-- Canonical actual integrability of all bounded weighted radial losses. -/
theorem representedCutPositiveIntegral_weightedRadial (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (d : DistanceData C X) (p y : X) (cap : C)
    (density loss : C → C) (hBound : ∀ x z, d.dist x z ≤ cap)
    (hDen : AntitoneOn density (Icc 0 cap)) (hLoss : MonotoneOn loss (Icc 0 cap))
    (hDen0 : ∀ t ∈ Icc 0 cap, 0 ≤ density t) (hLoss0 : ∀ t ∈ Icc 0 cap, 0 ≤ loss t)
    (hmDen : HasMeasurableCutThresholds (fun x => density (d.dist x p)))
    (hmLoss : HasMeasurableCutThresholds (fun x => loss (d.dist x y))) :
    (representedCutPositiveIntegral μ).Integrable
      (cutWeightedLoss density loss (fun x => d.dist x p) (fun x => d.dist x y)) :=
  ⟨cutBoundedRadialWeightedL1 em μ d p y cap density loss hBound hDen hLoss hDen0 hLoss0 hmDen hmLoss⟩

/-- The first-paper comparison from a supplied finite measure, without threshold
membership decisions or a separately postulated integrable weighted loss.
The exchanges are existential for each positively separated competitor. -/
theorem boundedRadial_uniqueMinimum_of_measurableThresholds
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (d : DistanceData C X) (p : X)
    (cap : C) (density loss : C → C) (hBound : ∀ x y, d.dist x y ≤ cap)
    (hDen : AntitoneOn density (Icc 0 cap)) (hLoss : MonotoneOn loss (Icc 0 cap))
    (hDen0 : ∀ t ∈ Icc 0 cap, 0 ≤ density t) (hLoss0 : ∀ t ∈ Icc 0 cap, 0 ≤ loss t)
    (hmDen : HasMeasurableCutThresholds (fun x => density (d.dist x p)))
    (hmLoss : ∀ y, HasMeasurableCutThresholds (fun x => loss (d.dist x y)))
    (hDensityGap : ∀ {a b : Q}, 0 ≤ a → a < b → q b ≤ cap →
      HasPositiveLowerBound (density (q a) - density (q b)))
    (hLossGap : ∀ {a b : Q}, 0 ≤ a → a < b → q b ≤ cap →
      HasPositiveLowerBound (loss (q b) - loss (q a)))
    (hExchange : ∀ y, HasPositiveLowerBound (d.dist p y) →
      ∃ R : CutMetricExchange d p y, ∃ hT : Measurable R.map, μ.map R.map hT = μ)
    (hBall : ∀ r : Q, MeasurableSet {x | d.dist x p ≤ q r})
    (hMass : ∀ r : Q, 0 < r → HasPositiveLowerBound (μ.value {x | d.dist x p ≤ q r} (hBall r))) :
    let I := representedCutPositiveIntegral μ
    let hF (y : X) := representedCutPositiveIntegral_weightedRadial em μ d p y cap density loss
      hBound hDen hLoss hDen0 hLoss0 hmDen (hmLoss y)
    let F (y : X) := I.value _ (hF y)
    ∀ y, F p ≤ F y ∧ (F y ≤ F p → y = p) := by
  dsimp only
  intro y
  let I := representedCutPositiveIntegral μ
  let hF (z : X) := representedCutPositiveIntegral_weightedRadial em μ d p z cap density loss
    hBound hDen hLoss hDen0 hLoss0 hmDen (hmLoss z)
  have hEx : ∀ z, HasPositiveLowerBound (d.dist p z) →
      Nonempty (CutIntegralRadiusExchange I (fun x => d.dist x p) (fun x => d.dist x z)) := by
    intro z hz
    obtain ⟨R,hT,hMap⟩ := hExchange z hz
    exact ⟨R.toIntegralRadiusExchange I (representedCutPositiveIntegral_preserves μ R.map hT hMap)⟩
  exact I.symmetric_unique_minimum_on_boundedMetric d p cap hBound hEx hDen hLoss
    hDensityGap hLossGap (hF p) (representedCutPositiveIntegral_localTests em μ d p hBall hMass) y (hF y)

end PhiMeans.ChoiceFree
