module

public import PHI1Paper.Native.ChoiceFreeCutFiniteAtomicIntegral
public import PHI1Paper.BorelSingleton
public import PHI1ACFree.Native.ChoiceFreeCutPowerLoss

@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

def TwoPointInterval (L : C) := {t : C // 0 ≤ t ∧ t ≤ L}

def twoPointIntervalMetric (L : C) : DistanceData C (TwoPointInterval L) where
  dist x y := cutDistanceData.dist x.1 y.1
  nonnegative x y := cutDistanceData.nonnegative x.1 y.1
  eq_zero_iff x y := ⟨fun h => Subtype.ext ((cutDistanceData.eq_zero_iff _ _).mp h),
    fun h => (cutDistanceData.eq_zero_iff _ _).mpr (congrArg Subtype.val h)⟩
  symmetric x y := cutDistanceData.symmetric x.1 y.1
  triangle x y z := cutDistanceData.triangle x.1 y.1 z.1

instance twoPointIntervalBorel (L : C) : MeasurableSpace (TwoPointInterval L) :=
  cutBorelSpace (twoPointIntervalMetric L)

def twoPointLeft (L : PositiveCut) : TwoPointInterval L.1 := ⟨0,le_rfl,L.2.nonneg⟩
def twoPointRight (L : PositiveCut) : TwoPointInterval L.1 := ⟨L.1,L.2.nonneg,le_rfl⟩

private theorem abs_nonnegative12 {x : C} (h : 0 ≤ x) : cutAbs x = x := by
  have h' := BracketedReal.add_le_add h (BracketedReal.le_refl (-x))
  rw [_root_.zero_add,add_neg_cancel] at h'
  rw [cutAbs,posPart_of_nonneg h,posPart_of_nonpos h',_root_.add_zero]

theorem twoPointInterval_dist_left (L : PositiveCut) (x : TwoPointInterval L.1) :
    (twoPointIntervalMetric L.1).dist x (twoPointLeft L) = x.1 := by
  change cutAbs (x.1-0) = _
  rw [sub_zero,abs_nonnegative12 x.2.1]

theorem twoPointInterval_dist_right (L : PositiveCut) (x : TwoPointInterval L.1) :
    (twoPointIntervalMetric L.1).dist x (twoPointRight L) = L.1-x.1 := by
  change cutAbs (x.1-L.1) = _
  rw [show x.1-L.1 = -(L.1-x.1) by ring,cutAbs_neg,abs_nonnegative12 (sub_nonneg.mpr x.2.2)]

/-- The probability `a δ₀ + (1-a) δL` on the closed interval. -/
def twoPointIntervalMeasure (em : ∀ P : Prop, P ∨ ¬ P) (L a : PositiveCut)
    (hb : HasPositiveLowerBound (1-a.1)) : CutMeasure (TwoPointInterval L.1) :=
  cutFiniteAtomicMeasure em [(twoPointLeft L,⟨a.1,a.2.nonneg⟩),
    (twoPointRight L,⟨1-a.1,hb.nonneg⟩)]

theorem twoPointIntervalMeasure_total (em : ∀ P : Prop, P ∨ ¬ P) (L a : PositiveCut)
    (hb : HasPositiveLowerBound (1-a.1)) : (twoPointIntervalMeasure em L a hb).total = 1 := by
  unfold twoPointIntervalMeasure
  rw [cutFiniteAtomicMeasure_total]
  change a.1+(1-a.1+0) = 1
  ring

/-- Exact ordinary extended radial objective on the actual interval for
any loss nonnegative on the ray, without a representation premise. -/
theorem twoPointInterval_objective (em : ∀ P : Prop, P ∨ ¬ P) (L a : PositiveCut)
    (hb : HasPositiveLowerBound (1-a.1)) (φ : C → C) (hφ : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (x : TwoPointInterval L.1) :
    radialObjective (twoPointIntervalMeasure em L a hb) (twoPointIntervalMetric L.1) φ x =
      {r : Q | (a.1*φ x.1+(1-a.1)*φ (L.1-x.1)).lower r} := by
  unfold radialObjective twoPointIntervalMeasure
  rw [lowerIntegral_cutFiniteAtomicMeasure em _
    (fun atom _ => cutBorel_measurable_singleton (twoPointIntervalMetric L.1) em atom.1) _
    (fun y => hφ _ ((twoPointIntervalMetric L.1).nonnegative x y))]
  change {r : Q | (a.1*φ ((twoPointIntervalMetric L.1).dist x (twoPointLeft L))+
    ((1-a.1)*φ ((twoPointIntervalMetric L.1).dist x (twoPointRight L))+0)).lower r} = _
  rw [twoPointInterval_dist_left,twoPointInterval_dist_right,_root_.add_zero]

end PhiMeans.ChoiceFree.PHI1
