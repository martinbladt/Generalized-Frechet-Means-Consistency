module

public import PHI1Paper.RoundAngularMetric
public import PHI1Paper.AntipodalMetricMeanSet

@[expose] public section

/-! # Exact equatorial means for arbitrary Cartesian antipodes

The metric is the canonical half-turn cosine metric, whose complete metric
axioms were proved in AngularMetric. Actual equal-atom Borel probabilities
are used, with their actual extended lower integrals.
-/

namespace PhiMeans.ChoiceFree.CutEuclidean

open BracketedReal Set PHI1ACFree.CompactAnalysis

local notation "C" => CutReal
local notation "Q" => ConstructiveRational

private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

/-- The literal antipodal vector on the Cartesian sphere. -/
def cutCartesianAntipode (p : CutCartesianUnitSphere) : CutCartesianUnitSphere :=
  ⟨-p.1,(norm_neg p.1).trans p.2⟩

theorem cutCartesianAntipode_involutive (p : CutCartesianUnitSphere) :
    cutCartesianAntipode (cutCartesianAntipode p) = p :=
  Subtype.ext (neg_neg p.1)

theorem cutCartesianAntipode_dot (x p : CutCartesianUnitSphere) :
    dot x.1 (cutCartesianAntipode p).1 = -dot x.1 p.1 := by
  change dot x.1 (-p.1) = _
  rw [← neg_one_smul C p.1,dot_comm x.1 ((-1 : C) • p.1),dot_smul,
    dot_comm p.1 x.1,neg_one_mul]

/-- The antipodal angle complement is derived from cosine reflection. -/
theorem cutSphereAngle_antipode_right (em : ∀ P : Prop, P ∨ ¬P)
    (x p : CutCartesianUnitSphere) :
    cutSphereAngle em x (cutCartesianAntipode p) = cutPi-cutSphereAngle em x p := by
  apply cutSphereAngle_eq em x (cutCartesianAntipode p)
    (sub_nonneg.mpr (cutSphereAngle_le_pi em x p))
    (sub_le_self _ (cutSphereAngle_nonnegative em x p))
  rw [cutCos_cutPi_sub,cutSphereAngle_cos,cutCartesianAntipode_dot]

/-- Every point has complementary distances to an arbitrary antipodal pair. -/
theorem cutSphereAngle_antipodal_sum (em : ∀ P : Prop, P ∨ ¬P)
    (p x : CutCartesianUnitSphere) :
    cutSphereAngle em x p+cutSphereAngle em x (cutCartesianAntipode p) = cutPi := by
  rw [cutSphereAngle_antipode_right]
  ring

theorem cutSphereAngle_antipodal_distance (em : ∀ P : Prop, P ∨ ¬P)
    (p : CutCartesianUnitSphere) :
    cutSphereAngle em p (cutCartesianAntipode p) = cutPi := by
  rw [cutSphereAngle_antipode_right,cutSphereAngle_self,sub_zero]

/-- Orthogonality is equivalent to angular distance pi/2. -/
theorem cutSphereAngle_eq_half_pi_iff (em : ∀ P : Prop, P ∨ ¬P)
    (x p : CutCartesianUnitSphere) :
    cutSphereAngle em x p = cutHalf*cutPi ↔ dot x.1 p.1 = 0 := by
  have hmid : cutCos (cutHalf*cutPi) = 0 := cutCos_half_pi_zero
  constructor
  · intro h
    rw [← cutSphereAngle_cos em x p,h,hmid]
  · intro h
    apply cutSphereAngle_eq em x p (mul_nonneg cutHalf_nonnegative cutPi_positive.nonneg)
    · have hHalf : cutHalf ≤ (1 : C) :=
        (le_add_of_nonneg_right cutHalf_nonnegative).trans_eq cutHalf_add_self
      exact (cut_mul_le_mul_right hHalf cutPi_positive.nonneg).trans_eq (one_mul _)
    · exact hmid.trans h.symm

/-- A midpoint exists for every antipodal pair, with no midpoint selector. -/
theorem exists_cutSphereAngle_antipodal_midpoint (em : ∀ P : Prop, P ∨ ¬P)
    (p : CutCartesianUnitSphere) :
    ∃ m : CutCartesianUnitSphere, cutSphereAngle em m p = cutHalf*cutPi := by
  obtain ⟨m,hm⟩ := exists_cutCartesianUnitSphere_perpendicular em p
  exact ⟨m,(cutSphereAngle_eq_half_pi_iff em m p).mpr hm⟩

/-- The entire actual mean set for any antipodal pair is its pi/2 equator. -/
theorem cutRoundAngular_equalAntipodes_meanSet (em : ∀ P : Prop, P ∨ ¬P)
    (p : CutCartesianUnitSphere) :
    let d := cutRoundAngularDistance em
    letI : MeasurableSpace CutCartesianUnitSphere := cutBorelSpace d
    ExtendedCutIntegral.radialMinimizers (cutEqualTwoAtomMeasure em p (cutCartesianAntipode p))
      d (fun t => t*t) =
      {x : CutCartesianUnitSphere | d.dist x p = cutHalf*cutPi ∧
        d.dist x (cutCartesianAntipode p) = cutHalf*cutPi} := by
  let d := cutRoundAngularDistance em
  letI : MeasurableSpace CutCartesianUnitSphere := cutBorelSpace d
  obtain ⟨m,hm⟩ := exists_cutSphereAngle_antipodal_midpoint em p
  exact (radialMinimizers_equalTwoAtom_square_eq em d p (cutCartesianAntipode p)
    (cutBorel_measurable_singleton d em p)
    (cutBorel_measurable_singleton d em (cutCartesianAntipode p))).trans
      (cutArgminSet_antipodalSquared d p (cutCartesianAntipode p) cutPi
        (cutSphereAngle_antipodal_sum em p) m hm)

/-- The equator is the literal great circle perpendicular to the pole vector. -/
theorem cutRoundAngular_equalAntipodes_meanSet_orthogonal (em : ∀ P : Prop, P ∨ ¬P)
    (p : CutCartesianUnitSphere) :
    let d := cutRoundAngularDistance em
    letI : MeasurableSpace CutCartesianUnitSphere := cutBorelSpace d
    ExtendedCutIntegral.radialMinimizers (cutEqualTwoAtomMeasure em p (cutCartesianAntipode p))
      d (fun t => t*t) = {x : CutCartesianUnitSphere | dot x.1 p.1 = 0} := by
  let d := cutRoundAngularDistance em
  letI : MeasurableSpace CutCartesianUnitSphere := cutBorelSpace d
  refine (cutRoundAngular_equalAntipodes_meanSet em p).trans ?_
  apply Set.ext
  intro x
  change (cutSphereAngle em x p = cutHalf*cutPi ∧
    cutSphereAngle em x (cutCartesianAntipode p) = cutHalf*cutPi) ↔ dot x.1 p.1 = 0
  constructor
  · exact fun h => (cutSphereAngle_eq_half_pi_iff em x p).mp h.1
  · intro h
    refine ⟨(cutSphereAngle_eq_half_pi_iff em x p).mpr h,?_⟩
    apply (cutSphereAngle_eq_half_pi_iff em x (cutCartesianAntipode p)).mpr
    rw [cutCartesianAntipode_dot,h,neg_zero]

/-- The normalized atomic law has mass one in the canonical angular Borel space. -/
theorem cutRoundAngular_equalAntipodes_probability (em : ∀ P : Prop, P ∨ ¬P)
    (p : CutCartesianUnitSphere) :
    letI : MeasurableSpace CutCartesianUnitSphere := cutBorelSpace (cutRoundAngularDistance em)
    (cutEqualTwoAtomMeasure em p (cutCartesianAntipode p)).total = 1 := by
  letI : MeasurableSpace CutCartesianUnitSphere := cutBorelSpace (cutRoundAngularDistance em)
  exact cutEqualTwoAtomMeasure_total em p (cutCartesianAntipode p)

/-- The actual extended objective equals the finite completed-square formula. -/
theorem cutRoundAngular_equalAntipodes_objective (em : ∀ P : Prop, P ∨ ¬P)
    (p x : CutCartesianUnitSphere) :
    let d := cutRoundAngularDistance em
    letI : MeasurableSpace CutCartesianUnitSphere := cutBorelSpace d
    ExtendedCutIntegral.radialObjective (cutEqualTwoAtomMeasure em p (cutCartesianAntipode p))
      d (fun t => t*t) x =
      {r : Q | ((cutHalf*cutPi)*(cutHalf*cutPi)+
        (cutSphereAngle em x p-cutHalf*cutPi)*(cutSphereAngle em x p-cutHalf*cutPi)).lower r} := by
  let d := cutRoundAngularDistance em
  letI : MeasurableSpace CutCartesianUnitSphere := cutBorelSpace d
  have h : ExtendedCutIntegral.radialObjective
      (cutEqualTwoAtomMeasure em p (cutCartesianAntipode p)) d (fun t => t*t) x =
      {r : Q | (cutAntipodalSquaredObjective d p (cutCartesianAntipode p) x).lower r} :=
    lowerIntegral_cutEqualTwoAtomMeasure em p (cutCartesianAntipode p)
      (cutBorel_measurable_singleton d em p)
      (cutBorel_measurable_singleton d em (cutCartesianAntipode p))
      (fun z => d.dist x z*d.dist x z) (fun z => cutMul_self_nonneg _)
  exact h.trans (congrArg (fun t : C => {r : Q | t.lower r})
    (cutAntipodalSquaredObjective_eq_square d p (cutCartesianAntipode p) cutPi
      (cutSphereAngle_antipodal_sum em p) x))

/-- The printed two-point formulation, allowing a supplied antipodal point q. -/
theorem cutRoundAngular_antipodalPair_meanSet (em : ∀ P : Prop, P ∨ ¬P)
    (p q : CutCartesianUnitSphere) (hpq : q.1 = -p.1) :
    let d := cutRoundAngularDistance em
    letI : MeasurableSpace CutCartesianUnitSphere := cutBorelSpace d
    ExtendedCutIntegral.radialMinimizers (cutEqualTwoAtomMeasure em p q) d (fun t => t*t) =
      {x : CutCartesianUnitSphere | d.dist x p = cutHalf*cutPi ∧ d.dist x q = cutHalf*cutPi} := by
  have he : q = cutCartesianAntipode p := Subtype.ext hpq
  rw [he]
  exact cutRoundAngular_equalAntipodes_meanSet em p

end PhiMeans.ChoiceFree.CutEuclidean
