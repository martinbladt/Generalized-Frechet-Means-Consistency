module

public import PHI1Paper.RoundInvariantProbability

@[expose] public section

/-! # The actual great circle and a sharp mean-set diameter example

The circle is the unit Cartesian sphere intersected with the plane
perpendicular to a supplied pole. Its metric is the inherited canonical
angular metric. Antipodal invariance alone forces a linear objective pi/2.
The equal-two-antipodes law gives an explicit probability realizing the
sharp diameter without assuming a construction of uniform measure.
-/
namespace PhiMeans.ChoiceFree.CutEuclidean
open Set BracketedReal ExtendedCutIntegral PHI1ACFree.CompactAnalysis
open PHI1Paper.AntipodalProbability
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "S" => CutCartesianUnitSphere
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

/-- The literal equatorial great circle, without a chosen orthonormal frame. -/
def CutEquatorialCircle (p : S) := {y : S // y ∈ cutSphereEquator p}

def cutEquatorialDistance (em : ∀ P : Prop, P ∨ ¬P) (p : S) :
    DistanceData C (CutEquatorialCircle p) :=
  cutSubtypeDistanceData (cutRoundAngularDistance em) (cutSphereEquator p)

def cutEquatorialAntipode (p : S) (x : CutEquatorialCircle p) : CutEquatorialCircle p :=
  ⟨cutCartesianAntipode x.1,by
    change dot (cutCartesianAntipode x.1).1 p.1=0
    rw [dot_comm,cutCartesianAntipode_dot,dot_comm,x.2,neg_zero]⟩

theorem cutEquatorialAntipode_involutive (p : S) (x : CutEquatorialCircle p) :
    cutEquatorialAntipode p (cutEquatorialAntipode p x)=x :=
  Subtype.ext (cutCartesianAntipode_involutive x.1)

def cutEquatorialAntipodeEquiv (p : S) : CutEquatorialCircle p ≃ CutEquatorialCircle p where
  toFun := cutEquatorialAntipode p
  invFun := cutEquatorialAntipode p
  left_inv := cutEquatorialAntipode_involutive p
  right_inv := cutEquatorialAntipode_involutive p

theorem cutEquatorialAntipode_isometry (em : ∀ P : Prop, P ∨ ¬P) (p : S)
    (x y : CutEquatorialCircle p) :
    (cutEquatorialDistance em p).dist (cutEquatorialAntipode p x) (cutEquatorialAntipode p y)=
      (cutEquatorialDistance em p).dist x y := cutCartesianAntipode_isometry em x.1 y.1

theorem cutEquatorialAntipode_borel_measurable (em : ∀ P : Prop, P ∨ ¬P) (p : S) :
    @Measurable (CutEquatorialCircle p) (CutEquatorialCircle p)
      (cutBorelSpace (cutEquatorialDistance em p)) (cutBorelSpace (cutEquatorialDistance em p))
      (cutEquatorialAntipodeEquiv p) :=
  cutBorel_measurable_isometry (cutEquatorialDistance em p) (cutEquatorialDistance em p)
    (cutEquatorialAntipodeEquiv p) (cutEquatorialAntipode_isometry em p)

theorem cutEquatorialDistance_complement (em : ∀ P : Prop, P ∨ ¬P) (p : S)
    (x y : CutEquatorialCircle p) :
    (cutEquatorialDistance em p).dist x y+
      (cutEquatorialDistance em p).dist x (cutEquatorialAntipode p y)=cutPi :=
  cutSphereAngle_antipodal_sum em y.1 x.1

theorem cutEquatorialDistance_antipodal (em : ∀ P : Prop, P ∨ ¬P) (p : S)
    (x : CutEquatorialCircle p) :
    (cutEquatorialDistance em p).dist x (cutEquatorialAntipode p x)=cutPi :=
  cutSphereAngle_antipodal_distance em x.1

/-- A point of the actual equator exists; no point-selection function is used. -/
theorem cutEquatorialCircle_nonempty (em : ∀ P : Prop, P ∨ ¬P) (p : S) :
    Nonempty (CutEquatorialCircle p) := by
  obtain ⟨y,hy⟩ := exists_cutCartesianUnitSphere_perpendicular em p
  exact ⟨⟨y,hy⟩⟩

/-- The actual angular diameter is pi, witnessed by an antipodal pair. -/
theorem cutEquatorialDistance_diameter (em : ∀ P : Prop, P ∨ ¬P) (p : S) :
    IsLUB {r : C | ∃ x y : CutEquatorialCircle p, (cutEquatorialDistance em p).dist x y=r} cutPi := by
  constructor
  · rintro r ⟨x,y,rfl⟩
    exact cutSphereAngle_le_pi em x.1 y.1
  · intro b hb
    obtain ⟨x⟩ := cutEquatorialCircle_nonempty em p
    exact hb ⟨x,cutEquatorialAntipode p x,cutEquatorialDistance_antipodal em p x⟩

/-- Any supplied antipodal-invariant Borel probability has the constant
actual linear-loss objective pi/2 on the whole great circle. -/
theorem cutEquatorialInvariant_linear_objective (em : ∀ P : Prop, P ∨ ¬P) (p : S) :
    let d := cutEquatorialDistance em p
    letI : MeasurableSpace (CutEquatorialCircle p) := cutBorelSpace d
    ∀ μ : CutMeasure (CutEquatorialCircle p), μ.total=1 →
      μ.map (cutEquatorialAntipodeEquiv p) (cutEquatorialAntipode_borel_measurable em p)=μ →
      ∀ z : CutEquatorialCircle p,
        radialObjective μ d (fun t => t) z={r : Q | (cutHalf*cutPi).lower r} := by
  let d := cutEquatorialDistance em p
  letI : MeasurableSpace (CutEquatorialCircle p) := cutBorelSpace d
  dsimp only
  intro μ hProb hInv z
  have hF : HasFiniteValue μ (fun y => d.dist z y) :=
    bounded_finite μ (fun y => cutSphereAngle_le_pi em z.1 y.1)
  have H := complementary_linear_value em μ hProb (cutEquatorialAntipodeEquiv p)
    (cutEquatorialAntipode_borel_measurable em p) (cutEquatorialAntipode_borel_measurable em p)
    hInv (d.nonnegative z) cutPi_positive.nonneg
    (measurable_distance d (cutBorelSpace_open_measurable d) z)
    (cutEquatorialDistance_complement em p z) hF
  exact (finiteValue_lower em μ (d.nonnegative z) hF).trans
    (congrArg (fun c : C => {r : Q | c.lower r}) H)

theorem cutEquatorialInvariant_linear_meanSet (em : ∀ P : Prop, P ∨ ¬P) (p : S) :
    let d := cutEquatorialDistance em p
    letI : MeasurableSpace (CutEquatorialCircle p) := cutBorelSpace d
    ∀ μ : CutMeasure (CutEquatorialCircle p), μ.total=1 →
      μ.map (cutEquatorialAntipodeEquiv p) (cutEquatorialAntipode_borel_measurable em p)=μ →
      radialMinimizers μ d (fun t => t)=univ := by
  let d := cutEquatorialDistance em p
  letI : MeasurableSpace (CutEquatorialCircle p) := cutBorelSpace d
  dsimp only
  intro μ hProb hInv
  apply Set.ext
  intro z
  constructor
  · exact fun _ => trivial
  · intro _ w r hr
    exact (Set.ext_iff.mp (cutEquatorialInvariant_linear_objective em p μ hProb hInv w) r).mpr
      ((Set.ext_iff.mp (cutEquatorialInvariant_linear_objective em p μ hProb hInv z) r).mp hr)

/-- An explicitly constructed finite law already attains the sharp bound. -/
theorem cutEquatorial_equalAntipodes_linear_objective (em : ∀ P : Prop, P ∨ ¬P)
    (p : S) (x z : CutEquatorialCircle p) :
    let d := cutEquatorialDistance em p
    letI : MeasurableSpace (CutEquatorialCircle p) := cutBorelSpace d
    radialObjective (cutEqualTwoAtomMeasure em x (cutEquatorialAntipode p x)) d (fun t => t) z=
      {r : Q | (cutHalf*cutPi).lower r} := by
  let d := cutEquatorialDistance em p
  letI : MeasurableSpace (CutEquatorialCircle p) := cutBorelSpace d
  have H := lowerIntegral_cutEqualTwoAtomMeasure em x (cutEquatorialAntipode p x)
    (cutBorel_measurable_singleton d em x)
    (cutBorel_measurable_singleton d em (cutEquatorialAntipode p x))
    (fun y => d.dist z y) (d.nonnegative z)
  have he : cutHalf*(d.dist z x+d.dist z (cutEquatorialAntipode p x))=cutHalf*cutPi :=
    congrArg (fun c : C => cutHalf*c) (cutEquatorialDistance_complement em p z x)
  exact H.trans (congrArg (fun c : C => {r : Q | c.lower r}) he)

theorem cutEquatorial_equalAntipodes_linear_meanSet (em : ∀ P : Prop, P ∨ ¬P)
    (p : S) (x : CutEquatorialCircle p) :
    let d := cutEquatorialDistance em p
    letI : MeasurableSpace (CutEquatorialCircle p) := cutBorelSpace d
    radialMinimizers (cutEqualTwoAtomMeasure em x (cutEquatorialAntipode p x)) d (fun t => t)=univ := by
  let d := cutEquatorialDistance em p
  letI : MeasurableSpace (CutEquatorialCircle p) := cutBorelSpace d
  apply Set.ext
  intro z
  constructor
  · exact fun _ => trivial
  · intro _ w r hr
    exact (Set.ext_iff.mp (cutEquatorial_equalAntipodes_linear_objective em p x w) r).mpr
      ((Set.ext_iff.mp (cutEquatorial_equalAntipodes_linear_objective em p x z) r).mp hr)

/-- There exists an actual Borel probability whose linear mean set is the
entire circle, with value pi/2 and diameter pi. -/
theorem cutEquatorial_sharpDiameter_example (em : ∀ P : Prop, P ∨ ¬P) (p : S) :
    let d := cutEquatorialDistance em p
    letI : MeasurableSpace (CutEquatorialCircle p) := cutBorelSpace d
    ∃ μ : CutMeasure (CutEquatorialCircle p), μ.total=1 ∧
      radialMinimizers μ d (fun t => t)=univ ∧
      (∀ z,radialObjective μ d (fun t => t) z={r : Q | (cutHalf*cutPi).lower r}) ∧
      IsLUB {r : C | ∃ x y : CutEquatorialCircle p, d.dist x y=r} cutPi := by
  let d := cutEquatorialDistance em p
  letI : MeasurableSpace (CutEquatorialCircle p) := cutBorelSpace d
  obtain ⟨x⟩ := cutEquatorialCircle_nonempty em p
  exact ⟨cutEqualTwoAtomMeasure em x (cutEquatorialAntipode p x),
    cutEqualTwoAtomMeasure_total em x (cutEquatorialAntipode p x),
    cutEquatorial_equalAntipodes_linear_meanSet em p x,
    cutEquatorial_equalAntipodes_linear_objective em p x,
    cutEquatorialDistance_diameter em p⟩

end PhiMeans.ChoiceFree.CutEuclidean
