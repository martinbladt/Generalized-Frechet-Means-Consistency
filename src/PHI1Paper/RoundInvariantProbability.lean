module

public import PHI1Paper.RadialSquareSupport
public import PHI1Paper.SpherePolarAlgebra

@[expose] public section

/-! # Antipodal-invariant laws on the actual round sphere

The complement identity, measurability, integrability, and variance formula
are all derived for the canonical angular metric. The final polar theorem
uses only a supplied invariant probability, concentration on the equator,
and actual metric support on that equator.
-/
namespace PhiMeans.ChoiceFree.CutEuclidean
open Set BracketedReal ExtendedCutIntegral PHI1ACFree.CompactAnalysis
open PHI1Paper.AntipodalProbability
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "S" => CutCartesianUnitSphere
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2500) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2500) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H

/-- The actual antipodal involution as an explicit equivalence. -/
def cutCartesianAntipodeEquiv : S ≃ S where
  toFun := cutCartesianAntipode
  invFun := cutCartesianAntipode
  left_inv := cutCartesianAntipode_involutive
  right_inv := cutCartesianAntipode_involutive

theorem cutCartesianAntipode_isometry (em : ∀ P : Prop, P ∨ ¬P) (x y : S) :
    cutSphereAngle em (cutCartesianAntipode x) (cutCartesianAntipode y) =
      cutSphereAngle em x y := by
  apply cutSphereAngle_preserved_of_dot em cutCartesianAntipode
  intro a b
  rw [cutCartesianAntipode_dot,dot_comm,cutCartesianAntipode_dot,dot_comm,neg_neg]

theorem cutCartesianAntipode_borel_measurable (em : ∀ P : Prop, P ∨ ¬P) :
    @Measurable S S (cutBorelSpace (cutRoundAngularDistance em))
      (cutBorelSpace (cutRoundAngularDistance em)) cutCartesianAntipodeEquiv :=
  cutBorel_measurable_isometry (cutRoundAngularDistance em) (cutRoundAngularDistance em)
    cutCartesianAntipodeEquiv (cutCartesianAntipode_isometry em)

def cutSphereEquator (p : S) : Set S := {y | dot y.1 p.1=0}

def cutSphereSquareDeviation (em : ∀ P : Prop, P ∨ ¬P) (z y : S) : C :=
  (cutSphereAngle em z y-cutHalf*cutPi)*(cutSphereAngle em z y-cutHalf*cutPi)

theorem cutSphereSquareDeviation_nonnegative (em : ∀ P : Prop, P ∨ ¬P) (z y : S) :
    0 ≤ cutSphereSquareDeviation em z y := cutMul_self_nonneg _

theorem cutSphere_halfPi_bounds : 0 ≤ cutHalf*cutPi ∧ cutHalf*cutPi ≤ cutPi := by
  refine ⟨mul_nonneg cutHalf_nonnegative cutPi_positive.nonneg,?_⟩
  have hHalf : cutHalf ≤ (1 : C) :=
    (le_add_of_nonneg_right cutHalf_nonnegative).trans_eq cutHalf_add_self
  exact (cut_mul_le_mul_right hHalf cutPi_positive.nonneg).trans_eq (one_mul _)

theorem cutSphereSquareDeviation_zero_iff (em : ∀ P : Prop, P ∨ ¬P) (z y : S) :
    cutSphereSquareDeviation em z y=0 ↔ dot z.1 y.1=0 := by
  unfold cutSphereSquareDeviation
  rw [cutMul_self_eq_zero_iff,sub_eq_zero,cutSphereAngle_eq_half_pi_iff]

theorem cutSphereSquareDeviation_local (em : ∀ P : Prop, P ∨ ¬P) (z : S) :
    ∀ x : S, ∀ η : Q, 0 < η → ∃ r : Q, 0 < r ∧
      ∀ y : S, cutSphereAngle em x y ≤ ofBase r →
        cutSphereSquareDeviation em z x ≤ cutSphereSquareDeviation em z y+ofBase η :=
  shifted_square_local_modulus (cutRoundAngularDistance em) z cutPi_positive.nonneg
    cutSphere_halfPi_bounds.1 cutSphere_halfPi_bounds.2 (cutSphereAngle_le_pi em z)

section SuppliedSigmaAlgebra
variable [MeasurableSpace S]

theorem cutSphereSquareDeviation_measurable (em : ∀ P : Prop, P ∨ ¬P)
    (hBorel : CutBorelMeasurable (cutRoundAngularDistance em)) (z : S) :
    HasMeasurableCutLowerRays (cutSphereSquareDeviation em z) := by
  have hm := (measurable_distance (cutRoundAngularDistance em) hBorel z).sub em
    (HasMeasurableCutLowerRays.const em (cutHalf*cutPi))
  exact hm.mul em hm

theorem cutSphereEquator_measurable (em : ∀ P : Prop, P ∨ ¬P)
    (hBorel : CutBorelMeasurable (cutRoundAngularDistance em)) (p : S) :
    MeasurableSet (cutSphereEquator p) := by
  have h := zero_set_measurable em (cutRoundAngularDistance em) hBorel
    (cutSphereSquareDeviation_nonnegative em p) (cutSphereSquareDeviation_local em p)
  have he : {y | cutSphereSquareDeviation em p y=0}=cutSphereEquator p := by
    apply Set.ext
    intro y
    change cutSphereSquareDeviation em p y=0 ↔ dot y.1 p.1=0
    rw [cutSphereSquareDeviation_zero_iff,dot_comm]
  rwa [he] at h

theorem cutSphereSquared_finite (em : ∀ P : Prop, P ∨ ¬P) (μ : CutMeasure S) (z : S) :
    HasFiniteValue μ (fun y => cutSphereAngle em z y*cutSphereAngle em z y) :=
  bounded_finite μ (fun y =>
    (cut_mul_le_mul_left (cutSphereAngle_le_pi em z y) (cutSphereAngle_nonnegative em z y)).trans
      (cut_mul_le_mul_right (cutSphereAngle_le_pi em z y) cutPi_positive.nonneg))

theorem cutSphereDeviation_finite (em : ∀ P : Prop, P ∨ ¬P) (μ : CutMeasure S) (z : S) :
    HasFiniteValue μ (cutSphereSquareDeviation em z) :=
  bounded_finite μ (fun y => shifted_square_le (cutRoundAngularDistance em) z y
    cutPi_positive.nonneg cutSphere_halfPi_bounds.1 cutSphere_halfPi_bounds.2
    (cutSphereAngle_le_pi em z y))

def cutSphereSquaredValue (em : ∀ P : Prop, P ∨ ¬P) (μ : CutMeasure S) (z : S) : C :=
  finiteValue em μ (fun y => cutSphereAngle em z y*cutSphereAngle em z y)
    (fun y => cutMul_self_nonneg _) (cutSphereSquared_finite em μ z)

def cutSphereDeviationValue (em : ∀ P : Prop, P ∨ ¬P) (μ : CutMeasure S) (z : S) : C :=
  finiteValue em μ (cutSphereSquareDeviation em z)
    (cutSphereSquareDeviation_nonnegative em z) (cutSphereDeviation_finite em μ z)

/-- Actual invariant-probability variance identity on the Cartesian sphere. -/
theorem cutSphereSquaredValue_variance (em : ∀ P : Prop, P ∨ ¬P) (μ : CutMeasure S)
    (hProb : μ.total=1) (hBorel : CutBorelMeasurable (cutRoundAngularDistance em))
    (he : Measurable cutCartesianAntipodeEquiv)
    (hInv : μ.map cutCartesianAntipodeEquiv he=μ) (z : S) :
    cutSphereSquaredValue em μ z = (cutHalf*cutPi)*(cutHalf*cutPi)+cutSphereDeviationValue em μ z := by
  have hFe : HasFiniteValue μ (fun y => cutSphereAngle em z (cutCartesianAntipode y)*
      cutSphereAngle em z (cutCartesianAntipode y)) := bounded_finite μ (fun y =>
    (cut_mul_le_mul_left (cutSphereAngle_le_pi em z (cutCartesianAntipode y))
      (cutSphereAngle_nonnegative em z (cutCartesianAntipode y))).trans
      (cut_mul_le_mul_right (cutSphereAngle_le_pi em z (cutCartesianAntipode y)) cutPi_positive.nonneg))
  exact complementary_square_value em μ hProb cutCartesianAntipodeEquiv he he hInv
    (measurable_distance (cutRoundAngularDistance em) hBorel z)
    (fun y => cutSphereAngle_antipodal_sum em y z)
    (cutSphereSquared_finite em μ z) hFe (cutSphereDeviation_finite em μ z)

theorem cutSphereSquaredValue_minimizer_iff (em : ∀ P : Prop, P ∨ ¬P)
    (μ : CutMeasure S) (z : S) :
    z ∈ radialMinimizers μ (cutRoundAngularDistance em) (fun t => t*t) ↔
      ∀ w : S, cutSphereSquaredValue em μ z ≤ cutSphereSquaredValue em μ w := by
  change (∀ w,lowerIntegral μ (fun y => cutSphereAngle em z y*cutSphereAngle em z y) ⊆
    lowerIntegral μ (fun y => cutSphereAngle em w y*cutSphereAngle em w y)) ↔ _
  have hVal (w : S) := finiteValue_lower em μ (fun y => cutMul_self_nonneg (cutSphereAngle em w y))
    (cutSphereSquared_finite em μ w)
  constructor
  · intro h w
    have H := h w
    rw [hVal z,hVal w] at H
    exact H
  · intro h w
    rw [hVal z,hVal w]
    exact h w

/-- Concentration on an equator puts the pole at the universal lower value. -/
theorem cutSphereSquaredValue_pole (em : ∀ P : Prop, P ∨ ¬P)
    (μ : CutMeasure S) (hProb : μ.total=1)
    (hBorel : CutBorelMeasurable (cutRoundAngularDistance em)) (p : S)
    (hNull : μ.value (cutSphereEquator p)ᶜ (cutSphereEquator_measurable em hBorel p).compl=0) :
    cutSphereSquaredValue em μ p=(cutHalf*cutPi)*(cutHalf*cutPi) := by
  have H := constant_on_full_mass em μ (cutSphereEquator_measurable em hBorel p) hNull
    (fun y => cutMul_self_nonneg (cutSphereAngle em p y)) (cutMul_self_nonneg (cutHalf*cutPi))
    (cutSphereSquared_finite em μ p) (fun y hy => by
      have hh : cutSphereAngle em p y=cutHalf*cutPi :=
        (cutSphereAngle_eq_half_pi_iff em p y).mpr ((dot_comm p.1 y.1).trans hy)
      rw [hh])
  rwa [hProb,mul_one] at H

/-- For an invariant law with full equatorial support, the entire actual
squared-distance mean set consists exactly of the two literal poles. -/
theorem cutRoundAngular_equatorialInvariant_meanSet
    (em : ∀ P : Prop, P ∨ ¬P) (μ : CutMeasure S) (hProb : μ.total=1)
    (hBorel : CutBorelMeasurable (cutRoundAngularDistance em))
    (he : Measurable cutCartesianAntipodeEquiv)
    (hInv : μ.map cutCartesianAntipodeEquiv he=μ) (p : S)
    (hNull : μ.value (cutSphereEquator p)ᶜ (cutSphereEquator_measurable em hBorel p).compl=0)
    (hSupport : ∀ y ∈ cutSphereEquator p, y ∈ cutMeasureSupport (cutRoundAngularDistance em) μ) :
    radialMinimizers μ (cutRoundAngularDistance em) (fun t => t*t)=
      {z : S | z=p ∨ z=cutCartesianAntipode p} := by
  apply Set.ext
  intro z
  rw [cutSphereSquaredValue_minimizer_iff]
  constructor
  · intro hz
    have hV : cutSphereDeviationValue em μ z=0 := by
      apply BracketedReal.le_antisymm
      · have H := hz p
        rw [cutSphereSquaredValue_variance em μ hProb hBorel he hInv z,
          cutSphereSquaredValue_pole em μ hProb hBorel p hNull] at H
        exact le_of_add_le_add_left (H.trans_eq (_root_.add_zero _).symm)
      · exact finiteValue_nonnegative em μ (cutSphereSquareDeviation_nonnegative em z)
          (cutSphereDeviation_finite em μ z)
    apply (cutCartesianUnitSphere_equator_polar em p z).mp
    intro y hy
    apply (cutSphereSquareDeviation_zero_iff em z y).mp
    exact zero_on_support em (cutRoundAngularDistance em) μ
      (cutSphereSquareDeviation_nonnegative em z) (cutSphereSquareDeviation_measurable em hBorel z)
      (cutSphereSquareDeviation_local em z) (cutSphereDeviation_finite em μ z) hV (hSupport y hy)
  · intro hz w
    have hV : cutSphereDeviationValue em μ z=0 := by
      have H := constant_on_full_mass em μ (cutSphereEquator_measurable em hBorel p) hNull
        (cutSphereSquareDeviation_nonnegative em z) (le_rfl : (0 : C) ≤ 0)
        (cutSphereDeviation_finite em μ z) (fun y hy =>
          (cutSphereSquareDeviation_zero_iff em z y).mpr
            ((cutCartesianUnitSphere_equator_polar em p z).mpr hz y hy))
      rwa [zero_mul] at H
    rw [cutSphereSquaredValue_variance em μ hProb hBorel he hInv z,
      cutSphereSquaredValue_variance em μ hProb hBorel he hInv w,hV,_root_.add_zero]
    exact le_add_of_nonneg_right (finiteValue_nonnegative em μ
      (cutSphereSquareDeviation_nonnegative em w) (cutSphereDeviation_finite em μ w))

end SuppliedSigmaAlgebra

/-- Canonical Borel form: the only measure hypotheses are probability,
antipodal invariance, concentration, and full equatorial support. -/
theorem cutRoundAngular_equatorialBorelProbability_meanSet
    (em : ∀ P : Prop, P ∨ ¬P) (p : S) :
    letI : MeasurableSpace S := cutBorelSpace (cutRoundAngularDistance em)
    ∀ μ : CutMeasure S, μ.total=1 →
      μ.map cutCartesianAntipodeEquiv (cutCartesianAntipode_borel_measurable em)=μ →
      μ.value (cutSphereEquator p)ᶜ
        (cutSphereEquator_measurable em (cutBorelSpace_open_measurable (cutRoundAngularDistance em)) p).compl=0 →
      (∀ y ∈ cutSphereEquator p, y ∈ cutMeasureSupport (cutRoundAngularDistance em) μ) →
      radialMinimizers μ (cutRoundAngularDistance em) (fun t => t*t)=
        {z : S | z=p ∨ z=cutCartesianAntipode p} := by
  letI : MeasurableSpace S := cutBorelSpace (cutRoundAngularDistance em)
  intro μ hProb hInv hNull hSupport
  exact cutRoundAngular_equatorialInvariant_meanSet em μ hProb
    (cutBorelSpace_open_measurable (cutRoundAngularDistance em))
    (cutCartesianAntipode_borel_measurable em) hInv p hNull hSupport

end PhiMeans.ChoiceFree.CutEuclidean
