module

public import PHI1Paper.LossElementary
public import PHI1ACFree.Native.Geometry.ChoiceFreeCutEuclideanMetric
public import PHI1Paper.BorelSingleton
public import PHI1Paper.Native.ChoiceFreeCutFiniteAtomicIntegral
public import PHI1ACFree.CompactArgminCompactness

@[expose] public section

/-!
# Exact antipodal squared-loss mean sets

The two equal atomic weights give a completed-square identity. In any
metric whose distances to two poles sum to a constant, the entire mean
set is the set of points at half that constant from both poles. The
identity is then specialized to the existing intrinsic warped-sphere
metric, whose pole distances have already been proved geometrically.

The specialization retains the atlas and realized-length presentation of
that native metric. It does not assert an identification with an arbitrary
externally supplied sphere metric.
-/

namespace PhiMeans.ChoiceFree

open Set BracketedReal CutEuclidean PHI1ACFree.CompactAnalysis

set_option autoImplicit false

local notation "C" => CutReal
local notation "Q" => ConstructiveRational

private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

variable {X : Type*}

/-- The exact expectation of squared distance for the two equal atomic
weights at the supplied poles. -/
def cutAntipodalSquaredObjective (d : DistanceData C X) (p q : X) (x : X) : C :=
  cutHalf * (d.dist x p*d.dist x p + d.dist x q*d.dist x q)

/-- Completing the square needs only the antipodal distance identity. -/
theorem cutAntipodalSquaredObjective_eq_square (d : DistanceData C X)
    (p q : X) (L : C) (hSum : ∀ x, d.dist x p+d.dist x q = L) (x : X) :
    cutAntipodalSquaredObjective d p q x =
      (cutHalf*L)*(cutHalf*L) + (d.dist x p-cutHalf*L)*(d.dist x p-cutHalf*L) := by
  have hq : d.dist x q = L-d.dist x p := by rw [← hSum x]; ring
  rw [cutAntipodalSquaredObjective, hq]
  calc
    cutHalf*(d.dist x p*d.dist x p+(L-d.dist x p)*(L-d.dist x p)) =
        (cutHalf*L)*(cutHalf*L)+(d.dist x p-cutHalf*L)*(d.dist x p-cutHalf*L) +
          (cutHalf+cutHalf-1)*(d.dist x p*d.dist x p-cutHalf*(L*L)) := by ring
    _ = _ := by rw [cutHalf_add_self, sub_self, zero_mul, _root_.add_zero]

theorem cutAntipodalSquaredObjective_lower_bound (d : DistanceData C X)
    (p q : X) (L : C) (hSum : ∀ x, d.dist x p+d.dist x q = L) (x : X) :
    (cutHalf*L)*(cutHalf*L) ≤ cutAntipodalSquaredObjective d p q x := by
  rw [cutAntipodalSquaredObjective_eq_square d p q L hSum x]
  exact le_add_of_nonneg_right (cutMul_self_nonneg _)

/-- A midpoint witness supplies the minimum value; equality forces
the distances to both poles to be exactly half the antipodal length. -/
theorem isCutMinOn_antipodalSquared_iff (d : DistanceData C X)
    (p q : X) (L : C) (hSum : ∀ x, d.dist x p+d.dist x q = L)
    (m : X) (hm : d.dist m p = cutHalf*L) (x : X) :
    IsCutMinOn (cutAntipodalSquaredObjective d p q) univ x ↔
      d.dist x p = cutHalf*L ∧ d.dist x q = cutHalf*L := by
  have hmVal : cutAntipodalSquaredObjective d p q m = (cutHalf*L)*(cutHalf*L) := by
    rw [cutAntipodalSquaredObjective_eq_square d p q L hSum m, hm,
      sub_self, zero_mul, _root_.add_zero]
  constructor
  · intro hx
    have h := hx.2 m trivial
    rw [hmVal, cutAntipodalSquaredObjective_eq_square d p q L hSum x] at h
    have hSq : (d.dist x p-cutHalf*L)*(d.dist x p-cutHalf*L) ≤ 0 := by
      apply cut_le_of_add_left_le (a := (cutHalf*L)*(cutHalf*L))
      simpa only [_root_.add_zero] using h
    have hEq : d.dist x p = cutHalf*L := sub_eq_zero.mp
      ((cutMul_self_eq_zero_iff _).mp
        (BracketedReal.le_antisymm hSq (cutMul_self_nonneg _)))
    refine ⟨hEq, ?_⟩
    have hpq := hSum x
    rw [hEq] at hpq
    have hTwo : cutHalf*L+cutHalf*L = L := cutHalf_mul_add_self L
    exact add_left_cancel (hpq.trans hTwo.symm)
  · rintro ⟨hxp, _⟩
    refine ⟨trivial, fun y _ => ?_⟩
    have hxVal : cutAntipodalSquaredObjective d p q x = (cutHalf*L)*(cutHalf*L) := by
      rw [cutAntipodalSquaredObjective_eq_square d p q L hSum x, hxp,
        sub_self, zero_mul, _root_.add_zero]
    exact hxVal.trans_le (cutAntipodalSquaredObjective_lower_bound d p q L hSum y)

/-- Exact equality of the whole antipodal squared-loss mean set with
the equidistant half-radius set. No minimizer selector is involved. -/
theorem cutArgminSet_antipodalSquared (d : DistanceData C X)
    (p q : X) (L : C) (hSum : ∀ x, d.dist x p+d.dist x q = L)
    (m : X) (hm : d.dist m p = cutHalf*L) :
    cutArgminSet (cutAntipodalSquaredObjective d p q) univ =
      {x | d.dist x p = cutHalf*L ∧ d.dist x q = cutHalf*L} :=
  Set.ext (isCutMinOn_antipodalSquared_iff d p q L hSum m hm)

/-- Multiplying a native metric by one supplied positive scalar is a
metric; its inverse cancellation uses the supplied positive witness. -/
def cutPositiveRescaleDistance (d : DistanceData C X) (c : C)
    (hc : HasPositiveLowerBound c) : DistanceData C X where
  dist x y := c*d.dist x y
  nonnegative x y := mul_nonneg hc.nonneg (d.nonnegative x y)
  eq_zero_iff x y := by
    constructor
    · intro h
      apply (d.eq_zero_iff x y).mp
      have H := congrArg (fun t => reciprocalPositive c hc*t) h
      rwa [← mul_assoc, reciprocalPositive_signedMul hc, one_mul, mul_zero] at H
    · intro h
      rw [(d.eq_zero_iff x y).mpr h, mul_zero]
  symmetric x y := congrArg (fun t => c*t) (d.symmetric x y)
  triangle x y z :=
    (cut_mul_le_mul_left (d.triangle x y z) hc.nonneg).trans_eq (mul_add _ _ _)

/-- The finite objective is exactly the extended radial integral for
the actual equal-atom probability, including its whole minimizer set. -/
theorem radialMinimizers_equalTwoAtom_square_eq [MeasurableSpace X]
    (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X) (p q : X)
    (hp : MeasurableSet ({p} : Set X)) (hq : MeasurableSet ({q} : Set X)) :
    ExtendedCutIntegral.radialMinimizers (cutEqualTwoAtomMeasure em p q) d (fun t => t*t) =
      cutArgminSet (cutAntipodalSquaredObjective d p q) univ := by
  have hObj (x : X) :
      ExtendedCutIntegral.radialObjective (cutEqualTwoAtomMeasure em p q) d (fun t => t*t) x =
        {r : Q | (cutAntipodalSquaredObjective d p q x).lower r} :=
    lowerIntegral_cutEqualTwoAtomMeasure em p q hp hq
      (fun z => d.dist x z*d.dist x z) (fun z => cutMul_self_nonneg _)
  apply Set.ext
  intro x
  constructor
  · intro hx
    refine ⟨trivial, fun y _ => ?_⟩
    have h := hx y
    rw [hObj x, hObj y] at h
    exact h
  · intro hx y
    rw [hObj x, hObj y]
    exact hx.2 y trivial

end PhiMeans.ChoiceFree

