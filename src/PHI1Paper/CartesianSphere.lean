module

public import PHI1ACFree.Native.Geometry.ChoiceFreeCutEuclideanMetric
public import PHI1Paper.Native.ChoiceFreeCutRelationalSimple
public import PHI1Paper.ScalarIntermediateValue

@[expose] public section

/-! The literal Cartesian unit two-sphere and an existential perpendicular.
The perpendicular is obtained from two explicit coordinate cases, followed
by normalization of one nonzero vector. No angular coordinates are assumed. -/
namespace PhiMeans.ChoiceFree.CutEuclidean
open BracketedReal
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "V₃" => Point Q 3
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

/-- The Cartesian unit sphere with three cut coordinates. -/
def CutCartesianUnitSphere := {x : V₃ // norm x = 1}

theorem cartesianSphere_dot_three (u v : V₃) :
    dot u v = u 0*v 0 + u 1*v 1 + u 2*v 2 := by
  simp only [dot,show List.finRange 3 = [0,1,2] from rfl,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,_root_.add_zero]
  ring

/-- Every sphere vector has an actual perpendicular unit vector, without
choosing a frame or selecting these witnesses simultaneously. -/
theorem exists_cutCartesianUnitSphere_perpendicular
    (em : ∀ P : Prop, P ∨ ¬P) (p : CutCartesianUnitSphere) :
    ∃ m : CutCartesianUnitSphere, dot m.1 p.1 = 0 := by
  let w : V₃ := Fin.cases (-p.1 1) (Fin.cases (p.1 0) (fun _ => 0))
  have hwp : dot w p.1 = 0 := by
    rw [cartesianSphere_dot_three]
    change (-p.1 1)*p.1 0 + p.1 0*p.1 1 + 0*p.1 2 = 0
    ring
  rcases em (norm w = 0) with hz | hn
  · have hw : w = 0 := (norm_eq_zero_iff w).mp hz
    have hp0 : p.1 0 = 0 := congrArg (fun v : V₃ => v 1) hw
    let e : V₃ := Fin.cases 1 (Fin.cases 0 (fun _ => 0))
    have he : norm e = 1 := by
      apply cutSqrt_eq_of_mul_self _
        (ofBase_le_iff.mpr ConstructiveRational.zero_lt_fraction_one.le)
      rw [normSq,cartesianSphere_dot_three]
      change (1 : C)*1 = 1*1+0*0+0*0
      ring
    refine ⟨⟨e,he⟩,?_⟩
    rw [cartesianSphere_dot_three]
    change 1*p.1 0 + 0*p.1 1 + 0*p.1 2 = 0
    rw [hp0]
    ring
  · have hp : HasPositiveLowerBound (norm w) :=
      sphereScalar_positive_of_nonzero_of_em em (norm_nonnegative w) hn
    let j := reciprocalPositive (norm w) hp
    have hj : 0 ≤ j := (reciprocalPositive_hasPositiveLowerBound hp).nonneg
    have hjabs : cutAbs j = j := BracketedReal.le_antisymm
      ((cutAbs_le_iff hj).mpr ⟨le_rfl,(neg_nonpos.mpr hj).trans hj⟩) (le_cutAbs j)
    have he : norm (j • w) = 1 := by
      rw [norm_smul,hjabs]
      exact reciprocalPositive_signedMul hp
    refine ⟨⟨j • w,he⟩,?_⟩
    rw [dot_smul,hwp,mul_zero]

end PhiMeans.ChoiceFree.CutEuclidean
