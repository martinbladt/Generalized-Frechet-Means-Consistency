module

public import PHI1Paper.HalfTurnCosine
public import PHI1Paper.CartesianSphere

@[expose] public section

/-! # The canonical Cartesian angular metric on the unit sphere

Distance is the unique angle in `[0,pi]` whose cosine is the Euclidean dot
product. Its triangle inequality follows from orthogonal projections and
Cauchy--Schwarz; no chosen orthogonal basis or division by sine is required.
-/

namespace PhiMeans.ChoiceFree.CutEuclidean

open BracketedReal PHI1ACFree.CompactAnalysis

local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "V₃" => Point Q 3

private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

theorem cutCartesianUnitSphere_dot_self (x : CutCartesianUnitSphere) : dot x.1 x.1 = 1 := by
  have h := norm_mul_self x.1
  rw [x.2,one_mul] at h
  exact h.symm

theorem cutCartesianUnitSphere_abs_dot_le_one (x y : CutCartesianUnitSphere) :
    cutAbs (dot x.1 y.1) ≤ 1 := by
  have h := abs_dot_le_norm_mul x.1 y.1
  rwa [x.2,y.2,one_mul] at h

/-- The unique half-turn angle is the actual distance formula. -/
def cutSphereAngle (em : ∀ P : Prop, P ∨ ¬P) (x y : CutCartesianUnitSphere) : C :=
  cutClosedAcos em (dot x.1 y.1) (cutCartesianUnitSphere_abs_dot_le_one x y)

theorem cutSphereAngle_nonnegative (em : ∀ P : Prop, P ∨ ¬P)
    (x y : CutCartesianUnitSphere) : 0 ≤ cutSphereAngle em x y :=
  (cutClosedAcos_spec em _ _).1

theorem cutSphereAngle_le_pi (em : ∀ P : Prop, P ∨ ¬P)
    (x y : CutCartesianUnitSphere) : cutSphereAngle em x y ≤ cutPi :=
  (cutClosedAcos_spec em _ _).2.1

theorem cutSphereAngle_cos (em : ∀ P : Prop, P ∨ ¬P)
    (x y : CutCartesianUnitSphere) : cutCos (cutSphereAngle em x y) = dot x.1 y.1 :=
  (cutClosedAcos_spec em _ _).2.2

theorem cutSphereAngle_eq (em : ∀ P : Prop, P ∨ ¬P)
    (x y : CutCartesianUnitSphere) {a : C}
    (ha : 0 ≤ a) (ha' : a ≤ cutPi) (hc : cutCos a = dot x.1 y.1) :
    cutSphereAngle em x y = a := cutClosedAcos_eq em _ _ ha ha' hc

theorem cutSphereAngle_symmetric (em : ∀ P : Prop, P ∨ ¬P)
    (x y : CutCartesianUnitSphere) : cutSphereAngle em x y = cutSphereAngle em y x := by
  apply cutSphereAngle_eq em x y (cutSphereAngle_nonnegative em y x) (cutSphereAngle_le_pi em y x)
  exact (cutSphereAngle_cos em y x).trans (dot_comm _ _)

theorem cutSphereAngle_self (em : ∀ P : Prop, P ∨ ¬P) (x : CutCartesianUnitSphere) :
    cutSphereAngle em x x = 0 := by
  apply cutSphereAngle_eq em x x le_rfl cutPi_positive.nonneg
  rw [cutCos_zero,cutCartesianUnitSphere_dot_self]

theorem cutSphereAngle_eq_zero_iff (em : ∀ P : Prop, P ∨ ¬P)
    (x y : CutCartesianUnitSphere) : cutSphereAngle em x y = 0 ↔ x = y := by
  constructor
  · intro h
    have hd : dot x.1 y.1 = 1 := by
      rw [← cutSphereAngle_cos em x y,h,cutCos_zero]
    apply Subtype.ext
    apply (distanceSq_eq_zero_iff x.1 y.1).mp
    rw [distanceSq_polarization,two_nsmul,dot_comm y.1 x.1,hd]
    change dot x.1 x.1+dot y.1 y.1-(1+1)=0
    rw [cutCartesianUnitSphere_dot_self,cutCartesianUnitSphere_dot_self,sub_self]
  · rintro rfl
    exact cutSphereAngle_self em x

private theorem dot_sub_right (x y z : V₃) : dot x (y-z) = dot x y-dot x z := by
  rw [dot_comm x (y-z),dot_sub,dot_comm y x,dot_comm z x]

private theorem dot_smul_right (x y : V₃) (t : C) : dot x (t • y) = t*dot x y := by
  rw [dot_comm x (t • y),dot_smul,dot_comm y x]

private theorem angular_projection_normSq (x y : CutCartesianUnitSphere) (c : C)
    (hc : dot x.1 y.1 = c) : normSq (x.1-c • y.1) = 1-c*c := by
  simp only [normSq,dot_sub,dot_sub_right,dot_smul,dot_smul_right,
    cutCartesianUnitSphere_dot_self,dot_comm y.1 x.1,hc]
  ring

theorem cutSphereAngle_projection_norm (em : ∀ P : Prop, P ∨ ¬P)
    (x y : CutCartesianUnitSphere) :
    norm (x.1-cutCos (cutSphereAngle em x y) • y.1) = cutSin (cutSphereAngle em x y) := by
  apply cutSqrt_eq_of_mul_self _
    (cutSin_nonnegative_closedHalfTurn em (cutSphereAngle_nonnegative em x y)
      (cutSphereAngle_le_pi em x y))
  rw [angular_projection_normSq x y _ (cutSphereAngle_cos em x y).symm]
  have h := cutSin_sq_add_cutCos_sq (cutSphereAngle em x y)
  calc
    _ = (cutSin (cutSphereAngle em x y)^2+cutCos (cutSphereAngle em x y)^2)-
        cutCos (cutSphereAngle em x y)*cutCos (cutSphereAngle em x y) := by ring
    _ = _ := by rw [h]

private theorem angular_projection_pair (x y z : CutCartesianUnitSphere) (c d : C)
    (hc : dot x.1 y.1 = c) (hd : dot z.1 y.1 = d) :
    dot (x.1-c • y.1) (z.1-d • y.1) = dot x.1 z.1-c*d := by
  simp only [dot_sub,dot_sub_right,dot_smul,dot_smul_right,
    cutCartesianUnitSphere_dot_self,dot_comm y.1 z.1,hc,hd]
  ring

/-- The projection estimate underlying the spherical triangle inequality. -/
theorem cutSphereAngle_cos_triangle_lower (em : ∀ P : Prop, P ∨ ¬P)
    (x y z : CutCartesianUnitSphere) :
    cutCos (cutSphereAngle em x y+cutSphereAngle em y z) ≤ dot x.1 z.1 := by
  let a := cutSphereAngle em x y
  let b := cutSphereAngle em z y
  let u := x.1-cutCos a • y.1
  let v := z.1-cutCos b • y.1
  have hu : norm u = cutSin a := cutSphereAngle_projection_norm em x y
  have hv : norm v = cutSin b := cutSphereAngle_projection_norm em z y
  have hpair : dot u v = dot x.1 z.1-cutCos a*cutCos b :=
    angular_projection_pair x y z _ _ (cutSphereAngle_cos em x y).symm
      (cutSphereAngle_cos em z y).symm
  have hneg : -(dot u v) ≤ norm u*norm v :=
    ((le_cutAbs (-(dot u v))).trans_eq (cutAbs_neg _)).trans (abs_dot_le_norm_mul u v)
  have hlo : -(norm u*norm v) ≤ dot u v := by
    simpa only [neg_neg] using neg_le_neg hneg
  rw [hu,hv,hpair] at hlo
  have h := le_sub_iff_add_le.mp hlo
  rw [cutSphereAngle_symmetric em y z,cutCos_add]
  exact (show cutCos a*cutCos b-cutSin a*cutSin b =
    -(cutSin a*cutSin b)+cutCos a*cutCos b by ring).trans_le h

/-- The angular distance satisfies the triangle inequality, including
coincident and antipodal endpoints. -/
theorem cutSphereAngle_triangle (em : ∀ P : Prop, P ∨ ¬P)
    (x y z : CutCartesianUnitSphere) :
    cutSphereAngle em x z ≤ cutSphereAngle em x y+cutSphereAngle em y z := by
  rcases cut_le_total_of_em em cutPi (cutSphereAngle em x y+cutSphereAngle em y z) with h | h
  · exact (cutSphereAngle_le_pi em x z).trans h
  · apply (cutCos_order_closedHalfTurn em (cutSphereAngle_nonnegative em x z)
      (cutSphereAngle_le_pi em x z)
      (BracketedReal.add_nonneg (cutSphereAngle_nonnegative em x y)
        (cutSphereAngle_nonnegative em y z)) h).mpr
    rw [cutSphereAngle_cos]
    exact cutSphereAngle_cos_triangle_lower em x y z

/-- The canonical round angular metric on the actual Cartesian unit sphere. -/
def cutRoundAngularDistance (em : ∀ P : Prop, P ∨ ¬P) :
    DistanceData C CutCartesianUnitSphere where
  dist := cutSphereAngle em
  nonnegative := cutSphereAngle_nonnegative em
  eq_zero_iff := cutSphereAngle_eq_zero_iff em
  symmetric := cutSphereAngle_symmetric em
  triangle := cutSphereAngle_triangle em

/-- Every supplied orthogonal map preserving the actual dot product preserves
the canonical angular distance. No orthogonal map is selected here. -/
theorem cutSphereAngle_preserved_of_dot (em : ∀ P : Prop, P ∨ ¬P)
    (f : CutCartesianUnitSphere → CutCartesianUnitSphere)
    (hf : ∀ x y, dot (f x).1 (f y).1 = dot x.1 y.1)
    (x y : CutCartesianUnitSphere) : cutSphereAngle em (f x) (f y) = cutSphereAngle em x y := by
  apply cutSphereAngle_eq em (f x) (f y) (cutSphereAngle_nonnegative em x y)
    (cutSphereAngle_le_pi em x y)
  exact (cutSphereAngle_cos em x y).trans (hf x y).symm

/-- The Euclidean chord length is exactly twice the sine of half the angle. -/
theorem cutSphereAngle_chord_identity (em : ∀ P : Prop, P ∨ ¬P)
    (x y : CutCartesianUnitSphere) :
    norm (x.1-y.1) = cutSin (cutHalf*cutSphereAngle em x y)+
      cutSin (cutHalf*cutSphereAngle em x y) := by
  let a := cutSphereAngle em x y
  let h := cutHalf*a
  have hh : 0 ≤ h := mul_nonneg cutHalf_nonnegative (cutSphereAngle_nonnegative em x y)
  have hadd : h+h=a := cutHalf_mul_add_self _
  have hpi : h ≤ cutPi :=
    ((le_add_of_nonneg_right hh).trans_eq hadd).trans (cutSphereAngle_le_pi em x y)
  have hs : 0 ≤ cutSin h := cutSin_nonnegative_closedHalfTurn em hh hpi
  apply cutSqrt_eq_of_mul_self _ (BracketedReal.add_nonneg hs hs)
  change (cutSin h+cutSin h)*(cutSin h+cutSin h)=distanceSq x.1 y.1
  rw [distanceSq_polarization,two_nsmul,dot_comm y.1 x.1]
  change (cutSin h+cutSin h)*(cutSin h+cutSin h)=
    dot x.1 x.1+dot y.1 y.1-(dot x.1 y.1+dot x.1 y.1)
  rw [cutCartesianUnitSphere_dot_self,cutCartesianUnitSphere_dot_self,
    ← cutSphereAngle_cos em x y]
  change (cutSin h+cutSin h)*(cutSin h+cutSin h) = 1+1-(cutCos a+cutCos a)
  rw [← hadd,cutCos_add]
  have he := cutSin_sq_add_cutCos_sq h
  calc
    _ = (1+1-((cutCos h*cutCos h-cutSin h*cutSin h)+
        (cutCos h*cutCos h-cutSin h*cutSin h)))+
        2*(cutSin h^2+cutCos h^2-1) := by ring
    _ = _ := by rw [he,sub_self,mul_zero,_root_.add_zero]

end PhiMeans.ChoiceFree.CutEuclidean
