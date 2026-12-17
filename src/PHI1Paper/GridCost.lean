module
public import PHI1Paper.FiniteMesh
public import PHI1Paper.Native.Geometry.ChoiceFreeCutRationalGrid
@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1.Hausdorff
open Set BracketedReal ExtendedCutIntegral
open PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational

private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2500) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2500) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2500) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2500) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H

open PHI1ACFree PHI1Paper.Specialize
set_option maxHeartbeats 1300000
variable (em : ∀ P : Prop, P ∨ ¬P)
variable {X : Type} {d : DistanceData C X} {a b x y z w : X}

open CutEuclidean PHI1Paper.FiniteCoordinateCompactness
variable {n : ℕ} {p : X} {f : Tangent n → X}


theorem mesh_product (n m : ℕ) {a b : Q} (h : a≤b) :
    let D : C := ofBase (((n+1 : ℕ) : Q)*(b-a))
    let r : C := ofBase (rationalCubeGridMesh n a b m)
    0≤r ∧ ((m+2 : ℕ) : C)*(r+r)≤ (D+D)+(D+D) := by
  intro D r
  have p : 0≤r := ofBase_le_iff.mpr (mul_nonneg (constructiveRational_natCast_nonnegative _)
    (rationalIntervalGridStep_nonnegative h m))
  have g : ((m+1 : ℕ) : C)*r=D := by
    have l : ofBase (((m+1 : ℕ) : Q)) = ((m+1 : ℕ) : C) := map_natCast (ofBaseRingHom : Q →+* C) _
    unfold r D
    rw [←l,←ofBase_mul,rationalCubeGridMesh,rationalIntervalGridStep]
    apply congrArg ofBase
    rw [_root_.mul_comm (((m+1 : ℕ) : Q)),_root_.mul_assoc,_root_.mul_assoc,natReciprocal_mul_cast,mul_one]
  have z := scalar_mono (show m+2 ≤ (m+1)+(m+1) by omega)
  rw [Nat.cast_add (m+1) (m+1)] at z
  have e := mul_le_mul_of_nonneg_right z p
  rw [add_mul,g] at e
  rw [mul_add]
  exact ⟨p,BracketedReal.add_le_add e e⟩

/- A fixed cost works for every positive diameter cutoff, including in dimension zero. -/
include em in
theorem finite_grid_cost (n : ℕ) (R c : C) (hc : 0≤c) :
    ∃ B : C, ∀ δ : C, 0<δ → ∃ (r : C) (U : List (Set (Tangent n))),
      0≤r ∧ r≤δ ∧ Cells (euclid n) r U ∧ Covers {x | norm x≤R} U ∧
      (U.length:C)*(c*r^n)≤B := by
  obtain ⟨b,pb,inbox⟩ := exists_cutRationalCube_containing_norm_sublevel (n:=n) R
  let D : C := ofBase (((n+1 : ℕ) : Q)*(b- -b))
  have h := (neg_nonpos.mpr pb.le).trans pb.le
  refine ⟨c*((D+D)+(D+D))^n,?_⟩
  intro δ pδ
  obtain ⟨t,pt,l⟩ := CutScalars.positive_lower_of_pos em pδ
  obtain ⟨s,ps,e⟩ := UniformSimpleApproximation.exists_rational_half pt
  obtain ⟨m,hm⟩ := exists_small_rationalCubeGridMesh n (-b) b ps
  let r := ofBase (rationalCubeGridMesh n (-b) b m)
  let A (v : Fin n → Q) := {x | (euclid n).dist x (cutOfRationalCoordinates v) ≤ r}
  let U := (rationalCubeGrid n (-b) b m).map A
  obtain ⟨p,g⟩ := mesh_product n m h
  have pr : 0≤r+r := BracketedReal.add_nonneg p p
  refine ⟨r+r,U,pr,?_,?_,?_,?_⟩
  · have u := ofBase_le_iff.mpr hm.le
    exact (BracketedReal.add_le_add u u).trans (by rw [←ofBase_add,e]; exact ofBase_le_of_lower l)
  · intro E hE x hx y hy
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hE
    exact ((euclid n).triangle x (cutOfRationalCoordinates v) y).trans
      (BracketedReal.add_le_add hx (((euclid n).symmetric _ _).trans_le hy))
  · intro x hx
    obtain ⟨v,hv,hxv⟩ := exists_rationalCubeGrid_near h m (inbox x hx)
    exact ⟨A v,List.mem_map.mpr ⟨v,hv,rfl⟩,hxv⟩
  · have nonneg : 0≤((m+2 : ℕ) : C) := by
      simpa only [Nat.cast_zero] using scalar_mono (Nat.zero_le (m+2))
    unfold U
    rw [List.length_map,rationalCubeGrid_length,Nat.cast_pow,mul_left_comm,←mul_pow]
    exact mul_le_mul_of_nonneg_left (power_bound (mul_nonneg nonneg pr) g n).2 hc

end PhiMeans.ChoiceFree.PHI1.Hausdorff
