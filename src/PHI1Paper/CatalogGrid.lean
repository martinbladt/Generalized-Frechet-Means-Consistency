module
public import PHI1Paper.GridTheorems
public import PHI1Paper.ChartDensity
public import PHI1Paper.LossCatalogCompactnessCore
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


open SquareIndexing Lee.Constructive.CountableCoding
open PHI1Paper.CutUniqueValue
variable {q : X} {c s t L : C}

/-- A natural number suffices to name each closed tangent grid cell. -/
def catalogCell (n j : ℕ) : Set (Tangent n) :=
  {x | (euclid n).dist x (cutOfRationalCoordinates (functionAt rationalAt n (unpair j).2))
       ≤ ofBase (rationalAt (unpair j).1)}

def InCatalog (U : List (Set (Tangent n))) :=
  ∀ E ∈ U, ∃ j, catalogCell n j=E

theorem catalog_indices {U : List (Set (Tangent n))} (h : InCatalog U) :
    ∃ l : List ℕ, l.map (catalogCell n)=U := by
  induction U with
  | nil => exact ⟨[],rfl⟩
  | cons E U ih =>
    obtain ⟨j,hj⟩ := h E List.mem_cons_self
    obtain ⟨l,hl⟩ := ih (fun F hF => h F (List.mem_cons_of_mem _ hF))
    exact ⟨j::l,by rw [List.map_cons,hj,hl]⟩

include em in
theorem coded_grid_cost (n : ℕ) (R c : C) (hc : 0≤c) :
    ∃ B : C, ∀ δ : C, 0<δ → ∃ (r : C) (U : List (Set (Tangent n))),
      0≤r ∧ r≤δ ∧ Cells (euclid n) r U ∧ Covers {x | norm x≤R} U ∧
      (∃ a : Q, ofBase a=r) ∧ InCatalog U ∧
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
  refine ⟨r+r,U,pr,?_,?_,?_,?_,?_,?_⟩
  · have u := ofBase_le_iff.mpr hm.le
    exact (BracketedReal.add_le_add u u).trans (by rw [←ofBase_add,e]; exact ofBase_le_of_lower l)
  · intro E hE x hx y hy
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hE
    exact ((euclid n).triangle x (cutOfRationalCoordinates v) y).trans
      (BracketedReal.add_le_add hx (((euclid n).symmetric _ _).trans_le hy))
  · intro x hx
    obtain ⟨v,hv,hxv⟩ := exists_rationalCubeGrid_near h m (inbox x hx)
    exact ⟨A v,List.mem_map.mpr ⟨v,hv,rfl⟩,hxv⟩
  · exact ⟨_,(ofBase_add _ _ )⟩
  · intro E hE
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hE
    obtain ⟨k,hk⟩ := functionAt_surjective rationalAt_surjective n v
    obtain ⟨j,hj⟩ := rationalAt_surjective (rationalCubeGridMesh n (-b) b m)
    refine ⟨pair j k,?_⟩
    simp only [catalogCell,unpair_pair,hj,hk]
    rfl
  · have nonneg : 0≤((m+2 : ℕ) : C) := by
      simpa only [Nat.cast_zero] using scalar_mono (Nat.zero_le (m+2))
    unfold U
    rw [List.length_map,rationalCubeGrid_length,Nat.cast_pow,mul_left_comm,←mul_pow]
    exact mul_le_mul_of_nonneg_left (power_bound (mul_nonneg nonneg pr) g n).2 hc

end PhiMeans.ChoiceFree.PHI1.Hausdorff
