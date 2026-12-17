module
public import PHI1Paper.TreeTripods
@[expose] public section

namespace PHI1Paper.Tripod
open PhiMeans.ChoiceFree PHI1ACFree MaskAlgebra ClusterHeights
open ProperTreeCoordinates TreeRayPoints TreeRayCoordinateBridge NormalizedCompletion SourceCentering
open TreeSourceCompactness SourceMetric SourceConeMetric SourceEuclidean FiniteCutContinuity FiniteCoordinateCompactness
open PHI1ACFree.CompactAnalysis
open BracketedReal (cutDistanceData)
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 2300000
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
private local instance : IsOrderedRing C := CutScalars.orderedRing
private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
variable (em : ∀ P : Prop, P ∨ ¬P)
variable {n : ℕ} {S : Set (Matrix C n)} {x y z : Matrix C n} {l m : C}

universe u
variable {E : Type u} [AddCommGroup E]

/-- Only the additive consequences of a real inner product are needed. -/
structure Pairing (E : Type u) [AddCommGroup E] where
  dot : E → E → C
  symm : ∀ x y, dot x y=dot y x
  add : ∀ x y z, dot (x+y) z=dot x z+dot y z
  nonneg : ∀ x, 0≤dot x x

theorem right_add (P : Pairing E) (x y z : E) : P.dot x (y+z)=P.dot x y+P.dot x z := by
  rw [P.symm,P.add,P.symm y x,P.symm z x]
theorem left_sub (P : Pairing E) (x y z : E) : P.dot (x-y) z=P.dot x z-P.dot y z := by
  apply eq_sub_iff_add_eq.mpr
  rw [←P.add,sub_add_cancel]
theorem right_sub (P : Pairing E) (x y z : E) : P.dot x (y-z)=P.dot x y-P.dot x z := by
  rw [P.symm,left_sub,P.symm y x,P.symm z x]

theorem obstruction_identity (P : Pairing E) (o x y z : E) :
    P.dot ((o-x)+(o-y)+(o-z)) ((o-x)+(o-y)+(o-z))=
    3*(P.dot (o-x) (o-x)+P.dot (o-y) (o-y)+P.dot (o-z) (o-z))-
    (P.dot (x-y) (x-y)+P.dot (x-z) (x-z)+P.dot (y-z) (y-z)) := by
  simp only [P.add,right_add,left_sub,right_sub]
  ring

def Preserves {X : Type} (d : DistanceData C X) (P : Pairing E) (f : X → E) :=
  ∀ x y, P.dot (f x-f y) (f x-f y)=d.dist x y*d.dist x y

include em in
theorem impossible {X : Type} (d : DistanceData C X) (t : HasTripod d) (P : Pairing E)
    (f : X → E) : ¬Preserves d P f := by
  intro h
  obtain ⟨o,x,y,z,R,p,a,b,c,i,j,k⟩ := t
  have q := P.nonneg ((f o-f x)+(f o-f y)+(f o-f z))
  rw [obstruction_identity,h,h,h,h,h,h,a,b,c,i,j,k] at q
  have u := CutScalars.product_positive em R R p p
  have v := add_pos u (add_pos u u)
  exact (not_le_of_gt v) (neg_nonneg.mp (q.trans_eq (by ring)))

def normalizedSet (n : ℕ) : Set (Matrix C n) :=
  {x | Ultra x ∧ x ∈ TreeClusterGeometry.projectiveSlice n}
theorem normalized_eq (n : ℕ) : normalizedSet n=slice n := by
  apply Set.ext; intro x
  exact and_congr_right (fun _ => (mass_eq_one_iff_projectiveSlice _).symm)

def coneIntrinsic (n : ℕ) : DistanceData C (ConeTree n) :=
  intrinsic em (S:=cone n) (fun _ h => h) (cone_reachable n)
def projectiveIntrinsic (hn : 2≤n) : DistanceData C (ProjectiveTree n) :=
  intrinsic em (S:=normalizedSet n) (fun _ h => h.1)
    (by rw [normalized_eq];exact slice_reachable em hn)

theorem cone_tripod (hn : 3≤n) : HasTripod (coneIntrinsic em n) :=
  all_tripods em hn (fun _ h => h.1) (fun _ h => h) (cone_reachable n)
theorem projective_tripod (hn : 3≤n) : HasTripod (projectiveIntrinsic em (by omega : 2≤n)) := by
  unfold projectiveIntrinsic
  apply all_tripods em hn
  exact fun x hx => ⟨hx.1,(mass_eq_one_iff_projectiveSlice x).mp hx.2⟩

theorem no_intrinsic_cone (hn : 3≤n) (P : Pairing E) (f : ConeTree n → E) :
    ¬Preserves (coneIntrinsic em n) P f :=
  impossible em _ (cone_tripod em hn) P f
theorem no_intrinsic_projective (hn : 3≤n) (P : Pairing E) (f : ProjectiveTree n → E) :
    ¬Preserves (projectiveIntrinsic em (by omega : 2≤n)) P f :=
  impossible em _ (projective_tripod em hn) P f

end PHI1Paper.Tripod
