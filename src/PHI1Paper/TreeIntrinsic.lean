module
public import PHI1Paper.TreeWalks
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

def below (S : Set (Matrix C n)) (x y : S) (t : C) := ∀ l, Walk S x.val y.val l → t≤l

theorem chord_lower (s : S ⊆ cone n) (x y : S) : below S x y (distance x.val y.val) :=
  fun _ h => (walk_bound s h).2.2

theorem below_bounded (r : Reachable S) (x y : S) : ∃ B, ∀ b, below S x y b → b≤B := by
  obtain ⟨l,h⟩ := r x.val x.property y.val y.property
  exact ⟨l,fun _ u => u _ h⟩

def infLength (s : S ⊆ cone n) (r : Reachable S) (x y : S) :=
  cutSupOfBoundedEM em (below S x y) ⟨_,chord_lower s x y⟩ (below_bounded r x y)

theorem length_glb (s : S ⊆ cone n) (r : Reachable S) (x y : S) :
    (∀ b, below S x y b → b≤infLength em s r x y) ∧ below S x y (infLength em s r x y) := by
  have g := cutSupOfBoundedEM_spec em (below S x y) ⟨_,chord_lower s x y⟩ (below_bounded r x y)
  exact ⟨g.1,fun l h => g.2 _ (fun b t => t l h)⟩

theorem same (s : S ⊆ cone n) (x : S) : distance x.val x.val=0 :=
  ((treeDistanceData n).eq_zero_iff ⟨x.val,s x.property⟩ ⟨x.val,s x.property⟩).mpr rfl

def intrinsic (s : S ⊆ cone n) (r : Reachable S) : DistanceData C S where
  dist := infLength em s r
  nonnegative x y := (distance_nonnegative _ _).trans ((length_glb em s r x y).1 _ (chord_lower s x y))
  eq_zero_iff x y := by
    constructor
    · intro h
      have q := le_antisymm (((length_glb em s r x y).1 _ (chord_lower s x y)).trans_eq h)
        (distance_nonnegative _ _)
      have t := ((treeDistanceData n).eq_zero_iff ⟨x.val,s x.property⟩ ⟨y.val,s y.property⟩).mp q
      exact Subtype.ext (congrArg (fun z : ConeTree n => z.val) t)
    rintro rfl
    have w : Walk S x.val x.val (distance x.val x.val) := segment (by
      intro t _ _
      rw [show mix x.val x.val t=x.val by funext i j;rw [mix,sub_self,zero_mul,add_zero]]
      exact x.property)
    exact le_antisymm (((length_glb em s r x x).2 _ w).trans_eq (same s x))
      ((same s x).ge.trans ((length_glb em s r x x).1 _ (chord_lower s x x)))
  symmetric x y := le_antisymm
    ((length_glb em s r y x).1 _ (fun _ h => (length_glb em s r x y).2 _ (.back h)))
    ((length_glb em s r x y).1 _ (fun _ h => (length_glb em s r y x).2 _ (.back h)))
  triangle x y z := by
    apply sub_le_iff_le_add.mp
    apply (length_glb em s r x y).1
    intro l t
    apply sub_le_iff_le_add.mpr
    apply sub_le_iff_le_add'.mp
    apply (length_glb em s r y z).1
    intro m u
    exact sub_le_iff_le_add'.mpr ((length_glb em s r x z).2 _ (.join t u))

theorem straight_dist (s : S ⊆ cone n) (r : Reachable S) (x y : S)
    (w : Walk S x.val y.val (distance x.val y.val)) :
    (intrinsic em s r).dist x y=distance x.val y.val :=
  le_antisymm ((length_glb em s r x y).2 _ w) ((length_glb em s r x y).1 _ (chord_lower s x y))

end PHI1Paper.Tripod
