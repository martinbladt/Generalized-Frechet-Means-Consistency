module
public import PHI1Paper.TreeTripodSteps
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

variable {k : ℕ} {T : Set (Matrix C (3+k))} {a b : Matrix C 3}

def radius (k : ℕ) := distance (atHeight k (A (unitStep k))) (atHeight k (O (unitStep k)))
theorem radius_sq (k : ℕ) : radius k*radius k=6*(unitStep k*unitStep k) := by
  unfold radius atHeight
  rw [distance_squared,pad_chord,arm_center (show Arm (unitStep k) (A (unitStep k)) from .inl rfl)]

include em in
theorem radius_pos (k : ℕ) : 0<radius k := by
  apply lt_of_le_of_ne (distance_nonnegative _ _)
  intro h
  have f := radius_sq k
  change 0=radius k at h
  rw [←h,zero_mul] at f
  have u := CutScalars.product_positive em _ _ (step_pos k) (step_pos k)
  have v := add_pos u (add_pos u (add_pos u (add_pos u (add_pos u u))))
  exact (lt_irrefl (0:C)) (v.trans_eq ((by ring : _=6*(unitStep k*unitStep k)).trans f.symm))

theorem arm_length (h : Arm (unitStep k) a) :
    distance (atHeight k a) (atHeight k (O (unitStep k)))=radius k := by
  have t : distance (atHeight k a) (atHeight k (O (unitStep k)))*
      distance (atHeight k a) (atHeight k (O (unitStep k)))=radius k*radius k := by
    rw [distance_squared,radius_sq,atHeight,atHeight,pad_chord,arm_center h]
  exact le_antisymm (BracketedReal.le_of_cutMul_self_le_cutMul_self (distance_nonnegative _ _) t.le)
    (BracketedReal.le_of_cutMul_self_le_cutMul_self (distance_nonnegative _ _) t.ge)

def hub (inc : slice (3+k) ⊆ T) : T := ⟨_,inc (padded_center k)⟩
def endpoint (inc : slice (3+k) ⊆ T) (h : Arm (unitStep k) a) : T := ⟨_,inc (padded_arm h)⟩

theorem spoke (inc : slice (3+k) ⊆ T) (sub : T ⊆ cone (3+k)) (r : Reachable T)
    (h : Arm (unitStep k) a) :
    (intrinsic em sub r).dist (hub inc) (endpoint inc h)=radius k := by
  have w := segment (S:=T) (x:=atHeight k (O (unitStep k))) (y:=atHeight k a)
    (fun _ p q => inc (padded_segment h p q))
  exact (straight_dist em sub r (hub inc) (endpoint inc h) w).trans
    ((chord_sym (padded_center k).1 (padded_arm h).1).trans (arm_length h))

theorem across (inc : slice (3+k) ⊆ T) (sub : T ⊆ cone (3+k)) (r : Reachable T)
    (h : Arm (unitStep k) a) (j : Arm (unitStep k) b) (p : Separated a b) :
    (intrinsic em sub r).dist (endpoint inc h) (endpoint inc j)=radius k+radius k := by
  apply le_antisymm
  · have t := (intrinsic em sub r).triangle (endpoint inc h) (hub inc) (endpoint inc j)
    rw [(intrinsic em sub r).symmetric _ (hub inc),spoke em inc sub r h,spoke em inc sub r j] at t
    exact t
  apply (length_glb em sub r (endpoint inc h) (endpoint inc j)).1
  intro l w
  obtain ⟨z,t,u,v⟩ := meets_star em sub p w
  have q := star_lower (sub t) u h
  have f := star_lower (sub t) u j
  rw [arm_length h] at q
  rw [arm_length j,chord_sym (padded_arm j).1 (sub t)] at f
  exact (add_le_add q f).trans v

def HasTripod {X : Type} (d : DistanceData C X) := ∃ o a b c : X, ∃ R : C, 0<R ∧
  d.dist o a=R ∧ d.dist o b=R ∧ d.dist o c=R ∧
  d.dist a b=R+R ∧ d.dist a c=R+R ∧ d.dist b c=R+R

theorem tree_tripod (inc : slice (3+k) ⊆ T) (sub : T ⊆ cone (3+k)) (r : Reachable T) :
    HasTripod (intrinsic em sub r) := by
  let u := unitStep k
  have a : Arm (unitStep k) (A u) := .inl rfl
  have b : Arm (unitStep k) (B u) := .inr (.inl rfl)
  have c : Arm (unitStep k) (D u) := .inr (.inr rfl)
  have p := (step_pos k).le
  exact ⟨hub inc,endpoint inc a,endpoint inc b,endpoint inc c,radius k,radius_pos em k,
    spoke em inc sub r a,spoke em inc sub r b,spoke em inc sub r c,
    across em inc sub r a b (sep_AB p),across em inc sub r a c (sep_AD p),
    across em inc sub r b c (sep_BD p)⟩

theorem all_tripods (hn : 3≤n) (inc : slice n ⊆ S) (sub : S ⊆ cone n) (r : Reachable S) :
    HasTripod (intrinsic em sub r) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact tree_tripod em inc sub r

end PHI1Paper.Tripod
