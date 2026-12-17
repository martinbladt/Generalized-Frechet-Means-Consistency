module
public import PHI1Paper.LengthConverse
public import PHI1Paper.ExponentialBisector
public import PHI1Paper.SymmetricVolume
public import PHI1Paper.VaryPolynomial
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

def BallCompact (d : DistanceData C X) : Prop :=
  ∀ p R, 0≤R → HasFiniteCutOpenSubcovers.{0,0} d {x | d.dist p x≤R}

def Between (d : DistanceData C X) (x z y : X) := d.dist x y=d.dist x z+d.dist z y
def Divisible (d : DistanceData C X) : Prop :=
  ∀ x y r, 0≤r → r≤d.dist x y → ∃ z, d.dist x z=r ∧ Between d x z y

theorem Between.flip (t : Between d a z b) : Between d b z a := by
  unfold Between
  rw [d.symmetric b a,t,d.symmetric a z,d.symmetric z b,_root_.add_comm]

theorem Between.fst (t : Between d a z b) : d.dist a z ≤ d.dist a b := by
  rw [t]
  exact le_add_of_nonneg_right (d.nonnegative _ _)

theorem Between.snd (t : Between d a z b) : d.dist z b ≤ d.dist a b := by
  rw [t]
  exact le_add_of_nonneg_left (d.nonnegative _ _)

theorem Between.extend (t : Between d a z b) (h : Between d z w b) :
    Between d a w b ∧ Between d a z w := by
  have g : d.dist a w = d.dist a z+d.dist z w := by
    apply BracketedReal.le_antisymm (d.triangle _ _ _)
    apply le_of_add_le_add_right (a:=d.dist w b)
    rw [_root_.add_assoc,←show d.dist z b=_ from h,←show d.dist a b=_ from t]
    exact d.triangle _ _ _
  exact ⟨by unfold Between;rw [g,_root_.add_assoc,←show d.dist z b=_ from h];exact t,g⟩

theorem Between.pre (t : Between d a z b) (h : Between d a w z) :
    Between d a w b ∧ Between d w z b := by
  obtain ⟨l,r⟩ := t.flip.extend h.flip
  exact ⟨l.flip,r.flip⟩

def StaysClosed (d : DistanceData C X) (P : X → Prop) : Prop :=
  ∀ x, ¬P x → (localAt x d.dist).holds (fun y => ¬P y)
def Scalar (d : DistanceData C X) (f : X → C) : Prop :=
  ∀ x, Varies (localAt x d.dist) f (f x)

theorem distance_scalar (d : DistanceData C X) (p : X) :
    Scalar d (fun x => d.dist p x) := by
  intro x ε h
  refine ⟨ε,h,?_⟩
  intro y t
  exact (cutDistanceData_dist_le_iff (positive_gap h).le).mpr
    ⟨(d.triangle p y x).trans (BracketedReal.add_le_add le_rfl ((d.symmetric _ _).trans_le t)),
     (d.triangle p x y).trans (BracketedReal.add_le_add le_rfl t)⟩

theorem scalar_distance (d : DistanceData C X) (p : X) :
    Scalar d (fun x => d.dist x p) := by
  have e : (fun x => d.dist x p)=(fun x => d.dist p x) := funext (fun x => d.symmetric _ _)
  rw [e]
  exact distance_scalar d p

theorem Scalar.const (d : DistanceData C X) (a : C) : Scalar d (fun _ => a) :=
  fun _ => fixed _ _
theorem Scalar.plus {f g : X → C} (h : Scalar d f) (k : Scalar d g) :
    Scalar d (fun x => f x+g x) := fun x => (h x).add (k x)

include em in
theorem Scalar.closed {f g : X → C} (h : Scalar d f) (k : Scalar d g) :
    StaysClosed d (fun x => f x=g x) := by
  intro x t
  exact (localAt x d.dist).imp (((h x).sub (k x)).nz em (fun e => t (sub_eq_zero.mp e)))
    (fun _ w e => w (sub_eq_zero.mpr e))

include em in
theorem StaysClosed.both {P S : X → Prop} (h : StaysClosed d P) (k : StaysClosed d S) :
    StaysClosed d (fun x => P x ∧ S x) := by
  intro x t
  rcases em (P x) with a|a
  · exact (localAt x d.dist).imp (k x (fun b => t ⟨a,b⟩)) (fun _ b c => b c.2)
  exact (localAt x d.dist).imp (h x a) (fun _ b c => b c.1)

include em in
theorem minimize {P : X → Prop} {F : X → C} {K : Set X}
    (k : HasFiniteCutOpenSubcovers.{0,0} d K)
    (h : StaysClosed d P) (c : Scalar d F) (e : ∃ x ∈ K, P x) :
    ∃ x ∈ K, P x ∧ ∀ y ∈ K, P y → F x ≤ F y := by
  let S := {x | x∈K ∧ P x}
  have a : HasFiniteCutOpenSubcovers.{0,0} d S := by
    apply k.closed_subset_of_em em (fun _ t => t.1)
    intro x hx n
    obtain ⟨r,p,v⟩ := h x (fun l => n ⟨hx,l⟩)
    exact ⟨r,p,fun y _ t j => v y t j.2⟩
  obtain ⟨w,hw,qw⟩ := e
  have b : CutContinuousOn d S F := by
    apply (continuousOn_iff_pointwiseScalarModulus d).mpr
    intro x _ ε p
    obtain ⟨r,t,l⟩ := c x ε p
    exact ⟨r,t,fun y _ => l y⟩
  obtain ⟨x,⟨hx,m⟩,j⟩ := continuousOn_exists_min em d a ⟨w,hw,qw⟩ b
  exact ⟨x,hx,m,fun y sy py => j y ⟨sy,py⟩⟩

include em in
theorem divide_chord (proper : BallCompact d) (length : LengthConverse.Intrinsic d) :
    Divisible d := by
  intro p y r hr h
  obtain ⟨v,e,_⟩ := LengthConverse.split em length p y r hr h 1
    ConstructiveRational.zero_lt_fraction_one
  obtain ⟨x,_,a,g⟩ := minimize em (proper p r hr)
    ((distance_scalar d p).closed em (Scalar.const d r)) (scalar_distance d y) ⟨v,e.le,e⟩
  refine ⟨x,a,BracketedReal.le_antisymm (d.triangle _ _ _) ?_⟩
  apply close_le em CutAtomCompletion.one_positive
  intro ε t
  obtain ⟨z,b,w⟩ := LengthConverse.split em length p y r hr h ε t
  rw [_root_.one_mul]
  exact (BracketedReal.add_le_add a.le (g z b.le b)).trans w

end PhiMeans.ChoiceFree.PHI1.Hausdorff

