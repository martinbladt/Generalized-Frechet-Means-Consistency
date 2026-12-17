module
public import PHI1Paper.SymmetricNeighborhoods
public import PHI1Paper.CutSupremum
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



/-- Curves are parameterized proportionally to length on [0,1].
The additional arguments of the total functions are ignored. -/
def Trip (A : (C → X) → C → Prop) (x y : X) (l : C) : Prop :=
  ∃ γ, A γ l ∧ γ 0=x ∧ γ 1=y

structure Routes (A : (C → X) → C → Prop) : Prop where
  positive : ∀ γ l, A γ l → 0≤l
  connected : ∀ x y, ∃ l, Trip A x y l
  constant : ∀ x, Trip A x x 0
  back : ∀ x y l, Trip A x y l → Trip A y x l
  append : ∀ x y z l m, Trip A x y l → Trip A y z m → Trip A x z (l+m)
  restrict : ∀ γ l, A γ l → ∀ u v : C, 0≤u → u≤v → v≤1 →
    Trip A (γ u) (γ v) ((v-u)*l)

variable {A : (C → X) → C → Prop} {l : C}

def LowerLength (A : (C → X) → C → Prop) (x y : X) (t : C) :=
  ∀ l, Trip A x y l → t≤l

theorem Routes.zero (r : Routes A) (x y : X) : LowerLength A x y 0 := by
  rintro l ⟨γ,h,_,_⟩
  exact r.positive γ l h

theorem Routes.upper (r : Routes A) (x y : X) :
    ∃ B, ∀ b, LowerLength A x y b → b≤B := by
  obtain ⟨l,h⟩ := r.connected x y
  exact ⟨l,fun _ e => e _ h⟩

def routeDist (r : Routes A) (x y : X) : C :=
  cutSupOfBoundedEM em (LowerLength A x y) ⟨0,r.zero x y⟩ (r.upper x y)

theorem Routes.glb (r : Routes A) (x y : X) :
    (∀ b, LowerLength A x y b → b≤routeDist em r x y) ∧
    LowerLength A x y (routeDist em r x y) := by
  have g := cutSupOfBoundedEM_spec em (LowerLength A x y) ⟨0,r.zero x y⟩ (r.upper x y)
  exact ⟨g.1,fun l h => g.2 _ (fun b t => t l h)⟩

theorem Routes.near (r : Routes A) (x y : X) {ε : C} (pe : 0<ε) :
    ∃ l, Trip A x y l ∧ l≤routeDist em r x y+ε := by
  rcases em (∃ l, Trip A x y l ∧ l≤routeDist em r x y+ε) with h|h
  · exact h
  refine (not_le_of_gt (lt_add_of_pos_right (routeDist em r x y) pe)
    ((r.glb em x y).1 _ ?_)).elim
  intro l t
  rcases cut_le_total_of_em em l (routeDist em r x y+ε) with e|e
  · exact (h ⟨l,t,e⟩).elim
  exact e

def SeparatedRoutes (A : (C → X) → C → Prop) : Prop :=
  ∀ x y, x≠y → ∃ t, 0<t ∧ LowerLength A x y t

def pathMetric (r : Routes A) (s : SeparatedRoutes A) : DistanceData C X where
  dist := routeDist em r
  nonnegative x y := (r.glb em x y).1 0 (r.zero x y)
  eq_zero_iff x y := by
    constructor
    · intro e
      rcases em (x=y) with h|h
      · exact h
      obtain ⟨t,p,k⟩ := s x y h
      exact (not_le_of_gt p (((r.glb em x y).1 _ k).trans_eq e)).elim
    · rintro rfl
      exact BracketedReal.le_antisymm ((r.glb em x x).2 _ (r.constant x)) ((r.glb em x x).1 _ (r.zero x x))
  symmetric x y := by
    exact BracketedReal.le_antisymm ((r.glb em y x).1 _ (fun l h => (r.glb em x y).2 _ (r.back _ _ _ h)))
      ((r.glb em x y).1 _ (fun l h => (r.glb em y x).2 _ (r.back _ _ _ h)))
  triangle x y z := by
    apply sub_le_iff_le_add.mp
    apply (r.glb em x y).1
    intro l t
    apply sub_le_iff_le_add.mpr
    apply sub_le_iff_le_add'.mp
    apply (r.glb em y z).1
    intro m u
    exact sub_le_iff_le_add'.mpr ((r.glb em x z).2 _ (r.append x y z l m t u))

def SpeedBound (d : DistanceData C X) (γ : C → X) (l : C) : Prop :=
  ∀ u v : C, 0≤u → u≤v → v≤1 → d.dist (γ u) (γ v)≤(v-u)*l

variable {γ : C → X}

theorem polygon_order {u v L : C} (h : LengthConverse.Polygon d γ u v L) : u≤v := by
  induction h with
  | chord h => exact h
  | join _ _ a b => exact a.trans b

theorem polygon_bound (h : SpeedBound d γ l) {u v L : C}
    (k : LengthConverse.Polygon d γ u v L) (a : 0≤u) (b : v≤1) : L≤(v-u)*l := by
  induction k with
  | chord g => exact h _ _ a g b
  | join m n i j =>
    exact (BracketedReal.add_le_add (i a ((polygon_order n).trans b))
      (j (a.trans (polygon_order m)) b)).trans_eq (by ring)

include em in
theorem speed_intrinsic (h : ∀ x y, ∀ ε : Q, 0<ε →
    ∃ (γ : C → X) (l : C), γ 0=x ∧ γ 1=y ∧ 0≤l ∧ l≤d.dist x y+ofBase ε ∧
      SpeedBound d γ l) : LengthConverse.Intrinsic d := by
  intro x y ε p
  obtain ⟨γ,l,h0,h1,pl,q,b⟩ := h x y ε p
  refine ⟨γ,h0,h1,?_,?_⟩
  · intro r hr hr' η pη
    obtain ⟨s,ps,e⟩ := divide_pos em (add_pos_of_nonneg_of_pos pl CutAtomCompletion.one_positive)
      (positive_gap pη)
    obtain ⟨δ,pδ,m⟩ := CutScalars.positive_lower_of_pos em ps
    refine ⟨δ,pδ,?_⟩
    intro t ht ht' k
    have a := (cutDistanceData_dist_le_iff (positive_gap pδ).le).mp k
    have bd (u v : C) (pu : 0≤u) (uv : u≤v) (pv : v≤1) (le : v≤u+ofBase δ) :
        d.dist (γ u) (γ v)≤ofBase η := by
      have ls := (sub_le_iff_le_add'.mpr le).trans (ofBase_le_of_lower m)
      refine (b u v pu uv pv).trans ?_
      rw [_root_.mul_comm]
      exact (mul_le_mul (le_add_of_nonneg_right CutAtomCompletion.one_positive.le)
        ls (sub_nonneg.mpr uv) (BracketedReal.add_nonneg pl CutAtomCompletion.one_positive.le)).trans_eq e
    rcases cut_le_total_of_em em r t with rt|rt
    · exact bd r t hr rt ht' a.2
    exact (d.symmetric _ _).trans_le (bd t r ht rt hr' a.1)
  · intro L k
    have u := polygon_bound b k le_rfl le_rfl
    rw [sub_zero,one_mul] at u
    exact u.trans q

theorem path_intrinsic (r : Routes A) (s : SeparatedRoutes A) :
    LengthConverse.Intrinsic (pathMetric em r s) := by
  apply speed_intrinsic em
  intro x y ε p
  obtain ⟨l,⟨γ,h,u,v⟩,le⟩ := r.near em x y (positive_gap p)
  exact ⟨γ,l,u,v,r.positive γ l h,le,fun a b j k t =>
    (r.glb em _ _).2 _ (r.restrict γ l h a b j k t)⟩

theorem route_isometry (r : Routes A) (s : SeparatedRoutes A) (R : X → X)
    (rev : ∀ x, R (R x)=x) (act : ∀ x y l, Trip A x y l → Trip A (R x) (R y) l) :
    ∀ x y, (pathMetric em r s).dist (R x) (R y) = (pathMetric em r s).dist x y := by
  have sh (x y : X) : routeDist em r (R x) (R y) ≤ routeDist em r x y :=
    (r.glb em x y).1 _ (fun l h => (r.glb em _ _).2 _ (act _ _ _ h))
  intro x y
  exact BracketedReal.le_antisymm (sh x y) (by have h := sh (R x) (R y); rw [rev,rev] at h; exact h)


end PhiMeans.ChoiceFree.PHI1.Hausdorff
