module
public import PHI1Paper.BallDescent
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


namespace Rinow
open CountableCharts SquareIndexing LengthConverse PHI1Paper.FiniteCoordinateCompactness
variable {U : ℕ → Set X} {p q : X} {R S : C}

def First (P : ℕ → Prop) (i : ℕ) := P i ∧ ∀ j<i, ¬P j

theorem same {P : ℕ → Prop} {i j : ℕ} (a : First P i) (b : First P j) : i=j :=
  Nat.le_antisymm (Nat.le_of_not_gt (fun e => a.2 _ e b.1))
    (Nat.le_of_not_gt (fun e => b.2 _ e a.1))

def Eligible (d : DistanceData C X) (p : X) (R : C) (i : ℕ) (x : X) :=
  d.dist p x≤ofBase (rad i+rad i)+ofBase (rad i) ∧ Bad d x (R-ofBase (rad i))

def Move (d : DistanceData C X) (U : ℕ → Set X) (A B : X × C) :=
  ∃ i, First (Fits d A.1) i ∧ B.2=A.2-ofBase (rad i) ∧ Eligible d A.1 A.2 i B.1 ∧
  ∃ j, First (fun k => ∃ x, Last U (hull d (U k)) x ∧ Eligible d A.1 A.2 i x) j ∧
    Last U (hull d (U j)) B.1

variable {A B D : X × C}

include em in
theorem move_exists (l : Intrinsic d) (basis : Basis d U) (loc : ∀ x, CompactAt d x)
    (b : Bad d A.1 A.2) : ∃ B, Move d U A B := by
  obtain ⟨_,hr,i,v⟩ := fit_near em (loc A.1)
  obtain ⟨j,h,_⟩ := existsUnique_leastHit em (Fits d A.1)
    ⟨i,v _ (((d.eq_zero_iff _ _).mpr rfl).trans_le (positive_gap hr).le)⟩
  obtain ⟨x,⟨k,q⟩,s⟩ := descend em l basis loc b (pos j) h.1
  obtain ⟨m,t,_⟩ := existsUnique_leastHit em
    (fun n => ∃ x, Last U (hull d (U n)) x ∧ Eligible d A.1 A.2 j x) ⟨k,x,q,s⟩
  obtain ⟨y,a,c⟩ := t.1
  exact ⟨(y,A.2-ofBase (rad j)),j,h,rfl,c,m,t,a⟩

theorem move_unique (basis : Basis d U) (a : Move d U A B) (b : Move d U A D) : B=D := by
  obtain ⟨i,p,e,_,j,q,r⟩ := a
  obtain ⟨k,s,f,_,m,t,u⟩ := b
  have z := same p s
  subst k
  have w := same q t
  subst m
  exact Prod.ext (last_unique basis r u) (e.trans f.symm)

theorem move_bad (a : Move d U A B) : Bad d B.1 B.2 := by
  obtain ⟨i,_,e,v,_⟩ := a
  rw [e];exact v.2

def scaledRadius (A : X × C) := A.2+A.2+A.2

theorem scaledRadius_pos (h : Bad d A.1 A.2) : 0≤scaledRadius A :=
  BracketedReal.add_nonneg (BracketedReal.add_nonneg h.1 h.1) h.1

theorem progress (a : Move d U A B) : d.dist A.1 B.1+scaledRadius B ≤ scaledRadius A := by
  obtain ⟨i,_,e,v,_⟩ := a
  apply (BracketedReal.add_le_add v.1 le_rfl).trans
  unfold scaledRadius
  rw [e,ofBase_add]
  exact le_of_eq (by ring)

theorem radius_drop (a : Move d U A B) {i : ℕ} (g : Fits d A.1 i)
    {t : Q} (h : ∀ j≤i, t≤rad j) : ofBase t+scaledRadius B≤scaledRadius A := by
  obtain ⟨j,p,e,_,_⟩ := a
  have u := positive_gap (pos j)
  have f : ofBase t≤ofBase (rad j) := ofBase_le_iff.mpr (h _ (Nat.le_of_not_gt (fun l => p.2 _ l g)))
  apply (BracketedReal.add_le_add (f.trans (le_add_of_nonneg_right
    (BracketedReal.add_nonneg u.le u.le))) le_rfl).trans
  unfold scaledRadius
  rw [e]
  exact le_of_eq (by ring)

def walk (d : DistanceData C X) (U : ℕ → Set X) (A : X × C) : ℕ → Set (X × C) :=
  Nat.rec {A} (fun _ T => {B | ∃ D∈T, Move d U D B})

variable {i j : ℕ}

theorem bad_walk (h : Bad d A.1 A.2) (m : B∈walk d U A i) : Bad d B.1 B.2 := by
  cases i with
  | zero => exact (show B=A from m).symm ▸ h
  | succ i =>
    obtain ⟨_,_,a⟩ := m
    exact move_bad a

include em in
theorem visited (l : Intrinsic d) (basis : Basis d U) (loc : ∀ x, CompactAt d x)
    (b : Bad d A.1 A.2) (i : ℕ) : ∃! B, B∈walk d U A i := by
  induction i with
  | zero => exact ⟨A,rfl,fun _ e => e⟩
  | succ i ih =>
    obtain ⟨B,h,v⟩ := ih
    obtain ⟨D,s⟩ := move_exists em l basis loc (bad_walk b h)
    refine ⟨D,⟨B,h,s⟩,?_⟩
    rintro E ⟨F,u,g⟩
    rw [v F u] at g
    exact move_unique basis g s

theorem travel_bound (basis : Basis d U) (s : i≤j)
    (a : B∈walk d U A i) (b : D∈walk d U A j) :
    d.dist B.1 D.1+scaledRadius D≤scaledRadius B := by
  induction s generalizing D with
  | refl =>
    have sing (n : ℕ) : ∀ X Y, X∈walk d U A n → Y∈walk d U A n → X=Y := by
      induction n with
      | zero => exact fun _ _ e f => (show _=A from e).trans (show _=A from f).symm
      | succ n ih =>
        rintro _ _ ⟨X,h,g⟩ ⟨Y,l,m⟩
        rw [ih X Y h l] at g
        exact move_unique basis g m
    rw [sing i D B b a,(d.eq_zero_iff _ _).mpr rfl,_root_.zero_add]
  | step _ ih =>
    obtain ⟨E,k,m⟩ := b
    apply (BracketedReal.add_le_add (d.triangle _ E.1 _) le_rfl).trans
    rw [_root_.add_assoc]
    exact (BracketedReal.add_le_add le_rfl (progress m)).trans (ih k)

end Rinow

end PhiMeans.ChoiceFree.PHI1.Hausdorff
