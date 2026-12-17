module
public import PHI1Paper.CrossingRegions
@[expose] public section

namespace PHI1Paper.Crossing
open PHI1ACFree MaskAlgebra MaskPermutations ClusterHeights
open PHI1Paper.FinitePartialPermutation Lee.ChoiceFree.Exterior
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {n : ℕ} {A B C D : Mask n}


abbrev Triple := ℕ × ℕ × ℕ

def valid (n : ℕ) (u : Triple) : Prop :=
  0<u.1 ∧ u.1≤u.2.1 ∧ 0<u.2.2 ∧ u.1+u.2.1+u.2.2≤n

def sorted (x y z : ℕ) : Triple := (min x y,max x y,z)
def profile (A B : Mask n) :=
  sorted (sizeOfRegion A B true false) (sizeOfRegion A B false true) (sizeOfRegion A B true true)
def Orbit (A B C D : Mask n) :=
  ∃ σ : Equiv.Perm (Fin n), (relabel σ A=C ∧ relabel σ B=D) ∨ (relabel σ A=D ∧ relabel σ B=C)

theorem profile_symm (A B : Mask n) : profile B A=profile A B := by
  unfold profile sorted
  rw [region_symm A B false true,region_symm A B true false,region_symm A B true true,
    min_comm,max_comm]

theorem profile_relabel (σ : Equiv.Perm (Fin n)) (A B : Mask n) :
    profile (relabel σ A) (relabel σ B)=profile A B := by
  unfold profile
  rw [region_invariant,region_invariant,region_invariant]

theorem same_three (i : sizeOfRegion A B true false=sizeOfRegion C D true false)
    (j : sizeOfRegion A B false true=sizeOfRegion C D false true)
    (k : sizeOfRegion A B true true=sizeOfRegion C D true true) :
    ∃ σ : Equiv.Perm (Fin n), relabel σ A=C ∧ relabel σ B=D := by
  apply match_regions
  have a := (regions_split A B).2.2
  have b := (regions_split C D).2.2
  intro u v
  cases u <;> cases v <;> omega

theorem sorted_eq {i j k a b c : ℕ} (e : sorted i j k=sorted a b c) :
    (i=a ∧ j=b ∧ k=c) ∨ (i=b ∧ j=a ∧ k=c) := by
  have x : min i j=min a b := congrArg Prod.fst e
  have y : max i j=max a b := congrArg (fun t => t.2.1) e
  have z : k=c := congrArg (fun t => t.2.2) e
  rcases Nat.decEq i a with h|h
  · exact Or.inr ⟨by omega,by omega,z⟩
  exact Or.inl ⟨h,by omega,z⟩

theorem orbit_iff (A B C D : Mask n) : Orbit A B C D ↔ profile A B=profile C D := by
  constructor
  · rintro ⟨σ,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact (profile_relabel σ A B).symm
    rw [profile_relabel,profile_symm]
  intro e
  rcases sorted_eq e with ⟨i,j,k⟩|⟨i,j,k⟩
  · obtain ⟨σ,a,b⟩ := same_three i j k
    exact ⟨σ,.inl ⟨a,b⟩⟩
  obtain ⟨σ,a,b⟩ := same_three (C:=D) (D:=C)
    (i.trans (region_symm C D false true).symm)
    (j.trans (region_symm C D true false).symm)
    (k.trans (region_symm C D true true).symm)
  exact ⟨σ,.inr ⟨a,b⟩⟩

theorem ordered_regions (x y z : ℕ) (h : x+y+z≤n) :
    ∃ A B : Mask n, sizeOfRegion A B true false=x ∧ sizeOfRegion A B false true=y ∧
      sizeOfRegion A B true true=z := by
  induction n generalizing x y z with
  | zero =>
    have ex : x=0 := by omega
    have ey : y=0 := by omega
    have ez : z=0 := by omega
    exact ⟨empty 0,empty 0,ex.symm,ey.symm,ez.symm⟩
  | succ n ih =>
    cases x with
    | succ x =>
      obtain ⟨A,B,a,b,c⟩ := ih x y z (by omega)
      exact ⟨(true,A),(false,B),show 1+sizeOfRegion A B true false=x+1 from by omega,
        show 0+sizeOfRegion A B false true=y from by omega,
        show 0+sizeOfRegion A B true true=z from by omega⟩
    | zero =>
      cases y with
      | succ y =>
        obtain ⟨A,B,a,b,c⟩ := ih 0 y z (by omega)
        exact ⟨(false,A),(true,B),show 0+sizeOfRegion A B true false=0 from by omega,
          show 1+sizeOfRegion A B false true=y+1 from by omega,
          show 0+sizeOfRegion A B true true=z from by omega⟩
      | zero =>
        cases z with
        | succ z =>
          obtain ⟨A,B,a,b,c⟩ := ih 0 0 z (by omega)
          exact ⟨(true,A),(true,B),show 0+sizeOfRegion A B true false=0 from by omega,
            show 0+sizeOfRegion A B false true=0 from by omega,
            show 1+sizeOfRegion A B true true=z+1 from by omega⟩
        | zero =>
          obtain ⟨A,B,a,b,c⟩ := ih 0 0 0 (by omega)
          exact ⟨(false,A),(false,B),show 0+sizeOfRegion A B true false=0 from by omega,
            show 0+sizeOfRegion A B false true=0 from by omega,
            show 0+sizeOfRegion A B true true=0 from by omega⟩

theorem cross_valid (h : ¬Compat A B) : Proper A ∧ Proper B ∧ valid n (profile A B) := by
  obtain ⟨a,b,c⟩ := (crossing_iff _ _).mp h
  obtain ⟨i,j,k⟩ := regions_split A B
  unfold Proper valid profile sorted
  dsimp only
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_,?_⟩ <;> omega

theorem realize {u : Triple} (h : valid n u) :
    ∃ A B : Mask n, Proper A ∧ Proper B ∧ ¬Compat A B ∧ profile A B=u := by
  obtain ⟨x,y,z⟩ := u
  change 0<x ∧ x≤y ∧ 0<z ∧ x+y+z≤n at h
  obtain ⟨i,j,k,l⟩ := h
  obtain ⟨A,B,a,b,c⟩ := ordered_regions x y z l
  have g : ¬Compat A B := (crossing_iff _ _).mpr ⟨i.trans_eq a.symm,
    (i.trans_le j).trans_eq b.symm,k.trans_eq c.symm⟩
  refine ⟨A,B,(cross_valid g).1,(cross_valid g).2.1,g,?_⟩
  rw [profile,a,b,c,sorted,min_eq_left j,max_eq_right j]

/-- The paper records the two cardinalities and the intersection. -/
def paperCode (t : Triple) : Triple := (t.1+t.2.2,t.2.1+t.2.2,t.2.2)

def paperValid (n : ℕ) (t : Triple) :=
  2≤t.1 ∧ t.1≤t.2.1 ∧ t.2.1≤n-1 ∧ max 1 (t.1+t.2.1-n)≤t.2.2 ∧ t.2.2≤t.1-1

theorem paper_profile (A B : Mask n) :
    paperCode (profile A B)=(min (card A) (card B),max (card A) (card B),sizeOfRegion A B true true) := by
  obtain ⟨i,j,_⟩ := regions_split A B
  unfold paperCode profile sorted
  dsimp only
  exact Prod.ext (by dsimp only;omega) (Prod.ext (by dsimp only;omega) rfl)

theorem code_injective : Function.Injective paperCode := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ e
  have h : c=z := congrArg (fun t => t.2.2) e
  have i : a+c=x+z := congrArg Prod.fst e
  have j : b+c=y+z := congrArg (fun t => t.2.1) e
  rw [show a=x by omega,show b=y by omega,h]

theorem paper_range (u : Triple) : paperValid n u ↔ ∃ t, valid n t ∧ paperCode t=u := by
  obtain ⟨a,b,k⟩ := u
  constructor
  · intro h
    change 2≤a ∧ a≤b ∧ b≤n-1 ∧ max 1 (a+b-n)≤k ∧ k≤a-1 at h
    obtain ⟨p,q,r,s,t⟩ := h
    refine ⟨(a-k,b-k,k),?_,?_⟩
    · unfold valid
      dsimp only
      refine ⟨?_,?_,?_,?_⟩ <;> omega
    unfold paperCode
    dsimp only
    rw [Nat.sub_add_cancel (by omega : k≤a),Nat.sub_add_cancel (by omega : k≤b)]
  rintro ⟨⟨x,y,z⟩,h,e⟩
  rw [←e]
  change 0<x ∧ x≤y ∧ 0<z ∧ x+y+z≤n at h
  obtain ⟨p,q,r,s⟩ := h
  unfold paperValid paperCode
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

end PHI1Paper.Crossing
