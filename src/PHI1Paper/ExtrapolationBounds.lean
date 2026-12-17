module
public import PHI1Paper.LocalExtrapolation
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


namespace LocalFlow
open Track
variable {p q : X} {R L s t a₀ b₀ : C} {n : ℕ}

/-- z is the point at fraction 1/k on a minimizing segment to x. -/
structure AtScale (d : DistanceData C X) (p : X) (R s k : C) (z x : X) : Prop where
  bounded : d.dist p x≤R
  short : d.dist p z≤s
  aligned : Between d p z x
  ratio : d.dist p x=k*d.dist p z

def Stable (d : DistanceData C X) (p : X) (R s k L : C) :=
  ∀ z x w y, AtScale d p R s k z x → AtScale d p R s k w y →
    d.dist x y≤L*d.dist z w

variable {k m J : C}

theorem preceding (div : Divisible d) (h : AtScale d p R s k z x) (l : 1≤m) (u : m≤k) :
    ∃ b, AtScale d p R s m z b ∧ Between d p b x := by
  have v := d.nonnegative p z
  have e := (mul_le_mul_of_nonneg_right u v).trans_eq h.ratio.symm
  obtain ⟨b,t,g,f⟩ := interpolate div h.aligned
    ((one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right l v)) e
  exact ⟨b,⟨g.fst.trans h.bounded,h.short,t,f⟩,g⟩

theorem two_steps (div : Divisible d) (h : AtScale d p R s (k+1+t) z x)
    (l : 1≤k) (pt : 0≤t) :
    ∃ a b, AtScale d p R s k z a ∧ AtScale d p R s (k+1) z b ∧
      d.dist a b≤s ∧ Extends d a b x t := by
  have g : k≤k+1 := le_add_of_nonneg_right CutAtomCompletion.one_positive.le
  obtain ⟨b,u,v⟩ := preceding div h (l.trans g) (le_add_of_nonneg_right pt)
  obtain ⟨a,w,j⟩ := preceding div u l g
  have e : d.dist a b=d.dist p z := by rw [precedes_distance j,u.ratio,w.ratio];ring
  refine ⟨a,b,w,u,e.trans_le h.short,(v.pre j).2,?_⟩
  rw [precedes_distance v,h.ratio,u.ratio,e]
  ring

theorem next_bound (div : Divisible d) (g : UniformEstimate d p R s L) (pl : 0≤L)
    (l : 1≤k) (u : Stable d p R s k J) (v : Stable d p R s (k+1) m)
    (a : 0≤t) (b : t≤1) : Stable d p R s (k+1+t) (L*(J+m)) := by
  intro z x w y i j
  obtain ⟨r,h,m₁,m₂,m₃,m₄⟩ := two_steps div i l a
  obtain ⟨r',h',n₁,n₂,n₃,n₄⟩ := two_steps div j l a
  rw [mul_assoc,add_mul]
  exact (g h m₂.bounded h' r r' x y t a b m₃ n₃ m₄ n₄).trans
    (mul_le_mul_of_nonneg_left (BracketedReal.add_le_add (u _ _ _ _ m₁ n₁) (v _ _ _ _ m₂ n₂)) pl)

theorem basic (g : UniformEstimate d p R s L) (_pr : 0≤R) :
    Stable d p R s (1+1) L := by
  intro z x w y h i
  have t {z x} (f : AtScale d p R s (1+1) z x) : Extends d p z x 1 :=
    ⟨f.aligned,by rw [precedes_distance f.aligned,f.ratio];ring⟩
  have a := g z (h.aligned.fst.trans h.bounded) w p p x y 1 CutAtomCompletion.one_positive.le
    le_rfl h.short i.short (t h) (t i)
  rw [(d.eq_zero_iff p p).mpr rfl,_root_.zero_add] at a
  exact a

theorem initial (d : DistanceData C X) (p : X) (R s : C) : Stable d p R s 1 1 := by
  intro z x w y h g
  have e {z x} (f : AtScale d p R s 1 z x) : z=x := by
    apply (d.eq_zero_iff _ _).mp
    rw [precedes_distance f.aligned,f.ratio,one_mul,sub_self]
  rw [e h,e g,one_mul]

def lengthAt (k : ℕ) : C := (k:C)+1
theorem length_pos (j : ℕ) : 1≤lengthAt j :=
  le_add_of_nonneg_left (SourceCentering.nat_cut_nonnegative _)

include em in
theorem propagate (div : Divisible d) (g : UniformEstimate d p R s L) (pl : 0<L)
    (pr : 0≤R) (j : ℕ) :
    ∃ u v, 0<u ∧ 0<v ∧ Stable d p R s (lengthAt j) u ∧ Stable d p R s (lengthAt j+1) v := by
  induction j with
  | zero =>
    rw [lengthAt,Nat.cast_zero,_root_.zero_add]
    exact ⟨1,L,CutAtomCompletion.one_positive,pl,initial _ _ _ _,basic g pr⟩
  | succ j ih =>
    obtain ⟨u,v,a,b,h,i⟩ := ih
    rw [show lengthAt (j+1)=lengthAt j+1 by unfold lengthAt;rw [Nat.cast_succ]]
    exact ⟨v,L*(u+v),b,CutScalars.product_positive em _ _ pl (add_pos a b),i,
      next_bound div g pl.le (length_pos j) h i CutAtomCompletion.one_positive.le le_rfl⟩

def dilate (j i : ℕ) := lengthAt j+stretch i

include em in
theorem common_bound (div : Divisible d) (g : UniformEstimate d p R s L) (pl : 0<L)
    (pr : 0≤R) (j : ℕ) :
    ∃ K, 0<K ∧ ∀ i, Stable d p R s (dilate j i) K := by
  obtain ⟨u,v,a,b,h,i⟩ := propagate em div g pl pr j
  refine ⟨L*(u+v),CutScalars.product_positive em _ _ pl (add_pos a b),?_⟩
  intro n
  rw [dilate,stretch,←_root_.add_assoc]
  exact next_bound div g pl.le (length_pos j) h i (ofBase_le_iff.mpr (natReciprocal_pos n).le)
    (ofBase_le_iff.mpr (example_reciprocal_le_one n))

end LocalFlow

end PhiMeans.ChoiceFree.PHI1.Hausdorff
