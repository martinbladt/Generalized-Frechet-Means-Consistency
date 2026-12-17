module
public import PHI1Paper.AtlasLegs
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




namespace CoordinateAtlas
open Energy CutEuclidean Track LocalFlow LengthConverse
set_option maxHeartbeats 4900000
set_option maxRecDepth 8200
variable {n : ℕ} {p q : X} {r s t u h l k δ σ τ ε : C}
local notation "E" => Tangent n

variable {v : C → C} {a b c x y z w : C}

/-- Bounds for both signs determine the ordinary Darboux integral
by finite intervals, including its uniqueness. -/
def Darboux (v : C → C) (a : C) :=
  (∀ b, UpperSum v 0 1 b → a≤b) ∧
  (∀ b, UpperSum (fun t => -v t) 0 1 b → -a≤b) ∧
  IntegralBound v a ∧ IntegralBound (fun t => -v t) (-a)

theorem cuts_interval (h : UpperSum v x y b) : 0≤x ∧ x≤y ∧ y≤1 := by
  induction h with
  | single px xy u _ => exact ⟨px,xy,u⟩
  | add _ _ i j => exact ⟨i.1,i.2.1.trans j.2.1,j.2.2⟩

include em in
theorem split_upper (h : UpperSum v x y b) (i : x≤z) (j : z≤y) :
    ∃ a c, UpperSum v x z a ∧ UpperSum v z y c ∧ a+c=b := by
  induction h with
  | @single s t k p q r f =>
    exact ⟨_,_,.single p i (j.trans r) (fun _ h u => f _ h (u.trans j)),
      .single (p.trans i) j r (fun _ h u => f _ (i.trans h) u),by ring⟩
  | @add s t u k l f g a b =>
    rcases cut_le_total_of_em em z t with h|h
    · obtain ⟨x,y,r,w,e⟩ := a i h
      exact ⟨_,_,r,.add w g,by rw [←_root_.add_assoc,e]⟩
    obtain ⟨x,y,r,w,e⟩ := b h j
    exact ⟨_,_,.add f r,w,by rw [_root_.add_assoc,e]⟩

theorem lower_constant (h : UpperSum v x y b) (i : ∀ t, x≤t → t≤y → a≤v t) :
    (y-x)*a≤b := by
  induction h with
  | single p q r f =>
    exact mul_le_mul_of_nonneg_left ((i _ le_rfl q).trans (f _ le_rfl q)) (sub_nonneg.mpr q)
  | add f g u w =>
    have k := (cuts_interval f).2.1
    have j := (cuts_interval g).2.1
    exact calc_le (join (u (fun _ p q => i _ p (q.trans j))) (w (fun _ p q => i _ (k.trans p) q))) (by ring)

include em in
theorem no_gap (h : UpperSum v x y b) (k : UpperSum (fun t => -v t) x y a) :
    0≤b+a := by
  induction h generalizing a with
  | @single s t l p q r g =>
    have m : ∀ u, s≤u → u≤t → -l≤ -v u := fun _ i j => neg_le_neg (g _ i j)
    exact calc_le (lower_constant k m) (by ring)
  | @add s t u l r f g i j =>
    obtain ⟨c,d,e,h,q⟩ := split_upper em k (cuts_interval f).2.1 (cuts_interval g).2.1
    rw [←q]
    exact calc_le (join (i e) (j h)) (by ring)

def UniformSpeed (v : C → C) :=
  ∀ ε : C, 0<ε → ∃ δ : Q, 0<δ ∧ ∀ x y, 0≤x → x≤y → y≤1 → y-x≤ofBase δ →
    v x≤v y+ε ∧ v y≤v x+ε

include em in
theorem upper_lower (h : UniformSpeed v) (p : 0<ε) :
    ∃ a b, UpperSum v 0 1 a ∧ UpperSum (fun t => -v t) 0 1 b ∧ a+b≤ε := by
  let e := cutHalf*ε
  have he := (half_inside em p).1
  obtain ⟨δ,pd,k⟩ := h e he
  let P := fun t : Icc (0:C) 1 => ∃ a b, UpperSum v 0 t.val a ∧
    UpperSum (fun t => -v t) 0 t.val b ∧ a+b≤ε*t.val
  have init : P ⟨0,le_rfl,one⟩ := by
    refine ⟨_,_,.single (b:=v 0) le_rfl le_rfl one ?_,
      .single (b:= -v 0) le_rfl le_rfl one ?_,?_⟩
    · intro t u w;rw [BracketedReal.le_antisymm w u]
    · intro t u w;rw [BracketedReal.le_antisymm w u]
    change (0-0)*v 0+(0-0)*(-v 0)≤ε*0
    rw [sub_self,zero_mul,zero_mul,_root_.add_zero,mul_zero]
  have step (s t : Icc (0:C) 1) (st : s.val≤t.val) (w : t.val-s.val≤ofBase δ)
      (old : P s) : P t := by
    obtain ⟨a,b,i,j,u⟩ := old
    have g (z) (p : s.val≤z) (q : z≤t.val) :=
      k s.val z s.property.1 p (q.trans t.property.2) ((sub_le_sub_right q s.val).trans w)
    have l : UpperSum v s.val t.val ((t.val-s.val)*(v s.val+e)) :=
      .single s.property.1 st t.property.2 (fun _ p q => (g _ p q).2)
    have m : UpperSum (fun z => -v z) s.val t.val ((t.val-s.val)*(-v s.val+e)) :=
      .single s.property.1 st t.property.2 (fun _ p q => calc_le (g _ p q).1 (by ring))
    refine ⟨_,_,.add i l,.add j m,?_⟩
    have ee : e+e=ε := cutHalf_mul_add_self _
    exact calc_le u (by rw [←ee];ring)
  obtain ⟨a,b,i,j,u⟩ := cut_interval_induction_of_uniform_step (P:=P) one pd init step
  exact ⟨a,b,i,j,u.trans_eq (mul_one _)⟩

include em in
theorem integrable_speed (h : UniformSpeed v) : ∃! a, Darboux v a := by
  let L := fun z => ∀ b, UpperSum v 0 1 b → z≤b
  obtain ⟨a,b,i,j,_⟩ := upper_lower em h CutAtomCompletion.one_positive
  have low (k : C) (g : UpperSum (fun t => -v t) 0 1 k) : L (-k) := by
    intro u w
    exact calc_le (no_gap em w g) (by ring)
  have u : ∃ m, (∀ x, L x → x≤m) ∧ ∀ t, (∀ x, L x → x≤t) → m≤t :=
    ⟨_,cutSupOfBoundedEM_spec em L ⟨_,low _ j⟩ ⟨a,fun _ g => g a i⟩⟩
  obtain ⟨m,le,least⟩ := u
  have lower : L m := fun _ f => least _ (fun _ g => g _ f)
  have upper (k) (g : UpperSum (fun t => -v t) 0 1 k) : -m≤k :=
    calc_le (le _ (low _ g)) (by ring)
  refine ⟨m,⟨lower,upper,?_,?_⟩,?_⟩
  · intro ε p
    obtain ⟨x,y,hx,hy,k⟩ := upper_lower em h p
    exact ⟨x,hx,calc_le (join k (upper _ hy)) (by ring)⟩
  · intro ε p
    obtain ⟨x,y,hx,hy,k⟩ := upper_lower em h p
    exact ⟨y,hy,calc_le (join k (lower _ hx)) (by ring)⟩
  intro z hz
  apply BracketedReal.le_antisymm (le z hz.1)
  apply BracketedReal.le_of_forall_le_add_ofBase
  intro q pq
  obtain ⟨l,r,s⟩ := hz.2.2.1 _ (positive_gap pq)
  exact (lower l r).trans s

end CoordinateAtlas
end PhiMeans.ChoiceFree.PHI1.Hausdorff
