module
public import PHI1Paper.EnergyChord
public import PHI1Paper.EnergyTensor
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



namespace Energy
open CutEuclidean Track LocalFlow LengthConverse
set_option maxHeartbeats 4300000
set_option maxRecDepth 7200
variable {n : ℕ} {p q : X} {r s t u h L R V : C}
local notation "E" => Tangent n

section

variable {A B P U W : X × X} {δ : Q} {ρ H ε : C}

def Sits (d : DistanceData C X) (a x b : X) (s : C) :=
  d.dist a x=s*d.dist a b ∧ d.dist x b=(1-s)*d.dist a b

structure Node (d : DistanceData C X) (A B : X × X) (s : C) (P : X × X) : Prop where
  lo : 0≤s
  hi : s≤1
  left : Sits d A.1 P.1 B.1 s
  right : Sits d A.2 P.2 B.2 s

def Link (d : DistanceData C X) (A B : X × X) (h : C) (P U : X × X) :=
  d.dist P.1 U.1=h*d.dist A.1 B.1 ∧ d.dist P.2 U.2=h*d.dist A.2 B.2

theorem begin_node (d : DistanceData C X) (A B : X × X) : Node d A B 0 A :=
  ⟨le_rfl,one,by simp only [Sits,((d.eq_zero_iff _ _).mpr rfl),zero_mul,sub_zero,one_mul,and_self],
   by simp only [Sits,((d.eq_zero_iff _ _).mpr rfl),zero_mul,sub_zero,one_mul,and_self]⟩
theorem end_node (d : DistanceData C X) (A B : X × X) : Node d A B 1 B :=
  ⟨one,le_rfl,by simp only [Sits,((d.eq_zero_iff _ _).mpr rfl),one_mul,sub_self,zero_mul,and_self],
   by simp only [Sits,((d.eq_zero_iff _ _).mpr rfl),one_mul,sub_self,zero_mul,and_self]⟩

theorem left_link (m : Node d A B s P) : Link d A B s A P := ⟨m.left.1,m.right.1⟩
theorem right_link (m : Node d A B s P) : Link d A B (1-s) P B := ⟨m.left.2,m.right.2⟩

/-- Divisibility is needed only on subintervals of a specified chord. -/
def Cuts (d : DistanceData C X) (a b : X) :=
  ∀ x y, Between d a x y → Between d a y b →
  ∀ r, 0≤r → r≤d.dist x y → ∃ z, d.dist x z=r ∧ Between d x z y

def Both (d : DistanceData C X) (A B : X × X) := Cuts d A.1 B.1 ∧ Cuts d A.2 B.2

theorem split_leg (div : Cuts d a b) (g : Sits d a x b s) (l : Sits d a y b (s+h))
    (e : d.dist x y=h*d.dist a b) (pr : 0≤r) (w : r≤h) :
    ∃ z, Sits d a z b (s+r) ∧ d.dist x z=r*d.dist a b ∧ d.dist z y=(h-r)*d.dist a b := by
  have t : Between d a x y := by unfold Between;rw [l.1,g.1,e];ring
  have u : Between d a y b := by unfold Between;rw [l.1,l.2];ring
  obtain ⟨z,k,m⟩ := div x y t u _ (mul_nonneg pr (d.nonnegative a b))
    ((mul_le_mul_of_nonneg_right w (d.nonnegative a b)).trans_eq e.symm)
  have i := t.extend m
  have v := u.pre i.1
  have h₁ : d.dist a z=(s+r)*d.dist a b := by rw [show d.dist a z=_ from i.2,k,g.1];ring
  have h₂ : d.dist z y=(h-r)*d.dist a b := by
    rw [sub_mul,←e,←k,show d.dist x y=_ from m,add_sub_cancel_left]
  exact ⟨z,⟨h₁,by rw [show d.dist z b=_ from v.2,h₂,l.2];ring⟩,k,h₂⟩

theorem split_node (div : Both d A B) (a : Node d A B s P) (b : Node d A B (s+h) U)
    (e : Link d A B h P U) (pr : 0≤r) (w : r≤h) :
    ∃ z, Node d A B (s+r) z ∧ Link d A B r P z ∧ Link d A B (h-r) z U := by
  obtain ⟨x,g,j,k⟩ := split_leg div.1 a.left b.left e.1 pr w
  obtain ⟨y,l,v,u⟩ := split_leg div.2 a.right b.right e.2 pr w
  exact ⟨(x,y),⟨BracketedReal.add_nonneg a.lo pr,(join le_rfl w).trans b.hi,g,l⟩,⟨j,v⟩,⟨k,u⟩⟩

include em in
theorem mesh (div : Both d A B) (pd : 0<δ) (f : C → X × X → C) (K : C)
    (localStep : ∀ s h P U, 0<h → h≤ofBase δ → Node d A B s P → Node d A B (s+h) U →
      Link d A B h P U → f (s+h) U-f s P≤h*K)
    (ph : 0≤h) (a : Node d A B s P) (b : Node d A B (s+h) U)
    (e : Link d A B h P U) : f (s+h) U-f s P≤h*K := by
  obtain ⟨m,g⟩ := steps h pd
  induction m generalizing s h P U with
  | zero =>
    rw [zero_smul] at g
    have z := BracketedReal.le_antisymm g ph
    have q : P=U := Prod.ext ((d.eq_zero_iff _ _).mp (e.1.trans (by rw [z,zero_mul])))
      ((d.eq_zero_iff _ _).mp (e.2.trans (by rw [z,zero_mul])))
    rw [q,z,_root_.add_zero,sub_self,zero_mul]
  | succ m ih =>
    rw [succ_nsmul] at g
    rcases em (h=0) with z|z
    · exact ih ph a b e (by rw [z];exact nsmul_nonneg (ofBase_le_iff.mpr pd.le) _)
    rcases cut_le_total_of_em em h (ofBase δ) with j|j
    · exact localStep _ _ _ _ (lt_of_le_of_ne ph (Ne.symm z)) j a b e
    have v := positive_gap pd
    obtain ⟨x,k,p,q⟩ := split_node div a b e v.le j
    have eq : s+ofBase δ+(h-ofBase δ)=s+h := by ring
    have step := localStep _ _ _ _ v le_rfl a k p
    have tail := ih (sub_nonneg.mpr j) k (show Node d A B (s+ofBase δ+(h-ofBase δ)) U by rwa [eq])
      q (sub_le_iff_le_add.mpr g)
    rw [eq] at tail
    exact calc_le (join step tail) (by ring)

end
section

variable {F : Tangent n → X} {g : X → Tangent n}
variable {G : Tangent n → Tangent n → Tangent n → C} {δ ε H ρ : C}

include em in
theorem paired (T : Tensor G R V) (ap : Approx d F G R V ε δ)
    {x y v w c m : E} {l j : C}
    (nx : norm x≤R) (ny : norm y≤R) (nv : norm v≤V) (nw : norm w≤V)
    (nc : norm c≤R) (nm : norm m≤V) (p : 0<h) (u : h≤δ)
    (e : d.dist (F x) (F (x+h • v))=h*l) (r : d.dist (F y) (F (y+h • w))=h*j)
    (a : normSq (dev x y)≤H) (b : normSq c≤H) (k : E) :
    let X₀ := mean x y
    let X₁ := mean (x+h • v) (y+h • w)
    let r₁ := d.dist (F (X₀+c)) (F (X₁+(c+h • m)))
    let r₂ := d.dist (F (X₀-c)) (F (X₁-(c+h • m)))
    100*(l*r₁+j*r₂)+180*dot (dev (x+h • v) (y+h • w)-dev x y) k ≤
      h*(100*(l*l+j*j)+(110*normSq m+2*H+90*normSq k)+200*ε) := by
  have o : 0≤R := (norm_nonnegative _).trans nx
  have z : 0≤V := (norm_nonnegative _).trans nv
  have X₀ := norm_mean nx ny
  have U := norm_mean nv nw
  have g₁ := (ap x v (nx.trans (le_add_of_nonneg_right o))
    (nv.trans (le_add_of_nonneg_right z)) h p u).2
  have g₂ := (ap y w (ny.trans (le_add_of_nonneg_right o))
    (nw.trans (le_add_of_nonneg_right z)) h p u).2
  rw [e] at g₁
  rw [r] at g₂
  have c₁ := (ap (mean x y+c) (mean v w+m) ((norm_add_le _ _).trans (join X₀ nc))
    ((norm_add_le _ _).trans (join U nm)) h p u).1
  have c₂ := (ap (mean x y-c) (mean v w-m) ((subnorm _ _).trans (join X₀ nc))
    ((subnorm _ _).trans (join U nm)) h p u).1
  have test := compare em T X₀ (norm_dev nx ny) nc U a b (dev v w) k m
  unfold pair at test
  rw [restore,restore,restore',restore'] at test
  have result := chord em p g₁ g₂ c₁ c₂ test
  rw [addstep,substep] at result
  dsimp only
  rw [move_mean,move_dev,add_sub_cancel_left,dot_smul]
  exact result

end
section

variable {A B P U W : X × X} {δ : Q} {ρ H ε : C}

variable {F : Tangent n → X} {g : X → Tangent n}
variable {G : Tangent n → Tangent n → Tangent n → C} {η : C}

def sep (g : X → E) (P : X × X) := dev (g P.1) (g P.2)
def mid (g : X → E) (P : X × X) := mean (g P.1) (g P.2)

structure Short (d : DistanceData C X) (p : X) (A B : X × X) (L ρ V : C) : Prop where
  first : d.dist p A.1 + d.dist A.1 B.1 ≤ ρ
  second : d.dist p A.2 + d.dist A.2 B.2 ≤ ρ
  slow : L*d.dist A.1 B.1≤V
  slow' : L*d.dist A.2 B.2≤V

theorem sit_le (a : Sits d x y z s) (h : s≤1) : d.dist x y≤d.dist x z :=
  a.1.trans_le ((mul_le_mul_of_nonneg_right h (d.nonnegative _ _)).trans_eq (one_mul _))

theorem Short.inside (c : Short d p A B L ρ V) (a : Node d A B t P) :
    d.dist p P.1≤ρ ∧ d.dist p P.2≤ρ :=
  ⟨(d.triangle _ A.1 _).trans ((join le_rfl (sit_le a.left a.hi)).trans c.first),
   (d.triangle _ A.2 _).trans ((join le_rfl (sit_le a.right a.hi)).trans c.second)⟩

theorem sep_bound (ch : Chart d p F g G R V L ρ) (c : Short d p A B L ρ V)
    (a : Node d A B t P) : norm (sep g P)≤R :=
  norm_dev (ch.small _ (c.inside a).1) (ch.small _ (c.inside a).2)

theorem change_bound (ch : Chart d p F g G R V L ρ) (c : Short d p A B L ρ V) :
    norm (sep g B-sep g A)≤V := by
  have x := c.inside (begin_node d A B)
  have y := c.inside (end_node d A B)
  have e : sep g B-sep g A=dev (g B.1-g A.1) (g B.2-g A.2) := by
    unfold sep dev
    rw [←smul_sub]
    congr 1
    abel
  rw [e]
  apply norm_dev
  · rw [dsym];exact (ch.lower _ _ x.1 y.1).trans c.slow
  rw [dsym];exact (ch.lower _ _ x.2 y.2).trans c.slow'

def tight (d : DistanceData C X) (g : X → E) (A B : X × X) (H : C) :=
  ∀ t P, Node d A B t P → normSq (sep g P)≤H

include em in
theorem largest (ch : Chart d p F g G R V L ρ) (c : Short d p A B L ρ V) :
    ∃ H, tight d g A B H ∧ ∀ u, tight d g A B u → H≤u := by
  let S (w : C) := ∃ t P, Node d A B t P ∧ normSq (sep g P)=w
  have full : ∃ y, S y := ⟨_,_,_,begin_node d A B,rfl⟩
  have bd : ∃ v, ∀ z, S z → z≤v := by
    refine ⟨R^2,?_⟩
    rintro _ ⟨t,P,e,rfl⟩
    exact norm_sq_le (sep_bound ch c e)
  have q := cutSupOfBoundedEM_spec em S full bd
  refine ⟨_,fun t P e => q.1 _ ⟨t,P,e,rfl⟩,fun u k => q.2 _ ?_⟩
  rintro _ ⟨t,P,e,rfl⟩
  exact k t P e

include em in
theorem step_coordinates (ch : Chart d p F g G R V L ρ)
    (b : d.dist p x≤ρ) (e : d.dist p y≤ρ) (ph : 0<h)
    (small : L*s≤V) (link : d.dist x y=h*s) :
    ∃ v, norm v≤V ∧ g y=g x+h • v ∧ d.dist (F (g x)) (F (g x+h • v))=h*s := by
  have l : norm (g y-g x)≤h*V := by
    rw [dsym]
    apply (ch.lower x y b e).trans
    rw [link,←_root_.mul_assoc,_root_.mul_comm L h,_root_.mul_assoc]
    exact mul_le_mul_of_nonneg_left small ph.le
  obtain ⟨v,a,k⟩ := step_vector em ph l
  exact ⟨v,a,k,by rw [←k,ch.inverse _ b,ch.inverse _ e,link]⟩

end
section

variable {A B P U W : X × X} {δ : Q} {ρ H ε : C}

variable {F : Tangent n → X} {g : X → Tangent n}
variable {G : Tangent n → Tangent n → Tangent n → C} {η : C}

def rival (F : E → X) (g : X → E) (A B : X × X) (t : C) (P : X × X) :=
  let z := mid g P
  let c := blend (sep g A) (sep g B) t
  (F (z+c), F (z-c))

def cost (d : DistanceData C X) (A B Y : X × X) :=
  100*(d.dist A.1 B.1*d.dist A.1 Y.1+d.dist A.2 B.2*d.dist A.2 Y.2)
def amount (d : DistanceData C X) (g : X → E) (A B : X × X) (H ε : C) :=
  cost d A B B+(110*normSq (sep g B-sep g A)+2*H)+200*ε

def value (d : DistanceData C X) (F : E → X) (g : X → E)
    (A B : X × X) (k : E) (t : C) (P : X × X) :=
  cost d A B (rival F g A B t P)+180*dot (sep g P) k

theorem rival_left (ch : Chart d p F g G R V L ρ) (c : Short d p A B L ρ V) :
    rival F g A B 0 A=A := by
  have a := c.inside (begin_node d A B)
  unfold rival mid sep
  dsimp only
  rw [blend0,restore,restore',ch.inverse _ a.1,ch.inverse _ a.2]

theorem rival_right (ch : Chart d p F g G R V L ρ) (c : Short d p A B L ρ V) :
    rival F g A B 1 B=B := by
  have a := c.inside (end_node d A B)
  unfold rival mid sep
  dsimp only
  rw [blend1,restore,restore',ch.inverse _ a.1,ch.inverse _ a.2]

theorem cost_at (d : DistanceData C X) (A B : X × X) : cost d A B A=0 := by
  unfold cost
  rw [(d.eq_zero_iff A.1 _).mpr rfl,(d.eq_zero_iff A.2 _).mpr rfl]
  ring

theorem expense (d : DistanceData C X) (A B x y : X × X) :
    cost d A B y-cost d A B x ≤
      100*(d.dist A.1 B.1 * d.dist x.1 y.1+d.dist A.2 B.2 * d.dist x.2 y.2) := by
  unfold cost
  exact calc_le (scale 100 (join (mul_le_mul_of_nonneg_left (d.triangle A.1 x.1 y.1) (d.nonnegative A.1 B.1))
    (mul_le_mul_of_nonneg_left (d.triangle A.2 x.2 y.2) (d.nonnegative A.2 B.2)))) (by ring)

include em in
theorem local_step (ch : Chart d p F g G R V L ρ) (c : Short d p A B L ρ V)
    (bound : tight d g A B H) (ap : Approx d F G R V ε η) (k : E)
    (ph : 0<h) (lh : h≤η) (a : Node d A B s P) (b : Node d A B (s+h) U)
    (j : Link d A B h P U) :
    value d F g A B k (s+h) U - value d F g A B k s P ≤
      h*(amount d g A B H ε+90*normSq k) := by
  have pa := (c.inside a).1
  have qa := (c.inside a).2
  obtain ⟨v,mv,hv,xv⟩ := step_coordinates em ch pa (c.inside b).1 ph c.slow j.1
  obtain ⟨w,mw,hw,xw⟩ := step_coordinates em ch qa (c.inside b).2 ph c.slow' j.2
  have na := begin_node d A B
  have nb := end_node d A B
  have g₁ := norm_blend (sep_bound ch c na) (sep_bound ch c nb) a.lo a.hi
  have g₂ := sq_blend (bound _ _ na) (bound _ _ nb) a.lo a.hi
  have test := paired em ch.tensor ap (ch.small _ pa) (ch.small _ qa) mv mw g₁ (change_bound ch c)
    ph lh xv xw (bound _ _ a) g₂ k
  dsimp only at test
  rw [←advance,←hv,←hw,dot_sub] at test
  have e := expense d A B (rival F g A B s P) (rival F g A B (s+h) U)
  unfold value amount
  change cost d A B (rival F g A B (s+h) U) + 180*dot (sep g U) k -
    (cost d A B (rival F g A B s P)+180*dot (sep g P) k) ≤ _
  apply calc_le (join e test)
  unfold rival mid sep cost
  dsimp only
  ring


open PHI1Paper.FiniteCoordinateCompactness

include em in
theorem chart_cuts (length : Intrinsic d) (ch : Chart d p F g G R V L ρ)
    (e : d.dist p a + d.dist a b≤ρ) : Cuts d a b := by
  let K := {v : E | (euclid n).dist 0 v≤R}
  have eq (v : E) : v∈K ↔ norm v≤R := by
    change (euclid n).dist 0 v≤R ↔ norm v≤R
    rw [(euclid n).symmetric,rad_eq]
  have comp : HasFiniteCutOpenSubcovers.{0,0} d (F '' K) := by
    apply PHI1Paper.FiniteCoordinateCompactness.HasFiniteCutOpenSubcovers.image
      (tangent_compact em n 0 R ch.size.le)
    intro ε pe
    obtain ⟨t,h,j⟩ := divide_pos em ch.scale (positive_gap pe)
    obtain ⟨s,ps,k⟩ := CutScalars.positive_lower_of_pos em h
    refine ⟨s,ps,?_⟩
    intro x hx y hy m
    exact ((ch.upper x ((eq _).mp hx) y ((eq _).mp hy)).trans
      (mul_le_mul_of_nonneg_left (m.trans (ofBase_le_of_lower k)) ch.scale.le)).trans_eq j
  intro x y l m r pr u
  have k : HasFiniteCutOpenSubcovers.{0,0} d {z | d.dist x z≤d.dist x y} := by
    apply compact_ball_subset em comp
    intro z h
    have w : d.dist p z ≤ ρ := by
      apply (d.triangle _ a _).trans
      apply (join le_rfl ((d.triangle a x z).trans (join le_rfl h))).trans
      rw [←show d.dist a y=_ from l]
      exact (join le_rfl ((le_add_of_nonneg_right (d.nonnegative y b)).trans_eq
        (show d.dist a b=_ from m).symm)).trans e
    exact ⟨g z,(eq _).mpr (ch.small _ w),ch.inverse _ w⟩
  exact short_split em length k y r pr u u

include em in
theorem along (length : Intrinsic d) (ch : Chart d p F g G R V L ρ)
    (c : Short d p A B L ρ V) (bound : tight d g A B H)
    (ap : Approx d F G R V ε (ofBase δ)) (pd : 0<δ)
    (k : E) (ph : 0≤h) (a : Node d A B s P) (b : Node d A B (s+h) U)
    (j : Link d A B h P U) :
    value d F g A B k (s+h) U - value d F g A B k s P ≤
      h*(amount d g A B H ε+90*normSq k) :=
  mesh em ⟨chart_cuts em length ch c.first,chart_cuts em length ch c.second⟩ pd _ _ (fun _ _ _ _ => local_step em ch c bound ap k) ph a b j

end

section

section

variable {A B P U W : X × X} {δ : Q} {ρ H ε : C}

variable {F : Tangent n → X} {g : X → Tangent n}
variable {G : Tangent n → Tangent n → Tangent n → C} {η : C}

def penalty (g : X → E) (A B : X × X) (H : C) :=
  110*normSq (sep g B-sep g A)+2*H

include em in
theorem dual (length : Intrinsic d) (ch : Chart d p F g G R V L ρ)
    (c : Short d p A B L ρ V) (bound : tight d g A B H) (m : Node d A B t P)
    (k l : E) :
    180*dot (sep g P-sep g A) k + 180*dot (sep g B-sep g P) l ≤
    penalty g A B H + 90*(t*normSq k+(1-t)*normSq l) := by
  apply close_le em (pos (by decide : 0<200))
  intro ε pe
  obtain ⟨δ,pd,ap⟩ := ch.expansion (ofBase ε) (positive_gap pe)
  have a := begin_node d A B
  have b := end_node d A B
  have i := along em length ch c bound ap pd k m.lo a
    (show Node d A B (0+t) P by rwa [_root_.zero_add]) (left_link m)
  have j := along em length ch c bound ap pd l (sub_nonneg.mpr m.hi) m
    (show Node d A B (t+(1-t)) B by rw [show t+(1-t)=1 by ring];exact b) (right_link m)
  rw [_root_.zero_add] at i
  rw [show t+(1-t)=1 by ring] at j
  unfold value amount at i j
  rw [rival_left ch c,cost_at] at i
  rw [rival_right ch c] at j
  rw [dot_sub,dot_sub]
  unfold penalty
  exact calc_le (join i j) (by ring)

theorem zero_right (x : E) : dot x 0=0 := by
  have e := dot_sub x x x
  rw [sub_self,sub_self,dot_comm] at e
  exact e

theorem nzero : normSq (0:E)=0 := zero_right _

include em in
theorem deviation (length : Intrinsic d) (ch : Chart d p F g G R V L ρ)
    (c : Short d p A B L ρ V) (bound : tight d g A B H) (m : Node d A B t P) :
    90*normSq (sep g P-sep g A)≤penalty g A B H := by
  have b := dual em length ch c bound m (sep g P-sep g A) 0
  rw [zero_right,nzero] at b
  exact calc_le (join b (scale 90 (mul_le_mul_of_nonneg_right m.hi
    (normSq_nonnegative (sep g P-sep g A))))) (by unfold normSq;ring)

include em in
theorem uniform_bound (length : Intrinsic d) (ch : Chart d p F g G R V L ρ)
    (c : Short d p A B L ρ V) (bound : tight d g A B H)
    (least : ∀ u, tight d g A B u → H≤u) :
    2*H≤6*normSq (sep g A)+6*normSq (sep g B-sep g A) := by
  let a := normSq (sep g A)
  let b := normSq (sep g B-sep g A)
  obtain ⟨w,pw,e⟩ := divide_pos em (pos (by decide : 0<90)) CutAtomCompletion.one_positive
  have le : H≤w*(180*a+220*b+4*H) := by
    apply least
    intro t P m
    have v := deviation em length ch c bound m
    unfold penalty at v
    have h := sum_bd (sep g P-sep g A) (sep g A)
    rw [sub_add_cancel] at h
    apply le_of_cut_mul_le_mul_right (CutScalars.positive_lower_of_pos em
      (pos (by decide : 0<90)))
    change (normSq (sep g P) * 90)≤w*(180*a+220*b+4*H)*90
    rw [show w*(180*a+220*b+4*H)*90=(90*w)*(180*a+220*b+4*H) by ring]
    rw [show (90:C)*w=1 from e,one_mul]
    unfold a b
    exact calc_le (join (scale 2 v) (scale 90 h)) (by ring)
  have l := scale 90 le
  rw [Nat.cast_ofNat,←_root_.mul_assoc,show (90:C)*w=1 from e,one_mul] at l
  unfold a b at l
  exact divide_le em (by decide : 0<43) (join l (join (scale 78 (normSq_nonnegative (sep g A)))
     (scale 38 (normSq_nonnegative (sep g B-sep g A))))) (by ring)

include em in
theorem mid_control (length : Intrinsic d) (ch : Chart d p F g G R V L ρ)
    (c : Short d p A B L ρ V) (m : Node d A B t P) :
    normSq (sep g P)≤3*normSq (sep g A)+3*normSq (sep g B-sep g A) := by
  obtain ⟨H,b,l⟩ := largest em ch c
  exact divide_le em (by decide : 0<2) (join (scale 2 (b t P m))
    (uniform_bound em length ch c b l)) (by ring)

end
section

variable {A B P U W : X × X} {δ : Q} {ρ H ε : C}

variable {F : Tangent n → X} {g : X → Tangent n}
variable {G : Tangent n → Tangent n → Tangent n → C} {η : C}

theorem four_times (v : E) : normSq ((2:C) • v)=4*normSq v := by
  rw [qscale];ring

theorem diff_control (x y : E) : 4*normSq (x-y)≤5*normSq x+20*normSq y := by
  have p := normSq_nonnegative (x+(4:C) • y)
  rw [sqsum,qscale,dot_comm x,dot_smul,dot_comm y] at p
  rw [sqdiff]
  exact calc_le p (by ring)

theorem cross_control (x y : E) : 360*dot x y≤20*normSq y+1620*normSq x := by
  have p := normSq_nonnegative (y-(9:C) • x)
  rw [sqdiff,qscale,dot_comm y,dot_smul] at p
  exact calc_le (scale 20 p) (by ring)

include em in
theorem end_control (length : Intrinsic d) (ch : Chart d p F g G R V L ρ)
    (c : Short d p A B L ρ V) (m : Node d A B t P) (time : 1≤t+t) :
    normSq (sep g B)≤50*normSq (sep g A)+120*normSq (sep g P) := by
  obtain ⟨H,b,l⟩ := largest em ch c
  have i := dual em length ch c b m 0 ((2:C) • sep g B)
  rw [zero_right,nzero,four_times,dot_comm _ ((2:C) • sep g B),dot_smul,
    dot_comm (sep g B),dot_sub] at i
  have q := uniform_bound em length ch c b l
  have j := mul_le_mul_of_nonneg_right time (normSq_nonnegative (sep g B))
  have u := diff_control (sep g B) (sep g A)
  have v := cross_control (sep g P) (sep g B)
  have h := join (scale 164 (normSq_nonnegative (sep g A))) (scale 180 (normSq_nonnegative (sep g P)))
  unfold penalty at i
  exact divide_le em (by decide : 0<15) (join (join i q) (join (join (scale 180 j) (scale 29 u))
    (join v h))) (by unfold normSq;ring)

theorem sqrt_bound {x y z : E} (u : normSq z≤50*normSq x+120*normSq y) :
    norm z≤16*(norm x+norm y) := by
  have px := norm_nonnegative x
  have py := norm_nonnegative y
  apply le_of_cutMul_self_le_cutMul_self (mul_nonneg (show (0:C)≤16 from natural 16)
    (BracketedReal.add_nonneg px py))
  rw [norm_mul_self]
  apply u.trans
  rw [←ns,←ns]
  exact calc_le (join (join (scale 206 (cutMul_self_nonneg (norm x)))
    (scale 136 (cutMul_self_nonneg (norm y)))) (scale 512 (mul_nonneg px py))) (by ring)

theorem link_bound (ch : Chart d p F g G R V L ρ) (a : d.dist p P.1≤ρ)
    (b : d.dist p P.2≤ρ) : norm (sep g P) ≤ L*d.dist P.1 P.2 :=
  (le_add_of_nonneg_right (norm_nonnegative (sep g P))).trans
    ((norm_dev_dist _ _).trans_le (ch.lower _ _ a b))

theorem linked (ch : Chart d p F g G R V L ρ) (a : d.dist p P.1≤ρ)
    (b : d.dist p P.2≤ρ) : d.dist P.1 P.2≤L*(norm (sep g P)+norm (sep g P)) := by
  have l := ch.upper (g P.1) (ch.small _ a) (g P.2) (ch.small _ b)
  rw [ch.inverse _ a,ch.inverse _ b] at l
  rw [sep,norm_dev_dist]
  exact l

include em in
theorem extension (length : Intrinsic d) (ch : Chart d p F g G R V L ρ)
    (c : Short d p A B L ρ V) (m : Node d A B t P) (time : 1≤t+t) :
    d.dist B.1 B.2 ≤ 32*L*L*(d.dist A.1 A.2+d.dist P.1 P.2) := by
  have a := c.inside (begin_node d A B)
  have b := c.inside (end_node d A B)
  have u := c.inside m
  have w := sqrt_bound (end_control em length ch c m time)
  have r := join (link_bound ch (P:=A) a.1 a.2) (link_bound ch (P:=P) u.1 u.2)
  have e := w.trans (mul_le_mul_of_nonneg_left r (show (0:C)≤16 from natural 16))
  exact (linked ch (P:=B) b.1 b.2).trans ((mul_le_mul_of_nonneg_left (join e e) ch.scale.le).trans_eq (by ring))

end
section

variable {A B P U W : X × X} {δ : Q} {ρ H ε : C}

variable {F : Tangent n → X} {g : X → Tangent n}
variable {G : Tangent n → Tangent n → Tangent n → C} {η : C}

include em in
theorem sizes (ch : Chart d p F g G R V L ρ) :
    ∃ r : Q, 0<r ∧ ofBase r+(ofBase r+ofBase r)≤ρ ∧
      L*(ofBase r+ofBase r)≤V := by
  obtain ⟨t,pt,k⟩ := divide_pos em ch.scale ch.speed
  obtain ⟨u,pu,us,ut,_⟩ := smaller em ch.reach pt pt
  obtain ⟨j,pj,l⟩ := CutScalars.positive_lower_of_pos em pu
  obtain ⟨s,ps,eq⟩ := UniformSimpleApproximation.exists_rational_half pj
  obtain ⟨r,pr,es⟩ := UniformSimpleApproximation.exists_rational_half ps
  have a : (ofBase r:C)≤ofBase s := ofBase_le_iff.mpr
    ((le_add_of_nonneg_right pr.le).trans_eq es)
  have b : (ofBase s:C)≤ofBase j := ofBase_le_iff.mpr
    ((le_add_of_nonneg_right ps.le).trans_eq eq)
  refine ⟨r,pr,?_,?_⟩
  · rw [←ofBase_add,es]
    exact ((join a le_rfl).trans_eq (by rw [←ofBase_add,eq] : ofBase s+ofBase s=(ofBase j:C))).trans
      ((ofBase_le_of_lower l).trans us)
  rw [←ofBase_add,es]
  exact (mul_le_mul_of_nonneg_left ((b.trans (ofBase_le_of_lower l)).trans ut) ch.scale.le).trans_eq k

theorem one_leg {a b y : X} (near : d.dist p b≤r)
    (small : d.dist a b≤r) (u : t≤1) (e : Extends d a b y t) :
    d.dist p a+d.dist a y≤r+(r+(r+r)) ∧ d.dist a y≤r+r := by
  have i := e.2.trans_le ((mul_le_mul_of_nonneg_right u (d.nonnegative a b)).trans_eq (one_mul _))
  have j := (show d.dist a y=_ from e.1).trans_le (join small (i.trans small))
  have b' := (d.triangle p b a).trans (join near ((d.symmetric _ _).trans_le small))
  exact ⟨(join b' j).trans_eq (by ring),j⟩

theorem location {a b y : X} (e : Extends d a b y t) (q : s*(1+t)=1) :
    Sits d a b y s := by
  have r := e.1
  unfold Between at r
  rw [e.2] at r
  have f : s*d.dist a y=d.dist a b := by
    rw [r,show d.dist a b + t*d.dist a b = (1+t)*d.dist a b by ring,
      ←_root_.mul_assoc,q,one_mul]
  exact ⟨f.symm,by rw [sub_mul,f,one_mul,r,add_sub_cancel_left,e.2]⟩

include em in
theorem local_estimate (length : Intrinsic d) (a : Atlas d n) : LocalEstimate d := by
  intro p
  obtain ⟨F,g,G,R,V,L,ρ,ch⟩ := a p
  obtain ⟨r,pr,i,j⟩ := sizes em ch
  obtain ⟨s,ps,m⟩ := UniformSimpleApproximation.exists_rational_half pr
  have v := positive_gap ps
  have u : (ofBase s:C)≤ofBase r := ofBase_le_iff.mpr ((le_add_of_nonneg_right ps.le).trans_eq m)
  have h : 0<32*L*L := CutScalars.product_positive em _ _
    (CutScalars.product_positive em _ _ (pos (by decide : 0<32)) ch.scale) ch.scale
  refine ⟨s,ofBase s,32*L*L,ps,v,h,?_⟩
  intro b y b₀ y₀ x w z k t pt t1 sx sw ex ew
  obtain ⟨a₁,a₂⟩ := one_leg b₀ sx t1 ex
  obtain ⟨b₁,b₂⟩ := one_leg y₀ sw t1 ew
  have lo : ofBase s+(ofBase s+(ofBase s+ofBase s))≤ρ := by
    rw [←ofBase_add,m]
    exact (join u (join u le_rfl)).trans i
  have slow : L*(ofBase s+ofBase s)≤V := (mul_le_mul_of_nonneg_left
    (join u u) ch.scale.le).trans j
  have C₀ : Short d p (x,w) (z,k) L ρ V :=
    ⟨a₁.trans lo,b₁.trans lo,(mul_le_mul_of_nonneg_left a₂ ch.scale.le).trans slow,
      (mul_le_mul_of_nonneg_left b₂ ch.scale.le).trans slow⟩
  obtain ⟨tau,l,e⟩ := divide_pos em (add_pos_of_pos_of_nonneg CutAtomCompletion.one_positive pt)
    CutAtomCompletion.one_positive
  have l1 : tau≤1 := by
    rw [←e,add_mul,one_mul]
    exact le_add_of_nonneg_right (mul_nonneg pt l.le)
  have l2 : 1≤tau+tau := by
    rw [←e,add_mul,one_mul]
    exact join le_rfl ((mul_le_mul_of_nonneg_right t1 l.le).trans_eq (one_mul _))
  have e' : tau*(1+t)=1 := (_root_.mul_comm _ _).trans e
  exact extension em length ch C₀ (P:=(b,y)) ⟨l.le,l1,location ex e',location ew e'⟩ l2

theorem mid_sits (m : Between d x a y) (l : d.dist a x=d.dist a y) :
    Sits d x a y cutHalf := by
  have i := mid_distance m l
  have e := (d.symmetric a y).trans i
  have z : 1-cutHalf=cutHalf := sub_eq_iff_eq_add.mpr cutHalf_add_self.symm
  exact ⟨(d.symmetric _ _).trans (l.trans e),by rw [z];exact e⟩

include em in
theorem midpoints (length : Intrinsic d) (a : Atlas d n) : LocalMidpoints d := by
  intro p
  obtain ⟨F,g,G,R,V,L,ρ,ch⟩ := a p
  obtain ⟨r,pr,i,j⟩ := sizes em ch
  refine ⟨ofBase r,positive_gap pr,?_⟩
  intro x y hx hy u v a b s t
  have e := (d.triangle x p y).trans (join ((d.symmetric _ _).trans_le hx) hy)
  have f := (join hx e).trans i
  have l := (mul_le_mul_of_nonneg_left e ch.scale.le).trans j
  have c : Short d p (x,x) (y,y) L ρ V := ⟨f,f,l,l⟩
  have m : Node d (x,x) (y,y) cutHalf (u,v) :=
    ⟨cutHalf_nonnegative,hs,mid_sits a b,mid_sits s t⟩
  have h := mid_control em length ch c m
  have z (x : X) : sep g (x,x)=0 := by
    change cutHalf • (g x-g x)=0
    rw [sub_self,smul_zero]
  rw [z,z,sub_self,nzero,mul_zero,_root_.add_zero] at h
  have k := (normSq_eq_zero_iff _).mp (BracketedReal.le_antisymm h (normSq_nonnegative _))
  have q := linked ch (P:=(u,v)) (c.inside m).1 (c.inside m).2
  rw [k,(norm_eq_zero_iff _).mpr rfl,_root_.add_zero,mul_zero] at q
  exact (d.eq_zero_iff u v).mp (BracketedReal.le_antisymm q (d.nonnegative u v))

end
section

open Rinow CountableCharts
variable {U : ℕ → Set X} {c : C}

include em in
theorem local_compact (a : Atlas d n) (x : X) : CompactAt d x :=
  (patch em a x).compact_at em

include em in
theorem complete_proper (l : Intrinsic d) (a : Atlas d n)
    (basis : Basis d U) (comp : CompleteGraphs d) : BallCompact d :=
  proper_graphs em l basis (local_compact em a) comp

include em in
theorem bisector_null (l : Intrinsic d) (a : Atlas d n) (basis : Basis d U)
    (comp : CompleteGraphs d) (ne : p≠q) (hc : 0≤c) :
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ H : Supplied d n c,
      MeasurableSet (bisector d p q) ∧ H.mass (bisector d p q)=some 0 := by
  letI : MeasurableSpace X := cutBorelSpace d
  intro H
  have k := complete_proper em l a basis comp
  exact local_bisector em (cutBorelSpace_open_measurable d) H k l
    (local_estimate em l a) (patch em a p) ne hc

include em in
theorem bisector_covers (l : Intrinsic d) (a : Atlas d n) (basis : Basis d U)
    (comp : CompleteGraphs d) (ne : p≠q) (hc : 0≤c) (δ b : C) (pd : 0<δ) (pb : 0<b) :
    Budget d n c (bisector d p q) δ b := by
  have k := complete_proper em l a basis comp
  exact LocalFlow.bisector_covers em k l (local_estimate em l a)
    (patch em a p) ne hc δ b pd pb

include em in
theorem proper_of_symmetry (l : Intrinsic d) (a : Atlas d n) (s : IsolatedSymmetries d) :
    BallCompact d :=
  reflections_proper em (local_compact em a) l (opposites (local_estimate em l a))
    (local_reflections_of_isolated em l (local_compact em a) (midpoints em l a) s)

include em in
theorem exchange (l : Intrinsic d) (a : Atlas d n) (k : BallCompact d)
    (sy : IsolatedSymmetries d) (p y : X) (ne : y≠p) : Nonempty (CutMetricSwap d p y) := by
  have r := local_reflections_of_isolated em l (local_compact em a) (midpoints em l a) sy
  exact swap_of_local em k l (opposites (local_estimate em l a)) r p y ne

include em in
theorem symmetric_mean (l : Intrinsic d) (a : Atlas d n) (basis : Basis d U)
    (comp : CompleteGraphs d) (sy : IsolatedSymmetries d) (p : X) (c : C) :
    CenterConclusion d p n c :=
  Mass.center em p (exchange em l a (complete_proper em l a basis comp) sy p) n c

include em in
theorem symmetric_space (l : Intrinsic d) (a : Atlas d n) (basis : Basis d U)
    (comp : CompleteGraphs d) (sy : IsolatedSymmetries d) (p : X) (c : C) :
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ (H : Supplied d n c) (μ : CutMeasure X) (ρ φ : C → C),
    HasPositiveLowerBound μ.total →
    (∀ t, 0≤t → 0≤ρ t) → (∀ t, 0≤t → 0≤φ t) →
    StrictAntiOn ρ (range (d.dist p)) → StrictMonoOn φ (Ici 0) →
    ExtendedDensity μ (fun S => below (H.mass S)) (fun x => ρ (d.dist p x)) →
    (∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) →
    radialMinimizers μ d φ = {p} :=
  (symmetric_mean em l a basis comp sy p c).supplied

variable {A : (C → X) → C → Prop}
theorem route_results (h : Routes A) (sep : SeparatedRoutes A)
    (a : Atlas (pathMetric em h sep) n) (basis : Basis (pathMetric em h sep) U)
    (comp : CompleteGraphs (pathMetric em h sep)) (c : C) (hc : 0≤c) :
    let d := pathMetric em h sep
    letI : MeasurableSpace X := cutBorelSpace d
    BallCompact d ∧
      (∀ H : Supplied d n c, ∀ p q, p≠q → H.mass (bisector d p q)=some 0) ∧
      (RouteSymmetries A → ∀ p, CenterConclusion d p n c) := by
  have l := path_intrinsic em h sep
  exact ⟨complete_proper em l a basis comp,fun H _ _ ne => (bisector_null em l a basis comp ne hc H).2,
    fun s p => symmetric_mean em l a basis comp (s.isolated em h sep) p c⟩

end

end

end Energy
end PhiMeans.ChoiceFree.PHI1.Hausdorff
