module
public import PHI1Paper.EnergyGeometry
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

variable {F : Tangent n → X} {g : X → Tangent n}
  {G : Tangent n → Tangent n → Tangent n → C}
  {N : Tangent n → Tangent n → C} {ρ δ e : C}

/-- Fibre norms of the metric tensor. Only the closed coordinate ball
of radius 12R is used. -/
structure Fibres (G : E → E → E → C) (N : E → E → C) (R : C) : Prop where
  nonneg : ∀ x v, norm x≤12*R → 0≤N x v
  lower : ∀ x v, norm x≤12*R → norm v≤2*N x v
  upper : ∀ x v, norm x≤12*R → N x v≤2*norm v
  scale : ∀ x v, norm x≤12*R → ∀ h : C, 0≤h → N x (h • v)=h*N x v
  triangle : ∀ x v w, norm x≤12*R → N x (v+w)≤N x v+N x w
  square : ∀ x v, norm x≤12*R → N x v*N x v=G x v v
  continuous : ∀ e : C, 0<e → ∃ δ : C, 0<δ ∧
    ∀ x y v, norm x≤12*R → norm y≤12*R → norm (y-x)≤δ → N y v≤N x v+e*norm v

/-- A Darboux upper cost on one straight leg. Subdivision is unrestricted. -/
def Leg (N : E → E → C) (x y : E) (b : C) :=
  ∀ t : C, 0≤t → t≤1 → N (blend x y t) (y-x)≤b

inductive Journey (N : E → E → C) (R : C) : E → E → C → Prop
  | stop (x : E) : norm x≤12*R → Journey N R x x 0
  | via {x y z : E} {b c : C} : norm x≤12*R → Leg N x y b →
      Journey N R y z c → Journey N R x z (b+c)

/-- On the inner part of the chart the actual distance is the infimum
of polygonal costs computed from the tensor. -/
def Polygonal (d : DistanceData C X) (F : E → X) (N : E → E → C) (R : C) :=
  ∀ x y : E, norm x≤R+R → norm (y-x)≤R+R →
    (∀ b, Journey N R x y b → d.dist (F x) (F y)≤b) ∧
    ∀ k, (∀ b, Journey N R x y b → k≤b) → k≤d.dist (F x) (F y)

variable {x y z : Tangent n} {b c : C}
theorem origin (l : Leg N x y b) : N x (y-x)≤b := by
  simpa only [blend0] using l 0 le_rfl one

theorem shift (x y z : E) : norm (z-x)≤norm (z-y)+norm (y-x) :=
  (congrArg norm (show z-x=z-y+(y-x) by abel)).trans_le (norm_add_le _ _)

theorem budget_leg (f : Fibres G N R) (i : norm x≤12*R) (l : Leg N x y b) :
    0≤b ∧ norm (y-x)≤2*b :=
  ⟨(f.nonneg x _ i).trans (origin l),(f.lower x _ i).trans (scale 2 (origin l))⟩

theorem budget_path (f : Fibres G N R) (j : Journey N R x y b) :
    0≤b ∧ norm (y-x)≤2*b := by
  induction j with
  | stop x _ => rw [sub_self,(norm_eq_zero_iff _).mpr rfl,mul_zero];exact ⟨le_rfl,le_rfl⟩
  | @via x y z b c i l _ ih =>
    have k := budget_leg f i l
    exact ⟨BracketedReal.add_nonneg k.1 ih.1,(shift x y z).trans
      ((join ih.2 k.2).trans_eq (by ring))⟩

theorem outer (i : norm x≤R+R) (k : norm (y-x)≤R+R) :
    norm x≤12*R ∧ norm y≤12*R := by
  have a : norm y ≤ norm (y-x)+norm x :=
    (congrArg norm (show y=y-x+x by abel)).trans_le (norm_add_le _ _)
  exact ⟨calc_le (join i (scale 5 ((norm_nonnegative _).trans i))) (by ring),
    a.trans (calc_le (join (join k i) (scale 4 ((norm_nonnegative _).trans i))) (by ring))⟩

theorem bilateral (f : Fibres G N R) (m : Polygonal d F N R)
    (i : norm x≤R+R) (k : norm (y-x)≤R+R) :
    d.dist (F x) (F y)≤2*norm (y-x) ∧ norm (y-x)≤2*d.dist (F x) (F y) := by
  obtain ⟨a,b⟩ := outer i k
  obtain ⟨u,l⟩ := m x y i k
  constructor
  · exact u _ (Journey.via a (fun _ s t => f.upper _ _ (norm_blend a b s t)) (.stop y b))
      |>.trans_eq (_root_.add_zero _)
  have v := l (cutHalf*norm (y-x)) (fun c j =>
    (mul_le_mul_of_nonneg_left (budget_path f j).2 cutHalf_nonnegative).trans_eq
      (by rw [two_mul,mul_add,cutHalf_mul_add_self]))
  have w := join v v
  rw [cutHalf_mul_add_self] at w
  exact w.trans_eq (two_mul _).symm

def Varies (N : E → E → C) (R δ e : C) :=
  ∀ x y v, norm x≤12*R → norm y≤12*R → norm (y-x)≤δ → N y v≤N x v+e*norm v

theorem freeze_cost (f : Fibres G N R) (v : Varies N R δ e) (pe : 0≤e)
    (i : norm x≤12*R) (j : Journey N R y z b)
    (k : norm (y-x)+2*b≤δ) : N x (z-y)≤b+2*e*b := by
  induction j with
  | stop w _ =>
    apply (f.upper _ _ i).trans
    rw [sub_self,(norm_eq_zero_iff _).mpr rfl,mul_zero,mul_zero,_root_.add_zero]
  | @via y u z b c h l j ih =>
    obtain ⟨pb,s⟩ := budget_leg f h l
    have pc := (budget_path f j).1
    have t : norm (x-y)≤δ := by
      rw [dsym]
      exact (le_add_of_nonneg_right (mul_nonneg (natural 2)
        (BracketedReal.add_nonneg pb pc))).trans k
    have s1 := (v y x (u-y) h i t).trans (join (origin l) (mul_le_mul_of_nonneg_left s pe))
    have s2 : norm (u-x)+2*c≤δ :=
      (join ((shift x y u).trans (join s le_rfl)) le_rfl).trans
        ((show 2*b+norm (y-x)+2*c=norm (y-x)+2*(b+c) by ring).trans_le k)
    have a := (f.triangle x (z-u) (u-y) i).trans (join (ih s2) s1)
    rw [show z-u+(u-y)=z-y by abel] at a
    exact a.trans_eq (by ring)

include em in
theorem freeze (f : Fibres G N R) (m : Polygonal d F N R) (v : Varies N R δ e)
    (pe : 0≤e) (i : norm x≤R+R) (k : norm (y-x)≤R+R) (s : 4*norm (y-x)≤δ) :
    d.dist (F x) (F y) - N x (y-x) ≤ 4*e*norm (y-x) ∧
    N x (y-x) - d.dist (F x) (F y) ≤ 4*e*norm (y-x) := by
  obtain ⟨a,b⟩ := outer i k
  obtain ⟨u,l⟩ := m x y i k
  have w := norm_nonnegative (y-x)
  have pw := mul_nonneg pe w
  constructor
  · have leg : Leg N x y (N x (y-x)+e*norm (y-x)) := by
      intro t pt t1
      apply v _ _ _ a (norm_blend a b pt t1)
      rw [show blend x y t-x=t • (y-x) by unfold blend;module,scaled_norm pt]
      exact (mul_le_mul_of_nonneg_right t1 w).trans
        ((one_mul _).trans_le ((show norm (y-x)≤4*norm (y-x) from calc_le (scale 3 w) (by ring)).trans s))
    have w1 := u _ (Journey.via a leg (.stop y b))
    exact calc_le (join w1 (scale 3 pw)) (by ring)
  suffices h : N x (y-x)-4*e*norm (y-x)≤d.dist (F x) (F y) from calc_le h (by ring)
  apply l
  intro c j
  rcases cut_le_total_of_em em c (2*norm (y-x)) with h|h
  · have z : norm (x-x)+2*c≤δ := by
      rw [sub_self,(norm_eq_zero_iff _).mpr rfl,_root_.zero_add]
      exact (scale 2 h).trans ((show 2*(2*norm (y-x))=4*norm (y-x) by ring).trans_le s)
    exact calc_le (join (freeze_cost f v pe a j z)
      (mul_le_mul_of_nonneg_left h (mul_nonneg (natural 2) pe))) (by ring)
  exact calc_le (join ((f.upper x _ a).trans h) (scale 4 pw)) (by ring)

variable {ε : C}
theorem change_square {a b z : C} (u : 0≤a) (v : 0≤b) (w : 0≤z)
    (ha : a≤2*z) (hb : b≤2*z) (pe : 0≤e) (ab : a-b≤4*e*z) :
    a*a-b*b≤16*e*z^2 := by
  have k := mul_le_mul_of_nonneg_right ab (BracketedReal.add_nonneg u v)
  have l := mul_le_mul_of_nonneg_left (join ha hb) (mul_nonneg (mul_nonneg (natural 4) pe) w)
  exact calc_le (k.trans l) (by ring)

include em in
theorem short_error (f : Fibres G N R) (m : Polygonal d F N R) (v : Varies N R δ e)
    (pe : 0≤e) {x y : E} (i : norm x≤R+R) (k : norm (y-x)≤R+R)
    (s : 4*norm (y-x)≤δ) :
    let D := d.dist (F x) (F y)
    D*D-G x (y-x) (y-x)≤16*e*norm (y-x)^2 ∧
    G x (y-x) (y-x)-D*D≤16*e*norm (y-x)^2 := by
  have a := (outer i k).1
  obtain ⟨u,l⟩ := freeze em f m v pe i k s
  have q := d.nonnegative (F x) (F y)
  have t := f.nonneg x (y-x) a
  have r := (bilateral f m i k).1
  have b := f.upper x (y-x) a
  dsimp only
  rw [← f.square x _ a]
  exact ⟨change_square q t (norm_nonnegative _) r b pe u,
    change_square t q (norm_nonnegative _) b r pe l⟩

include em in
theorem expansion (f : Fibres G N R) (m : Polygonal d F N R)
    (r : 0<R) (p : 0<V) (pe : 0<ε) : ∃ q : Q, 0<q ∧ Approx d F G R V ε (ofBase q) := by
  have pv : 0<V+V := add_pos_of_pos_of_nonneg p p.le
  have pd := CutScalars.product_positive em _ _ (pos (by decide : 0<16))
    (CutScalars.product_positive em _ _ pv pv)
  obtain ⟨e,he,ee⟩ := divide_pos em pd pe
  obtain ⟨δ,hδ,w⟩ := f.continuous e he
  obtain ⟨z,hz,zr,zd,_⟩ := smaller em r hδ r
  have pu := CutScalars.product_positive em _ _ (pos (by decide : 0<4)) pv
  obtain ⟨u,hu,eu⟩ := divide_pos em pu hz
  obtain ⟨q,hq,eq⟩ := CutScalars.positive_lower_of_pos em hu
  refine ⟨q,hq,?_⟩
  intro x v hx hv h ph hh
  let y := x+h • v
  have dif : y-x=h • v := by unfold y;abel
  have s : 4*norm (y-x)≤z := by
    rw [dif,scaled_norm ph.le,←eu]
    have l := mul_le_mul (hh.trans (ofBase_le_of_lower eq)) hv (norm_nonnegative _) hu.le
    exact (scale 4 l).trans_eq (by ring)
  have a : norm (y-x)≤R+R := by
    have k : norm (y-x)≤4*norm (y-x) := calc_le (scale 3 (norm_nonnegative (y-x))) (by ring)
    exact ((k.trans s).trans zr).trans (le_add_of_nonneg_right r.le)
  have i := (outer hx a).1
  have er := short_error em f m w he.le hx a (s.trans zd)
  have g : G x (y-x) (y-x)=h*h*G x v v := by
    rw [dif,←f.square x _ i,←f.square x v i,f.scale x v i h ph.le]
    ring
  have k : 16*e*norm (y-x)^2≤h*h*ε := by
    rw [dif,scaled_norm ph.le,←ee]
    have b := mul_le_mul_of_nonneg_left (sq_le (norm_nonnegative _) hv)
      (mul_nonneg (mul_nonneg (natural 16) he.le) (cutMul_self_nonneg h))
    exact calc_le b (by ring)
  dsimp only at er
  rw [g] at er
  exact ⟨calc_le (er.1.trans k) (by unfold y;ring),calc_le (er.2.trans k) (by unfold y;ring)⟩

include em in
/-- All metric estimates in Chart follow from local polygonal lengths. -/
theorem chart_of_lengths (f : Fibres G N R) (m : Polygonal d F N R)
    (r : 0<R) (s : 0<V) (t : 0<ρ) (a : ∀ x, d.dist p x≤ρ → norm (g x)≤R)
    (i : ∀ x, d.dist p x≤ρ → F (g x)=x) (T : Tensor G R V) :
    Chart d p F g G R V 2 ρ := by
  refine ⟨r,s,pos (by decide : 0<2),t,a,i,?_,?_,T,fun _ h => expansion em f m r s h⟩
  · intro x hx y hy
    have q := (bilateral f m (hx.trans (le_add_of_nonneg_right r.le))
      ((subnorm y x).trans (join hy hx))).1
    rw [dsym] at q
    exact q
  intro x y hx hy
  have q := (bilateral f m ((a x hx).trans (le_add_of_nonneg_right r.le))
    ((subnorm (g y) (g x)).trans (join (a y hy) (a x hx)))).2
  rw [dsym,i x hx,i y hy] at q
  exact q

section

open PHI1Paper.FiniteCoordinateCompactness
variable {F : Tangent n → X} {g : X → Tangent n}
  {G : Tangent n → Tangent n → Tangent n → C}
  {N : Tangent n → Tangent n → C} {ρ δ e ε : C}
  {A : (C → X) → C → Prop} {γ : C → X} {l : C}

theorem Journey.concat {x y z : E} (a : Journey N R x y s)
    (b : Journey N R y z t) : Journey N R x z (s+t) := by
  induction a with
  | stop => rw [_root_.zero_add];exact b
  | via h j _ ih => rw [_root_.add_assoc];exact .via h j (ih b)

/-- At a chart point, sufficiently short one-sided coordinate chords
admit first-order approximations with speed at most the route budget.
Left and right velocities may differ at a corner. -/
def Speed (F : E → X) (g : X → E) (N : E → E → C)
    (R : C) (γ : C → X) (l : C) :=
  ∀ t, 0≤t → t≤1 → ∀ w, norm w≤11*R → F w=γ t →
    ∀ a b : C, 0<a → 0<b → ∃ δ : C, 0<δ ∧
    ∀ u v, 0≤u → u≤v → v≤1 → v-u≤δ → (t=u ∨ t=v) →
      let x := g (γ u)
      let y := g (γ v)
      F x=γ u ∧ F y=γ v ∧ norm x≤12*R ∧ norm y≤12*R ∧
      norm (x-w)≤b ∧ norm (y-w)≤b ∧
      ∃ z, N w z≤l ∧ norm ((y-x)-(v-u) • z)≤(v-u)*a

structure Rules (A : (C → X) → C → Prop) (F : E → X) (g : X → E)
    (N : E → E → C) (R : C) : Prop where
  size : 0<R
  inverse : ∀ x, norm x≤12*R → g (F x)=x
  straight : ∀ x y b, norm x≤12*R → norm y≤12*R → Leg N x y b → Trip A (F x) (F y) b
  speed : ∀ γ l, A γ l → Speed F g N R γ l

theorem widen (p : 0≤R) : 11*R≤12*R := calc_le p (by ring)

theorem leg_of_speed (f : Fibres G N R) (c : Varies N R δ e)
    (pe : 0≤e) (q : (2+2*l)*e=ε) {x y z w : E}
    (a : norm x≤12*R) (b : norm y≤12*R) (i : norm w≤12*R)
    (hx : norm (x-w)≤δ) (hy : norm (y-w)≤δ)
    (p : 0≤h) (d : N w z≤l) (j : norm ((y-x)-h • z)≤h*e) :
    Leg N x y (h*(l+ε)) := by
  intro t pt t1
  have k := norm_blend a b pt t1
  have r : norm (blend x y t-w)≤δ := by
    rw [show blend x y t-w=blend (x-w) (y-w) t by unfold blend;module]
    exact norm_blend hx hy pt t1
  have u := (c _ _ z i k r).trans (join d
    (mul_le_mul_of_nonneg_left ((f.lower w _ i).trans (scale 2 d)) pe))
  have v := (f.upper (blend x y t) _ k).trans (scale 2 j)
  have m := f.triangle (blend x y t) ((y-x)-h • z) (h • z) k
  rw [sub_add_cancel,f.scale _ z k h p] at m
  exact m.trans ((join v (mul_le_mul_of_nonneg_left u p)).trans_eq (by rw [←q];ring))

include em in
theorem step_path (f : Fibres G N R) (r : Rules A F g N R) (s : A γ l) (hl : 0≤l)
    (pt : 0≤t) (t1 : t≤1) {w : E} (pw : norm w≤11*R) (wt : F w=γ t) (pe : 0<ε) :
    ∃ δ : C, 0<δ ∧ ∀ u v, 0≤u → u≤v → v≤1 → v-u≤δ → (t=u ∨ t=v) →
      F (g (γ v))=γ v ∧ Journey N R (g (γ u)) (g (γ v)) ((v-u)*(l+ε)) := by
  have k : 0<2+2*l := add_pos_of_pos_of_nonneg (pos (by decide : 0<2)) (mul_nonneg (natural 2) hl)
  obtain ⟨e,h,q⟩ := divide_pos em k pe
  obtain ⟨b,bp,c⟩ := f.continuous e h
  obtain ⟨δ,pd,m⟩ := r.speed γ l s t pt t1 w pw wt e b h bp
  refine ⟨δ,pd,?_⟩
  intro u v pu uv v1 g₀ o
  obtain ⟨_,a,i,j,k₁,k₂,z,d,g₁⟩ := m u v pu uv v1 g₀ o
  have leg := leg_of_speed f c h.le q i j (pw.trans (widen r.size.le)) k₁ k₂
    (sub_nonneg.mpr uv) d g₁
  have j₀ := Journey.via i leg (.stop _ j)
  rw [_root_.add_zero] at j₀
  exact ⟨a,j₀⟩

include em in
theorem chart_compact (a : Routes A) (b : SeparatedRoutes A)
    (f : Fibres G N R) (r : Rules A F g N R) :
    HasFiniteCutOpenSubcovers.{0,0} (pathMetric em a b) (F '' {w | norm w≤11*R}) := by
  have h : {w : E | norm w≤11*R}={w | (euclid n).dist 0 w≤11*R} := by
    ext w
    change norm w≤11*R ↔ (euclid n).dist 0 w≤11*R
    rw [(euclid n).symmetric,rad_eq]
  rw [h]
  apply PHI1Paper.FiniteCoordinateCompactness.HasFiniteCutOpenSubcovers.image
    (tangent_compact em n 0 _ (mul_nonneg (natural 11) r.size.le))
  intro ε pe
  obtain ⟨t,ht,z⟩ := UniformSimpleApproximation.exists_rational_half pe
  refine ⟨t,ht,?_⟩
  intro x hx y hy k
  have i : norm x≤12*R := by
    change (euclid n).dist 0 x≤_ at hx
    rw [(euclid n).symmetric,rad_eq] at hx
    exact hx.trans (widen r.size.le)
  have j : norm y≤12*R := by
    change (euclid n).dist 0 y≤_ at hy
    rw [(euclid n).symmetric,rad_eq] at hy
    exact hy.trans (widen r.size.le)
  have l := r.straight x y (2*norm (y-x)) i j
    (fun _ u v => f.upper _ _ (norm_blend i j u v))
  apply ((a.glb em _ _).2 _ l).trans
  rw [two_mul,dsym]
  exact (join k k).trans_eq (by rw [←ofBase_add,z])

theorem near_sup {P : C → Prop} (h : ∀ b, (∀ t, P t → t≤b) → s≤b)
    (em : ∀ P : Prop, P ∨ ¬P) (q : 0<δ) : ∃ u, P u ∧ s-u≤δ := by
  rcases em (∃ u, P u ∧ s-u≤δ) with a|a
  · exact a
  have l : s≤s-δ := by
    apply h
    intro t pt
    rcases cut_le_total_of_em em (s-t) δ with i|i
    · exact (a ⟨t,pt,i⟩).elim
    exact calc_le i (by ring)
  exact (not_le_of_gt q (calc_le l (by ring))).elim

include em in
theorem sup_image (a : Routes A) (b : SeparatedRoutes A) (f : Fibres G N R)
    (r : Rules A F g N R) (ag : A γ l) {P : C → Prop}
    (init : P 0) (hs : s≤1) (ub : ∀ u, P u → u≤s)
    (low : ∀ k, (∀ u, P u → u≤k) → s≤k)
    (active : ∀ u, P u → 0≤u ∧ ∃ w, norm w≤11*R ∧ F w=γ u) :
    ∃ w, norm w≤11*R ∧ F w=γ s := by
  let d := pathMetric em a b
  have cl : StaysClosed d (fun _ => True) := fun _ no => (no trivial).elim
  obtain ⟨w,pw,ew⟩ := (active _ init).2
  obtain ⟨z,⟨v,hv,hz⟩,_,m⟩ := minimize em (chart_compact em a b f r)
    cl (scalar_distance d (γ s)) ⟨_,⟨w,pw,ew⟩,trivial⟩
  refine ⟨v,hv,hz.trans ((d.eq_zero_iff _ _).mp (BracketedReal.le_antisymm ?_ (d.nonnegative _ _)))⟩
  have hl := a.positive _ _ ag
  apply close_le em (add_pos_of_pos_of_nonneg CutAtomCompletion.one_positive hl)
  intro q pq
  obtain ⟨u,pu,k⟩ := near_sup low em (positive_gap pq)
  obtain ⟨i,x,hx,eq⟩ := active u pu
  have h := a.restrict _ _ ag u s i (ub u pu) hs
  exact (m _ ⟨x,hx,eq⟩ trivial).trans (((a.glb em _ _).2 _ h).trans
    (calc_le (join (mul_le_mul_of_nonneg_right k hl) (positive_gap pq).le) (by ring)))

end

section

variable {F : Tangent n → X} {g : X → Tangent n}
  {G : Tangent n → Tangent n → Tangent n → C}
  {N : Tangent n → Tangent n → C} {ρ δ e ε : C}
  {A : (C → X) → C → Prop} {γ : C → X} {l : C}

def Retained (F : E → X) (γ : C → X) (R : C) :=
  ∀ (P : C → Prop) (s : C), P 0 → s≤1 → (∀ u, P u → u≤s) →
    (∀ k, (∀ u, P u → u≤k) → s≤k) →
    (∀ u, P u → 0≤u ∧ ∃ w, norm w≤11*R ∧ F w=γ u) →
    ∃ w, norm w≤11*R ∧ F w=γ s

include em in
theorem curve_cost (a : Routes A) (stay : Retained F γ R) (f : Fibres G N R)
    (r : Rules A F g N R) {x : E} (i : norm x≤R+R)
    (ag : A γ l) (start : γ 0=F x) (small : l≤4*R)
    (pe : 0<ε) (err : ε+ε≤R) :
    F (g (γ 1))=γ 1 ∧ Journey N R x (g (γ 1)) (l+ε) := by
  let P (t : C) := 0≤t ∧ t≤1 ∧ F (g (γ t))=γ t ∧ Journey N R x (g (γ t)) (t*(l+ε))
  have ix : norm x≤12*R := calc_le (join i (scale 10 r.size.le)) (by ring)
  have init : P 0 := by
    unfold P
    rw [start,r.inverse _ ix,zero_mul]
    exact ⟨le_rfl,one,rfl,.stop x ix⟩
  have hl := a.positive _ _ ag
  have active : ∀ u, P u → 0≤u ∧ ∃ w, norm w≤11*R ∧ F w=γ u := by
    rintro u ⟨pu,u1,eq,j⟩
    refine ⟨pu,g (γ u),?_,eq⟩
    have l₁ := (mul_le_mul_of_nonneg_right u1 (BracketedReal.add_nonneg hl pe.le)).trans_eq (one_mul _)
    have t := (budget_path f j).2.trans (scale 2 l₁)
    have c := (norm_add_le (g (γ u)-x) x).trans (join t i)
    rw [sub_add_cancel] at c
    exact c.trans (calc_le (join (scale 2 small) err) (by ring))
  have h : ∃ s, (∀ u, P u → u≤s) ∧ ∀ k, (∀ u, P u → u≤k) → s≤k :=
    ⟨_,cutSupOfBoundedEM_spec em P ⟨0,init⟩ ⟨1,fun _ m => m.2.1⟩⟩
  obtain ⟨s,ub,low⟩ := h
  have ps := ub _ init
  have s1 := low 1 (fun _ m => m.2.1)
  obtain ⟨w,pw,wt⟩ := stay P s init s1 ub low active
  obtain ⟨δ,pd,z⟩ := step_path em f r ag hl ps s1 pw wt pe
  have step (u v : C) (pu : P u) (uv : u≤v) (v1 : v≤1) (k : v-u≤δ)
      (o : s=u ∨ s=v) : P v := by
    obtain ⟨eq,j⟩ := z u v pu.1 uv v1 k o
    have m := Journey.concat pu.2.2.2 j
    rw [show u*(l+ε)+(v-u)*(l+ε)=v*(l+ε) by ring] at m
    exact ⟨pu.1.trans uv,v1,eq,m⟩
  obtain ⟨u,pu,ku⟩ := near_sup low em pd
  have last := step u s pu (ub u pu) s1 ku (.inr rfl)
  have eq : s=1 := by
    rcases cut_le_total_of_em em (1-s) δ with d|d
    · exact BracketedReal.le_antisymm s1 (ub 1 (step s 1 last s1 le_rfl d (.inl rfl)))
    have g₀ := step s (s+δ) last (le_add_of_nonneg_right pd.le) (calc_le d (by ring))
      (by rw [add_sub_cancel_left]) (.inl rfl)
    exact ((not_le_of_gt (lt_add_of_pos_right s pd)) (ub _ g₀)).elim
  rw [eq] at last
  have endpath := last.2.2.2
  rw [one_mul] at endpath
  exact ⟨last.2.2.1,endpath⟩

include em in
theorem polygon_approximation (a : Routes A) (b : SeparatedRoutes A) (f : Fibres G N R)
    (r : Rules A F g N R) {x : E} (i : norm x≤R+R)
    (ag : A γ l) (start : γ 0=F x) (small : l≤4*R)
    (pe : 0<ε) (err : ε+ε≤R) :
    F (g (γ 1))=γ 1 ∧ Journey N R x (g (γ 1)) (l+ε) :=
  curve_cost em a (fun _ _ => sup_image em a b f r ag) f r i ag start small pe err

include em in
theorem inner_coordinates (a : Routes A) (b : SeparatedRoutes A)
    (f : Fibres G N R) (r : Rules A F g N R) (x : X)
    (h : (pathMetric em a b).dist (F 0) x≤cutHalf*(cutHalf*R)) :
    norm (g x)≤R ∧ F (g x)=x := by
  obtain ⟨p₁,l₁⟩ := half_inside em r.size
  obtain ⟨p₂,l₂⟩ := half_inside em p₁
  obtain ⟨p₃,l₃⟩ := half_inside em p₂
  obtain ⟨l,⟨γ,k,z,j⟩,w⟩ := a.near em (F 0) x p₃
  have k₀ := w.trans (join h le_rfl)
  have k₁ : l+cutHalf*(cutHalf*(cutHalf*R))≤cutHalf*R :=
    (join k₀ le_rfl).trans_eq (by rw [_root_.add_assoc,cutHalf_mul_add_self,cutHalf_mul_add_self])
  have k₂ : l≤4*R := ((le_add_of_nonneg_right p₃.le).trans (k₁.trans l₁.le)).trans
    (calc_le (scale 3 r.size.le) (by ring))
  have i : norm (0 : E)≤R+R := by
    rw [(norm_eq_zero_iff _).mpr rfl]
    exact BracketedReal.add_nonneg r.size.le r.size.le
  have e := (cutHalf_mul_add_self _).trans_le (l₂.le.trans l₁.le)
  obtain ⟨v,m⟩ := polygon_approximation em a b f r i k z k₂ p₃ e
  rw [j] at v m
  have u := (budget_path f m).2.trans (scale 2 k₁)
  rw [sub_zero,Nat.cast_ofNat,two_mul,cutHalf_mul_add_self] at u
  exact ⟨u,v⟩

theorem path_from_polygon (a : Routes A) (b : SeparatedRoutes A)
    (r : Rules A F g N R) {x y : E} (j : Journey N R x y l) :
    (pathMetric em a b).dist (F x) (F y)≤l := by
  induction j with
  | stop x => exact ((pathMetric em a b).eq_zero_iff _ _).mpr rfl |>.le
  | @via x y z i k h t m ih =>
    have w : norm y≤12*R := by
      cases m with
      | via h _ _ => exact h
      | stop _ h => exact h
    exact ((pathMetric em a b).triangle _ (F y) _).trans (join
      ((a.glb em _ _).2 _ (r.straight x y i h w t)) ih)

theorem polygonal_metric (a : Routes A) (b : SeparatedRoutes A)
    (f : Fibres G N R) (r : Rules A F g N R) : Polygonal (pathMetric em a b) F N R := by
  intro x y i k
  refine ⟨fun _ h => path_from_polygon em a b r h,?_⟩
  intro t lb
  apply (a.glb em _ _).1
  rintro l ⟨γ,ag,h₀,h₁⟩
  have j := outer i k
  rcases cut_le_total_of_em em l (4*R) with hl|hl
  · apply close_le em CutAtomCompletion.one_positive
    intro q pq
    obtain ⟨e,pe,le,lr,_⟩ := smaller em (positive_gap pq) (half_inside em r.size).1 r.size
    have er := (join lr lr).trans_eq (cutHalf_mul_add_self _)
    have u := (polygon_approximation em a b f r i ag h₀ hl pe er).2
    rw [h₁,r.inverse _ j.2] at u
    exact (lb _ u).trans (join le_rfl (le.trans_eq (one_mul _).symm))
  have leg : Leg N x y (2*norm (y-x)) :=
    fun _ v w => f.upper _ _ (norm_blend j.1 j.2 v w)
  have u := lb _ (.via j.1 leg (.stop _ j.2))
  exact u.trans ((show 2*norm (y-x)+0≤4*R from calc_le (scale 2 k) (by ring)).trans hl)

end

end Energy
end PhiMeans.ChoiceFree.PHI1.Hausdorff
