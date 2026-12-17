module
public import PHI1Paper.EnergyLength
public import PHI1Paper.IntervalScalarCalculus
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

variable {G : Tangent n → Tangent n → Tangent n → C}
  {D : Tangent n → Tangent n → Tangent n → Tangent n → C}
  {B K : C}

theorem slope_bound {f g : C → C} (d : HasUniformCutDerivativeOnInterval f g 0 1)
    (b : ∀ u, 0≤u → u≤1 → g u≤K) (p : 0≤t) (q : t≤1) : f t-f 0≤K*t := by
  apply BracketedReal.le_of_forall_le_add_ofBase
  intro ε pe
  obtain ⟨δ,pd,h⟩ := d ε pe
  let P := fun s : Icc (0:C) t => f s.val-f 0≤(K+ofBase ε)*s.val
  have z : P ⟨0,le_rfl,p⟩ := by
    change f 0-f 0≤(K+ofBase ε)*0
    rw [sub_self,mul_zero]
  have step (i j : Icc (0:C) t) (l : i.val≤j.val) (k : j.val-i.val≤ofBase δ)
      (ih : P i) : P j := by
    have e : cutDistanceData.dist j.val i.val=j.val-i.val := abs_nonneg_eq (sub_nonneg.mpr l)
    have m := h _ _ i.property.1 l (j.property.2.trans q) (e.le.trans k)
    rw [e] at m
    have a := mul_le_mul_of_nonneg_right (b _ i.property.1 (i.property.2.trans q)) (sub_nonneg.mpr l)
    change f j.val-f 0≤(K+ofBase ε)*j.val
    exact calc_le (join ih (join a ((le_cutAbs _).trans m))) (by ring)
  have w : f t-f 0≤(K+ofBase ε)*t := cut_interval_induction_of_uniform_step (P:=P) p pd z step
  exact calc_le (join w (mul_le_mul_of_nonneg_left q (positive_gap pe).le)) (by ring)

theorem taylor_bound {f g k : C → C} (d : HasUniformCutDerivativeOnInterval f g 0 1)
    (dd : HasUniformCutDerivativeOnInterval g k 0 1)
    (m : 0≤K) (b : ∀ u, 0≤u → u≤1 → k u≤K) :
    f 1-f 0-g 0≤K := by
  have h : ∀ u, 0≤u → u≤1 → g u≤K+g 0 := by
    intro u pu u1
    exact sub_le_iff_le_add.mp ((slope_bound dd b pu u1).trans
      ((mul_le_mul_of_nonneg_left u1 m).trans_eq (mul_one _)))
  exact calc_le (slope_bound d h one le_rfl) (by ring)

/-- The first and second derivatives are along ordinary affine lines
in the coordinate domain. K is any common local bound, in operator norm. -/
structure Regular (G : E → E → E → C) (D : E → E → E → E → C) (B K : C) : Prop where
  radius : 0<B
  bound : 0<K
  centre : ∀ v, G 0 v v=normSq v
  quadratic : ∀ x v b, G x (v+b) (v+b)=G x v v+2*G x v b+G x b b ∧
    G x (v-b) (v-b)=G x v v-2*G x v b+G x b b
  opposite : ∀ x a v, norm x≤B → D x (-a) v v= -D x a v v
  linear_bound : ∀ x a v b, norm x≤B → D x a v b≤K*norm a*norm v*norm b
  derivative : ∀ x a v b, norm x≤B → norm (x+a)≤B →
    HasUniformCutDerivativeOnInterval (fun t => G (x+t • a) v b) (fun t => D (x+t • a) a v b) 0 1
  twice : ∀ x a v, norm x≤B → norm (x+a)≤B → ∃ k : C → C,
    HasUniformCutDerivativeOnInterval (fun t => D (x+t • a) a v v) k 0 1 ∧
    ∀ t, 0≤t → t≤1 → k t≤K*normSq a*normSq v ∧ -k t≤K*normSq a*normSq v

theorem difference (r : Regular G D B K) {x y : E} (px : norm x≤B) (py : norm y≤B) (v b : E) :
    G y v b-G x v b≤K*norm (y-x)*norm v*norm b := by
  have d := r.derivative x (y-x) v b px (by rw [add_sub_cancel]; exact py)
  have k : ∀ t : C, 0≤t → t≤1 → D (x+t • (y-x)) (y-x) v b≤K*norm (y-x)*norm v*norm b := by
    intro t pt t1
    apply r.linear_bound
    rw [show x+t • (y-x)=blend x y t by unfold blend;module]
    exact norm_blend px py pt t1
  have h := slope_bound d k one le_rfl
  rw [one_smul,add_sub_cancel,zeroScale,_root_.add_zero,mul_one] at h
  exact h

theorem remainder (r : Regular G D B K) {x a : E} (px : norm x≤B)
    (py : norm (x+a)≤B) (v : E) :
    G (x+a) v v-G x v v-D x a v v≤K*normSq a*normSq v ∧
    G x v v-G (x+a) v v+D x a v v≤K*normSq a*normSq v := by
  have d := r.derivative x a v v px py
  obtain ⟨k,dd,b⟩ := r.twice x a v px py
  have m := mul_nonneg (mul_nonneg r.bound.le (normSq_nonnegative a)) (normSq_nonnegative v)
  have s := taylor_bound d dd m (fun t p q => (b t p q).1)
  have u := taylor_bound d.negate dd.negate m (fun t p q => (b t p q).2)
  rw [one_smul,zeroScale,_root_.add_zero] at s u
  exact ⟨s,calc_le u (by ring)⟩

theorem central (r : Regular G D B K) {x a : E} (px : norm x≤B)
    (py : norm (x+a)≤B) (pz : norm (x-a)≤B) (v : E) :
    G (x+a) v v+G (x-a) v v-2*G x v v≤2*K*normSq a*normSq v ∧
    2*G x v v-G (x+a) v v-G (x-a) v v≤2*K*normSq a*normSq v := by
  have h := remainder r px py v
  rw [sub_eq_add_neg] at pz
  have q := remainder r px pz v
  rw [r.opposite _ _ _ px,←ns (-a),norm_neg,ns] at q
  rw [sub_eq_add_neg x a]
  exact ⟨calc_le (join h.1 q.1) (by ring),calc_le (join h.2 q.2) (by ring)⟩

section

variable {G : Tangent n → Tangent n → Tangent n → C}
  {D : Tangent n → Tangent n → Tangent n → Tangent n → C}
  {B K : C}

structure Radii (B K R V : C) : Prop where
  size : 0<R
  within : 12*R≤B
  small : 20*K*(12*R)≤1
  speed : 0<V
  unit : V≤1
  slow : 400*K*V≤1

include em in
theorem radii (b : 0<B) (k : 0<K) : ∃ R V, Radii B K R V := by
  have o := CutAtomCompletion.one_positive
  obtain ⟨x,px,ex⟩ := divide_pos em (pos (by decide : 0<12)) b
  obtain ⟨t,pt,et⟩ := divide_pos em
    (CutScalars.product_positive em _ _ (pos (by decide : 0<240)) k) o
  obtain ⟨u,pu,eu⟩ := divide_pos em
    (CutScalars.product_positive em _ _ (pos (by decide : 0<400)) k) o
  obtain ⟨R,pR,rx,rt,_⟩ := smaller em px pt pt
  obtain ⟨V,pV,v1,vu,_⟩ := smaller em o pu pu
  refine ⟨R,V,pR,(scale 12 rx).trans_eq ex,?_,pV,v1,?_⟩
  · have h := mul_le_mul_of_nonneg_left rt (mul_nonneg (natural 240) k.le)
    exact (show 20*K*(12*R)≤240*K*t from calc_le h (by ring)).trans_eq et
  exact (mul_le_mul_of_nonneg_left vu (mul_nonneg (natural 400) k.le)).trans_eq eu

theorem inner (r : Radii B K R V) : R+R≤12*R := calc_le (scale 10 r.size.le) (by ring)

theorem elliptic (a : Regular G D B K) (r : Radii B K R V)
    {x : E} (p : norm x≤12*R) (v : E) :
    190*normSq v≤200*G x v v ∧ 200*G x v v≤210*normSq v := by
  have z : norm (0 : E)≤B := ((norm_eq_zero_iff _).mpr rfl).trans_le a.radius.le
  have i := difference a z (p.trans r.within) v v
  have j := difference a (p.trans r.within) z v v
  rw [a.centre,sub_zero] at i
  rw [a.centre,dsym,sub_zero] at j
  have h := (mul_le_mul_of_nonneg_left p (mul_nonneg (natural 20) a.bound.le)).trans r.small
  have u := mul_le_mul_of_nonneg_right h (normSq_nonnegative v)
  rw [←ns] at u i j ⊢
  exact ⟨calc_le (join (scale 200 j) (scale 10 u)) (by ring),
    calc_le (join (scale 200 i) (scale 10 u)) (by ring)⟩

theorem tensor (a : Regular G D B K) (r : Radii B K R V) : Tensor G R V := by
  refine ⟨a.quadratic,fun _ v h => elliptic a r (h.trans (inner r)) v,?_,?_⟩
  · intro x u v b px pu pv
    have h := (inner r).trans r.within
    have p := ((norm_add_le x u).trans (join px pu)).trans h
    have q := ((subnorm x u).trans (join px pu)).trans h
    have i := difference a q p v b
    have j := difference a p q v b
    rw [dsym (x-u)] at j
    have d : norm (x+u-(x-u))≤norm u+norm u := by
      rw [show x+u-(x-u)=u+u by abel]
      exact norm_add_le _ _
    have e := (mul_le_mul_of_nonneg_left pv (mul_nonneg (natural 400) a.bound.le)).trans r.slow
    have f := mul_le_mul_of_nonneg_right e (mul_nonneg (norm_nonnegative u) (norm_nonnegative b))
    have g := mul_le_mul_of_nonneg_left d
      (mul_nonneg (mul_nonneg a.bound.le (norm_nonnegative v)) (norm_nonnegative b))
    exact ⟨calc_le (join (scale 200 (join i g)) f) (by ring),
      calc_le (join (scale 200 (join j g)) f) (by ring)⟩
  intro x u v px pu pv
  have h := (inner r).trans r.within
  have p := ((norm_add_le x u).trans (join px pu)).trans h
  have q := ((subnorm x u).trans (join px pu)).trans h
  have x₀ := (px.trans (le_add_of_nonneg_right r.size.le)).trans h
  have s := central a x₀ p q v
  have l : normSq v≤V := by
    rw [←norm_mul_self]
    exact (mul_le_mul pv (pv.trans r.unit) (norm_nonnegative _) r.speed.le).trans_eq (mul_one _)
  have g := (mul_le_mul_of_nonneg_left l (mul_nonneg (natural 400) a.bound.le)).trans r.slow
  have k := mul_le_mul_of_nonneg_right g (normSq_nonnegative u)
  exact ⟨calc_le (join (scale 200 s.1) k) (by ring),calc_le (join (scale 200 s.2) k) (by ring)⟩

end

section

variable {G : Tangent n → Tangent n → Tangent n → C}
  {D : Tangent n → Tangent n → Tangent n → Tangent n → C}
  {N : Tangent n → Tangent n → C} {B K : C}

/-- The norm of the tangent inner product in a coordinate domain. -/
structure MetricNorm (G : E → E → E → C) (N : E → E → C) (B : C) : Prop where
  nonneg : ∀ x v, norm x≤B → 0≤N x v
  square : ∀ x v, norm x≤B → N x v*N x v=G x v v
  scale : ∀ x v, norm x≤B → ∀ h : C, 0≤h → N x (h • v)=h*N x v
  triangle : ∀ x v w, norm x≤B → N x (v+w)≤N x v+N x w

include em in
theorem fibres (a : Regular G D B K) (m : MetricNorm G N B) (r : Radii B K R V) :
    Fibres G N R := by
  refine ⟨fun _ _ i => m.nonneg _ _ (i.trans r.within),?_,?_,
    fun _ _ i => m.scale _ _ (i.trans r.within),fun _ _ _ i => m.triangle _ _ _ (i.trans r.within),
    fun _ _ i => m.square _ _ (i.trans r.within),?_⟩
  · intro x v h
    have i := h.trans r.within
    apply le_of_cutMul_self_le_cutMul_self (mul_nonneg (natural 2) (m.nonneg x v i))
    have e := (elliptic a r h v).1
    rw [←m.square _ _ i,←ns] at e
    exact divide_le em (by decide : 0<50) (join e (scale 140 (cutMul_self_nonneg (norm v)))) (by ring)
  · intro x v h
    have i := h.trans r.within
    apply le_of_cutMul_self_le_cutMul_self (mul_nonneg (natural 2) (norm_nonnegative v))
    have e := (elliptic a r h v).2
    rw [←m.square _ _ i,←ns] at e
    exact divide_le em (by decide : 0<200) (join e (scale 590 (cutMul_self_nonneg (norm v)))) (by ring)
  intro e pe
  obtain ⟨δ,pd,k⟩ := divide_pos em a.bound (CutScalars.product_positive em _ _ pe pe)
  refine ⟨δ,pd,?_⟩
  intro x y v ix iy v₀
  have px := ix.trans r.within
  have py := iy.trans r.within
  have dv := difference a px py v v
  rw [←m.square _ _ py,←m.square _ _ px] at dv
  have z := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left v₀ a.bound.le).trans_eq k) (cutMul_self_nonneg (norm v))
  have w := mul_nonneg pe.le (norm_nonnegative v)
  have u := m.nonneg x v px
  apply le_of_cutMul_self_le_cutMul_self (BracketedReal.add_nonneg u w)
  exact calc_le (join (join dv z) (scale 2 (mul_nonneg u w))) (by ring)

end

section

variable {G : Tangent n → Tangent n → Tangent n → C}
  {D : Tangent n → Tangent n → Tangent n → Tangent n → C}
  {N : Tangent n → Tangent n → C} {B K : C}
  {A : (C → X) → C → Prop} {F : Tangent n → X} {g : X → Tangent n}

/-- Chartwise continuity and one-sided differentiability of admissible
curves, with the norm of each velocity bounded by the time-one budget. -/
def Velocities (F : E → X) (g : X → E) (N : E → E → C)
    (B : C) (γ : C → X) (l : C) :=
  ∀ t, 0≤t → t≤1 → ∀ w, norm w<B → F w=γ t →
    ∃ vl vr, N w vl≤l ∧ N w vr≤l ∧
    ∀ ε : C, 0<ε → ∃ δ : C, 0<δ ∧
    ∀ u, 0≤u → u≤1 → u-t≤δ → t-u≤δ →
      F (g (γ u))=γ u ∧ norm (g (γ u)-w)≤ε ∧
      (u≤t → norm ((w-g (γ u))-(t-u) • vl)≤(t-u)*ε) ∧
      (t≤u → norm ((g (γ u)-w)-(u-t) • vr)≤(u-t)*ε)

/-- Local coordinates in which straight segments are admissible when
their speed is bounded by the stated budget. -/
structure Coordinates (A : (C → X) → C → Prop) (F : E → X) (g : X → E)
    (N : E → E → C) (B : C) : Prop where
  inverse : ∀ x, norm x≤B → g (F x)=x
  straight : ∀ x y b, norm x≤B → norm y≤B → Leg N x y b → Trip A (F x) (F y) b
  velocities : ∀ γ l, A γ l → Velocities F g N B γ l

include em in
theorem to_rules (c : Coordinates A F g N B) (r : Radii B K R V) : Rules A F g N R := by
  refine ⟨r.size,fun _ i => c.inverse _ (i.trans r.within),
    fun _ _ _ i j => c.straight _ _ _ (i.trans r.within) (j.trans r.within),?_⟩
  intro γ l ag t pt t1 w pw wt a b pa pb
  have h : norm w<B := lt_of_le_of_lt pw (lt_of_lt_of_le
    ((lt_add_of_pos_right (11*R) r.size).trans_eq (by ring : 11*R+R=12*R)) r.within)
  obtain ⟨vl,vr,pl,pr,v⟩ := c.velocities _ _ ag t pt t1 w h wt
  obtain ⟨e,pe,ea,eb,er⟩ := smaller em pa pb r.size
  obtain ⟨δ,pd,k⟩ := v e pe
  refine ⟨δ,pd,?_⟩
  intro u s pu us s1 m z
  have up : u-t≤δ ∧ t-u≤δ ∧ s-t≤δ ∧ t-s≤δ := by
    rcases z with rfl|rfl
    · exact ⟨(sub_self _).trans_le pd.le,(sub_self _).trans_le pd.le,m,(sub_nonpos.mpr us).trans pd.le⟩
    exact ⟨(sub_nonpos.mpr us).trans pd.le,m,(sub_self _).trans_le pd.le,(sub_self _).trans_le pd.le⟩
  have hu := k u pu (us.trans s1) up.1 up.2.1
  have hs := k s (pu.trans us) s1 up.2.2.1 up.2.2.2
  have bound (x : E) (i : norm (x-w)≤e) : norm x≤12*R := by
    have j := (norm_add_le (x-w) w).trans (join (i.trans er) pw)
    rw [sub_add_cancel] at j
    exact j.trans_eq (by ring)
  refine ⟨hu.1,hs.1,bound _ hu.2.1,bound _ hs.2.1,hu.2.1.trans eb,hs.2.1.trans eb,?_⟩
  have sc := mul_le_mul_of_nonneg_left ea (sub_nonneg.mpr us)
  have eq : g (γ t)=w := by rw [←wt,c.inverse _ h.le]
  rcases z with rfl|rfl
  · exact ⟨vr,pr,by rw [eq];exact (hs.2.2.2 us).trans sc⟩
  exact ⟨vl,pl,by rw [eq];exact (hu.2.2.1 us).trans sc⟩

/-- No exponential, normal-coordinate, continuation, or minimizing
segment premise occurs in this local presentation. -/
def Riemannian (A : (C → X) → C → Prop) (n : ℕ) :=
  ∀ p, ∃ (F : Tangent n → X), ∃ g G D N B K,
    F 0=p ∧ Regular G D B K ∧ MetricNorm G N B ∧ Coordinates A F g N B

theorem from_curves (a : Routes A) (b : SeparatedRoutes A) (m : Riemannian A n) :
    Atlas (pathMetric em a b) n := by
  intro p
  obtain ⟨F,g,G,D,N,B,K,h,z,l,c⟩ := m p
  obtain ⟨R,V,r⟩ := radii em z.radius z.bound
  have f := fibres em z l r
  have u := to_rules em c r
  have k := inner_coordinates em a b f u
  rw [h] at k
  exact ⟨F,g,G,R,V,2,_,chart_of_lengths em f (polygonal_metric em a b f u)
    r.size r.speed (half_inside em (half_inside em r.size).1).1
    (fun x i => (k x i).1) (fun x i => (k x i).2) (tensor z r)⟩

open Rinow CountableCharts
variable {U : ℕ → Set X} {c : C}

theorem path_bisector (a : Routes A) (b : SeparatedRoutes A) (m : Riemannian A n)
    (basis : Basis (pathMetric em a b) U) (comp : CompleteGraphs (pathMetric em a b))
    (ne : p≠q) (hc : 0≤c) :
    let d := pathMetric em a b
    letI : MeasurableSpace X := cutBorelSpace d
    (∀ δ t : C, 0<δ → 0<t → Budget d n c (bisector d p q) δ t) ∧
    ∀ H : Supplied d n c, MeasurableSet (bisector d p q) ∧ H.mass (bisector d p q)=some 0 := by
  have l := path_intrinsic em a b
  have w := from_curves em a b m
  exact ⟨bisector_covers em l w basis comp ne hc,bisector_null em l w basis comp ne hc⟩

theorem path_exchange (a : Routes A) (b : SeparatedRoutes A) (m : Riemannian A n)
    (basis : Basis (pathMetric em a b) U) (comp : CompleteGraphs (pathMetric em a b))
    (sy : RouteSymmetries A) (p y : X) (ne : y≠p) :
    Nonempty (CutMetricSwap (pathMetric em a b) p y) := by
  have l := path_intrinsic em a b
  have w := from_curves em a b m
  exact exchange em l w (complete_proper em l w basis comp) (sy.isolated em a b) p y ne

theorem path_symmetric (a : Routes A) (b : SeparatedRoutes A) (m : Riemannian A n)
    (basis : Basis (pathMetric em a b) U) (comp : CompleteGraphs (pathMetric em a b))
    (sy : RouteSymmetries A) (p : X) (c : C) :
    let d := pathMetric em a b
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ (H : Supplied d n c) (μ : CutMeasure X) (ρ φ : C → C),
    HasPositiveLowerBound μ.total →
    (∀ t, 0≤t → 0≤ρ t) → (∀ t, 0≤t → 0≤φ t) →
    StrictAntiOn ρ (range (d.dist p)) → StrictMonoOn φ (Ici 0) →
    ExtendedDensity μ (fun S => below (H.mass S)) (fun x => ρ (d.dist p x)) →
    (∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) →
    radialMinimizers μ d φ = {p} :=
  symmetric_space em (path_intrinsic em a b) (from_curves em a b m) basis comp
    (sy.isolated em a b) p c

end

end Energy
end PhiMeans.ChoiceFree.PHI1.Hausdorff
