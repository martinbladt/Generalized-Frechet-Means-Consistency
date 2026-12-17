module
public import PHI1Paper.PolarCurvature
public import PHI1Paper.PolarMoments
public import PHI1Paper.FiniteAgreement
public import PHI1Paper.RadialFiniteBridge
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




namespace Polar
open CoordinateAtlas Energy CutEuclidean Track LocalFlow LengthConverse
set_option maxHeartbeats 4900000
set_option maxRecDepth 8200
variable {n : ℕ} {p q : X} {r s t u h l k δ σ τ ε : C}

section


local notation "P" => cutPi
open CutSimpleFunction
variable [MeasurableSpace X] {μ V : CutMeasure X} {L c M : C} {r₀ : X → C}
  {A : C → C} {ν : Set X → Q → Prop} {w : X → C} {a₀ b₀ i j : C}

/-- Unweighted cap area identity. The polar area element here is the
one for a full angular period and radial variable in the unit interval. -/
def CapArea (H : Supplied d 2 c) (a : X) (L : C) :=
  ∀ t, UnitTime t → MeasurableSet (cap (d.dist a) t) ∧
    ∃ b, H.mass (cap (d.dist a) t)=some b ∧ 2*P*b=areaPrim L t-areaPrim L 0

omit [MeasurableSpace X] in
theorem full_cap (r : ∀ x, UnitTime (r₀ x)) : cap r₀ 1=univ :=
  Set.ext fun x => ⟨fun _ => trivial,fun _ => ⟨CutAtomCompletion.one_positive,(r x).2⟩⟩

include em in
theorem CapArea.finite {H : Supplied d 2 c} (u : CapArea H a L)
    (r : ∀ x, UnitTime (d.dist a x)) :
    ∃ V : CutMeasure X, Restricted (fun S => below (H.mass S)) univ V ∧
      Cumulative V (d.dist a) (2*P) (areaPrim L) := by
  obtain ⟨_,b,k,_⟩ := u 1 finish
  rw [full_cap r] at k
  have g : FiniteWindows H a := by
    intro E h e
    obtain ⟨_,z,_,no,_⟩ := b.bracket ConstructiveRational.zero_lt_fraction_one
    have i := H.spec E h.1 z
    have j := H.spec univ measurableSet_univ z
    rw [e] at i
    rw [k] at j
    exact no (j.mpr (lower_mono (Set.subset_univ E) (i.mp trivial)))
  have l : (univ : Set X) ∈ cutMetricWindowSets d a :=
    ⟨measurableSet_univ,1,one,fun x _ => (d.symmetric x a).trans_le (r x).2⟩
  let V := H.restriction em g _ l
  have m (E : Set X) (e : MeasurableSet E) : H.mass (E ∩ univ)=some (V.value E e) :=
    read_window em H g _ l E e
  refine ⟨V,fun S e => ?_,r,CutScalars.product_positive em _ _
    (pos (by decide : 0<2)) pi_pos,?_⟩
  · exact congrArg below (m S e)
  intro t ht
  obtain ⟨e,y,j,s⟩ := u t ht
  have z := m _ e
  rw [inter_univ,j] at z
  exact ⟨e,(Option.some.inj z) ▸ s⟩

include em in
theorem density_band (v : Restricted ν univ V) (h : ExtendedDensity μ ν w)
    (p : ∀ x, 0≤w x) {E : Set X} (e : MeasurableSet E)
    (l : 0≤a₀) (b : ∀ x∈E, a₀≤w x ∧ w x≤b₀) :
    a₀*V.value E e≤μ.value E e ∧ μ.value E e≤b₀*V.value E e := by
  have s := v E e
  rw [inter_univ] at s
  have a : MassBound (ν E) (V.value E e) := by
    rw [s]
    exact ⟨V.nonnegative _ _,fun _ t => t⟩
  constructor
  · have z := h.upper e (.add e (Set.Subset.refl _) a l (fun x i => (b x i).1) (.zero _))
    rwa [_root_.add_zero] at z
  apply h.le e
  intro y j
  obtain ⟨t,u,q,k⟩ := j.simple em v p (Set.subset_univ _)
  rw [←relationalIndicator_integral em V E e b₀]
  apply k.trans
  apply CutSimpleFunction.integral_mono
  intro x
  rcases em (x∈E) with i|i
  · rw [relationalIndicator_mem em E e b₀ i]
    exact (u x).2.trans (b x i).2
  rw [relationalIndicator_not_mem em E e b₀ i,q x i]

theorem cap_event (u : Cumulative V r₀ M A) (i : Icc (0:C) 1) :
    MeasurableSet (cap r₀ i.val) := by obtain ⟨m,_⟩ := u.events _ i.property;exact m

def accumulator (μ : CutMeasure X) (r₀ : X → C) (A : C → C) (M : C)
    (u : Cumulative V r₀ M A) (t : Icc (0:C) 1) : C :=
  M*μ.value _ (cap_event u t)

theorem accumulator_zero (μ : CutMeasure X) (u : Cumulative V r₀ M A) :
    accumulator μ r₀ A M u ⟨0,le_rfl,one⟩=0 := by
  have z : cap r₀ 0=∅ := Set.ext fun _ =>
    ⟨fun h => (lt_irrefl _ h.1).elim,fun h => h.elim⟩
  unfold accumulator
  rw [μ.value_congr z _ MeasurableSet.empty,μ.value_empty,mul_zero]

include em in
theorem accumulator_increment (μ : CutMeasure X) (u : Cumulative V r₀ M A)
    (i j : Icc (0:C) 1) (k : i.val≤j.val)
    (e : MeasurableSet (cap r₀ j.val ∩ (cap r₀ i.val)ᶜ)) :
    accumulator μ r₀ A M u j-accumulator μ r₀ A M u i=M*μ.value _ e := by
  have a := cap_event u i
  have b := cap_event u j
  have id : cap r₀ j.val ∩ cap r₀ i.val=cap r₀ i.val := Set.ext fun _ =>
    ⟨fun x => x.2,fun x => ⟨⟨x.1.trans_le k,x.2.trans k⟩,x⟩⟩
  have p := μ.value_congr id (measurableSet_inter_of_em em b a) a
  unfold accumulator
  rw [CutMeasure.value_split em μ b a,p,mul_add,add_sub_cancel_left]


end

section


local notation "P" => cutPi
local notation "I" => Icc (0:C) 1
variable {L c M : C} {A W : C → C} {F G : Icc (0:C) 1 → C}

def Squeezed (A W : C → C) (F : I → C) :=
  F ⟨0,le_rfl,one⟩=0 ∧ ∀ i j : I, i.val≤j.val →
    W j.val*(A j.val-A i.val)≤F j-F i ∧ F j-F i≤W i.val*(A j.val-A i.val)

include em in
theorem squeeze_le (m : ∀ i j : I, i.val≤j.val → A i.val≤A j.val)
    (w : UniformSpeed W) (f : Squeezed A W F) (g : Squeezed A W G) (t : I) : F t≤G t := by
  apply BracketedReal.le_of_forall_le_add_ofBase
  intro r pr
  have p := sub_nonneg.mpr (m ⟨0,le_rfl,one⟩ t t.property.1)
  obtain ⟨e,pe,x⟩ := divide_pos em (add_pos_of_nonneg_of_pos p CutAtomCompletion.one_positive)
    (positive_gap pr)
  obtain ⟨δ,pδ,k⟩ := w e pe
  let R := fun i : I => F i≤G i+e*(A i.val-A 0)
  let B := fun i : Icc (0:C) t.val => (⟨i.val,i.property.1,i.property.2.trans t.property.2⟩ : I)
  have init : R ⟨0,le_rfl,one⟩ := by
    unfold R
    rw [f.1,g.1,sub_self,mul_zero,_root_.add_zero]
  have step (i j : I) (l : i.val≤j.val) (b : j.val-i.val≤ofBase δ) (ih : R i) : R j := by
    have a := (k _ _ i.property.1 l j.property.2 b).1
    have d := mul_le_mul_of_nonneg_right a (sub_nonneg.mpr (m i j l))
    unfold R at ih ⊢
    exact calc_le (join ih (join ((f.2 i j l).2.trans d) (g.2 i j l).1)) (by ring)
  have h : R t := cut_interval_induction_of_uniform_step («P»:=fun i => R (B i))
    t.property.1 pδ init (fun i j => step (B i) (B j))
  exact h.trans (join le_rfl ((calc_le pe.le (by ring) :
    e*(A t.val-A 0)≤(A t.val-A 0+1)*e).trans_eq x))

include em in
theorem squeeze_eq (m : ∀ i j : I, i.val≤j.val → A i.val≤A j.val)
    (w : UniformSpeed W) (f : Squeezed A W F) (g : Squeezed A W G) (t : I) : F t=G t :=
  BracketedReal.le_antisymm (squeeze_le em m w f g t) (squeeze_le em m w g f t)

def factor (c x : C) := c*(150*P)*tilt x

include em in
theorem factor_positive (p : 0<c) (x : C) : 0<factor c x :=
  CutScalars.product_positive em _ _ (CutScalars.product_positive em _ _ p
    (CutScalars.product_positive em _ _ (pos (by decide : 0<150)) pi_pos)) (tilt_positive x)

include em in
theorem factor_strict (p : 0<c) : StrictAntiOn (factor c) (Icc (0:C) 1) := by
  intro x i y j k
  have l := CutScalars.product_positive em _ _ p
    (CutScalars.product_positive em _ _ (pos (by decide : 0<150)) pi_pos)
  have h := CutScalars.product_positive em _ _ l (sub_pos.mpr (strictly_decreasing em i j k))
  exact sub_pos.mp (h.trans_eq (by unfold factor;ring))

include em in
theorem uniform_factor (c : C) : UniformSpeed (factor c) :=
  BoundedSlope.uniform em ((BoundedSlope.const (c*(150*P))).mul
    ((BoundedSlope.const 8).add ((BoundedSlope.const 3).mul trig_jets.2.function)))

include em in
theorem factor_weak (p : 0<c) : AntitoneOn (factor c) (Icc (0:C) 1) := by
  intro x i y j k
  rcases em (x=y) with e|e
  · rw [e]
  exact (factor_strict em p i j (lt_of_le_of_ne k e)).le

include em in
theorem primitive_bounds (p : 0≤L) (q : L≤2) (b : 0<c) :
    Squeezed (areaPrim L) (factor c) (fun t => c*(totalPrim L t.val-totalPrim L 0)) := by
  refine ⟨by ring,?_⟩
  intro i j h
  have pos (x : C) (s : i.val≤x) (t : x≤j.val) : 0≤4*P*profile L x :=
    mul_nonneg (mul_nonneg (natural 4) pi_pos.le)
      (profile_nonnegative em L p q x ⟨i.property.1.trans s,t.trans j.property.2⟩)
  have z (x : C) : c*density L x=factor c x*(4*P*profile L x) := by
    unfold density factor profile
    ring
  have r := factor_weak em b
  have a := (prim_d L).scaled c
  have g := area_derivative L
  constructor
  · have l := Jet.inc em (g.scaled (factor c j.val)) a i.property j.property h (by
      intro x s t
      rw [z]
      exact mul_le_mul_of_nonneg_right
        (r ⟨i.property.1.trans s,t.trans j.property.2⟩ j.property t) (pos _ s t))
    unfold totalPrim
    exact calc_le l (by ring)
  have l := Jet.inc em a (g.scaled (factor c i.val)) i.property j.property h (by
    intro x s t
    rw [z]
    exact mul_le_mul_of_nonneg_right
      (r i.property ⟨i.property.1.trans s,t.trans j.property.2⟩ s) (pos _ s t))
  unfold totalPrim
  exact calc_le l (by ring)


end

section

local notation "P" => cutPi
local notation "I" => Icc (0:C) 1
variable {L c z₀ : C}

include em in
theorem cancel_factor {a b u : C} (p : 0<u) (h : u*a=u*b) : a=b := by
  have z := CutScalars.positive_lower_of_pos em p
  rw [mul_comm u a,mul_comm u b] at h
  exact BracketedReal.le_antisymm (le_of_cut_mul_le_mul_right z h.le)
    (le_of_cut_mul_le_mul_right z h.ge)

variable [MeasurableSpace X] {μ V : CutMeasure X} {r₀ : X → C} {ν : Set X → Q → Prop}

include em in
theorem measure_bounds (p : 0<c) (v : Restricted ν univ V)
    (u : Cumulative V r₀ (2*P) (areaPrim L))
    (h : ExtendedDensity μ ν (fun x => factor c (r₀ x))) :
    Squeezed (areaPrim L) (factor c) (accumulator μ r₀ _ _ u) := by
  refine ⟨accumulator_zero μ u,?_⟩
  intro i j l
  obtain ⟨e,s⟩ := u.cut em i.property j.property l
  have f := factor_weak em p
  have k := density_band em v h (fun _ => (factor_positive em p _).le) e
    (factor_positive em p j.val).le (b₀:=factor c i.val) (by
      intro x hx
      obtain ⟨a,b⟩ := band_range em u.radius x hx
      exact ⟨f (u.radius x) j.property b,f i.property (u.radius x) a⟩)
  rw [accumulator_increment em μ u i j l e,←s]
  exact ⟨calc_le (mul_le_mul_of_nonneg_left k.1 u.weight.le) (by ring),
    calc_le (mul_le_mul_of_nonneg_left k.2 u.weight.le) (by ring)⟩

include em in
theorem distribution (p : 0<c) (i : 0≤L) (j : L≤2) (v : Restricted ν univ V)
    (u : Cumulative V r₀ (2*P) (areaPrim L))
    (h : ExtendedDensity μ ν (fun x => factor c (r₀ x))) (prob : μ.total=1) :
    c*mass L=2*P ∧ Cumulative μ r₀ (mass L) (totalPrim L) := by
  have a (s t : I) (l : s.val≤t.val) : areaPrim L s.val≤areaPrim L t.val := by
    obtain ⟨e,w⟩ := u.cut em s.property t.property l
    exact sub_nonneg.mp ((mul_nonneg u.weight.le (V.nonnegative _ e)).trans_eq w)
  have x (t : I) := squeeze_eq em a (uniform_factor em c)
    (measure_bounds em p v u h) (primitive_bounds em i j p) t
  have y : c*mass L=2*P := by
    have k := x ⟨1,one,le_rfl⟩
    have m : μ.value _ (cap_event u ⟨1,one,le_rfl⟩)=1 :=
      (μ.value_congr (full_cap u.radius) _ measurableSet_univ).trans prob
    change 2*P*μ.value _ (cap_event u ⟨1,one,le_rfl⟩)=c*(totalPrim L 1-totalPrim L 0) at k
    rw [m,mul_one,(totals L).1] at k
    exact k.symm
  refine ⟨y,u.radius,mass_positive em j,?_⟩
  intro t ht
  refine ⟨cap_event u ⟨t,ht⟩,?_⟩
  apply cancel_factor em p
  rw [←mul_assoc,y]
  exact x ⟨t,ht⟩

include em in
theorem from_area {H : Supplied d 2 z₀} (p : 0<c) (i : 0≤L) (j : L≤2)
    (area : CapArea H a L) (r : ∀ x, UnitTime (d.dist a x))
    (h : ExtendedDensity μ (fun S => below (H.mass S)) (fun x => c*tilt (d.dist a x)))
    (prob : μ.total=1) : Cumulative μ (d.dist a) (mass L) (totalPrim L) := by
  obtain ⟨V,v,u⟩ := area.finite em r
  obtain ⟨k,l,z⟩ := divide_pos em
    (CutScalars.product_positive em _ _ (pos (by decide : 0<150)) pi_pos) p
  have e : (fun x => c*tilt (d.dist a x))=(fun x => factor k (d.dist a x)) := by
    funext x
    unfold factor
    rw [←z];ring
  rw [e] at h
  exact (distribution em l i j v u h prob).2

end

section
open PHI1Paper.AntipodalProbability
local notation "P" => cutPi
variable {L c z₀ : C} [MeasurableSpace X] {μ : CutMeasure X}

/-- The two distances to the poles sum to the length of a meridian. -/
def Poles (d : DistanceData C X) (a b : X) :=
  ∀ x, d.dist b x=1-d.dist a x

omit [MeasurableSpace X] in
theorem Poles.range (h : Poles d a b) (x : X) : UnitTime (d.dist a x) :=
  ⟨d.nonnegative _ _,sub_nonneg.mp ((d.nonnegative b x).trans_eq (h x))⟩

omit [MeasurableSpace X] in
include em in
theorem Poles.diameter (h : Poles d a b) : d.dist a b=1 ∧ ∀ x y, d.dist x y≤1 := by
  constructor
  · rw [d.symmetric,h,(d.eq_zero_iff a a).mpr rfl,sub_zero]
  intro x y
  have i := d.triangle x a y
  have j := d.triangle x b y
  rw [d.symmetric x a] at i
  rw [d.symmetric x b,h,h] at j
  exact divide_le em (by decide : 0<2) (join i j) (by ring)

include em in
theorem Poles.finite (h : Poles d a b) (μ : CutMeasure X) (x : X) :
    HasFiniteValue μ (fun y => (d.dist x y)^2) :=
  bounded_finite μ (B:=(1:C)^2) (fun y => sq_mono (d.nonnegative _ _) ((h.diameter em).2 x y))

def objective (μ : CutMeasure X) (h : Poles d a b) (x : X) :=
  finiteValue em μ (fun y => (d.dist x y)^2) (fun _ => square_pos_weak em _) (h.finite em μ x)

theorem integral_congr_functions {f g : X → C} (e : f=g)
    (p : ∀ x, 0≤f x) (q : ∀ x, 0≤g x) (i : HasFiniteValue μ f) (j : HasFiniteValue μ g) :
    finiteValue em μ f p i=finiteValue em μ g q j := by subst g;rfl

theorem result_of_cumulative (p : 0≤L) (q : L≤2) (h : Poles d a b)
    (u : Cumulative μ (d.dist a) (mass L) (totalPrim L)) :
    8*(20-L)*(objective em μ h b-objective em μ h a)=15*(1-L) := by
  have e : (fun x => (d.dist b x)^2)=(fun x => (1-d.dist a x)^2) := by
    funext x
    rw [h x]
  have f := h.finite em μ b
  rw [e] at f
  have t := expectations em p q u (h.finite em μ a) f
  have k : objective em μ h b=finiteValue em μ (fun x => (1-d.dist a x)^2)
      (fun x => square_pos_weak em (1-d.dist a x)) f := by
    exact integral_congr_functions em e (fun y => square_pos_weak em (d.dist b y))
      (fun y => square_pos_weak em (1-d.dist a y)) (h.finite em μ b) f
  rw [k]
  apply cancel_factor em (CutScalars.product_positive em _ _ (pos (by decide : 0<60)) pi_pos)
  unfold mass at t
  unfold objective
  exact Eq.trans (by ring : _ = 480*P*(20-L)*(finiteValue em μ (fun x => (1-d.dist a x)^2)
    (fun x => square_pos_weak em (1-d.dist a x)) f - finiteValue em μ (fun x => (d.dist a x)^2)
    (fun _ => square_pos_weak em _) (h.finite em μ a))) (t.trans (by ring))

/-- Exact comparison for the squared-loss objective, for every positive
normalizing coefficient. The unweighted cap areas and the two pole
distances are the geometric hypotheses. -/
theorem loss_difference {H : Supplied d 2 z₀} (p : 0≤L) (q : L≤2) (h : Poles d a b)
    (area : CapArea H a L) (pc : 0<c) (prob : μ.total=1)
    (law : ExtendedDensity μ (fun S => below (H.mass S)) (fun x => c*tilt (d.dist a x))) :
    8*(20-L)*(objective em μ h b-objective em μ h a)=15*(1-L) :=
  result_of_cumulative em p q h (from_area em pc p q area h.range law prob)

/-- The counterexample conclusion uses the same population minimizer
set as PHI1. No objective identity or weighted marginal is assumed. -/
theorem not_mean {H : Supplied d 2 z₀} (p : 1<L) (q : L≤2) (h : Poles d a b)
    (area : CapArea H a L) (pc : 0<c) (prob : μ.total=1)
    (law : ExtendedDensity μ (fun S => below (H.mass S)) (fun x => c*tilt (d.dist a x))) :
    StrictAntiOn (fun t => c*tilt t) (Icc (0:C) 1) ∧
    objective em μ h b<objective em μ h a ∧
    a∉radialMinimizers μ d (fun t => t^2) ∧
    (L=2 → 48*(objective em μ h b-objective em μ h a)= -5) := by
  have z := loss_difference em (one.trans p.le) q h area pc prob law
  have t : 0≤8*(20-L) := mul_nonneg (natural 8)
    ((natural 18).trans (calc_le q (by ring)))
  have n := CutScalars.product_positive em _ _ (pos (by decide : 0<15)) (sub_pos.mpr p)
  have bad (k : objective em μ h a≤objective em μ h b) : False := by
    have l := (mul_nonneg t (sub_nonneg.mpr k)).trans_eq z
    exact not_le_of_gt n (calc_le l (by ring))
  have strict : objective em μ h b<objective em μ h a := by
    rcases cut_le_total_of_em em (objective em μ h a) (objective em μ h b) with e|e
    · exact (bad e).elim
    exact lt_of_le_of_ne e (fun w => bad w.ge)
  refine ⟨?_,strict,?_,?_⟩
  · intro x i y j k
    have l := CutScalars.product_positive em _ _ pc (sub_pos.mpr (strictly_decreasing em i j k))
    exact sub_pos.mp (l.trans_eq (by ring))
  · intro u
    have m := u b
    change lowerIntegral μ (fun x => (d.dist a x)^2) ⊆ lowerIntegral μ (fun x => (d.dist b x)^2) at m
    rw [finiteValue_lower em μ (fun _ => square_pos_weak em _) (h.finite em μ a),
      finiteValue_lower em μ (fun _ => square_pos_weak em _) (h.finite em μ b)] at m
    exact bad m
  intro eq
  rw [eq] at z
  apply cancel_factor em (pos (by decide : 0<3))
  exact Eq.trans (by ring : _ = 8*(20-2)*(objective em μ h b-objective em μ h a)) (z.trans (by ring))

end

section
local notation "P" => cutPi
variable {L : C}

/-- Polar coordinates may repeat at a pole and after a full turn.
A point can have more than one angle. Its radius is unambiguous. -/
structure Cylinder (X : Type) where
  atPoint : C → C → X
  radius : X → C
  north : X
  south : X
  start : ∀ θ, atPoint 0 θ=north
  finish : ∀ θ, atPoint 1 θ=south
  height : ∀ s θ, UnitTime s → radius (atPoint s θ)=s
  covers : ∀ x, ∃ s θ, UnitTime s ∧ atPoint s θ=x

/-- Finite concatenations of polar arcs. In the speed identity we
multiply by π² to use the pole-regular scaled warping function. -/
inductive PathCost (B : Cylinder X) (L : C) : X → X → C → Prop
  | arc {r θ v u N : C → C} {b : C} :
      HasUniformCutDerivativeOnInterval r v 0 1 →
      HasUniformCutDerivativeOnInterval θ u 0 1 →
      (∀ t, UnitTime t → UnitTime (r t)) →
      (∀ t, UnitTime t → 0≤N t ∧
        P^2*N t^2=P^2*v t^2+(profile L (r t)*u t)^2) →
      Darboux N b → PathCost B L (B.atPoint (r 0) (θ 0)) (B.atPoint (r 1) (θ 1)) b
  | chain {x y z : X} {a b : C} : PathCost B L x y a → PathCost B L y z b → PathCost B L x z (a+b)

def PolarMetric (d : DistanceData C X) (B : Cylinder X) (L : C) :=
  ∀ x y, (∀ t, PathCost B L x y t → d.dist x y≤t) ∧
    ∀ m, (∀ t, PathCost B L x y t → m≤t) → m≤d.dist x y

variable {B : Cylinder X}

include em in
theorem speed_ge {v N z : C} (p : 0≤N) (e : P^2*N^2=P^2*v^2+z^2) : v≤N := by
  rcases cut_le_total_of_em em v N with k|k
  · exact k
  rcases em (N=v) with a|a
  · exact a.ge
  have j := lt_of_le_of_ne k a
  have l := CutScalars.product_positive em _ _ (sub_pos.mpr j)
    (add_pos_of_pos_of_nonneg (p.trans_lt j) p)
  have q := CutScalars.product_positive em _ _ (CutScalars.product_positive em _ _ pi_pos pi_pos) l
  have u : P^2*v^2≤P^2*N^2 :=
    (le_add_of_nonneg_right (square_pos_weak em z)).trans_eq e.symm
  exact (not_le_of_gt q (calc_le u (by ring))).elim

theorem by_speed {r v N : C → C} (h : HasUniformCutDerivativeOnInterval r v 0 1)
    (d : ∀ t, UnitTime t → v t≤N t) (m : Darboux N l) : r 1-r 0≤l := by
  apply BracketedReal.le_of_forall_le_add_ofBase
  intro q p
  obtain ⟨_,u,w⟩ := m.2.2.1 _ (positive_gap p)
  apply _root_.le_trans _ w
  apply increment_bound h
  have mono {x y b : C} (a : UpperSum N x y b) : UpperSum v x y b := by
    induction a with
    | single i j k u => exact .single i j k (fun t s b => (d t ⟨i.trans s,b.trans k⟩).trans (u t s b))
    | add _ _ i j => exact .add i j
  exact mono u

include em in
theorem variation_bound (h : PathCost B L x y l) :
    B.radius y-B.radius x≤l ∧ B.radius x-B.radius y≤l := by
  induction h with
  | chain _ _ i j => exact ⟨calc_le (join i.1 j.1) (by ring),calc_le (join i.2 j.2) (by ring)⟩
  | @arc r θ v u N b f _ g k w =>
    rw [B.height _ _ (g 0 start),B.height _ _ (g 1 finish)]
    refine ⟨by_speed f (fun t i => speed_ge em (k t i).1 (k t i).2) w,?_⟩
    have a (t) (i : UnitTime t) : -v t≤N t :=
      speed_ge em (k t i).1 (z:=profile L (r t)*u t) (by rw [(k t i).2];ring)
    exact calc_le (by_speed f.negate a w) (by ring)

include em in
theorem meridian (B : Cylinder X) (L θ a v l : C) (p : 0≤l) (u : v^2=l^2)
    (k : ∀ t, UnitTime t → UnitTime (a+v*t)) :
    PathCost B L (B.atPoint a θ) (B.atPoint (a+v) θ) l := by
  have d : Jet (fun t => a+v*t) (fun _ => v) :=
    ((Jet.const a).plus (Jet.time.scaled v)).rewrite (fun _ => by ring)
  have e := ((Jet.time.scaled l).integral em)
  rw [mul_one,mul_zero,sub_zero] at e
  have s : PathCost B L (B.atPoint (a+v*0) θ) (B.atPoint (a+v*1) θ) l :=
    .arc (d.uniform em) ((Jet.const θ).uniform em) k (fun t _ => ⟨p,by rw [u];ring⟩) e
  rwa [mul_zero,_root_.add_zero,mul_one] at s

include em in
theorem PolarMetric.distances (h : PolarMetric d B L) (x : X) :
    d.dist B.north x=B.radius x ∧ d.dist B.south x=1-B.radius x := by
  obtain ⟨s,θ,k,rfl⟩ := B.covers x
  rw [B.height _ _ k]
  have i := meridian em B L θ 0 s s k.1 rfl (by
    intro t ht
    rw [_root_.zero_add]
    exact ⟨mul_nonneg k.1 ht.1,(mul_le_mul_of_nonneg_left ht.2 k.1).trans ((mul_one _).trans_le k.2)⟩)
  have j := meridian em B L θ 1 (s-1) (1-s) (sub_nonneg.mpr k.2) (by ring) (by
    intro t ht
    have u := sub_nonneg.mpr k.2
    exact ⟨calc_le (join k.1 (mul_le_mul_of_nonneg_left ht.2 u)) (by ring),
      calc_le (mul_nonneg u ht.1) (by ring)⟩)
  rw [B.start,_root_.zero_add] at i
  rw [B.finish,show 1+(s-1)=s by ring] at j
  have a : B.radius B.north=0 := (congrArg B.radius (B.start θ).symm).trans (B.height _ _ start)
  have b : B.radius B.south=1 := (congrArg B.radius (B.finish θ).symm).trans (B.height _ _ finish)
  refine ⟨BracketedReal.le_antisymm ((h _ _).1 _ i) ((h _ _).2 _ ?_),
    BracketedReal.le_antisymm ((h _ _).1 _ j) ((h _ _).2 _ ?_)⟩
  · intro t v
    have l := (variation_bound em v).1
    rwa [a,B.height _ _ k,sub_zero] at l
  intro t v
  have l := (variation_bound em v).2
  rwa [b,B.height _ _ k] at l

include em in
theorem PolarMetric.poles (h : PolarMetric d B L) : Poles d B.north B.south := by
  intro x
  rw [(h.distances em x).1,(h.distances em x).2]

theorem polar_counterexample [MeasurableSpace X] {μ : CutMeasure X} {c z₀ : C} {H : Supplied d 2 z₀}
    (p : 1<L) (q : L≤2) (h : PolarMetric d B L) (area : CapArea H B.north L) (pc : 0<c)
    (prob : μ.total=1) (law : ExtendedDensity μ (fun S => below (H.mass S))
      (fun x => c*tilt (B.radius x))) :
    StrictAntiOn (fun t => c*tilt t) (Icc (0:C) 1) ∧
    objective em μ (h.poles em) B.south<objective em μ (h.poles em) B.north ∧
    B.north∉radialMinimizers μ d (fun t => t^2) ∧
    (L=2 → 48*(objective em μ (h.poles em) B.south-objective em μ (h.poles em) B.north)= -5) := by
  have e : B.radius=d.dist B.north := funext fun x => (h.distances em x).1.symm
  rw [e] at law
  exact not_mean em p q (h.poles em) area pc prob law

end

end Polar
end PhiMeans.ChoiceFree.PHI1.Hausdorff
