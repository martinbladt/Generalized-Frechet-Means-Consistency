module
public import PHI1Paper.AtlasDarboux
public import PHI1Paper.AtlasManifold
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

variable {J : Set (Frame X n)} {O : Set X → Prop}
  {f g : Frame X n} {γ η : C → X}

open PHI1Paper.FiniteCoordinateCompactness
variable {G : Tangent n → Tangent n → Tangent n → C} {N : Tangent n → Tangent n → C}
  {R : C} {u₀ v₀ : C → Tangent n}

include em in
theorem speed_cap (h : Arc u₀ v₀ R) : ∃ M : C, 0<M ∧ ∀ t, UnitTime t → norm (v₀ t)≤M := by
  let P := fun x (_ : C) (l : C) => UnitTime x → norm (v₀ x)≤l
  have mono : ∀ x y a b, a≤b → P x y a → P x y b :=
    fun _ _ _ _ l h u => (h u).trans l
  have o := CutAtomCompletion.one_positive
  obtain ⟨δ,p,h₀⟩ := h.2 1 1 o o
  have loc : ∀ t∈Icc (0:C) 1, Locally cutDistanceData P t := by
    intro t ht
    refine ⟨δ,1+norm (v₀ t),p,add_pos_of_pos_of_nonneg o (norm_nonnegative _),?_⟩
    intro s _ d _ i
    have k := (cutDistanceData_dist_le_iff (positive_gap p).le).mp d
    have l : norm (v₀ s-v₀ t)≤1 := by
      rcases cut_le_total_of_em em s t with e|e
      · rw [dsym]
        exact (h₀ _ _ i.1 e ht.2 (calc_le k.1 (by ring))).2.1
      exact (h₀ _ _ ht.1 e i.2 (calc_le k.2 (by ring))).2.1
    have x := (norm_add_le (v₀ s-v₀ t) (v₀ t)).trans (join l le_rfl)
    rw [sub_add_cancel] at x
    exact x
  obtain ⟨r,L,pr,pl,m⟩ := uniform_local (hasFiniteCutOpenSubcovers_cutIcc25.{0} em one) mono loc
  exact ⟨L,pl,fun s u => m _ u s (((cutDistanceData.eq_zero_iff s s).mpr rfl).trans_le
    (positive_gap pr).le) u⟩

theorem vary_speed (a : Fibres G N R) {x y v w : E} (p : norm x≤12*R) (q : norm y≤12*R)
    {e M : C} (pe : 0≤e) (eq : (M+2)*e=ε) (b : norm w≤M)
    (m : Varies N R δ e) (d : norm (x-y)≤δ) (k : norm (v-w)≤e) :
    N x v≤N y w+ε := by
  have l := (a.upper x _ p).trans (scale 2 k)
  have u := (m y x w q p d).trans (join le_rfl (mul_le_mul_of_nonneg_left b pe))
  have h := (a.triangle x (v-w) w p).trans (join l u)
  rw [sub_add_cancel] at h
  exact h.trans_eq (by rw [←eq];ring)

include em in
theorem profile (a : Fibres G N R) (h : Arc u₀ v₀ R) :
    UniformSpeed (fun t => N (u₀ t) (v₀ t)) := by
  obtain ⟨M,p,b⟩ := speed_cap em h
  intro ε pe
  obtain ⟨e,q,z⟩ := divide_pos em (add_pos_of_pos_of_nonneg p (natural 2)) pe
  obtain ⟨δ,pd,m⟩ := a.continuous e q
  obtain ⟨w,pw,wd,we,_⟩ := smaller em pd q q
  obtain ⟨r,pr,l⟩ := h.2 1 w CutAtomCompletion.one_positive pw
  refine ⟨r,pr,?_⟩
  intro x y i j k t
  obtain ⟨u,v,_⟩ := l _ _ i j k t
  have x₀ := h.1 x i (j.trans k)
  have y₀ := h.1 y (i.trans j) k
  exact ⟨vary_speed a x₀ y₀ q.le z (b _ ⟨i.trans j,k⟩) m
    ((dsym _ _).trans_le (u.trans wd)) ((dsym _ _).trans_le (v.trans we)),
    vary_speed a y₀ x₀ q.le z (b _ ⟨i,j.trans k⟩) m (u.trans wd) (v.trans we)⟩

include em in
theorem length_exists (a : Fibres G N R) (h : Arc u₀ v₀ R) :
    ∃! b, Darboux (fun t => N (u₀ t) (v₀ t)) b :=
  integrable_speed em (profile em a h)

/-- A piecewise C¹ curve in the restricted coordinate balls. Every
arc is charged its actual integral. Endpoint curves are represented
relationally, without a choice of representatives. -/
inductive Piecewise (J : Set (Frame X n)) : X → X → C → Prop
  | stop (x : X) : Piecewise J x x 0
  | arc {f : Frame X n} {R : C} {G : Tangent n → Tangent n → Tangent n → C} {u v : C → Tangent n} {l : C} :
      f∈J → 12*R≤f.radius → 0<R → Fibres G f.speed R → Arc u v R →
      Darboux (fun t => f.speed (u t) (v t)) l → Piecewise J (f.put (u 0)) (f.put (u 1)) l
  | append {x y z : X} {l k : C} : Piecewise J x y l → Piecewise J y z k → Piecewise J x z (l+k)


include em in
theorem small_rules (m : MetricCharts J O) (j : f∈J) (w : 12*R≤f.radius) (p : 0<R) :
    Rules (Paths J) f.put f.get f.speed R := by
  have r : Radii f.radius 0 R 1 :=
    ⟨p,w,by rw [mul_zero,zero_mul];exact one,CutAtomCompletion.one_positive,le_rfl,
      by rw [mul_zero,zero_mul];exact one⟩
  exact to_rules em (coordinates em (m.system em) j) r

include em in
theorem Piecewise.budget (m : MetricCharts J O) (h : Piecewise J x y l) : Travel (Paths J) n x y l := by
  induction h with
  | stop x => exact .stop x
  | arc j w p g q i => exact .arc g (small_rules em m j w p) q i.2.2.1
  | append _ _ i j => exact .join i j

theorem Piecewise.lower (m : MetricCharts J O) (spec : HasDescriptions X) (con : Connected O)
    (h : Piecewise J x y l) : (distance em m spec con).dist x y≤l := by
  have s := m.surface em
  have a := s.routes em (m.operations em spec) con
  exact Travel.lower em a (s.separated em a) (h.budget em m)

include em in
theorem journey_integral (j : f∈J) (w : 12*R≤f.radius) (p : 0<R) (a : Fibres G f.speed R)
    {x y : E} (h : Journey f.speed R x y l) :
    ∃ b, Piecewise J (f.put x) (f.put y) b ∧ b≤l := by
  induction h with
  | stop => exact ⟨0,.stop _,le_rfl⟩
  | @via x y z l b i v q ih =>
    obtain ⟨d,k,hd⟩ := ih
    have y₀ : norm y≤12*R := by
      cases q with
      | via u _ _ => exact u
      | stop _ u => exact u
    have c := straight_arc em i y₀
    obtain ⟨t,e,_⟩ := length_exists em a c
    have r := Piecewise.arc j w p a c e
    rw [blend0,blend1] at r
    have t₀ : t≤l := (e.1 _ (.single (b:=l) le_rfl one le_rfl v)).trans_eq (by ring)
    exact ⟨_,.append r k,join t₀ hd⟩

theorem local_integrated (a : Routes (Paths J)) (b : SeparatedRoutes (Paths J)) (m : MetricCharts J O) (p : X) :
    ∃ ρ : C, 0<ρ ∧ ∀ x y, routeDist em a p x≤ρ → routeDist em a p y≤ρ →
      ∀ ε, 0<ε → ∃ c, Piecewise J x y c ∧ c≤routeDist em a x y+ε := by
  obtain ⟨F,jF,h⟩ := m.covers p
  obtain ⟨G,D,H,z⟩ := m.tensor F jF
  obtain ⟨K,w⟩ := z.regular em (m.patch _ jF).size
  obtain ⟨R,V,r⟩ := radii em w.radius w.bound
  have f := fibres em w (z.metric em) r
  have u := to_rules em (coordinates em (m.system em) jF) r
  have k := inner_coordinates em a b f u
  rw [h] at k
  refine ⟨_,(half_inside em (half_inside em r.size).1).1,?_⟩
  intro x y hx hy ε pe
  obtain ⟨i,ex⟩ := k x hx
  obtain ⟨j,ey⟩ := k y hy
  have ub := (polygonal_metric em a b f u (F.get x) (F.get y) (i.trans (le_add_of_nonneg_right r.size.le))
    ((subnorm _ _).trans (join j i))).2
  rw [ex,ey] at ub
  rcases em (∃ c, Piecewise J x y c ∧ c≤routeDist em a x y+ε) with v|v
  · exact v
  apply False.elim
  apply not_le_of_gt (lt_add_of_pos_right (routeDist em a x y) pe)
  apply ub
  intro t h
  obtain ⟨d₀,w,e₀⟩ := journey_integral em jF r.within r.size f h
  rw [ex,ey] at w
  rcases cut_le_total_of_em em (routeDist em a x y+ε) t with d|d
  · exact d
  exact (v ⟨d₀,w,e₀.trans d⟩).elim

include em in
theorem integrated_trip (a : Routes (Paths J)) (b : SeparatedRoutes (Paths J)) (m : MetricCharts J O)
    (h : Trip (Paths J) x y l) (pe : 0<ε) : ∃ t, Piecewise J x y t ∧ t≤l+ε := by
  obtain ⟨γ,q,rfl,rfl⟩ := h
  let P (t : C) := 0≤t ∧ t≤1 ∧ ∃ k, Piecewise J (γ 0) (γ t) k ∧ k≤t*(l+ε)
  have init : P 0 := ⟨le_rfl,one,0,.stop _,(zero_mul _).ge⟩
  have e : ∃ s, (∀ u, P u → u≤s) ∧ ∀ k, (∀ u, P u → u≤k) → s≤k :=
    ⟨_,cutSupOfBoundedEM_spec em P ⟨0,init⟩ ⟨1,fun _ m => m.2.1⟩⟩
  obtain ⟨s,ub,low⟩ := e
  have ps := ub _ init
  have s1 := low 1 (fun _ m => m.2.1)
  have hl := a.positive _ _ q
  obtain ⟨ρ,pr,h⟩ := local_integrated em a b m (γ s)
  obtain ⟨δ,pd,z⟩ := divide_pos em (add_pos_of_pos_of_nonneg CutAtomCompletion.one_positive hl) pr
  have local_bound (u v : C) (pu : 0≤u) (uv : u≤v) (v1 : v≤1) (o : v-u≤δ) :
      routeDist em a (γ u) (γ v)≤ρ := by
    apply ((a.glb em _ _).2 _ (a.restrict _ _ q u v pu uv v1)).trans
    rw [←z]
    exact calc_le (join (mul_le_mul_of_nonneg_right o hl) pd.le) (by ring)
  have step (u v : C) (pu : P u) (uv : u≤v) (v1 : v≤1)
      (i : routeDist em a (γ s) (γ u)≤ρ) (j : routeDist em a (γ s) (γ v)≤ρ) : P v := by
    rcases em (u=v) with rfl|ne
    · exact pu
    have pos := sub_pos.mpr (lt_of_le_of_ne uv ne)
    obtain ⟨t,f,p⟩ := h _ _ i j _ (CutScalars.product_positive em _ _ pos pe)
    obtain ⟨c,g,k⟩ := pu.2.2
    have v₀ := (a.glb em _ _).2 _ (a.restrict _ _ q u v pu.1 uv v1)
    exact ⟨pu.1.trans uv,v1,_,.append g f,(join k (p.trans (join v₀ le_rfl))).trans_eq (by ring)⟩
  have small : routeDist em a (γ s) (γ s)≤ρ :=
    (((pathMetric em a b).eq_zero_iff _ _).mpr rfl).trans_le pr.le
  obtain ⟨u,pu,ku⟩ := near_sup low em pd
  have last := step u s pu (ub u pu) s1 (((pathMetric em a b).symmetric _ _).trans_le
    (local_bound u s pu.1 (ub u pu) s1 ku)) small
  have eq : s=1 := by
    rcases cut_le_total_of_em em (1-s) δ with j|j
    · exact BracketedReal.le_antisymm s1 (ub 1 (step s 1 last s1 le_rfl small
        (local_bound _ _ ps s1 le_rfl j)))
    have w : s+δ≤1 := calc_le j (by ring)
    have l₀ : s≤s+δ := le_add_of_nonneg_right pd.le
    have g₀ := step s (s+δ) last l₀ w small (local_bound _ _ ps l₀ w (by rw [add_sub_cancel_left]))
    exact ((not_le_of_gt (lt_add_of_pos_right s pd)) (ub _ g₀)).elim
  rw [eq] at last
  obtain ⟨r,t,k⟩ := last.2.2
  exact ⟨r,t,k.trans_eq (one_mul _)⟩

def DarbouxDistance (d : DistanceData C X) (J : Set (Frame X n)) : Prop :=
  ∀ p q, (∀ t, Piecewise J p q t → d.dist p q≤t) ∧
    (∀ ε : C, 0<ε → ∃ t, Piecewise J p q t ∧ t≤d.dist p q+ε) ∧
    ∀ k, (∀ t, Piecewise J p q t → k≤t) → k≤d.dist p q

theorem integrated_metric (a : Routes (Paths J)) (b : SeparatedRoutes (Paths J)) (m : MetricCharts J O) :
    DarbouxDistance (pathMetric em a b) J := by
  intro p q
  have near (ε : C) (pe : 0<ε) :
      ∃ t, Piecewise J p q t ∧ t≤routeDist em a p q+ε := by
    have k := (half_inside em pe).1
    obtain ⟨l,v,h⟩ := a.near em p q k
    obtain ⟨t,g,j⟩ := integrated_trip em a b m v k
    exact ⟨t,g,j.trans ((join h le_rfl).trans_eq (by rw [_root_.add_assoc,cutHalf_mul_add_self]))⟩
  refine ⟨fun _ t => Travel.lower em a b (Piecewise.budget em m t),near,?_⟩
  intro k h
  apply BracketedReal.le_of_forall_le_add_ofBase
  intro q₀ pq
  obtain ⟨t,v,j⟩ := near _ (positive_gap pq)
  exact (h _ v).trans j


theorem by_integrals (m : MetricCharts J O) (spec : HasDescriptions X) (con : Connected O) :
    DarbouxDistance (distance em m spec con) J := by
  have a := (m.surface em).routes em (m.operations em spec) con
  exact integrated_metric em a ((m.surface em).separated em a) m

end CoordinateAtlas
end PhiMeans.ChoiceFree.PHI1.Hausdorff
