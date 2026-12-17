module
public import PHI1Paper.GateArticle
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




namespace AtlasConstruction
open CoordinateAtlas Energy CutEuclidean Track LocalFlow LengthConverse
set_option maxHeartbeats 4900000
set_option maxRecDepth 8200
variable {n : ℕ} {p q : X} {r s t u h l k δ σ τ ε : C}
local notation "E" => Tangent n

variable {F B : LocalChart X n} {O : Set X → Prop}
  {S : X → X} {x₀ y₀ : Tangent n} {T U : Tangent n ≃ₗ[C] Tangent n} {R r₁ : C}

variable {J : Set (LocalChart X n)} {v z : Tangent n}

variable {u₀ v₀ : C → Tangent n} {G : Tangent n → Tangent n → Tangent n → C}
  {N : Tangent n → Tangent n → C} {γ : C → X}

variable {f : Frame X n}

/-- Derivatives of all positive orders on the closed parameter
interval, with the same relative endpoint convention as COne. -/
def SmoothArc (u v : C → E) :=
  COne u v ∧ ∃ W : ℕ → C → E, W 0=v ∧ ∀ i, COne (W i) (W (i+1))

inductive SmoothLength (J : Set (LocalChart X n)) : X → X → C → Prop
  | stop (x : X) : SmoothLength J x x 0
  | arc {F : LocalChart X n} {u v : C → Tangent n} {l : C} :
      F∈J → (∀ t, UnitTime t → u t∈F.region) → SmoothArc u v →
      Darboux (fun t => F.speed (u t) (v t)) l → SmoothLength J (F.put (u 0)) (F.put (u 1)) l
  | append {x y z : X} {l k : C} : SmoothLength J x y l → SmoothLength J y z k → SmoothLength J x z (l+k)

/-- Segments in the original coordinates, with their integrated
tensor lengths. A segment must stay in its chart. -/
inductive Chords (J : Set (LocalChart X n)) : X → X → C → Prop
  | stop (x : X) : Chords J x x 0
  | line {F : LocalChart X n} {u v : Tangent n} {l : C} :
      F∈J → (∀ t, UnitTime t → blend u v t∈F.region) →
      Darboux (fun t => F.speed (blend u v t) (v-u)) l → Chords J (F.put u) (F.put v) l
  | append {x y z : X} {l k : C} : Chords J x y l → Chords J y z k → Chords J x z (l+k)

theorem SmoothLength.forget (h : SmoothLength J x y l) : Length J x y l := by
  induction h with
  | stop => exact .constant _
  | arc i j a k => exact .arc i j a.1 k
  | append _ _ i j => exact .chain i j

theorem constant_curve (v : E) : COne (fun _ => v) (fun _ => 0) := by
  intro t _ ε p
  refine ⟨ε,p,?_⟩
  intro s _ _
  rw [sub_self,sub_self,smul_zero,sub_self,(norm_eq_zero_iff _).mpr rfl]
  exact ⟨p.le,p.le,mul_nonneg (cutDistanceData.nonnegative _ _) p.le⟩

include em in
theorem smooth_line (x y : E) : SmoothArc (blend x y) (fun _ => y-x) := by
  let W : ℕ → C → E
    | 0 => fun _ => y-x
    | _+1 => fun _ => 0
  refine ⟨?_,W,rfl,?_⟩
  · intro t _ ε p
    obtain ⟨δ,q,k⟩ := shrink_time em (y-x) p
    refine ⟨δ,q,?_⟩
    intro s _ i
    rw [show blend x y s-blend x y t=(s-t) • (y-x) by unfold blend;module,
      sub_self,sub_self,(norm_eq_zero_iff _).mpr rfl,norm_smul]
    exact ⟨k _ i,p.le,mul_nonneg (cutDistanceData.nonnegative _ _) p.le⟩
  intro i
  cases i with
  | zero => exact constant_curve _
  | succ => exact constant_curve _

include em in
theorem Chords.smooth (h : Chords J x y l) : SmoothLength J x y l := by
  induction h with
  | stop => exact .stop _
  | append _ _ i j => exact .append i j
  | @line F u v l j i a =>
    have r := SmoothLength.arc j i (smooth_line em u v) a
    rwa [blend0,blend1] at r

theorem shift_blend (x : E) (T : Tangent n ≃ₗ[C] Tangent n) (v z : E) (s : C) :
    blend (shift x T v) (shift x T z) s=shift x T (blend v z s) := by
  unfold blend shift
  rw [map_add,map_smul,map_smul]
  module

theorem as_chord {u v : E} (j : f∈orthogonalCharts J) (w : 12*R≤f.radius)
    (c : Arc (blend u v) (fun _ => v-u) R)
    (e : Darboux (fun t => f.speed (blend u v t) (v-u)) l) :
    Chords J (f.put (blend u v 0)) (f.put (blend u v 1)) l := by
  obtain ⟨F,i,x,T,r,k,rfl⟩ := j
  rw [blend0,blend1]
  apply Chords.line (u:=shift x T u) (v:=shift x T v) i
  · intro t a
    rw [shift_blend]
    exact k.inside _ ((c.1 _ a.1 a.2).trans w)
  simp only [shift_blend,shift_sub]
  exact e

/- This strengthens the approximation argument of AtlasArc. The
intermediate paths consist solely of affine-coordinate pieces. -/
include em in
theorem chord_journey (j : f∈orthogonalCharts J) (w : 12*R≤f.radius) (a : Fibres G f.speed R)
    {x y : E} (h : Journey f.speed R x y l) :
    ∃ b, Chords J (f.put x) (f.put y) b ∧ b≤l := by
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
    have r := as_chord j w c e
    rw [blend0,blend1] at r
    have t₀ : t≤l := (e.1 _ (.single (b:=l) le_rfl one le_rfl v)).trans_eq (by ring)
    exact ⟨_,.append r k,join t₀ hd⟩

theorem local_chords (a : Routes (Paths (orthogonalCharts J))) (b : SeparatedRoutes (Paths (orthogonalCharts J))) (m : MetricCharts (orthogonalCharts J) O) (p : X) :
    ∃ ρ : C, 0<ρ ∧ ∀ x y, routeDist em a p x≤ρ → routeDist em a p y≤ρ →
      ∀ ε, 0<ε → ∃ c, Chords J x y c ∧ c≤routeDist em a x y+ε := by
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
  rcases em (∃ c, Chords J x y c ∧ c≤routeDist em a x y+ε) with v|v
  · exact v
  apply False.elim
  apply not_le_of_gt (lt_add_of_pos_right (routeDist em a x y) pe)
  apply ub
  intro t h
  obtain ⟨d₀,w,e₀⟩ := chord_journey em jF r.within f h
  rw [ex,ey] at w
  rcases cut_le_total_of_em em (routeDist em a x y+ε) t with d|d
  · exact d
  exact (v ⟨d₀,w,e₀.trans d⟩).elim

include em in
theorem chord_trip (a : Routes (Paths (orthogonalCharts J))) (b : SeparatedRoutes (Paths (orthogonalCharts J))) (m : MetricCharts (orthogonalCharts J) O)
    (h : Trip (Paths (orthogonalCharts J)) x y l) (pe : 0<ε) : ∃ t, Chords J x y t ∧ t≤l+ε := by
  obtain ⟨γ,q,rfl,rfl⟩ := h
  let P (t : C) := 0≤t ∧ t≤1 ∧ ∃ k, Chords J (γ 0) (γ t) k ∧ k≤t*(l+ε)
  have init : P 0 := ⟨le_rfl,one,0,.stop _,(zero_mul _).ge⟩
  have e : ∃ s, (∀ u, P u → u≤s) ∧ ∀ k, (∀ u, P u → u≤k) → s≤k :=
    ⟨_,cutSupOfBoundedEM_spec em P ⟨0,init⟩ ⟨1,fun _ m => m.2.1⟩⟩
  obtain ⟨s,ub,low⟩ := e
  have ps := ub _ init
  have s1 := low 1 (fun _ m => m.2.1)
  have hl := a.positive _ _ q
  obtain ⟨ρ,pr,h⟩ := local_chords em a b m (γ s)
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


variable {Y : Type} {Z : Set (Set Y)} [TopologicalSpace (↥Z)]
  {J₀ : Set (LocalChart (↥Z) n)}

theorem Riemannian.chords (a : Riemannian J₀) (x y : ↥Z) (pe : 0<ε) :
    ∃ t, Chords J₀ x y t ∧ t≤(a.canonical em).dist x y+ε := by
  have m := (a.atlas em).normal em
  have r := (m.surface em).routes em (m.operations em (subtype_descriptions (set_descriptions Y) Z)) a.connect
  have k := (half_inside em pe).1
  obtain ⟨l,v,h⟩ := r.near em x y k
  obtain ⟨t,g,j⟩ := chord_trip em r ((m.surface em).separated em r) m v k
  exact ⟨t,g,j.trans ((join h le_rfl).trans_eq (by rw [_root_.add_assoc,cutHalf_mul_add_self];rfl))⟩

def IsLengthInfimum (d : DistanceData C X) (A : X → X → C → Prop) :=
  ∀ x y, (∀ l, A x y l → d.dist x y≤l) ∧ (∀ ε : C, 0<ε → ∃ t, A x y t ∧ t≤d.dist x y+ε) ∧
    ∀ m, (∀ l, A x y l → m≤l) → m≤d.dist x y

theorem Riemannian.intermediate (a : Riemannian J₀) {A : ↥Z → ↥Z → C → Prop}
    (lo : ∀ x y l, Chords J₀ x y l → A x y l) (hi : ∀ x y l, A x y l → Length J₀ x y l) :
    IsLengthInfimum (a.canonical em) A := by
  intro x y
  have near (ε : C) (p : 0<ε) : ∃ t, A x y t ∧ t≤(a.canonical em).dist x y+ε := by
    obtain ⟨b,k,j⟩ := a.chords em x y p
    exact ⟨b,lo _ _ _ k,j⟩
  refine ⟨fun l t => ((a.path_distance em).1 x y).1 l (hi _ _ _ t),near,?_⟩
  intro m b
  apply BracketedReal.le_of_forall_le_add_ofBase
  intro z p
  obtain ⟨l,t,k⟩ := near _ (positive_gap p)
  exact (b _ t).trans k

theorem Riemannian.smooth_distance (a : Riemannian J₀) :
    let d := a.canonical em
    IsLengthInfimum d (Chords J₀) ∧ IsLengthInfimum d (SmoothLength J₀) ∧
    IsLengthInfimum d (Length J₀) :=
  ⟨a.intermediate em (fun _ _ _ h => h) (fun _ _ _ h => (h.smooth em).forget),
    a.intermediate em (fun _ _ _ h => h.smooth em) (fun _ _ _ h => h.forget),
    a.intermediate em (fun _ _ _ h => (h.smooth em).forget) (fun _ _ _ h => h)⟩

end AtlasConstruction
end PhiMeans.ChoiceFree.PHI1.Hausdorff
