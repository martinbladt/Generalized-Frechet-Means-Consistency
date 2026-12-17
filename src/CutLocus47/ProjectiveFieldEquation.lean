module
public import CutLocus47.ProjectiveVariation
@[expose] public noncomputable section

/- Source CutLocus/ProjectiveCommutator.lean -/
namespace CutLocus47.ProjectiveNoChoice.Curvature
open Calculus Ambient Affine Scalar Reciprocal Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace

variable {A : Type} [Ring A]
def tensor (x y z : A) := comm (comm x y) z
def bend (p x y : A) := comm (comm x p) y
theorem switch (x y : A) : comm x y = -comm y x := by rw [comm,comm,neg_sub]
theorem c_self (x : A) : comm x x = 0 := sub_self _
theorem c_zero (x : A) : comm x 0 = 0 := by rw [comm,mul_zero,zero_mul,sub_self]
theorem zero_c (x : A) : comm 0 x = 0 := by rw [switch,c_zero,neg_zero]
theorem c_add (x y z : A) : comm x (y+z) = comm x y + comm x z := by
  rw [comm,comm,comm,mul_add,add_mul,add_sub_add_comm]
theorem add_c (x y z : A) : comm (x+y) z = comm x z + comm y z := by
  rw [comm,comm,comm,mul_add,add_mul,add_sub_add_comm]
theorem c_sub (x y z : A) : comm x (y-z) = comm x y - comm x z := by
  rw [comm,comm,comm,mul_sub,sub_mul,sub_sub_sub_comm]
theorem sub_c (x y z : A) : comm (x-y) z = comm x z - comm y z := by
  rw [comm,comm,comm,mul_sub,sub_mul,sub_sub_sub_comm]
theorem c_neg (x y : A) : comm x (-y) = -comm x y := by
  rw [comm,comm,mul_neg,neg_mul,neg_sub_neg,neg_sub]
theorem neg_c (x y : A) : comm (-x) y = -comm x y := by
  rw [comm,comm,mul_neg,neg_mul,neg_sub_neg,neg_sub]
theorem c_scale {R : Type} [CommRing R] [Algebra R A] (r : R) (x y : A) :
    comm x (r • y) = r • comm x y := by rw [comm,comm,mul_smul_comm,smul_mul_assoc,smul_sub]
theorem scale_c {R : Type} [CommRing R] [Algebra R A] (r : R) (x y : A) :
    comm (r • x) y = r • comm x y := by rw [comm,comm,mul_smul_comm,smul_mul_assoc,smul_sub]
theorem lie (x y z : A) : comm x (comm y z) = comm (comm x y) z + comm y (comm x z) := by
  simp only [comm,mul_sub,sub_mul,mul_assoc];abel
theorem bianchi (x y z : A) : tensor x y z + tensor y z x + tensor z x y = 0 := by
  simp only [tensor,comm,mul_sub,sub_mul,mul_assoc];abel

variable [StarRing A] {p x y z u : A}

theorem skew (hx : star x = x) (hy : star y = y) : star (comm x y) = -comm x y := by
  rw [comm,star_diff,star_mul,star_mul,hx,hy,neg_sub]

theorem herm_comm (hx : star x = -x) (hy : star y = y) : star (comm x y) = comm x y := by
  rw [comm,star_diff,star_mul,star_mul,hx,hy,neg_mul,mul_neg,neg_sub_neg]

theorem orbit_tangent (hp : Projector p) (hx : star x = -x) : Tangent p (comm x p) := by
  refine ⟨herm_comm hx hp.herm,?_⟩
  rw [add_comm,← comm_prod,hp.idem]

theorem off_twice (hp : Projector p) (x : A) : comm (comm x p) p = off p x := by
  simp only [comm,off,mul_sub,sub_mul,mul_assoc,hp.idem]
  rw [← mul_assoc p p x,hp.idem];abel

theorem even_product (hx : p*x+x*p=x) (hy : p*y+y*p=y) : p*(x*y) = x*y*p := by
  rw [← mul_assoc,eq_sub_of_add_eq hx,sub_mul,mul_assoc,eq_sub_of_add_eq hy,
    mul_sub,sub_sub_cancel,← mul_assoc]

theorem even_comm (hx : p*x+x*p=x) (hy : p*y+y*p=y) : p*comm x y = comm x y*p := by
  rw [comm,mul_sub,sub_mul,even_product hx hy,even_product hy hx]

theorem bend_normal (hp : Projector p) (_hx : Tangent p x) (hy : Tangent p y) :
    p*bend p x y = bend p x y*p := by
  apply even_comm _ hy.lin
  rw [add_comm,← comm_prod,hp.idem]

theorem twist (hp : Projector p) (hx : Tangent p x) (hy : Tangent p y) :
    comm (comm x p) (comm y p) = comm y x := by
  rw [lie,comm_recover hp hx,show comm (comm (comm x p) y) p = 0 from
    sub_eq_zero.mpr (bend_normal hp hx hy).symm,zero_add]

theorem tangent_tensor (hx : Tangent p x) (hy : Tangent p y) (hz : Tangent p z) :
    Tangent p (tensor x y z) := by
  refine ⟨herm_comm (skew hx.herm hy.herm) hz.herm,?_⟩
  have he : comm (comm x y) p = 0 := sub_eq_zero.mpr (even_comm hx.lin hy.lin).symm
  have h := congrArg (comm (comm x y)) hz.lin
  rw [c_add,comm_prod,comm_prod,he,zero_mul,mul_zero,zero_add,add_zero] at h
  exact h

theorem normal_part (hp : Projector p) (hx : Tangent p x) (hy : Tangent p y)
    (hu : star u = u) (hd : p*u+u*p+(x*y+y*x) = u) :
    off p u = u - bend p x y := by
  have hb := (extendJet hp hy).diff x hx
  change p*bend p x y + bend p x y*p + (x*y+y*x) = bend p x y at hb
  have ht : Tangent p (u-bend p x y) := by
    refine ⟨by rw [star_diff,hu,show star (bend p x y) = bend p x y from
      herm_comm (skew hx.herm hp.herm) hy.herm],?_⟩
    rw [mul_sub,sub_mul,sub_add_sub_comm]
    exact (show p*u+u*p-(p*bend p x y+bend p x y*p) =
      (p*u+u*p+(x*y+y*x))-(p*bend p x y+bend p x y*p+(x*y+y*x)) by abel).trans (by rw [hd,hb])
  have h := off_fixed hp ht
  rwa [off_sub,(off_zero_iff hp _).mpr (bend_normal hp hx hy),sub_zero] at h

theorem bend_self (_hp : Projector p) (hx : Tangent p x) (hy : Tangent p y) :
    bend p x y = bend p y x := by
  have he : comm (comm x y) p = 0 := sub_eq_zero.mpr (even_comm hx.lin hy.lin).symm
  rw [bend,bend,switch _ y,lie,switch y x,neg_c,he,neg_zero,zero_add,switch x,neg_neg]

theorem ad_pair {T : Type} [AddCommGroup T] (G : Pairing A T) (x y z : A) :
    G.g (comm x y) z = G.g y (comm (star x) z) := by
  rw [comm,map_diff,AddMonoidHom.sub_apply,G.left,G.right,comm,map_diff]

theorem gauss_pair {T : Type} [AddCommGroup T] (G : Pairing A T) (hv : star y = y) (x z : A) :
    G.g (tensor x y y) z = G.g (comm x y) (comm z y) := by
  rw [tensor,switch _ y,map_neg,AddMonoidHom.neg_apply,ad_pair,hv,switch y z,map_neg,neg_neg]

end CutLocus47.ProjectiveNoChoice.Curvature

/- Source CutLocus/ProjectiveSecond.lean -/
namespace CutLocus47.ProjectiveNoChoice.Curvature
open Calculus Ambient Affine Scalar Reciprocal Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]

variable {E : Type} [AddCommGroup E] [Module R E] [TopologicalSpace E] [PathActions R E]
  {F : Type} [Ring F] [Algebra R F] [TopologicalSpace F] [PathActions R F] [Separated F]
  {L : Type} {f : E → F} {d : E → E → F}

theorem pair_actions {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]
    [TopologicalSpace X] [TopologicalSpace Y] [PathActions R X] [PathActions R Y] :
    PathActions R (X × Y) := by
  have h1 {z : R → X × Y} (h : ContinuousAt z 0) : ContinuousAt (fun t => (z t).1) 0 :=
    at_comp (g := Prod.fst) (at_of_cont continuous_product_fst _) h
  have h2 {z : R → X × Y} (h : ContinuousAt z 0) : ContinuousAt (fun t => (z t).2) 0 :=
    at_comp (g := Prod.snd) (at_of_cont continuous_product_snd _) h
  constructor
  · intro _ _ h k
    exact Jacobi.pair_at (PathActions.plus (h1 h) (h1 k)) (PathActions.plus (h2 h) (h2 k))
  · intro _ _ h k
    exact Jacobi.pair_at (PathActions.scale h (h1 k)) (PathActions.scale h (h2 k))

theorem pair_slope {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]
    [TopologicalSpace X] [TopologicalSpace Y] {a : R → X} {b : R → Y} {u : X} {v : Y}
    (ha : Slope a u) (hb : Slope b v) : Slope (fun t => (a t,b t)) (u,v) := by
  obtain ⟨g,hg,rfl,eg⟩ := ha
  obtain ⟨k,hk,rfl,ek⟩ := hb
  exact ⟨_,Jacobi.pair_at hg hk,rfl,fun t => Prod.ext (eg t) (ek t)⟩

/-- A differentiable divided difference representing the already specified
first derivative. Finite assembly takes place entirely inside Prop. -/
theorem second (A : Axes R F L) (hf : SmoothMap A f) (hd : Differential R Set.univ f d) :
    ∃ (q : E × E × R → F), ∃ j, Differential R Set.univ q j ∧
      (∀ x v, q (x,v,0) = d x v) ∧ ∀ x v t, f (x+t • v) = f x + t • q (x,v,t) := by
  let : ClusterZero R := cluster
  obtain ⟨a,ha⟩ := A.collect (fun l (p : E × E × R → R) =>
    Extends Set.univ (fun x => A.read l (f x)) p ∧ Calculus.C 1 Set.univ p) (by
      intro l
      obtain ⟨_,p,h,_,k⟩ := unpack (hf l 2)
      exact ⟨p,h,k⟩)
  let q := fun z => A.fill (fun l => a l z)
  have e (z : E × E × R) (l : L) : A.read l (q z) = a l z := A.decode _ l
  have hc (z) : ContinuousAt q z := by
    apply A.cont
    intro l
    simp only [e]
    exact at_of_cont (unpack (ha l).2).1 _
  obtain ⟨b,hb⟩ := A.collect (fun l (p : (E × E × R) × (E × E × R) × R → R) =>
    Extends Set.univ (a l) p ∧ LinearAtZero Set.univ p ∧ Calculus.C 0 Set.univ p) (by
      intro l
      exact (unpack (ha l).2).2)
  let Q := fun z => A.fill (fun l => b l z)
  have eq (z) (l : L) : A.read l (Q z) = b l z := A.decode _ l
  have step (x v : E) (t : R) : f (x+t • v) = f x + t • q (x,v,t) := by
    apply A.separate
    intro l
    rw [A.plus,A.scale,e]
    exact (ha l).1 _ _ _ ⟨trivial,trivial⟩
  refine ⟨q, fun x v => Q (x,v,0),⟨?_,?_,Q,?_,fun _ _ _ => rfl,?_⟩,?_,step⟩
  · intro x _ v w
    apply A.separate
    intro l
    rw [A.plus,eq,eq,eq]
    exact ((hb l).2.1 x trivial).1 v w
  · intro x _ t v
    apply A.separate
    intro l
    rw [A.scale,eq,eq]
    exact ((hb l).2.1 x trivial).2 t v
  · intro z _
    apply A.cont
    intro l
    simp only [eq]
    exact (hb l).2.2 z trivial
  · intro x v t _
    apply A.separate
    intro l
    rw [A.plus,A.scale,e,e,eq]
    exact (hb l).1 _ _ _ ⟨trivial,trivial⟩
  · intro x v
    have h : Slope (fun t : R => f (x+t • v)) (q (x,v,0)) := by
      have ht : ContinuousAt (fun t : R => (x,v,t)) 0 := Jacobi.pair_at const_cont
        (Jacobi.pair_at const_cont self_cont)
      refine ⟨_,at_comp (g := q) (f := fun t => (x,v,t)) (hc _) ht,rfl,?_⟩
      intro t
      simpa only [zero_smul,add_zero] using step x v t
    simpa only [zero_smul,add_zero] using h.unique (hd.curve (straight x v) univ_mem)

end CutLocus47.ProjectiveNoChoice.Curvature

/- Source CutLocus/ProjectiveSchwarz.lean -/
namespace CutLocus47.ProjectiveNoChoice.Curvature
open Calculus Ambient Affine Scalar Reciprocal Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {E : Type} [AddCommGroup E] [Module R E] [TopologicalSpace E] [PathActions R E]
  {F : Type} [Ring F] [Algebra R F] [TopologicalSpace F] [PathActions R F] [Separated F]
  {L : Type} {f : E → F} {d : E → E → F}

theorem rectangle {q : E × E × R → F}
    (step : ∀ x v t, f (x+t • v) = f x + t • q (x,v,t)) (x u v : E) (t : R) :
    q (x+t • u,v,t) - q (x,v,t) = q (x+t • v,u,t) - q (x,u,t) := by
  rcases EqCases.split t 0 with ht|ht
  · simp only [ht,zero_smul,add_zero,sub_self]
  have h := congrArg f (add_right_comm x (t • u) (t • v))
  rw [step,step x,step (x+t • v),step x] at h
  apply cancel_scale ht
  rw [smul_sub,smul_sub]
  apply sub_eq_sub_iff_add_eq_add.mpr
  rw [add_assoc,add_assoc] at h
  exact (add_comm _ _).trans ((add_left_cancel h).trans (add_comm _ _))

/-- Mixed increments over the same square give symmetry at the diagonal,
without exchanging two iterated limits. The final assertion is the rule for
differentiating a first differential in a moving direction. -/
theorem schwarz (A : Axes R F L) (hf : SmoothMap A f) (hd : Differential R Set.univ f d)
    (x : E) : ∃ H : E → E → F, (∀ u v, H u v = H v u) ∧
      ∀ u (b : R → E) w, Slope b w →
        Slope (fun t => d (x+t • u) (b t)) (H u (b 0) + d x w) := by
  let : ClusterZero R := cluster
  let : PathActions R R := scalar_actions
  let : PathActions R (E × R) := pair_actions
  let : PathActions R (E × E × R) := pair_actions
  obtain ⟨q,j,hj,eq,step⟩ := second A hf hd
  let H := fun u v : E => j (x,v,0) (u,0,0)
  have slope (u v : E) : Slope (fun t : R => q (x+t • u,v,t)-q (x,v,t)) (H u v) := by
    have h := hj.curve (pair_slope (straight x u) (pair_slope (slope_const R v) slope_id)) univ_mem
    have k := hj.curve (pair_slope (slope_const R x) (pair_slope (slope_const R v) slope_id)) univ_mem
    have e : j (x,v,0) (u,0,1) = H u v + j (x,v,0) (0,0,1) := by
      simpa only [Prod.mk_add_mk,add_zero,zero_add] using hj.add (x,v,0) trivial (u,0,0) (0,0,1)
    simpa only [zero_smul,add_zero,e,add_sub_cancel_right] using h.diff k
  refine ⟨H,?_,?_⟩
  · intro u v
    have he := slope u v
    simp only [rectangle step x u v] at he
    exact he.unique (slope v u)
  · intro u b w hb
    have h := hj.curve (pair_slope (straight x u) (pair_slope hb (slope_const R (0:R)))) univ_mem
    have k := hj.curve (pair_slope (slope_const R x) (pair_slope (straight (b 0) w)
      (slope_const R (0:R)))) univ_mem
    have k' : Slope (fun t : R => d x (b 0) + t • d x w) (j (x,b 0,0) (0,w,0)) := by
      simpa only [zero_smul,add_zero,eq,hd.add _ trivial,hd.scale _ trivial] using k
    have e := k'.unique (straight (d x (b 0)) (d x w))
    have h' : j (x,b 0,0) (u,w,0) = H u (b 0) + d x w := by
      rw [← e]
      simpa only [Prod.mk_add_mk,add_zero,zero_add] using hj.add (x,b 0,0) trivial (u,0,0) (0,w,0)
    simpa only [zero_smul,add_zero,eq,h'] using h

end CutLocus47.ProjectiveNoChoice.Curvature

/- Source CutLocus/ProjectiveFlat.lean -/
namespace CutLocus47.ProjectiveNoChoice.Curvature
open Calculus Ambient Affine Scalar Reciprocal Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
  [Collect J] [Listing J] [DecidableEq J] [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
local notation "Base" => image n K R
local notation "Sec" => Fields.Section B n
local notation "E₀" => Model n J R

open Fields
attribute [local instance 2150] modelSpace
variable {i : Fin (n+1)}
  {d : Model n J R → Model n J R → Mat (Fin (n+1)) K}
  {r : Mat (Fin (n+1)) K → Mat (Fin (n+1)) K → Model n J R}

def coord (i : I) (r : M → M → E₀) (Y : Sec) (x : E₀) := r (embed B i x) (Y.val (embed B i x))

theorem coord_slope (H : ChartDerivative B i d r) (Y : Sec) (x u : E₀) :
    ∃ w, Slope (fun t : R => coord B i r Y (x+t • u)) w := by
  let : PathActions R E₀ := model_actions
  have hr (v : M) : SmoothMap (modelAxes R J n) (fun x => r (embed B i x) v) := by
    intro k
    exact (Regular.comp_reg (matAxes B n) (H.inverse_regular v k) (embed B i)
      (fun l => embed_reg B i l.1 l.2.1 l.2.2) (fun _ _ => param_pos D i _)).smooth
  have ha := smooth_apply (matAxes B n) (modelAxes R J n) (fun x v => r (embed B i x) v)
    (fun _ => H.pull.add _ (param_pos D i _)) (fun _ => H.pull.scale _ (param_pos D i _))
    hr _ (Y.property.2 i)
  obtain ⟨_,he,_⟩ := SmoothMap.differentiates _ ha
  exact ⟨_,he.curve (straight x u) univ_mem⟩

theorem coord_id (H : ChartDerivative B i d r) (Y : Sec) (x : E₀) :
    d x (coord B i r Y x) = Y.val (embed B i x) :=
  H.right x _ (Y.property.1 _ (param_mem D i _))

def pathAt (X : Sec) (p : M) (z : R → M) :=
  z 0 = p ∧ Slope z (X.val p) ∧ ∀ t, z t ∈ Base

theorem coord_path (H : ChartDerivative B i d r) (X : Sec) (x : E₀) :
    pathAt B X (embed B i x) (fun t : R => embed B i (x+t • coord B i r X x)) := by
  have h := embed_line H.push x (coord B i r X x)
  rw [coord_id B H] at h
  exact ⟨by simp only [zero_smul,add_zero],h,fun _ => param_mem D i _⟩

def ambientD (Y Z : Sec) (p : M) := velocity B Z.val p (Y.val p)

/-- Flatness of the ambient derivative on arbitrary smooth sections, tested
on two chart curves. The chart directions themselves vary with the point. -/
theorem flat_chart (H : ChartDerivative B i d r) (X Y Z : Sec) (x : E₀) :
    ∃ a b : M,
      Slope (fun t : R => ambientD B Y Z (embed B i (x+t • coord B i r X x))) a ∧
      Slope (fun t : R => ambientD B X Z (embed B i (x+t • coord B i r Y x))) b ∧
      a-b = velocity B Z.val (embed B i x) (bracket B X Y (embed B i x)) := by
  let : ClusterZero R := cluster
  let : PathActions R E₀ := model_actions
  let u := coord B i r X x
  let v := coord B i r Y x
  obtain ⟨k,hk⟩ := coord_slope B H Y x u
  obtain ⟨l,hl⟩ := coord_slope B H X x v
  obtain ⟨P,hP,dp⟩ := schwarz (matAxes B n) (smooth_embed B i) H.push x
  obtain ⟨e,he,_⟩ := SmoothMap.differentiates _ (Z.property.2 i)
  obtain ⟨Q,hQ,dq⟩ := schwarz (matAxes B n) (Z.property.2 i) he x
  have ha := coord_path B H X x
  have hb := coord_path B H Y x
  have hv := velocity_response (p := embed B i x) B (param_mem D i (coefficients B x)) (X.property.1 _ (param_mem D i (coefficients B x))) Y _ ha.1 ha.2.1 ha.2.2
  have hw := velocity_response (p := embed B i x) B (param_mem D i (coefficients B x)) (Y.property.1 _ (param_mem D i (coefficients B x))) X _ hb.1 hb.2.1 hb.2.2
  have hp := dp u _ _ hk
  have hq := dp v _ _ hl
  simp only [zero_smul,add_zero,coord_id B H] at hp hq
  have hbr : bracket B X Y (embed B i x) = d x (k-l) := by
    unfold bracket
    rw [hv.unique hp,hw.unique hq]
    change P u v + d x k - (P v u + d x l) = _
    have hh := H.push.add x trivial (k-l) l
    rw [sub_add_cancel] at hh
    rw [hP,hh];abel
  have eq (y : E₀) (W : Sec) : ambientD B W Z (embed B i y) = e y (coord B i r W y) :=
    in_chart B H he y (W.property.1 _ (param_mem D i _))
  have hs := dq u _ _ hk
  have ht := dq v _ _ hl
  simp only [zero_smul,add_zero] at hs ht
  simp only [eq]
  refine ⟨_,_,hs,ht,?_⟩
  rw [in_chart B H he x (show Tangent (embed B i x) (bracket B X Y (embed B i x)) from
    (bracket_section B X Y).1 _ (param_mem D i (coefficients B x))),hbr,H.left]
  change Q u v + e x k - (Q v u + e x l) = _
  have hh := he.add x trivial (k-l) l
  rw [sub_add_cancel] at hh
  rw [hQ,hh];abel

end CutLocus47.ProjectiveNoChoice.Curvature

/- Source CutLocus/ProjectiveCurvature.lean -/
namespace CutLocus47.ProjectiveNoChoice.Curvature
open Calculus Ambient Affine Scalar Reciprocal Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
  [Collect J] [Listing J] [DecidableEq J] [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
local notation "Base" => image n K R
local notation "Sec" => Fields.Section B n
local notation "E₀" => Model n J R

open Fields
attribute [local instance 2150] modelSpace

def covField (X Y : Sec) : Sec := ⟨cov B X.val Y.val,cov_section B X Y⟩
def bracketField (X Y : Sec) : Sec := ⟨bracket B X Y,bracket_section B X Y⟩

/-- Sign convention R(X,Y)Z = ∇X ∇Y Z - ∇Y ∇X Z - ∇[X,Y] Z. -/
def curvature (X Y Z : Sec) (p : Base) :=
  connection B X (covField B Y Z) p - connection B Y (covField B X Z) p -
    connection B (bracketField B X Y) Z p

theorem cov_eq (X Y : Sec) {p : M} (hp : p ∈ Base) :
    cov B X.val Y.val p = ambientD B X Y p - bend p (X.val p) (Y.val p) := by
  let j := jet B Y ⟨p,hp⟩
  have hx := X.property.1 p hp
  exact normal_part (projector hp) hx j.tan (j.herm _ hx) (j.diff _ hx)

theorem slope_comm {f g : R → M} {x y : M} (hx : Slope f x) (hy : Slope g y) :
    Slope (fun t => comm (f t) (g t)) (comm x (g 0) + comm (f 0) y) := by
  have h := (hx.product hy).diff (hy.product hx)
  rw [show x*g 0 + f 0*y - (y*f 0 + g 0*x) = comm x (g 0)+comm (f 0) y by unfold comm;abel] at h
  exact h

def iter {A : Type} [Ring A] (p x y z dy zx zy a : A) :=
  a - (comm (comm dy p + comm y x) z + comm (comm y p) zx) -
    comm (comm x p) (zy - comm (comm y p) z)

theorem cov_twice (X Y Z : Sec) {p a : M} (hp : p ∈ Base)
    {g : R → M} (hg : pathAt B X p g)
    (ha : Slope (fun t => ambientD B Y Z (g t)) a) :
    cov B X.val (covField B Y Z).val p =
    iter p (X.val p) (Y.val p) (Z.val p) (ambientD B X Y p) (ambientD B X Z p) (ambientD B Y Z p) a := by
  let : ClusterZero R := cluster
  have h (U : Sec) := velocity_response B hp (X.property.1 p hp) U g hg.1 hg.2.1 hg.2.2
  have hb := slope_comm (slope_comm (h Y) hg.2.1) (h Z)
  rw [hg.1] at hb
  have hc := h (covField B Y Z)
  change Slope (fun t => cov B Y.val Z.val (g t)) (ambientD B X (covField B Y Z) p) at hc
  simp only [cov_eq B Y Z (hg.2.2 _)] at hc
  rw [cov_eq B X _ hp,hc.unique (ha.diff hb)]
  change _ - bend p (X.val p) (cov B Y.val Z.val p) = _
  rw [cov_eq B Y Z hp];rfl

theorem iter_cancel {A : Type} [Ring A] [StarRing A] {p x y : A}
    (hp : Projector p) (hx : Tangent p x) (hy : Tangent p y)
    (z dy dx zx zy a b : A) :
    iter p x y z dy zx zy a - iter p y x z dx zy zx b -
      ((a-b)-bend p (dy-dx) z) = tensor x y z := by
  have he := lie (comm x p) (comm y p) z
  rw [twist hp hx hy] at he
  unfold iter bend tensor
  rw [c_sub (comm x p),c_sub (comm y p),he,sub_c,sub_c,add_c,add_c,switch y x,neg_c]
  abel

theorem curvature_at (X Y Z : Sec) {i : I} (x : E₀) :
    let p : Base := ⟨embed B i x,param_mem D i _⟩
    curvature B X Y Z p = tensor (X.val p.val) (Y.val p.val) (Z.val p.val) := by
  let p := embed B i x
  have hp : p ∈ Base := param_mem D i _
  obtain ⟨d,r,H⟩ := chart_derivative B i
  obtain ⟨a,b,ha,hb,he⟩ := flat_chart B H X Y Z x
  change cov B X.val (covField B Y Z).val p - cov B Y.val (covField B X Z).val p -
      cov B (bracketField B X Y).val Z.val p = tensor (X.val p) (Y.val p) (Z.val p)
  rw [cov_twice B X Y Z hp (coord_path B H X x) ha,
      cov_twice B Y X Z hp (coord_path B H Y x) hb,cov_eq B (bracketField B X Y) Z hp]
  have k : ambientD B (bracketField B X Y) Z p = a-b := he.symm
  rw [k]
  exact iter_cancel (projector hp) (X.property.1 p hp) (Y.property.1 p hp) _ _ _ _ _ _ _

theorem curvature_formula (X Y Z : Sec) (p : Base) :
    curvature B X Y Z p = tensor (X.val p.val) (Y.val p.val) (Z.val p.val) := by
  obtain ⟨i,hi⟩ := cover D p.property
  have he : (⟨embed B i (direct B i p.val), param_mem D i _⟩ : Base) = p :=
    Subtype.ext (embed_direct B i p.property hi)
  exact he ▸ curvature_at B X Y Z (i := i) (direct B i p.val)

theorem realized {p x y z : M} (hp : p ∈ Base) (hx : Tangent p x) (hy : Tangent p y)
    (hz : Tangent p z) : ∃ X Y Z : Sec, X.val p = x ∧ Y.val p = y ∧ Z.val p = z ∧
      curvature B X Y Z ⟨p,hp⟩ = tensor x y z := by
  obtain ⟨X,rfl⟩ := extension B hp hx
  obtain ⟨Y,rfl⟩ := extension B hp hy
  obtain ⟨Z,rfl⟩ := extension B hp hz
  exact ⟨X,Y,Z,rfl,rfl,rfl,curvature_formula B X Y Z ⟨p,hp⟩⟩

end CutLocus47.ProjectiveNoChoice.Curvature

/- Source CutLocus/ProjectiveMotion.lean -/
namespace CutLocus47.ProjectiveNoChoice.Curvature
open Calculus Ambient Affine Scalar Reciprocal Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
  [Collect J] [Listing J] [DecidableEq J] [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
local notation "Base" => image n K R
local notation "Sec" => Fields.Section B n
local notation "E₀" => Model n J R

open Fields
variable {p v W U Z H : R → Mat (Fin (n+1)) K}

theorem tang_add {A : Type} [Ring A] [StarRing A] {p x y : A} (hx : Tangent p x) (hy : Tangent p y) :
    Tangent p (x+y) :=
  ⟨by rw [star_add,hx.herm,hy.herm],by rw [mul_add,add_mul,add_add_add_comm,hx.lin,hy.lin]⟩

theorem tang_zero {A : Type} [Ring A] [StarRing A] (p : A) : Tangent p 0 :=
  ⟨star_zero _,by rw [mul_zero,zero_mul,zero_add]⟩

include D in
theorem tang_scale {p x : M} (hx : Tangent p x) (r : R) : Tangent p (r • x) :=
  ⟨by rw [matRealStar D.norm.conjugate,hx.herm],
    by rw [mul_smul_comm,smul_mul_assoc,← smul_add,hx.lin]⟩

def spin {A : Type} [Ring A] (p v : R → A) := fun t => comm (v t) (p t)

/-- Ordinary velocity in the ambient matrix algebra equals the covariant
velocity plus a commutator. This definition also applies to skew matrices. -/
def Motion {A : Type} [Ring A] [Algebra R A] [TopologicalSpace A] (p v W U : R → A) :=
  Derives W (fun t => U t + comm (spin p v t) (W t))

def Covariant (p v W U : R → M) :=
  (∀ t, Tangent (p t) (W t)) ∧ (∃ j, Derives W j) ∧ ∀ t, Along B p v W t (U t)

/-- Intrinsic Jacobi system. U is the covariant velocity of W. -/
def Field (p v W U : R → M) :=
  Covariant B p v W U ∧ Covariant B p v U (fun t => -tensor (W t) (v t) (v t))

theorem curve_tangent (g : Geodesic B p v) (t : R) : Tangent (p t) (v t) := by
  let : ClusterZero R := cluster
  exact path_tangent (matRealStar D.norm.conjugate) (fun s => projector (g.1 s)) g.2.1 t

theorem spin_skew (g : Geodesic B p v) (t : R) : star (spin p v t) = -spin p v t :=
  skew (curve_tangent B g t).herm (projector (g.1 t)).herm

theorem curve_normal (g : Geodesic B p v) (ht : ∀ t, Tangent (p t) (W t))
    (hj : Derives W Z) (t : R) :
    off (p t) (Z t) = Z t - comm (spin p v t) (W t) := by
  let : ClusterZero R := cluster
  have hz := herm_derivative (matRealStar D.norm.conjugate) (fun s => (ht s).herm) hj t
  apply normal_part (projector (g.1 t)) (curve_tangent B g t) (ht t) hz
  have h := ((g.2.1.prod hj) t).add ((hj.prod g.2.1) t)
  simp only [(ht _).lin] at h
  exact Eq.trans (by abel) (h.unique (hj t))

theorem covariant_iff (g : Geodesic B p v) :
    Covariant B p v W U ↔ (∀ t, Tangent (p t) (W t)) ∧ Motion p v W U := by
  constructor
  · rintro ⟨ht,⟨j,hj⟩,ha⟩
    refine ⟨ht,fun t => ?_⟩
    have e := (along_iff B g.1 g.2.1 ht hj t (U t)).mp (ha t)
    rw [curve_normal B g ht hj] at e
    change Slope _ (U t + comm (spin p v t) (W t))
    rw [e,sub_add_cancel]
    exact hj t
  · rintro ⟨ht,hj⟩
    unfold Motion at hj
    refine ⟨ht,⟨_,hj⟩,fun t => (along_iff B g.1 g.2.1 ht hj t _).mpr ?_⟩
    rw [curve_normal B g ht hj,add_sub_cancel_right]

theorem velocity_parallel (g : Geodesic B p v) : Motion p v v (fun _ => 0) :=
  ((covariant_iff B g).mp ⟨curve_tangent B g,g.2.2.1,g.2.2.2⟩).2

theorem spin_fixed (g : Geodesic B p v) : Derives (spin p v) (fun _ => 0) := by
  obtain ⟨j,hj⟩ := g.2.2.1
  exact ((geodesic_iff B g.1 g.2.1 hj).mp g).momentum

theorem field_iff (g : Geodesic B p v) :
    Field B p v W U ↔ ((∀ t, Tangent (p t) (W t)) ∧ Motion p v W U) ∧
      ((∀ t, Tangent (p t) (U t)) ∧ Motion p v U (fun t => -tensor (W t) (v t) (v t))) :=
  and_congr (covariant_iff B g) (covariant_iff B g)

theorem motion_comm (h : Motion p v W U) (k : Motion p v Z H) :
    Motion p v (fun t => comm (W t) (Z t)) (fun t => comm (U t) (Z t) + comm (W t) (H t)) := by
  intro t
  have e := slope_comm (h t) (k t)
  dsimp only at e
  rw [add_zero,add_c,c_add] at e
  change Slope _ (_ + comm _ (comm _ _))
  rw [lie,add_add_add_comm]
  exact e

theorem field_sub (g : Geodesic B p v) (h : Field B p v W U) (k : Field B p v Z H) :
    Field B p v (fun t => W t - Z t) (fun t => U t - H t) := by
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := (field_iff B g).mp h
  obtain ⟨⟨k1,k2⟩,⟨k3,k4⟩⟩ := (field_iff B g).mp k
  refine (field_iff B g).mpr ⟨⟨fun t => (h1 t).sub (k1 t),fun t => ?_⟩,
    ⟨fun t => (h3 t).sub (k3 t),fun t => ?_⟩⟩
  · simpa only [c_sub,sub_add_sub_comm] using (h2 t).diff (k2 t)
  · have e := (h4 t).diff (k4 t)
    dsimp only at e
    rw [add_sub_add_comm,neg_sub_neg,← neg_sub] at e
    simpa only [tensor,sub_c,c_sub] using e

end CutLocus47.ProjectiveNoChoice.Curvature

/- Source CutLocus/ProjectiveEnergy.lean -/
namespace CutLocus47.ProjectiveNoChoice.Curvature
open Calculus Ambient Affine Scalar Reciprocal Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
  [Collect J] [Listing J] [DecidableEq J] [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
local notation "Base" => image n K R
local notation "Sec" => Fields.Section B n
local notation "E₀" => Model n J R

open Fields
variable {p v W U Z H : R → Mat (Fin (n+1)) K}

theorem metric_motion (g : Geodesic B p v) (h : Motion p v W U) :
    Derives (fun t => form D (W t) (W t)) (fun t => form D (U t) (W t)+form D (U t) (W t)) := by
  let : PathActions R R := scalar_actions
  let G := frobenius D (ι := Fin (n+1))
  intro t
  have e := ((frob_laws D).derives h h) t
  change Slope _ (G.g (U t + comm (spin p v t) (W t)) (W t) +
    G.g (W t) (U t + comm (spin p v t) (W t))) at e
  rw [map_add G.g,AddMonoidHom.add_apply,map_add,add_add_add_comm,
    G.skew_comm (spin_skew B g t),add_zero,G.symm (W t) (U t)] at e
  exact e

theorem motion_zero (g : Geodesic B p v) (h : Motion p v W (fun _ => 0)) (h0 : W 0 = 0) :
    ∀ t, W t = 0 := by
  have hd := metric_motion B g h
  simp only [Jacobi.g_zero,add_zero] at hd
  intro t
  have he := scalar_constancy _ hd t
  simp only [h0,Jacobi.g_zero] at he
  exact (frobenius D).separating _ he

def energy (D : Parts R K) (v W U : R → M) (t : R) :=
  form D (U t) (U t) + form D (comm (W t) (v t)) (comm (W t) (v t))

/-- Conservation uses only the LC equation, the pairing's adjoint identities
and the one-dimensional zero derivative theorem. -/
theorem conservation (g : Geodesic B p v) (h : Field B p v W U) (t : R) :
    energy D v W U t = energy D v W U 0 := by
  obtain ⟨⟨_,h1⟩,⟨_,h2⟩⟩ := (field_iff B g).mp h
  have hk := motion_comm h1 (velocity_parallel B g)
  simp only [c_zero,add_zero] at hk
  have hd : Derives (energy D v W U) (fun _ => 0) := by
    intro s
    have e := (Scalar.plus (metric_motion B g h2) (metric_motion B g hk)) s
    let G := frobenius D (ι := Fin (n+1))
    let a := tensor (W s) (v s) (v s)
    let b := comm (U s) (v s)
    let c := comm (W s) (v s)
    have eq : G.g (-a) (U s) = -G.g b c := by
      rw [map_neg,AddMonoidHom.neg_apply]
      exact congrArg Neg.neg ((gauss_pair G (curve_tangent B g s).herm (W s) (U s)).trans (G.symm _ _))
    change Slope _ (G.g (-a) (U s)+G.g (-a) (U s)+(G.g b c+G.g b c)) at e
    rw [eq,add_add_add_comm,neg_add_cancel,zero_add] at e
    exact e
  exact scalar_constancy _ hd t

theorem field_zero (g : Geodesic B p v) (h : Field B p v W U) (hw : W 0 = 0) (hu : U 0 = 0) :
    (∀ t, W t = 0) ∧ ∀ t, U t = 0 := by
  have hv (t : R) : U t = 0 := by
    have he := conservation B g h t
    unfold energy at he
    rw [hw,hu,zero_c,Jacobi.g_zero,zero_add] at he
    apply (frobenius D).separating
    exact le_antisymm ((le_add_of_nonneg_right (form_nn D _)).trans_eq he) (form_nn D _)
  have hh := ((field_iff B g).mp h).1.2
  rw [show U = fun _ => 0 from funext hv] at hh
  exact ⟨motion_zero B g hh hw,hv⟩

theorem field_unique (g : Geodesic B p v) (h : Field B p v W U) (k : Field B p v Z H)
    (hw : W 0 = Z 0) (hu : U 0 = H 0) : W = Z ∧ U = H := by
  obtain ⟨hw',hu'⟩ := field_zero B g (field_sub B g h k) (sub_eq_zero.mpr hw) (sub_eq_zero.mpr hu)
  exact ⟨funext (fun t => sub_eq_zero.mp (hw' t)),funext (fun t => sub_eq_zero.mp (hu' t))⟩

theorem geodesic_unique {q w : R → M} (g : Geodesic B p v) (k : Geodesic B q w)
    (hp : p 0 = q 0) (hv : v 0 = w 0) : p = q ∧ v = w := by
  let : PathActions R R := scalar_actions
  let : ClusterZero R := cluster
  obtain ⟨a,ha⟩ := g.2.2.1
  obtain ⟨b,hb⟩ := k.2.2.1
  have he := solution_unique (frob_laws D) scalar_constancy
    ((geodesic_iff B g.1 g.2.1 ha).mp g) ((geodesic_iff B k.1 k.2.1 hb).mp k) hp hv
  subst q
  exact ⟨rfl,funext (fun t => (g.2.1 t).unique (k.2.1 t))⟩

end CutLocus47.ProjectiveNoChoice.Curvature

/- Source CutLocus/ProjectiveKilling.lean -/
namespace CutLocus47.ProjectiveNoChoice.Curvature
open Calculus Ambient Affine Scalar Reciprocal Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
  [Collect J] [Listing J] [DecidableEq J] [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
local notation "Base" => image n K R
local notation "Sec" => Fields.Section B n
local notation "E₀" => Model n J R

open Fields
variable {p v W U Z H : R → Mat (Fin (n+1)) K}

section Algebra
variable {A : Type} [Ring A] [StarRing A] {q x b : A}

/-- Infinitesimal conjugation satisfies the algebraic Jacobi identity along
a geodesic. No exponential differential is used here. -/
theorem killing_algebra (hq : Projector q) (hx : Tangent q x) (hb : star b = -b) :
    let a := comm x q
    comm (comm (comm b a) a) q = -tensor (comm b q) x x := by
  let a := comm x q
  have ha : star a = -a := skew hx.herm hq.herm
  have hk : star (comm b a) = -comm b a := by
    rw [comm,star_diff,star_mul,star_mul,ha,hb,neg_mul_neg,neg_mul_neg,neg_sub]
  have hw := orbit_tangent hq hb
  have hu := orbit_tangent hq hk
  have e : comm (comm b a) q = comm b x - comm a (comm b q) := by
    have h := lie b a q
    rw [show comm a q = x from comm_recover hq hx] at h
    exact eq_sub_of_add_eq h.symm
  have h0 : comm (comm (comm b a) q) q = comm (comm b x) q := by
    rw [e,sub_c,show comm (comm a (comm b q)) q = 0 from
      sub_eq_zero.mpr (bend_normal hq hx hw).symm,sub_zero]
  have h1 := bend_self hq hu hx
  unfold bend at h1
  rw [h0] at h1
  have h2 := lie (comm b a) a q
  rw [show comm a q = x from comm_recover hq hx] at h2
  change comm (comm b a) x = _ + comm a (comm (comm b a) q) at h2
  have k : comm b a = comm (comm b x) q + comm x (comm b q) := lie b x q
  conv at h2 => lhs;rw [k,add_c,h1,switch x (comm b q),neg_c]
  change comm a (comm (comm b a) q) + -tensor (comm b q) x x =
      comm (comm (comm b a) a) q + comm a (comm (comm b a) q) at h2
  rw [add_comm] at h2
  exact add_right_cancel h2.symm

theorem skew_skew {a : A} (hb : star b = -b) (ha : star a = -a) :
    star (comm b a) = -comm b a := by
  rw [comm,star_diff,star_mul,star_mul,ha,hb,neg_mul_neg,neg_mul_neg,neg_sub]

end Algebra

def orbit (b : M) (p : R → M) := fun t => comm b (p t)
def orbitRate (b : M) (p v : R → M) := fun t => comm (comm b (spin p v t)) (p t)

theorem orbit_motion (g : Geodesic B p v) {b : R → M} (hb : Derives b (fun _ => 0)) :
    Motion p v (fun t => comm (b t) (p t)) (fun t => comm (comm (b t) (spin p v t)) (p t)) := by
  intro t
  have h := slope_comm (hb t) (g.2.1 t)
  dsimp only at h
  rw [add_zero,zero_c,zero_add] at h
  change Slope _ (comm (comm (b t) (spin p v t)) (p t) + comm (spin p v t) (comm (b t) (p t)))
  rw [← lie,show comm (spin p v t) (p t) = v t from
    comm_recover (projector (g.1 t)) (curve_tangent B g t)]
  exact h

theorem killing (g : Geodesic B p v) {b : M} (hb : star b = -b) :
    Field B p v (orbit b p) (orbitRate b p v) := by
  have hc : Derives (fun _ : R => b) (fun _ => 0) := fun _ => slope_const _ _
  have hs : Derives (fun t => comm b (spin p v t)) (fun _ => 0) := by
    intro t
    simpa only [zero_c,c_zero,zero_add] using slope_comm (hc t) (spin_fixed B g t)
  refine (field_iff B g).mpr ⟨⟨fun t => orbit_tangent (projector (g.1 t)) hb,orbit_motion B g hc⟩,
    ⟨fun t => orbit_tangent (projector (g.1 t)) (skew_skew hb (spin_skew B g t)),?_⟩⟩
  intro t
  have h := orbit_motion B g hs t
  have e : comm (comm (comm b (spin p v t)) (spin p v t)) (p t) =
      -tensor (comm b (p t)) (v t) (v t) :=
    killing_algebra (projector (g.1 t)) (curve_tangent B g t) hb
  dsimp only at h
  rw [e] at h
  exact h

theorem initial_position (g : Geodesic B p v) {z : M} (hz : Tangent (p 0) z) :
    ∃ W U, Field B p v W U ∧ W 0 = z ∧ U 0 = 0 := by
  have hp := projector (g.1 0)
  refine ⟨_,_,killing B g (skew hz.herm hp.herm),comm_recover hp hz,?_⟩
  rw [orbitRate,spin,twist hp hz (curve_tangent B g 0)]
  exact sub_eq_zero.mpr (even_comm (curve_tangent B g 0).lin hz.lin).symm

theorem field_add (g : Geodesic B p v) (h : Field B p v W U) (k : Field B p v Z H) :
    Field B p v (fun t => W t + Z t) (fun t => U t + H t) := by
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := (field_iff B g).mp h
  obtain ⟨⟨k1,k2⟩,⟨k3,k4⟩⟩ := (field_iff B g).mp k
  refine (field_iff B g).mpr ⟨⟨fun t => tang_add (h1 t) (k1 t),fun t => ?_⟩,
    ⟨fun t => tang_add (h3 t) (k3 t),fun t => ?_⟩⟩
  · have e := (h2 t).add (k2 t)
    dsimp only at e
    rw [add_add_add_comm,← c_add] at e
    exact e
  · have e := (h4 t).add (k4 t)
    dsimp only at e
    rw [add_add_add_comm,← c_add,← neg_add] at e
    simpa only [tensor,add_c] using e

theorem motion_scale {a d : R → R} (h : Motion p v W U) (hd : Derives a d) :
    Motion p v (fun t => a t • W t) (fun t => d t • W t + a t • U t) := by
  intro t
  have e := (hd t).scale (h t)
  simpa only [add_zero,smul_add,c_scale,add_assoc] using e

theorem radial_field (g : Geodesic B p v) (a : R) :
    Field B p v (fun t => (t*a) • v t) (fun t => a • v t) := by
  have hd : Derives (fun t => t*a) (fun _ => a) := by
    simpa only [one_mul,mul_zero,add_zero] using Scalar.times (derivative_id (R := R)) (derivative_const a)
  refine (field_iff B g).mpr ⟨⟨fun t => tang_scale (D := D) (curve_tangent B g t) _,?_⟩,
    ⟨fun t => tang_scale (D := D) (curve_tangent B g t) _,?_⟩⟩
  · simpa only [smul_zero,add_zero] using motion_scale (velocity_parallel B g) hd
  · simpa only [tensor,scale_c,c_self,zero_c,smul_zero,neg_zero,zero_smul,zero_add] using
      motion_scale (velocity_parallel B g) (derivative_const a)

end CutLocus47.ProjectiveNoChoice.Curvature

/- Source CutLocus/ProjectiveGenerator.lean -/
namespace CutLocus47.ProjectiveNoChoice.Curvature
open Calculus Ambient Affine Scalar Reciprocal Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
  [Collect J] [Listing J] [DecidableEq J] [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
local notation "Base" => image n K R
local notation "Sec" => Fields.Section B n
local notation "E₀" => Model n J R
open Jacobi Maps Rotation Fields
variable {x u h k : Fin (n+1) → K} {r : R}

def action (b : M) (y : I → K) := row y (entry b)

theorem act_turn (b : M) (x u : I → K) (c s : R) :
    action b (turn x u c s) = c • action b x + s • action b u := by
  funext j
  simp only [action,turn,row,Pi.smul_apply,Pi.add_apply,add_mul,smul_mul_assoc,total_add,smul_total]

theorem act_add (a b : M) (x : I → K) : action (a+b) x = action a x + action b x := by
  funext i
  simp only [action,row,entry_add,mul_add,total_add,Pi.add_apply]

theorem act_sub (a b : M) (x : I → K) : action (a-b) x = action a x - action b x := by
  apply eq_sub_of_add_eq
  rw [← act_add,sub_add_cancel]

theorem act_outer (x y z : I → K) : action (outer x y) z = phase (corr x z) y := by
  funext j
  change total (fun i => z i*(star (x i)*y j)) = total (fun i => z i*star (x i))*y j
  rw [total_mul]
  simp only [mul_assoc]

theorem outer_star (x y : I → K) : star (outer x y) = outer y x := by
  apply Ambient.ext
  intro i j
  change star (star (x j) * y i) = star (y i) * x j
  rw [star_mul,star_star]

theorem outer_act (x y : I → K) (b : M) : outer x y * b = outer x (action b y) := by
  apply Ambient.ext
  intro i j
  change total (fun k => star (x i)*y k*entry b k j) =
    star (x i) * total (fun k => y k*entry b k j)
  simp only [mul_total,mul_assoc]

theorem outer_zero (x : I → K) : outer x 0 = 0 := Ambient.ext (fun i _ => mul_zero (star (x i)))
theorem zero_outer (x : I → K) : outer 0 x = 0 := by
  rw [← outer_star,outer_zero,star_zero]
theorem outer_neg (x y : I → K) : outer x (-y) = -outer x y :=
  Ambient.ext (fun i j => mul_neg (star (x i)) (y j))

theorem outer_comm {b : M} (hb : star b = -b) (x y : I → K) :
    comm b (outer x y) = outer (-(action b x)) y + outer x (-(action b y)) := by
  have e := congrArg star (outer_act y x b)
  rw [star_mul,hb,outer_star,outer_star,neg_mul] at e
  rw [comm,outer_act,← outer_star y (-action b x),outer_neg,star_neg,outer_star,← e,neg_neg,
    outer_neg,sub_eq_add_neg]

theorem generator_value {b : M} (hb : star b = -b) (x : I → K) :
    comm b (put (P x)) = put (DP x (-(action b x))) := by
  rw [← outer_jet,outer_star,show put (P x) = outer x x from rfl,outer_comm hb]
  exact add_comm _ _

theorem generator_initial (f : Frame x u) {b : M} (hb : star b = -b) (hx : action b x = 0)
    (hu : action b u = -h) :
    comm (comm b (comm (put (DP x u)) (put (P x)))) (put (P x)) = put (DP x h) := by
  have h0 : comm b (put (P x)) = 0 := by
    rw [generator_value hb,hx,neg_zero,← outer_jet,outer_zero,star_zero,zero_add]
  have e : comm b (put (DP x u)) = put (DP x h) := by
    rw [← outer_jet,← outer_jet,outer_star,outer_star,c_add,outer_comm hb,outer_comm hb,
      hx,hu,neg_zero,neg_neg,zero_outer,outer_zero,zero_add,add_zero]
  rw [eq_sub_of_add_eq (lie b (comm (put (DP x u)) (put (P x))) (put (P x))).symm]
  rw [h0,c_zero,sub_zero]
  rw [comm_recover (Symmetry.project f.base) (jet_tangent f.base f.perp)]
  exact e

def generator (u k : I → K) :=
  outer k u - outer u k + outer u (phase (corr u k) u)

theorem generator_skew (hu : star (corr u k) = -corr u k) :
    star (generator u k) = -generator u k := by
  have he : star (outer u (phase (corr u k) u)) = -outer u (phase (corr u k) u) := by
    rw [outer_star]
    apply Ambient.ext
    intro i j
    change star (corr u k * u i)*u j = -(star (u i)*(corr u k * u j))
    rw [star_mul,hu,mul_neg,neg_mul,mul_assoc]
  rw [generator,star_add,star_diff,outer_star,outer_star,he,neg_add,neg_sub]

theorem generator_base (f : Frame x u) (hk : corr x k = 0) : action (generator u k) x = 0 := by
  have he : corr k x = 0 := by rw [← corr_star,hk,star_zero]
  rw [generator,act_add,act_sub,act_outer,act_outer,act_outer,f.rev,he,phase_zero,phase_zero,
    phase_zero,sub_self,zero_add]

theorem generator_axis (f : Frame x u) (hu : star (corr u k) = -corr u k) :
    action (generator u k) u = -k := by
  have he : corr k u = -corr u k := (corr_star _ _).symm.trans hu
  rw [generator,act_add,act_sub,act_outer,act_outer,act_outer,he,f.axis]
  funext i
  simp only [phase,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,one_mul,neg_mul]
  abel

theorem imag_part (D : Parts R K) (b : K) :
    star (b - D.re b • (1:K)) = -(b - D.re b • (1:K)) := by
  have h := D.image b
  rw [add_smul] at h
  rw [star_diff,D.norm.conjugate,star_one,neg_sub]
  exact sub_eq_sub_iff_add_eq_add.mpr ((add_comm _ _).trans h.symm)

def remainder (D : Parts R K) (u h : I → K) := h - D.re (corr u h) • u

theorem remainder_perp (D : Parts R K) (f : Frame x u) (hh : corr x h = 0) :
    corr x (remainder D u h) = 0 := by
  rw [remainder,corr_sub,hh,corr_scale,f.perp,smul_zero,sub_zero]

theorem remainder_skew (D : Parts R K) (f : Frame x u) (h : I → K) :
    star (corr u (remainder D u h)) = -corr u (remainder D u h) := by
  rw [remainder,corr_sub,corr_scale,f.axis,imag_part]

end CutLocus47.ProjectiveNoChoice.Curvature

/- Source CutLocus/ProjectiveWave.lean -/
namespace CutLocus47.ProjectiveNoChoice.Curvature
open Calculus Ambient Affine Scalar Reciprocal Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
  [Collect J] [Listing J] [DecidableEq J] [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
local notation "Base" => image n K R
local notation "Sec" => Fields.Section B n
local notation "E₀" => Model n J R
open Jacobi Maps Rotation Fields
variable {x u h k : Fin (n+1) → K} {r : R}

def track (x u : I → K) (t : R) := put (P (turn x u (C t) (S t)))
def speed (x u : I → K) (t : R) := put (DP (turn x u (C t) (S t)) (turn x u (-S t) (C t)))

theorem track_start (x u : I → K) : track x u (0:R) = put (P x) := by
  rw [track,cos_origin,sin_origin,turn,one_smul,zero_smul,add_zero]
theorem speed_start (x u : I → K) : speed x u (0:R) = put (DP x u) := by
  rw [speed,cos_origin,sin_origin,neg_zero,turn_cut,turn,one_smul,zero_smul,add_zero]

theorem track_geodesic (f : Frame x u) : Geodesic B (track x u) (speed x u) := by
  let : PathActions R R := scalar_actions
  let : ClusterZero R := cluster
  have h := line_solution coordinates (angle (oscillator R) D.norm)
    (trig _ _) D.norm.conjugate f
  have hm (t : R) : track x u t ∈ Base :=
    ⟨_,f.unit D.norm.conjugate (circle_law t),rfl⟩
  exact (geodesic_iff B hm (v := speed x u) h.vel h.acc).mpr h

/-- Fundamental solution for initial value zero in horizontal row coordinates. -/
def wave (D : Parts R K) (x u h : I → K) (t : R) :=
  put (expVar x u (remainder D u h) (C t) (S t) (t*D.re (corr u h)))

theorem angular_orbit (f : Frame x u) (hk : corr x k = 0) (hu : star (corr u k) = -corr u k)
    (t : R) : orbit (generator u k) (track x u) t =
      put (DP (turn x u (C t) (S t)) (S t • k)) := by
  rw [orbit,track,generator_value (generator_skew hu),act_turn,generator_base f hk,
    generator_axis f hu,smul_zero,zero_add,smul_neg,neg_neg]

theorem wave_split (D : Parts R K) (f : Frame x u) (hh : corr x h = 0) (t : R) :
    wave D x u h t = (t*D.re (corr u h)) • speed x u t +
      orbit (generator u (remainder D u h)) (track x u) t := by
  rw [angular_orbit f (remainder_perp D f hh) (remainder_skew D f h),speed,← jet_scale D,← jet_add,
    wave,expVar,liftVar,show turn x u (-S t) (C t) = (-S t) • x + C t • u from rfl,smul_add,smul_smul,smul_smul,mul_neg,add_assoc]

theorem wave_zero (D : Parts R K) (f : Frame x u) (hh : corr x h = 0) :
    wave D x u h 0 = 0 := by
  rw [wave_split D f hh,zero_mul,zero_smul,zero_add,
    angular_orbit f (remainder_perp D f hh) (remainder_skew D f h),sin_origin,zero_smul,
    ← outer_jet,outer_zero,star_zero,zero_add]

theorem wave_solution (f : Frame x u) (hh : corr x h = 0) :
    ∃ U, Field B (track x u) (speed x u) (wave D x u h) U ∧ U 0 = put (DP x h) := by
  have g := track_geodesic B f
  let a := D.re (corr u h)
  let k := remainder D u h
  have hs := remainder_skew D f h
  have h1 := radial_field B g a
  have h2 := killing B g (generator_skew hs)
  have hj := field_add B g h1 h2
  rw [← funext (wave_split D f hh)] at hj
  refine ⟨_,hj,?_⟩
  change a • speed x u (0:R) + orbitRate (generator u k) (track x u) (speed x u) 0 = _
  rw [orbitRate,spin,speed_start,track_start,
    generator_initial f (generator_skew hs) (generator_base f (remainder_perp D f hh))
      (generator_axis f hs),← jet_scale D,← jet_add]
  exact congrArg (fun z => put (DP x z)) (add_sub_cancel (a • u) h)

theorem wave_unique (f : Frame x u) (hh : corr x h = 0) {W U : R → M}
    (hw : Field B (track x u) (speed x u) W U) (h0 : W 0 = 0) (hu : U 0 = put (DP x h)) :
    W = wave D x u h := by
  obtain ⟨_,hj,he⟩ := wave_solution B f hh
  exact (field_unique B (track_geodesic B f) hw hj (h0.trans (wave_zero D f hh).symm) (hu.trans he.symm)).1

/-- This comparison uses v49 only after constructing the unique solution. -/
theorem wave_dexp (D : Parts R K) (f : Frame x u) (hh : corr x h = 0) (hr : 0 < r) :
    wave D x u h r = dexp D (put (P x)) (r • put (DP x u)) (r • put (DP x h)) := by
  have ht : corr x (r • h) = 0 := by rw [corr_scale,hh,smul_zero]
  have he := metric_row D f.base f.perp ht
  rw [corr_scale,re_scale] at he
  rw [← jet_scale D x h,polar D f ht hr he,Jacobi.angular,← smul_smul,← smul_sub,smul_smul,law _ hr.ne',one_smul]
  rfl

end CutLocus47.ProjectiveNoChoice.Curvature

/- Source CutLocus/ProjectiveJacobiIVP.lean -/
namespace CutLocus47.ProjectiveNoChoice.Curvature
open Calculus Ambient Affine Scalar Reciprocal Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
  [Collect J] [Listing J] [DecidableEq J] [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
local notation "Base" => image n K R
local notation "Sec" => Fields.Section B n
local notation "E₀" => Model n J R

open Fields
variable {p v W U Z H : R → Mat (Fin (n+1)) K}
open Jacobi Rotation
variable {x u h : Fin (n+1) → K} {r : R} {w : Mat (Fin (n+1)) K}

def UnitRay (p v : R → M) := Geodesic B p v ∧ form D (v 0) (v 0) = 1

theorem track_unit (f : Frame x u) : UnitRay B (track x u) (speed x u) := by
  refine ⟨track_geodesic B f,?_⟩
  rw [speed_start]
  exact (unit_frame D f).2

theorem represent (g : UnitRay B p v) :
    ∃ x u : I → K, Frame x u ∧ track x u = p ∧ speed x u = v := by
  obtain ⟨x,hx,he⟩ := g.1.1 0
  change put (P x) = p 0 at he
  have h : UnitSpeed D (put (P x)) (v 0) := he.symm ▸
    (show UnitSpeed D (p 0) (v 0) from ⟨curve_tangent B g.1 0,g.2⟩)
  obtain ⟨u,f,hv⟩ := frame_rep D hx h
  exact ⟨x,u,f,geodesic_unique B (track_geodesic B f) g.1
    ((track_start x u).trans he) ((speed_start x u).trans hv)⟩

theorem velocity_solution (g : UnitRay B p v) (hw : Tangent (p 0) w) :
    ∃ W U, Field B p v W U ∧ W 0 = 0 ∧ U 0 = w := by
  obtain ⟨x,u,f,rfl,rfl⟩ := represent B g
  rw [track_start] at hw
  obtain ⟨h,hh,rfl⟩ := jet_rep f.base hw
  obtain ⟨U,hU,he⟩ := wave_solution B f hh
  exact ⟨_,U,hU,wave_zero D f hh,he⟩

theorem initial_problem (g : UnitRay B p v) {z : M} (hz : Tangent (p 0) z) (hw : Tangent (p 0) w) :
    ∃! pair : (R → M) × (R → M), Field B p v pair.1 pair.2 ∧ pair.1 0 = z ∧ pair.2 0 = w := by
  obtain ⟨Y,H,h,a,b⟩ := initial_position B g.1 hz
  obtain ⟨Z,U,k,c,d⟩ := velocity_solution B g hw
  have he : Y 0+Z 0=z := by rw [a,c,add_zero]
  have hl : H 0+U 0=w := by rw [b,d,zero_add]
  refine ⟨(_, _),⟨field_add B g.1 h k,he,hl⟩,?_⟩
  rintro ⟨W,V⟩ ⟨e,h1,h2⟩
  obtain ⟨h3,h4⟩ := field_unique B g.1 e (field_add B g.1 h k) (h1.trans he.symm) (h2.trans hl.symm)
  exact Prod.ext h3 h4

theorem jacobi_dexp (g : UnitRay B p v) (e : Field B p v W U) (h0 : W 0 = 0) (hr : 0 < r) :
    W r = dexp D (p 0) (r • v 0) (r • U 0) := by
  obtain ⟨x,u,f,rfl,rfl⟩ := represent B g
  have hw := e.2.1 0
  rw [track_start] at hw
  obtain ⟨h,hh,he⟩ := jet_rep f.base hw
  rw [track_start,speed_start,← he,wave_unique B f hh e h0 he.symm]
  exact wave_dexp D f hh hr

/-- Initial covariant velocities of Jacobi fields with two prescribed zeros. -/
def Kernel (p v : R → M) (r : R) (w : M) :=
  ∃ W U, Field B p v W U ∧ W 0 = 0 ∧ U 0 = w ∧ W r = 0

def Conjugate (p v : R → M) (r : R) :=
  0 < r ∧ ∃ w, w ≠ 0 ∧ Kernel B p v r w

theorem kernel_iff (g : UnitRay B p v) (hr : 0 < r) :
    Kernel B p v r w ↔ Tangent (p 0) w ∧ dexp D (p 0) (r • v 0) w = 0 := by
  constructor
  · rintro ⟨W,U,h,h0,rfl,he⟩
    rw [jacobi_dexp B g h h0 hr,dexp_scale] at he
    exact ⟨h.2.1 0,cancel_scale hr.ne' (he.trans (smul_zero r).symm)⟩
  · rintro ⟨hw,he⟩
    obtain ⟨W,U,h,h0,h1⟩ := velocity_solution B g hw
    exact ⟨W,U,h,h0,h1,by rw [jacobi_dexp B g h h0 hr,h1,dexp_scale,he,smul_zero]⟩

theorem field_nonzero (g : Geodesic B p v) (e : Field B p v W U) (h0 : W 0 = 0) :
    U 0 ≠ 0 ↔ ¬ ∀ t, W t = 0 := by
  let : ClusterZero R := cluster
  constructor
  · intro hu h
    have hd := ((field_iff B g).mp e).1.2 0
    simp only [h,c_zero,add_zero] at hd
    exact hu (hd.unique (slope_const _ _))
  · exact fun h hu => h (field_zero B g e h0 hu).1

theorem conjugate_iff (g : Geodesic B p v) :
    Conjugate B p v r ↔ 0 < r ∧
      ∃ W U, Field B p v W U ∧ W 0 = 0 ∧ W r = 0 ∧ ¬ ∀ t, W t = 0 := by
  constructor
  · rintro ⟨hr,w,hn,W,U,e,h0,rfl,he⟩
    exact ⟨hr,W,U,e,h0,he,(field_nonzero B g e h0).mp hn⟩
  · rintro ⟨hr,W,U,e,h0,he,hn⟩
    exact ⟨hr,_,(field_nonzero B g e h0).mpr hn,W,U,e,h0,rfl,he⟩

theorem singular_iff (g : UnitRay B p v) (hr : 0 < r) :
    Conjugate B p v r ↔ Singular D (p 0) (r • v 0) := by
  constructor
  · rintro ⟨_,w,hn,hw⟩
    obtain ⟨ha,hb⟩ := (kernel_iff B g hr).mp hw
    exact ⟨w,ha,hn,hb⟩
  · rintro ⟨w,hw,hn,he⟩
    exact ⟨hr,w,hn,(kernel_iff B g hr).mpr ⟨hw,he⟩⟩

end CutLocus47.ProjectiveNoChoice.Curvature

/- Source CutLocus/ProjectiveWaveZeros.lean -/
namespace CutLocus47.ProjectiveNoChoice.Curvature
open Calculus Ambient Affine Scalar Reciprocal Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
  [Collect J] [Listing J] [DecidableEq J] [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
local notation "Base" => image n K R
local notation "Sec" => Fields.Section B n
local notation "E₀" => Model n J R

open Fields
variable {p v W U Z H : R → Mat (Fin (n+1)) K}
open Jacobi Rotation
variable {x u h : Fin (n+1) → K} {r : R} {w : Mat (Fin (n+1)) K}

theorem times_zero (hr : 0 < r) {a : R} (h : r*a = 0) : a = 0 :=
  cancel_scale hr.ne' (show r • a = r • (0:R) by rw [smul_eq_mul,h,smul_zero])

theorem rotating_frame (D : Parts R K) (f : Frame x u) (t : R) :
    Frame (turn x u (Rotation.C t) (S t)) (turn x u (-S t) (Rotation.C t)) := by
  refine ⟨f.unit D.norm.conjugate (circle_law t),f.unit D.norm.conjugate ?_,?_⟩
  · rw [neg_mul_neg,add_comm,circle_law]
  · rw [f.dot D.norm.conjugate,neg_mul,mul_comm,neg_add_cancel,zero_smul]

theorem sine_wave (D : Parts R K) (f : Frame x u) (hh : corr x h = 0) (hr : 0 < r) (hs : S r = 0) :
    wave D x u h r = 0 ↔ D.re (corr u h) = 0 := by
  have he : form D (speed x u r) (speed x u r) = 1 := (unit_frame D (rotating_frame D f r)).2
  rw [wave_split D f hh,angular_orbit f (remainder_perp D f hh) (remainder_skew D f h),hs,
      zero_smul,← Maps.outer_jet,outer_zero,star_zero,zero_add,add_zero]
  constructor
  · intro k
    have a := congrArg (form D (speed x u r)) k
    rw [g_scale,he,mul_one,form_symm D _ 0,g_zero] at a
    exact times_zero hr a
  · intro k
    rw [k,mul_zero,zero_smul]

theorem cosine_wave (D : Parts R K) (f : Frame x u) (hh : corr x h = 0) (hr : 0 < r)
    (hc : Rotation.C r = 0) : wave D x u h r = 0 ↔ ∃ b : Skew K, h = phase b.val u := by
  let : Nontrivial K := ⟨1,0,D.norm.nonzero⟩
  have hs := circle_law r
  rw [hc,zero_mul,zero_add] at hs
  rw [wave,hc,cosine_var D _ _ _ hs]
  change expVar x u (remainder D u h) (0:R) 1 (r*D.re (corr u h)) = 0 ↔ _
  rw [cut_kernel_iff f (remainder_perp D f hh)]
  constructor
  · rintro ⟨ha,hb,hk⟩
    have e : remainder D u h = h := by rw [remainder,times_zero hr ha,zero_smul,sub_zero]
    rw [e] at hb hk
    exact ⟨⟨_,hb⟩,hk⟩
  · rintro ⟨b,rfl⟩
    have he : corr u (phase b.val u) = b.val := by rw [corr_phase,f.axis,mul_one]
    rw [remainder,he,skew_re D b.property,mul_zero,zero_smul,sub_zero,he,b.property]
    exact ⟨rfl,rfl,rfl⟩

theorem regular_wave (D : Parts R K) (f : Frame x u) (hh : corr x h = 0)
    (hr : 0 < r) (hc : Rotation.C r ≠ 0) (hs : S r ≠ 0) (he : wave D x u h r = 0) : h = 0 := by
  let : Nontrivial K := ⟨1,0,D.norm.nonzero⟩
  obtain ⟨ha,hk⟩ := interior_kernel f D.norm.conjugate (no_two D.norm)
    (remainder_perp D f hh) (circle_law r) hc hs
    (a := r*D.re (corr u h)) (congrArg entry he)
  rwa [remainder,times_zero hr ha,zero_smul,sub_zero] at hk

theorem wave_kernel (f : Frame x u) (hh : corr x h = 0) (r : R) :
    Kernel B (track x u) (speed x u) r (put (DP x h)) ↔ wave D x u h r = 0 := by
  constructor
  · rintro ⟨Y,V,e,h0,h1,h2⟩
    rwa [← wave_unique B f hh e h0 h1]
  · intro he
    obtain ⟨U,k,hk⟩ := wave_solution B f hh
    exact ⟨_,U,k,wave_zero D f hh,hk,he⟩

theorem wave_conjugate (f : Frame x u) (hr : 0 < r) :
    Conjugate B (track x u) (speed x u) r ↔ ∃ h, corr x h = 0 ∧ h ≠ 0 ∧ wave D x u h r = 0 := by
  constructor
  · rintro ⟨_,w,hn,W,U,hj,h0,rfl,he⟩
    have hw := hj.2.1 0
    rw [track_start] at hw
    obtain ⟨h,hh,hk⟩ := jet_rep f.base hw
    exact ⟨h,hh,fun e => hn (hk.symm.trans ((jet_zero f.base hh).mpr e)),
      (wave_kernel B f hh r).mp ⟨W,U,hj,h0,hk.symm,he⟩⟩
  · rintro ⟨h,hh,hn,he⟩
    exact ⟨hr,_,fun e => hn ((jet_zero f.base hh).mp e),(wave_kernel B f hh r).mpr he⟩

/-- Classification from the solutions of the Jacobi equation alone. -/
theorem field_times (f : Frame x u) (hr : 0 < r) :
    Conjugate B (track x u) (speed x u) r ↔
    (Rotation.C r = 0 ∧ Imaginary K) ∨ (S r = 0 ∧ Transverse D x u) := by
  rw [wave_conjugate B f hr]
  constructor
  · rintro ⟨h,hh,hn,he⟩
    rcases EqCases.split (Rotation.C r) 0 with k|k
    · obtain ⟨b,rfl⟩ := (cosine_wave D f hh hr k).mp he
      exact Or.inl ⟨k,b,fun e => hn (by rw [e,phase_zero])⟩
    rcases EqCases.split (S r) 0 with l|l
    · exact Or.inr ⟨l,h,hh,hn,(sine_wave D f hh hr l).mp he⟩
    exact False.elim (hn (regular_wave D f hh hr k l he))
  · rintro (⟨hc,b,hb⟩|⟨hs,h,hh,hn,hk⟩)
    · have hh : corr x (phase b.val u) = 0 := by rw [corr_phase,f.perp,mul_zero]
      exact ⟨_,hh,fun e => hb (phase_inj f.axis (e.trans (phase_zero u).symm)),
        (cosine_wave D f hh hr hc).mpr ⟨b,rfl⟩⟩
    · exact ⟨h,hh,hn,(sine_wave D f hh hr hs).mpr hk⟩

end CutLocus47.ProjectiveNoChoice.Curvature

