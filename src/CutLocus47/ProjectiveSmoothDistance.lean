module
public import CutLocus47.ProjectiveNormalMaps
@[expose] public noncomputable section

/- Source CutLocus/ProjectiveCusp.lean -/
namespace CutLocus47.ProjectiveNoChoice.Series
open Calculus Ambient Affine Scalar Reciprocal Filter Topology Lee.Topology.ChoiceFree
open Rotation hiding C
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]

/-- One-sided secants of the square of the distance at the cut. -/
theorem cusp_secants {a : R} (ha : 0 < a) {f d : R → R}
    (he : ∀ t, |t| ≤ a → f t = (a-|t|)*(a-|t|))
    (h : ∀ t, f t = f 0 + t • d t) {t : R} (ht : 0 < t) (hu : t < a) :
    d t < -a ∧ a < d (-t) := by
  have h0 := he 0 (by rw [abs_zero];exact ha.le)
  rw [abs_zero,sub_zero] at h0
  have h1 := h t
  rw [he t (by rw [abs_of_nonneg ht.le];exact hu.le),abs_of_nonneg ht.le,h0,smul_eq_mul] at h1
  have h2 := h (-t)
  rw [he (-t) (by rw [abs_neg,abs_of_nonneg ht.le];exact hu.le),abs_neg,abs_of_nonneg ht.le,
    h0,smul_eq_mul,neg_mul] at h2
  have e1 : d t = (t-a)-a := by
    apply cancel_scale ht.ne'
    rw [smul_eq_mul,smul_eq_mul,← sub_eq_iff_eq_add'.mpr h1];ring
  have e2 : d (-t) = a+(a-t) := by
    apply cancel_scale ht.ne'
    rw [smul_eq_mul,smul_eq_mul,← neg_inj,← sub_eq_iff_eq_add'.mpr h2];ring
  rw [e1,e2]
  exact ⟨by rw [sub_eq_add_neg]; exact add_lt_of_neg_left _ (sub_neg.mpr hu),
    lt_add_of_pos_right _ (sub_pos.mpr hu)⟩

theorem cusp_failure {a : R} (ha : 0 < a) {f : R → R}
    (he : ∀ t, |t| ≤ a → f t = (a-|t|)*(a-|t|)) : ¬ ∃ v, Slope f v := by
  rintro ⟨_,d,hd,_,h⟩
  rcases totalLE 0 (d 0) with h0|h0
  · obtain ⟨e,hp,hm⟩ := near (hd (lower_mem ((neg_neg_of_pos ha).trans_le h0)))
    obtain ⟨t,ht,hu⟩ := between (ltMeet hp ha)
    have hh : -a < d t := hm t ((neg_neg_of_pos hp).trans ht) (hu.trans_le (lowerLeft _ _))
    exact hh.not_ge (cusp_secants ha he h ht (hu.trans_le (lowerRight _ _))).1.le
  · obtain ⟨e,hp,hm⟩ := near (hd (upper_mem (h0.trans_lt ha)))
    obtain ⟨t,ht,hu⟩ := between (ltMeet hp ha)
    have hh : d (-t) < a := hm _ (neg_lt_neg_iff.mpr (hu.trans_le (lowerLeft _ _))) ((neg_neg_of_pos ht).trans hp)
    exact hh.not_ge (cusp_secants ha he h ht (hu.trans_le (lowerRight _ _))).2.le

theorem quarter_angle (t : R) (ht : |t| ≤ L R) :
    inverseSq (oscillator R) (S t * S t) = L R - |t| := by
  have h : Rotation.C (L R-|t|) = S |t| := by
    rw [sub_eq_add_neg,cos_sum,first_zero.2.2,at_quarter,zero_mul,one_mul,(Jacobi.trig_reflect _).2,
      zero_sub,neg_neg]
  have e : S t*S t = S |t| * S |t| := by
    rcases totalLE 0 t with hh|hh
    · rw [abs_of_nonneg hh]
    · rw [abs_of_nonpos hh,(Jacobi.trig_reflect _).2,neg_mul_neg]
  rw [e,← h]
  exact inverse_cos (oscillator R) (sub_nonneg.mpr ht) (sub_le_self _ (abs_nonneg _))

variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
  [Collect J] [Listing J] [DecidableEq J]
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
local notation "Y" => Model n J R
attribute [local instance 2150] modelSpace
open Jacobi
variable [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]

open Curvature
def distanceSquare (D : Parts R K) (p q : M) := dist D p q * dist D p q

theorem cross_dist {x y : I → K} (f : Frame y x) {t : R} (ht : |t| ≤ L R) :
    dist D (put (P x)) (track y x t) = L R - |t| := by
  refine (intrinsic_eval (oscillator R) D.norm coordinates x _ f.axis
    (f.unit D.norm.conjugate (circle_law t))).trans ?_
  rw [f.snd,norm_scalar,quarter_angle t ht]

theorem cut_cusp {p q : M} (hp : p ∈ image n K R) (hq : Fields.CutLC B p q) :
    ∃ z v : R → M, UnitRay B z v ∧ z 0 = q ∧ z (L R) = p ∧
      (∀ t, |t| ≤ L R → dist D p (z t) = L R - |t|) ∧
      ¬ ∃ b, Slope (fun t => distanceSquare D p (z t)) b := by
  obtain ⟨x,hx,rfl⟩ := hp
  have hc : q ∈ {a | Fields.CutLC B (put (P x)) a} := hq
  rw [Fields.full_cut B hx] at hc
  obtain ⟨y,hy,hh,rfl⟩ := hc
  have f : Frame y x := ⟨hy,hx,by rw [← corr_star,hh,star_zero]⟩
  refine ⟨_,_,track_unit B f,track_start y x,track_at_quarter y x,fun _ ht => cross_dist f ht,
    cusp_failure first_zero.1 ?_⟩
  intro t ht
  exact congrArg (fun a => a*a) (cross_dist (D := D) f ht)

end CutLocus47.ProjectiveNoChoice.Series

/- Source CutLocus/ProjectivePointTest.lean -/
namespace CutLocus47.ProjectiveNoChoice.Series
open Calculus Ambient Affine Scalar Reciprocal Filter Topology Lee.Topology.ChoiceFree
open Rotation hiding C
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {E : Type} [AddCommGroup E] [Module R E] [TopologicalSpace E]

/-- A test only at x. No regularity of the quotient away from (x,v,0)
is prescribed. Even linearity in v is unnecessary for the obstruction. -/
def PointTest (f : E → R) (x : E) : Prop :=
  ∃ U ∈ 𝓝 x, ∃ q, Extends U f q ∧ ∀ v, ContinuousAt q (x,v,0)

theorem point_test {f : E → R} {x : E} {U : Set E} (hu : U ∈ 𝓝 x) (hf : C 1 U f) :
    PointTest f x := by
  obtain ⟨_,q,h,_,hq⟩ := hf
  have hm := Calculus.center hu
  exact ⟨U,hu,q,h,fun v => hq _ ⟨hm,by simpa only [zero_smul,add_zero] using hm⟩⟩

theorem point_slope [PathActions R E] {f : E → R} {g : R → E} {w : E}
    (h : PointTest f (g 0)) (hg : Slope g w) :
    ∃ a, Slope (fun t => f (g t)) a := by
  obtain ⟨V,hv,q,he,hc⟩ := h
  have hm := Calculus.center hv
  have hu : g ⁻¹' V ∈ 𝓝 (0:R) := hg.cont hv
  obtain ⟨b,hb,rfl,hg'⟩ := hg
  let u := fun t => (g 0,b t,t)
  have ct : ContinuousAt u 0 := Jacobi.pair_at const_cont (Jacobi.pair_at hb self_cont)
  refine ⟨_,local_slope (at_comp (f := u) (g := q) (hc _) ct) rfl hu ?_⟩
  intro t ht
  have hh : (g 0,b t,t) ∈ steps R V := ⟨hm,(hg' t) ▸ (show g t ∈ V from ht)⟩
  exact (congrArg f (hg' t)).trans (he _ _ _ hh)

theorem replace_slope {f g : R → R} {a : R} {U : Set R} (h : Slope f a)
    (hu : U ∈ 𝓝 (0:R)) (e : ∀ t ∈ U, f t = g t) : Slope g a := by
  obtain ⟨d,hd,h0,he⟩ := h
  refine local_slope hd h0 hu ?_
  intro t ht
  rw [← e _ ht,← e _ (Calculus.center hu),he t]

variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
  [Collect J] [Listing J] [DecidableEq J]
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
local notation "Y" => Model n J R
attribute [local instance 2150] modelSpace
open Jacobi
variable [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]

variable {p q : Mat (Fin (n+1)) K}

def distChart (p : M) (i : I) (u : Y) := distanceSquare D p (embed B i u)

theorem detects_curve (i : I) {z : R → M} {w : M} (hm : ∀ t, z t ∈ image n K R)
    (hd : Slope z w) (hi : 0 < pivot D i (z 0))
    (ht : PointTest (distChart B p i) (direct B i (z 0))) :
    ∃ a, Slope (fun t => distanceSquare D p (z t)) a := by
  let : PathActions R (Model n J R) := model_actions
  obtain ⟨r,hr,_⟩ := direct_derivative B i
  have hh := pivot_mem B i hi
  obtain ⟨a,ha⟩ := point_slope ht (hr.curve hd hh)
  refine ⟨a,replace_slope ha (hd.cont hh) ?_⟩
  intro t h
  rw [distChart,embed_direct B i (hm t) h]

theorem cut_obstruction (i : I) (hp : p ∈ image n K R) (hi : 0 < pivot D i q)
    (hc : Fields.CutLC B p q) : ¬ PointTest (distChart B p i) (direct B i q) := by
  intro h
  obtain ⟨z,v,hz,rfl,_,_,hn⟩ := cut_cusp B hp hc
  have ht := hz.1.2.1 0
  simp only [zero_add] at ht
  exact hn (detects_curve B i hz.1.1 ht hi h)

end CutLocus47.ProjectiveNoChoice.Series

/- Source CutLocus/ProjectiveRegularLocus.lean -/
namespace CutLocus47.ProjectiveNoChoice.Series
open Calculus Ambient Affine Scalar Reciprocal Filter Topology Lee.Topology.ChoiceFree
open Rotation hiding C
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
  [Collect J] [Listing J] [DecidableEq J]
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
local notation "Y" => Model n J R
attribute [local instance 2150] modelSpace
open Jacobi
variable [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]

variable {p q : Mat (Fin (n+1)) K}
def sliceDomain (p : M) (i : I) := {y : Y | embed B i y ∈ window D p}

theorem slice_open (p : M) (i : I) : IsOpen (sliceDomain B p i) := by
  apply open_of_mem
  intro y h
  exact (at_of_cont (embed_cont B i) y) (window_mem B h)

theorem slice_mem (hp : p ∈ image n K R) (hq : q ∈ image n K R) (i : I)
    (hi : 0 < pivot D i q) (hn : ¬ Fields.CutLC B p q) :
    sliceDomain B p i ∈ 𝓝 (direct B i q) := by
  rw [Fields.cut_iff B hp] at hn
  refine open_basis.mpr ⟨_,Set.Subset.rfl,slice_open B p i,?_⟩
  change embed B i (direct B i q) ∈ window D p
  rw [embed_direct B i hq hi]
  exact (domain_window D hp hq).mpr ⟨hq,hn⟩

theorem slice_domain (hp : p ∈ image n K R) (i : I) {x : Y} (hx : x ∈ sliceDomain B p i) :
    Maps.Domain D p (embed B i x) :=
  (domain_window D hp (show embed B i x ∈ image n K R from param_mem D i _)).mp hx

variable (em : ∀ p : Prop, p ∨ ¬p)
include em

theorem slice_dist (hp : p ∈ image n K R) (i : I) :
    Smooth (sliceDomain B p i) (distChart B p i) :=
  dist_smooth (p := fun _ => p) (q := embed B i) em (fun _ _ _ => .const _)
    (embed_reg B i) (slice_open B p i) (fun _ _ => hp) (fun _ h => slice_domain B hp i h)

theorem slice_log (hp : p ∈ image n K R) (i : I) :
    SM B (sliceDomain B p i) (fun x => Maps.logarithm D p (embed B i x)) :=
  log_smooth (p := fun _ => p) (q := embed B i) em (fun _ _ _ => .const _)
    (embed_reg B i) (slice_open B p i) (fun _ _ => hp) (fun _ h => slice_domain B hp i h)

theorem regular_iff (hp : p ∈ image n K R) (hq : q ∈ image n K R) (i : I)
    (hi : 0 < pivot D i q) :
    (¬ Fields.CutLC B p q) ↔ PointTest (distChart B p i) (direct B i q) :=
  ⟨fun h => point_test (slice_mem B hp hq i hi h) (slice_dist B em hp i 1),
   fun h hc => cut_obstruction B i hp hi hc h⟩

theorem regular_smooth_iff (hp : p ∈ image n K R) (hq : q ∈ image n K R) (i : I)
    (hi : 0 < pivot D i q) :
    (¬ Fields.CutLC B p q) ↔
      ∃ U ∈ 𝓝 (direct B i q), Smooth U (distChart B p i) := by
  refine ⟨fun h => ⟨_,slice_mem B hp hq i hi h,slice_dist B em hp i⟩,?_⟩
  rintro ⟨_,hu,hh⟩
  exact (regular_iff B em hp hq i hi).mpr (point_test hu (hh 1))

theorem cut_iff_failure (hp : p ∈ image n K R) (hq : q ∈ image n K R) (i : I)
    (hi : 0 < pivot D i q) :
    Fields.CutLC B p q ↔ ¬ PointTest (distChart B p i) (direct B i q) := by
  refine ⟨cut_obstruction B i hp hi,fun h => ?_⟩
  exact (em _).resolve_right (fun hn => h ((regular_iff B em hp hq i hi).mp hn))

theorem failure_set (hp : p ∈ image n K R) :
    {q | Fields.CutLC B p q} =
      {q | q ∈ image n K R ∧ ∀ i, 0 < pivot D i q →
        ¬ PointTest (distChart B p i) (direct B i q)} := by
  apply Set.ext
  intro q
  constructor
  · intro h
    obtain ⟨z,v,hz,e,_,_,_⟩ := cut_cusp B hp h
    exact ⟨e ▸ hz.1.1 0,fun i hi => cut_obstruction B i hp hi h⟩
  · rintro ⟨hq,h⟩
    obtain ⟨i,hi⟩ := cover D hq
    exact (cut_iff_failure B em hp hq i hi).mpr (h i hi)

end CutLocus47.ProjectiveNoChoice.Series

/- Source CutLocus/ProjectiveAngleSlope.lean -/
namespace CutLocus47.ProjectiveNoChoice.Series
open Calculus Ambient Affine Scalar Reciprocal Filter Topology Lee.Topology.ChoiceFree
open Rotation hiding C
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
open Jacobi

theorem gap_at (a : R) : gap a a = gate a := by
  rw [gap,gate,mul_add,← add_mul,← neg_add,alpha_diag,neg_neg]

theorem derivative_arc {f : R → R} {v : R}
    (h : Slope f (v+v)) (hn : ∀ t, 0 ≤ f t) (hu : f 0 < 1) :
    Slope (fun t => half (radius2 (f t))) (recip (gate (arc (f 0)))*v) := by
  let : PathActions R R := scalar_actions
  have hc := h.cont
  let a := arc (f 0)
  obtain ⟨ha,hb,e⟩ := arc_spec (hn 0) hu
  have hy := arc_cont hc hn hu
  have hg : ContinuousAt (fun t => gap a (arc (f t))) 0 :=
    at_mul (at_comp (g := fun y => -y) (at_of_cont neg_open _) (ca_alpha const_cont hy))
      (at_add (ca_cos hy) const_cont)
  have hi := at_recip hg (gap_positive ha ha hb hb)
  obtain ⟨b,hd,hv,he⟩ := h
  refine local_slope (q := fun t => recip (gap a (arc (f t))) * half (b t))
    (at_mul hi (ca_half hd)) ?_ (hc (upper_mem hu)) ?_
  · unfold a
    rw [gap_at,hv,half_sum,half_add]
  · intro t ht
    have ht' : f t < 1 := ht
    obtain ⟨hs,hl,eh⟩ := arc_spec (hn t) ht'
    have hh := chord_step a (arc (f t))
    rw [eh,show chord a = f 0 from e] at hh
    have hs' := sub_eq_iff_eq_add'.mpr (he t)
    rw [smul_eq_mul] at hs'
    rw [hs'] at hh
    have hk := congrArg (recip (gap a (arc (f t))) * ·) hh
    rw [← mul_assoc _ (gap a (arc (f t))),law _ (gap_positive ha hs hb hl).ne',one_mul] at hk
    apply sub_eq_iff_eq_add'.mp
    change half (arc (f t)*arc (f t)) - half (a*a) = _
    rw [half,half,← mul_sub,← hk,smul_eq_mul,half]
    ring

variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
  [Collect J] [Listing J] [DecidableEq J]
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
local notation "Y" => Model n J R
attribute [local instance 2150] modelSpace
open Jacobi
variable [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]

variable (D) {p q u : Mat (Fin (n+1)) K}
theorem sq_swap (p q : M) : sq D p q = sq D q p := by
  let G := frobenius D (ι := Fin (n+1))
  change G.g (q-p) (q-p) = G.g (p-q) (p-q)
  rw [← neg_sub p q,map_neg]
  rw [map_neg]
  change -(-(G.g (p-q) (p-q))) = _
  rw [neg_neg]

theorem reverse_domain (hp : p ∈ image n K R) (hq : Maps.Domain D p q) :
    Maps.Domain D q p := by
  apply (domain_window D hq.1 hp).mp
  change sq D q p < 1
  rw [sq_swap]
  exact (domain_window D hp hq.1).mpr hq

theorem denominator_swap (p q : M) : denom D p q = denom D q p := by
  rw [denom,denom,theta,theta,sq_swap]

end CutLocus47.ProjectiveNoChoice.Series

/- Source CutLocus/ProjectiveFirstVariation.lean -/
namespace CutLocus47.ProjectiveNoChoice.Series
open Calculus Ambient Affine Scalar Reciprocal Filter Topology Lee.Topology.ChoiceFree
open Rotation hiding C
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
  [Collect J] [Listing J] [DecidableEq J]
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
local notation "Y" => Model n J R
attribute [local instance 2150] modelSpace
open Jacobi
variable [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]

variable (D) {p q u v : Mat (Fin (n+1)) K}

theorem log_pairing (hp : p ∈ image n K R) (hq : Maps.Domain D p q) (hu : Tangent p u) :
    form D (Maps.logarithm D p q) u = recip (denom D p q) * form D (q-p) u := by
  let G := frobenius D (ι := Fin (n+1))
  have H := Fields.projector hp
  have J := Fields.projector hq.1
  have hz : G.g p u = 0 := by
    rw [← G.projection H p hu,(off_zero_iff H _).mpr rfl]
    exact g_zero D _
  have ht : G.g ((1-sq D p q) • p) u = 0 := by
    rw [show G.g ((1-sq D p q) • p) u = _ from (frob_laws D).scale _ _ _,hz,mul_zero]
  rw [← log_agrees D hp hq,logExt]
  change G.g (recip (denom D p q) • numer D p q) u = _ * G.g (q-p) u
  rw [show G.g (recip (denom D p q) • numer D p q) u =
    recip (denom D p q) * G.g (numer D p q) u from (frob_laws D).scale _ _ _]
  unfold numer raw
  rw [star_diff,star_mul,matRealStar D.norm.conjugate,H.herm,J.herm,
    map_add,AddMonoidHom.add_apply,map_diff,map_diff,map_diff,
    AddMonoidHom.sub_apply,AddMonoidHom.sub_apply,AddMonoidHom.sub_apply,
    ht,hz,sub_zero,sub_zero,sub_zero,G.left,G.right,H.herm,← map_add,hu.lin]

theorem log_norm (hp : p ∈ image n K R) (hq : Maps.Domain D p q) :
    form D (Maps.logarithm D p q) (Maps.logarithm D p q) = distanceSquare D p q := by
  rw [← (magnitude_spec D _).2,(Maps.exp_log D hp hq).2.2,distanceSquare]

theorem variation_pair (hp : p ∈ image n K R) (hq : Maps.Domain D p q) (hu : Tangent p u)
    (hv : Tangent q v) :
    recip (denom D p q) * form D (q-p) (v-u) =
    -(form D (Maps.logarithm D p q) u + form D (Maps.logarithm D q p) v) := by
  rw [log_pairing D hp hq hu, log_pairing D hq.1 (reverse_domain D hp hq) hv,
    denominator_swap D q p]
  let G := frobenius D (ι := Fin (n+1))
  have he : form D (p-q) v = -form D (q-p) v := by
    change G.g (p-q) v = -G.g (q-p) v
    rw [← neg_sub q p,map_neg];rfl
  have hh : form D (q-p) (v-u) = form D (q-p) v - form D (q-p) u :=
    map_diff (G.g (q-p)) _ _
  rw [he,hh];ring

variable {x y : R → Mat (Fin (n+1)) K}
theorem first_variation (hx : ∀ t, x t ∈ image n K R) (hy : ∀ t, y t ∈ image n K R)
    (dx : Slope x u) (dy : Slope y v) (h : Maps.Domain D (x 0) (y 0)) :
    Slope (fun t => half (distanceSquare D (x t) (y t)))
      (-(form D (Maps.logarithm D (x 0) (y 0)) u + form D (Maps.logarithm D (y 0) (x 0)) v)) := by
  let : PathActions R R := scalar_actions
  have hd := dy.diff dx
  have hh := (frob_laws D).slope hd hd
  change Slope (fun t => sq D (x t) (y t))
    (form D (v-u) (y 0-x 0) + form D (y 0-x 0) (v-u)) at hh
  rw [form_symm D (v-u)] at hh
  have hw : sq D (x 0) (y 0) < 1 := (domain_window D (hx 0) (hy 0)).mpr h
  have hr := derivative_arc hh (fun t => sq_nn D _ _) hw
  have h0 := variation_pair D (hx 0) h (tangent_of_curve (D := D) dx hx)
    (tangent_of_curve (D := D) dy hy)
  rw [← h0]
  have eq : (fun t => half (distanceSquare D (x t) (y t))) =
      (fun t => half (radius2 (sq D (x t) (y t)))) := by
    funext t
    change half (dist D (x t) (y t)*dist D (x t) (y t)) =
      half (theta D (x t) (y t)*theta D (x t) (y t))
    rw [theta_dist D (hx t) (hy t)]
  rw [eq]
  exact hr

end CutLocus47.ProjectiveNoChoice.Series

/- Source CutLocus/ProjectiveGradient.lean -/
namespace CutLocus47.ProjectiveNoChoice.Series
open Calculus Ambient Affine Scalar Reciprocal Filter Topology Lee.Topology.ChoiceFree
open Rotation hiding C
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
  [Collect J] [Listing J] [DecidableEq J]
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
local notation "Y" => Model n J R
attribute [local instance 2150] modelSpace
open Jacobi
variable [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]

variable {p q w : Mat (Fin (n+1)) K}
/-- Gradient in the second argument of half the squared distance,
tested on all projective curves differentiable at the marked point. -/
def EnergyGradient (D : Parts R K) (p q w : M) :=
  Tangent q w ∧ ∀ z : R → M, ∀ v, z 0 = q → (∀ t, z t ∈ image n K R) → Slope z v →
    Slope (fun t => half (distanceSquare D p (z t))) (form D w v)

theorem gradient_formula (hp : p ∈ image n K R) (hq : Maps.Domain D p q) :
    EnergyGradient D p q (-Maps.logarithm D q p) := by
  have ht := (Maps.exp_log D hq.1 (reverse_domain D hp hq)).1.1
  refine ⟨Symmetry.tangent_neg ht,?_⟩
  intro z v hz hm hv
  subst q
  have hh := first_variation D (x := fun _ => p) (fun _ => hp) hm (slope_const R p) hv hq
  have he : form D (Maps.logarithm D p (z 0)) 0 = 0 := map_zero ((frobenius D).g _)
  rw [he,zero_add] at hh
  have eq : form D (-Maps.logarithm D (z 0) p) v = -form D (Maps.logarithm D (z 0) p) v := by
    change (frobenius D).g (-Maps.logarithm D (z 0) p) v = _
    rw [map_neg];rfl
  rw [eq]
  exact hh

include B in
theorem gradient_unique {u : M} (hq : q ∈ image n K R)
    (h : EnergyGradient D p q w) (k : EnergyGradient D p q u) : w = u := by
  let : ClusterZero R := cluster
  let : Separated R := separated
  obtain ⟨z,hz,hd,hm⟩ := realize_tangent B hq (h.1.sub k.1)
  have he := (h.2 z _ hz hm hd).unique (k.2 z _ hz hm hd)
  apply sub_eq_zero.mp
  apply (frobenius D).separating
  rw [map_diff (frobenius D).g,AddMonoidHom.sub_apply]
  exact sub_eq_zero.mpr he

theorem gradient_failure (hp : p ∈ image n K R) (hc : Fields.CutLC B p q) :
    ¬ ∃ w, EnergyGradient D p q w := by
  let : PathActions R R := scalar_actions
  rintro ⟨w,hw⟩
  obtain ⟨z,v,hz,e,_,_,hn⟩ := cut_cusp B hp hc
  have hd := hz.1.2.1 0
  simp only [zero_add] at hd
  have hh := hw.2 z _ e hz.1.1 hd
  apply hn
  refine ⟨form D w (v 0) + form D w (v 0),?_⟩
  simpa only [half_add] using hh.add hh

theorem gradient_iff (hp : p ∈ image n K R) (hq : q ∈ image n K R) :
    EnergyGradient D p q w ↔ ¬ Fields.CutLC B p q ∧ w = -Maps.logarithm D q p := by
  have ha : ¬ Fields.CutLC B p q → EnergyGradient D p q (-Maps.logarithm D q p) := by
    rw [Fields.cut_iff B hp]
    exact fun h => gradient_formula hp ⟨hq,h⟩
  constructor
  · intro hw
    have h : ¬ Fields.CutLC B p q := fun hc => gradient_failure B hp hc ⟨_,hw⟩
    exact ⟨h,gradient_unique B hq hw (ha h)⟩
  · rintro ⟨h,rfl⟩
    exact ha h

end CutLocus47.ProjectiveNoChoice.Series

/- Source CutLocus/ProjectiveSmoothLaws.lean -/
namespace CutLocus47.ProjectiveNoChoice.Series
open Calculus Ambient Affine Scalar Reciprocal Filter Topology Lee.Topology.ChoiceFree
open Rotation hiding C
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
  [Collect J] [Listing J] [DecidableEq J]
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
local notation "Y" => Model n J R
attribute [local instance 2150] modelSpace
open Jacobi
variable [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]

variable {i j : Fin (n+1)} {d : Model n J R → Model n J R → Mat (Fin (n+1)) K}
  {r : Mat (Fin (n+1)) K → Mat (Fin (n+1)) K → Model n J R}
local notation "Z" => (Model n J R × Model n J R)

/-- Both representatives retain the base chart coordinate. The target domain
excludes exactly the LC cut pairs. The larger exponential patches cover
the entire tangent bundle and impose no radius bound. -/
structure PatchLaws (i j : I) (d : Y → Y → M) (r : M → M → Y) : Prop where
  output_graph : ∀ z : Z, ∀ q, Fields.ExpLC B (basePoint B i z) (d z.1 z.2) q ↔ output B i d z = q
  exp_open : IsOpen (expPatch B i j d)
  exp_all : PairSmooth (expPatch B i j d) (forward B i j d)
  coordinates : ∀ z ∈ expPatch B i j d, endPoint B j (forward B i j d z) = output B i d z
  source_open : IsOpen (normalSource B i j d)
  target_open : IsOpen (normalTarget B i j)
  cut_complement : ∀ z, z ∈ normalTarget B i j ↔ ¬ Fields.CutLC B (basePoint B i z) (endPoint B j z)
  normal : PairSmooth (normalSource B i j d) (forward B i j d)
  logarithm : PairSmooth (normalTarget B i j) (backward B i j r)
  left : ∀ z ∈ normalSource B i j d, forward B i j d z ∈ normalTarget B i j ∧
    backward B i j r (forward B i j d z) = z
  right : ∀ z ∈ normalTarget B i j, backward B i j r z ∈ normalSource B i j d ∧
    forward B i j d (backward B i j r z) = z
  square : Smooth (normalTarget B i j) (fun z => distanceSquare D (basePoint B i z) (endPoint B j z))

theorem patch_laws (em : ∀ p : Prop, p ∨ ¬p) (H : ChartDerivative B i d r) (j : I) :
    PatchLaws B i j d r :=
  ⟨output_lc B H,open_patch B em j H,forward_smooth B em j H Set.Subset.rfl,
    fun _ hz => represent B H hz,open_normal B em j H,open_pairs B i j,target_cut B i j,
    forward_smooth B em j H (fun _ h => h.1),backward_smooth B em j H,
    fun _ h => along_forward B H h,fun _ h => along_backward B H h,squared_distance B em i j⟩

structure Laws (n : ℕ) : Prop where
  exponential : SmoothMap (matAxes B n)
    (fun z : Mat (Fin (n+1)) K × Mat (Fin (n+1)) K => Maps.exponential D z.1 z.2)
  charts : ∀ i : Fin (n+1), ∃ d r, ChartDerivative B i d r ∧
    (∀ z, ∃ j, z ∈ expPatch B i j d) ∧ ∀ j, PatchLaws B i j d r
  arbitrary_charts : ∀ i : Fin (n+1), ∀ d r, ChartDerivative B i d r → ∀ j, PatchLaws B i j d r
  log : ∀ p ∈ image n K R, ∀ i, SM B (sliceDomain B p i) (fun z => Maps.logarithm D p (embed B i z))
  smooth_locus : ∀ p ∈ image n K R, ∀ q ∈ image n K R, ∀ i, 0 < pivot D i q →
    ((¬ Fields.CutLC B p q) ↔ ∃ U ∈ 𝓝 (direct B i q), Smooth U (distChart B p i))
  obstruction : ∀ p ∈ image n K R, ∀ q ∈ image n K R, ∀ i, 0 < pivot D i q →
    (Fields.CutLC B p q ↔ ¬ PointTest (distChart B p i) (direct B i q))
  cusp : ∀ p ∈ image n K R, ∀ q, Fields.CutLC B p q →
    ∃ z v : R → Mat (Fin (n+1)) K, Curvature.UnitRay B z v ∧ z 0 = q ∧ z (L R) = p ∧
      (∀ t, |t| ≤ L R → dist D p (z t) = L R - |t|) ∧
      ¬ ∃ b, Slope (fun t => distanceSquare D p (z t)) b
  gradient : ∀ p ∈ image n K R, ∀ q ∈ image n K R, ∀ w, EnergyGradient D p q w ↔
    ¬ Fields.CutLC B p q ∧ w = -Maps.logarithm D q p
  variation : ∀ x y : R → Mat (Fin (n+1)) K, ∀ u v,
    (∀ t, x t ∈ image n K R) → (∀ t, y t ∈ image n K R) → Slope x u → Slope y v →
      Maps.Domain D (x 0) (y 0) →
        Slope (fun t => half (distanceSquare D (x t) (y t)))
          (-(form D (Maps.logarithm D (x 0) (y 0)) u + form D (Maps.logarithm D (y 0) (x 0)) v))

theorem laws (em : ∀ a : Prop, a ∨ ¬a) (n : ℕ) : Laws B n := by
  have h := reg_pair B (n := n)
  refine ⟨exp_smooth em (of_reg h.1) (of_reg h.2),?_,fun _ _ _ H => patch_laws B em H,
    fun _ hp => slice_log B em hp,fun _ hp _ hq => regular_smooth_iff B em hp hq,
    fun _ hp _ hq => cut_iff_failure B em hp hq,fun _ hp _ hc => cut_cusp B hp hc,
    fun _ hp _ hq _ => gradient_iff B hp hq,fun _ _ _ _ => first_variation D⟩
  intro i
  obtain ⟨d,r,H⟩ := chart_derivative B i
  exact ⟨d,r,H,covered B H,patch_laws B em H⟩

end CutLocus47.ProjectiveNoChoice.Series

/- Source CutLocus/ProjectiveSmoothProjective.lean -/
namespace CutLocus47.ProjectiveNoChoice
open Calculus Ambient Affine Scalar Reciprocal Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
namespace RealModel
open PhiMeans.ChoiceFree
local notation "C" => CutReal
variable (em : ∀ p : Prop, p ∨ ¬ p)

/-- The exponential is smooth on the entire tangent bundle. Its normal
restriction has a smooth inverse on the complement of the cut relation.
The same relation is the obstruction to differentiating squared distance. -/
theorem projective_smooth (n : ℕ) :
    letI := order em
    letI := strict em
    letI := supSet em
    letI := complete em
    letI := left_strict (R := C)
    letI := right_strict (R := C)
    letI := weak_order (R := C)
    letI := inverse RealModel.split
    letI := intervalSpace C
    letI := interval_basis C
    letI := finEnumeration (n+1)
    letI : StarRing C := starRingOfComm
    letI : TrivialStar C := ⟨fun _ => rfl⟩
    letI := complexSpace (R := C)
    letI := quaternionSpace (R := C)
    letI : ContinuousStar C := ⟨⟨fun _ h => h⟩⟩
    letI : Separated C := separated
    letI : PathActions C C := scalar_actions
    letI : PathProduct C C := scalar_product
    letI : ContinuousStar (CPlane C) := complex_star
    letI : Separated (CPlane C) := complex_sep
    letI : PathActions C (CPlane C) := complex_actions
    letI : PathProduct C (CPlane C) := complex_product_cont
    letI : ContinuousStar (Quaternion C) := quaternion_star
    letI : Separated (Quaternion C) := quaternion_sep
    letI : PathActions C (Quaternion C) := quaternion_actions
    letI : PathProduct C (Quaternion C) := quaternion_product_cont
    Series.Laws (realComponents C) n ∧
    Series.Laws (complexComponents C) n ∧
    Series.Laws (quaternionComponents C) n := by
  let := order em
  let := strict em
  let := supSet em
  let := complete em
  let := left_strict (R := C)
  let := right_strict (R := C)
  let := weak_order (R := C)
  let := inverse RealModel.split
  let := intervalSpace C
  let := interval_basis C
  let := finEnumeration (n+1)
  let : StarRing C := starRingOfComm
  let : TrivialStar C := ⟨fun _ => rfl⟩
  let := complexSpace (R := C)
  let := quaternionSpace (R := C)
  let : ContinuousStar C := ⟨⟨fun _ h => h⟩⟩
  let : Separated C := separated
  let : PathActions C C := scalar_actions
  let : PathProduct C C := scalar_product
  let : ContinuousStar (CPlane C) := complex_star
  let : Separated (CPlane C) := complex_sep
  let : PathActions C (CPlane C) := complex_actions
  let : PathProduct C (CPlane C) := complex_product_cont
  let : ContinuousStar (Quaternion C) := quaternion_star
  let : Separated (Quaternion C) := quaternion_sep
  let : PathActions C (Quaternion C) := quaternion_actions
  let : PathProduct C (Quaternion C) := quaternion_product_cont
  exact ⟨Series.laws _ em n,Series.laws _ em n,Series.laws _ em n⟩

end RealModel
end CutLocus47.ProjectiveNoChoice
