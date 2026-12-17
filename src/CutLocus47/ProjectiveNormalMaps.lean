module
public import CutLocus47.ProjectivePowerSeries
@[expose] public noncomputable section

/- Source CutLocus/ProjectiveRemainder.lean -/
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

theorem integrate_bound {f g : R → R} {n : ℕ} (h : Derives f g) (hf : f 0 = 0)
    (hg : ∀ x, 0 ≤ x → |g x| ≤ term n x) (x : R) (hx : 0 ≤ x) :
    |f x| ≤ term (n+1) x := by
  have h0 : term (n+1) (0:R) = 0 := by rw [term,pow_succ,mul_zero,mul_zero]
  have hh := term_derivative (R := R) n
  have ha := Scalar.compare (plus h hh) hx (fun y hy _ =>
    neg_le_iff_add_nonneg.mp (absPair.mp (hg y hy)).1)
  have hb := compare_neg (subtract h hh) hx (fun y hy _ =>
    sub_nonpos.mpr (absPair.mp (hg y hy)).2)
  rw [hf,h0,zero_add] at ha
  rw [hf,h0,sub_zero] at hb
  exact absPair.mpr ⟨neg_le_iff_add_nonneg.mpr ha,sub_nonpos.mp hb⟩

theorem errors (n : ℕ) :
    (∀ x : R, 0 ≤ x → |co n x - Rotation.C x| ≤ term (n+n) x) ∧
    (∀ x : R, 0 ≤ x → |si n x - S x| ≤ term (n+n+1) x) := by
  suffices h : ∀ x : R, 0 ≤ x → |co n x - Rotation.C x| ≤ term (n+n) x by
    exact ⟨h,integrate_bound (subtract (dsi n) sin_derivative)
      (by rw [si_origin,sin_origin,sub_self]) h⟩
  induction n with
  | zero =>
    intro x _
    change |0 - Rotation.C x| ≤ 1*x^0
    rw [zero_sub,abs_neg,pow_zero,one_mul]
    exact norm_le (circle_law x)
  | succ n ih =>
    have hs := integrate_bound (subtract (dsi n) sin_derivative)
      (by rw [si_origin,sin_origin,sub_self]) ih
    rw [show n.succ + n.succ = n+n+1+1 by omega]
    apply integrate_bound (subtract (dco n) cos_derivative)
    · rw [co_origin,cos_origin,sub_self]
    · intro y hy
      rw [← neg_sub',abs_neg]
      exact hs y hy

theorem cos_series (em : ∀ p : Prop, p ∨ ¬p) {x : R} (hx : 0 ≤ x) :
    value (evenC R) (x*x) = Rotation.C x := by
  obtain ⟨d,_,h⟩ := coeff_dom em (square_nonneg x)
  apply tracked
  refine ⟨d,fun n => ((errors n).1 x hx).trans ?_⟩
  rw [term,pow_add]
  have hh := (mul_le_mul_of_nonneg_right (coeff_mono n n) (powNN (square_nonneg x) n)).trans (h n)
  rwa [mul_pow] at hh

theorem sin_series (em : ∀ p : Prop, p ∨ ¬p) {x : R} (hx : 0 ≤ x) :
    value (oddC R) (x*x) * x = S x := by
  obtain ⟨d,_,h⟩ := coeff_dom em (square_nonneg x)
  have ht : Tracks (fun n => si n x) (S x) := by
    refine ⟨d*x,fun n => ((errors n).2 x hx).trans ?_⟩
    rw [term,pow_succ,pow_add,← mul_assoc,← mul_assoc (rate R n)]
    apply mul_le_mul_of_nonneg_right _ hx
    have hh := (mul_le_mul_of_nonneg_right (coeff_mono n (n+1)) (powNN (square_nonneg x) n)).trans (h n)
    rwa [mul_pow] at hh
  exact (((series_tracks (odd_rapid em) (x*x)).times (tracks_const x)).eq ht (d := 0)
    (fun n => by change |si n x - si n x| ≤ _;rw [sub_self,abs_zero,mul_zero]))

end CutLocus47.ProjectiveNoChoice.Series

/- Source CutLocus/ProjectiveRadialSeries.lean -/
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
variable (em : ∀ p : Prop, p ∨ ¬p)

theorem puncture {f g : R → R} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (h : ∀ t, t ≠ 0 → f t = g t) : f 0 = g 0 := by
  let : Separated R := separated
  let : ClusterZero R := cluster
  apply Separated.eq
  intro U hu V hv
  obtain ⟨t,⟨ht,hk⟩,hne⟩ := ClusterZero.point _ (inter_mem (hf hu) (hg hv))
  exact ⟨f t,ht,(h t hne).symm ▸ (show g t ∈ V from hk)⟩

theorem sq_positive {t : R} (ht : t ≠ 0) : 0 < t*t :=
  lt_of_le_of_ne (square_nonneg t) (fun he => ht (square_zero he.symm))

theorem cancel_right {a b c : R} (h : c ≠ 0) (e : a*c = b*c) : a = b := by
  apply cancel_scale h
  rw [smul_eq_mul,smul_eq_mul,mul_comm c,mul_comm c]
  exact e

include em
theorem sinc_series {x : R} (hx : 0 ≤ x) : value (oddC R) (x*x) = sinc x := by
  have h {t : R} (ht : 0 < t) : value (oddC R) (t*t) = sinc t :=
    cancel_right ht.ne' ((sin_series em ht.le).trans (sinc_mul t).symm)
  rcases ltGe 0 x with he|he
  · exact h he
  rw [le_antisymm he hx]
  have ht : C 0 (Set.univ : Set R) (fun t => t*t) :=
    fun _ _ => at_mul self_cont self_cont
  have he' := puncture (f := fun t : R => value (oddC R) ((t*t)*(t*t)))
    (g := fun t => sinc (t*t))
    (point (value_order em (odd_rapid em) (prodC ht ht)) trivial)
    (ca_sinc (point ht trivial)) (fun _ h' => h (sq_positive h'))
  simpa only [mul_zero] using he'

theorem sec_off {r s : R} (hr : 0 ≤ r) (hs : 0 ≤ s) (hne : r ≠ s) :
    sec (evenC R) (r*r) (s*s) = alpha r s := by
  apply cancel_right (c := s*s-r*r) (fun h =>
    hne (square_unique hr hs (sub_eq_zero.mp h).symm))
  rw [← sec_eq (even_rapid em),cos_series em hr,cos_series em hs,cos_secant]

/-- At coalescing radii the same series gives the continuous extension.
The curve r+t² stays inside the half line, even at r = 0. -/
theorem sec_cos {r s : R} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    sec (evenC R) (r*r) (s*s) = alpha r s := by
  rcases EqCases.split r s with h|h
  · subst s
    let y := fun t : R => r+t*t
    have hy : C 0 (Set.univ : Set R) y := fun _ _ => at_add const_cont (at_mul self_cont self_cont)
    have he := puncture (f := fun t => sec (evenC R) (r*r) (y t*y t))
      (g := fun t => alpha r (y t))
      (point (sec_order em (even_rapid em) (cst _) (prodC hy hy)) trivial)
      (ca_alpha const_cont (point hy trivial)) (fun _ ht =>
        sec_off em hr (add_nonneg hr (square_nonneg _)) (lt_add_of_pos_right r (sq_positive ht)).ne)
    simpa only [y,mul_zero,add_zero] using he
  · exact sec_off em hr hs h

end CutLocus47.ProjectiveNoChoice.Series

/- Source CutLocus/ProjectiveAngleOrder.lean -/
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
variable {E F : Type} [AddCommGroup E] [Module R E] [TopologicalSpace E]
  [AddCommGroup F] [Module R F] [TopologicalSpace F]
  {U : Set E} {V : Set F} {f g : E → R} {k : ℕ}

open Jacobi
def radius2 (a : R) := arc a * arc a
def slopeChord (a b : R) :=
  -(sec (evenC R) a b) * (value (evenC R) b + value (evenC R) a)

variable (em : ∀ p : Prop, p ∨ ¬p)
include em

theorem cos_sq (r : R) : value (evenC R) (r*r) = Rotation.C r := by
  rcases totalLE 0 r with h|h
  · exact cos_series em h
  have hh := cos_series em (neg_nonneg.mpr h)
  rwa [neg_mul_neg,(trig_reflect r).1] at hh

theorem sinc_sq (r : R) : value (oddC R) (r*r) = sinc r := by
  rcases totalLE 0 r with h|h
  · exact sinc_series em h
  have hh := sinc_series em (neg_nonneg.mpr h)
  rwa [neg_mul_neg,sinc_even] at hh

theorem slope_spec {a b : R} (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 ≤ b) (hb' : b < 1) :
    0 < slopeChord (radius2 a) (radius2 b) ∧
    b-a = slopeChord (radius2 a) (radius2 b) * (radius2 b - radius2 a) := by
  obtain ⟨h,k,e⟩ := arc_spec ha ha'
  obtain ⟨i,j,l⟩ := arc_spec hb hb'
  have he := chord_step (arc a) (arc b)
  rw [e,l] at he
  unfold slopeChord radius2
  rw [cos_sq em,cos_sq em,sec_cos em h i]
  exact ⟨gap_positive h i k j,he⟩

theorem slope_order (hf : C k U f) (hg : C k U g) :
    C k U (fun z => slopeChord (f z) (g z)) :=
  prodC (negC (sec_order em (even_rapid em) hf hg))
    (sumC (value_order em (even_rapid em) hg) (value_order em (even_rapid em) hf))

/-- The square of the inverse angle gains one order at a time. The argument
uses both endpoints in the scalar domain and never divides by their difference. -/
theorem arc_order (hf : Regular U f) (hn : ∀ z, 0 ≤ f z) (hu : ∀ z ∈ U, f z < 1) :
    C k U (fun z => radius2 (f z)) := by
  induction k generalizing E with
  | zero =>
    intro x hx
    have h := arc_cont (hf.atPoint hx) hn (hu x hx)
    exact at_mul h h
  | succ k ih =>
    have hc := ih hf hn hu
    obtain ⟨q,hq,he,hl⟩ := hf.difference
    let b := fun z : E × E × R => slopeChord (radius2 (f z.1))
      (radius2 (f (z.1 + z.2.2 • z.2.1)))
    have hp (z : E × E × R) (hz : z ∈ steps R U) :
        0 < b z ∧ f (z.1 + z.2.2 • z.2.1) - f z.1 =
          b z * (radius2 (f (z.1 + z.2.2 • z.2.1)) - radius2 (f z.1)) :=
      slope_spec em (hn _) (hu _ hz.1) (hn _) (hu _ hz.2)
    have ha : C k (steps R U) (fun z => radius2 (f z.1)) :=
      ih hf.base (fun _ => hn _) (fun _ h => hu _ h.1)
    have hd : C k (steps R U) (fun z => radius2 (f (z.1+z.2.2 • z.2.1))) :=
      ih (endpoint hf) (fun _ => hn _) (fun _ h => hu _ h.2)
    have hb : C k (steps R U) b := slope_order em ha hd
    refine ⟨fun _ hx => point hc hx,fun z => q z * recip (b z),?_,?_,
      prodC (hq.smooth k) (invC hb (fun z h => (hp z h).1))⟩
    · intro x v t ht
      obtain ⟨pos,eq⟩ := hp _ ht
      dsimp only at eq
      apply sub_eq_iff_eq_add'.mp
      have e := sub_eq_iff_eq_add'.mpr (he _ _ _ ht)
      rw [e] at eq
      rw [← mul_assoc,eq,mul_comm _ (recip _),← mul_assoc,law _ pos.ne',one_mul]
    · intro x hx
      constructor
      · intro v w
        simp only [b,zero_smul,add_zero,(hl x hx).1];ring
      · intro r v
        simp only [b,zero_smul,add_zero,(hl x hx).2];ring

end CutLocus47.ProjectiveNoChoice.Series

/- Source CutLocus/ProjectiveLocalSmooth.lean -/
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
variable {E F : Type} [AddCommGroup E] [Module R E] [TopologicalSpace E]
  [AddCommGroup F] [Module R F] [TopologicalSpace F]
  {U : Set E} {V : Set F} {f g : E → R} {k : ℕ}

theorem constantS (a : R) : Smooth U (fun _ => a) := fun _ => cst a

theorem addS (a : Smooth U f) (b : Smooth U g) : Smooth U (fun z => f z + g z) :=
  fun n => sumC (a n) (b n)
theorem mulS (a : Smooth U f) (b : Smooth U g) : Smooth U (fun z => f z * g z) :=
  fun n => prodC (a n) (b n)
theorem subS (a : Smooth U f) (b : Smooth U g) : Smooth U (fun z => f z - g z) := by
  simp only [sub_eq_add_neg]
  exact addS a (fun n => negC (b n))
theorem invS (a : Smooth U f) (h : ∀ x ∈ U, 0 < f x) :
    Smooth U (fun z => recip (f z)) := fun n => invC (a n) h

theorem restrictS (a : Smooth U f) {W : Set E} (h : W ⊆ U) : Smooth W f :=
  fun _ => baseC (u := id) (a _) (fun _ hw => h hw) ⟨fun _ h => h⟩ (fun _ _ => rfl) (fun _ _ => rfl)

theorem agreeS (a : Smooth U f) (ho : IsOpen U) (h : ∀ x ∈ U, f x = g x) : Smooth U g := by
  have ct (x : E) (hx : x ∈ U) : ContinuousAt g x := by
    intro V hv
    rw [← h x hx] at hv
    have hm : U ∈ 𝓝 x := open_basis.mpr ⟨U,Set.Subset.rfl,ho,hx⟩
    apply mem_of_superset (inter_mem hm ((a 0 x hx) hv))
    rintro y ⟨hy,hk⟩
    change g y ∈ V
    rwa [← h y hy]
  intro k
  cases k with
  | zero => exact ct
  | succ k =>
    obtain ⟨_,q,hq,hl,hc⟩ := a (k+1)
    refine ⟨ct,q,?_,hl,hc⟩
    intro x v t hu
    rw [← h x hu.1,← h _ hu.2,hq _ _ _ hu]

variable {L : Type} (A : Axes R F L) [Listing L] [DecidableEq L]

theorem composeS {p : F → R} (hp : Regular V p) (u : E → F)
    (hu : ∀ i, Smooth U (fun x => A.read i (u x))) (hm : ∀ x ∈ U, u x ∈ V) :
    Smooth U (fun x => p (u x)) := by
  induction hp with
  | const => exact constantS _
  | lin g _ a s =>
    exact linear_eval A (Smooth U) constantS addS subS mulS
      (fun _ => g) (fun _ => a) (fun _ => s) (fun _ => constantS _) u hu
  | add _ _ a b => exact addS a b
  | mul _ _ a b => exact mulS a b
  | inv _ h ih => exact invS ih (fun x hx => h _ (hm x hx))

theorem evalS (d : E → F → R) (a : ∀ x y z, d x (y+z) = d x y+d x z)
    (s : ∀ x (r : R) v, d x (r • v) = r*d x v) (h : ∀ v, Smooth U (fun x => d x v))
    (u : E → F) (hu : ∀ i, Smooth U (fun x => A.read i (u x))) :
    Smooth U (fun x => d x (u x)) :=
  linear_eval A (Smooth U) constantS addS subS mulS d a s h u hu

end CutLocus47.ProjectiveNoChoice.Series

/- Source CutLocus/ProjectiveSmoothMatrix.lean -/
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
variable {E : Type} [AddCommGroup E] [Module R E] [TopologicalSpace E]
  {U : Set E} {p q : E → Mat (Fin (n+1)) K} {s : E → R}

def SM (U : Set E) (f : E → M) :=
  ∀ l, Smooth U (fun x => (matAxes B n).read l (f x))
variable {B}
theorem of_reg (h : RegMat B U p) : SM B U p :=
  fun l => (h l.1 l.2.1 l.2.2).smooth

theorem SM.cont (h : SM B U p) {x : E} (hx : x ∈ U) : ContinuousAt p x :=
  (matAxes B n).cont (fun l => h l 0 x hx)

theorem SM.restrict (h : SM B U p) {W : Set E} (hw : W ⊆ U) : SM B W p :=
  fun l => restrictS (h l) hw

theorem SM.agree (h : SM B U p) (ho : IsOpen U) (e : ∀ x ∈ U, p x = q x) : SM B U q :=
  fun l => agreeS (h l) ho (fun x hx => congrArg _ (e x hx))

theorem SM.plus (h : SM B U p) (j : SM B U q) : SM B U (fun x => p x + q x) := by
  intro l
  simp only [Axes.plus]
  exact addS (h l) (j l)

theorem SM.minus (h : SM B U p) (j : SM B U q) : SM B U (fun x => p x - q x) := by
  intro l
  simp only [Axes.sub]
  exact subS (h l) (j l)

theorem SM.scale (h : SM B U p) (j : Smooth U s) : SM B U (fun x => s x • p x) := by
  intro l
  simp only [Axes.scale]
  exact mulS j (h l)

theorem SM.conj (h : SM B U p) : SM B U (fun x => star (p x)) := by
  intro l
  exact evalS (matAxes B n) (fun _ w => (matAxes B n).read l (star w))
    (fun _ _ _ => by rw [star_add,Axes.plus])
    (fun _ _ _ => by rw [matRealStar D.norm.conjugate,Axes.scale])
    (fun _ => constantS _) p h

theorem SM.mul (h : SM B U p) (j : SM B U q) : SM B U (fun x => p x * q x) := by
  intro l
  refine evalS (matAxes B n) (fun x w => (matAxes B n).read l (p x * w))
    (fun _ _ _ => by rw [mul_add,Axes.plus])
    (fun _ _ _ => by rw [mul_smul_comm,Axes.scale]) ?_ q j
  intro v
  exact evalS (matAxes B n) (fun _ w => (matAxes B n).read l (w*v))
    (fun _ _ _ => by rw [add_mul,Axes.plus])
    (fun _ _ _ => by rw [smul_mul_assoc,Axes.scale]) (fun _ => constantS _) p h

variable [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
theorem SM.metric (h : SM B U p) (j : SM B U q) : Smooth U (fun x => form D (p x) (q x)) := by
  refine evalS (matAxes B n) (fun x w => form D (p x) w) (fun _ _ _ => form_add _ _ _ _)
    (fun _ _ _ => g_scale _ _ _ _) ?_ q j
  intro v
  rw [show (fun x => form D (p x) v) = (fun x => form D v (p x)) from
    funext (fun x => form_symm D _ _)]
  exact evalS (matAxes B n) (fun _ w => form D v w) (fun _ _ _ => form_add _ _ _ _)
    (fun _ _ _ => g_scale _ _ _ _) (fun _ => constantS _) p h

theorem SM.chart (h : SM B U p) (i : I) (hi : ∀ x ∈ U, 0 < pivot D i (p x)) (l : Fin n × J) :
    Smooth U (fun x => direct B i (p x) l) :=
  composeS (matAxes B n) (direct_reg B i l) p h hi

theorem reg_difference (h : RegMat B U p) (j : RegMat B U q) : RegMat B U (fun x => p x - q x) := by
  intro i k l
  change Regular U (fun x => (matAxes B n).read (i,k,l) (p x - q x))
  simp only [Axes.sub]
  exact (h i k l).sub (j i k l)

end CutLocus47.ProjectiveNoChoice.Series

/- Source CutLocus/ProjectiveSmoothRadial.lean -/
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
variable {E : Type} [AddCommGroup E] [Module R E] [TopologicalSpace E]
  {U : Set E} {p q : E → Mat (Fin (n+1)) K} {s : E → R}

theorem cos_order (em : ∀ p : Prop, p ∨ ¬p) (h : Smooth U (fun x => s x*s x)) :
    Smooth U (fun x => Rotation.C (s x)) := by
  intro k
  simpa only [cos_sq em] using value_order em (even_rapid em) (h k)

theorem sinc_order (em : ∀ p : Prop, p ∨ ¬p) (h : Smooth U (fun x => s x*s x)) :
    Smooth U (fun x => sinc (s x)) := by
  intro k
  simpa only [sinc_sq em] using value_order em (odd_rapid em) (h k)

variable {B}
variable (em : ∀ p : Prop, p ∨ ¬p)
include em
theorem exp_smooth (hp : SM B U p) (hv : SM B U q) :
    SM B U (fun x => Maps.exponential D (p x) (q x)) := by
  have h : Smooth U (fun x => magnitude D (q x)*magnitude D (q x)) := by
    simp only [(magnitude_spec D _).2]
    exact hv.metric hv
  have ha : SM B U (fun x => factor D (p x) (q x)) :=
    (hp.scale (cos_order em h)).plus ((hp.mul hv).scale (sinc_order em h))
  simp only [factor_spec]
  exact ha.conj.mul ha

theorem square_smooth (hp : RegMat B U p) (hq : RegMat B U q)
    (hw : ∀ x ∈ U, q x ∈ window D (p x)) :
    Smooth U (fun x => theta D (p x) (q x) * theta D (p x) (q x)) := by
  have hh := reg_difference hq hp
  have he : Regular U (fun x => sq D (p x) (q x)) := reg_form hh hh
  exact fun _ => arc_order em he (fun _ => sq_nn _ _ _) hw

theorem ext_smooth (hp : RegMat B U p) (hq : RegMat B U q)
    (hw : ∀ x ∈ U, q x ∈ window D (p x)) :
    SM B U (fun x => logExt D (p x) (q x)) := by
  have hh := square_smooth em hp hq hw
  have hg : Smooth U (fun x => denom D (p x) (q x)) :=
    mulS (sinc_order em hh) (cos_order em hh)
  have hm := of_reg hp
  have hl := of_reg hq
  have hd := hl.minus hm
  have hn : SM B U (fun x => raw D (p x) (q x)) :=
    (hm.mul hl).minus (hm.scale (subS (constantS 1) (hd.metric hd)))
  exact (hn.plus hn.conj).scale (invS hg (fun _ hx => denom_pos D (hw _ hx)))

theorem log_smooth (hp : RegMat B U p) (hq : RegMat B U q)
    (ho : IsOpen U) (hm : ∀ x ∈ U, p x ∈ image n K R)
    (hw : ∀ x ∈ U, Maps.Domain D (p x) (q x)) :
    SM B U (fun x => Maps.logarithm D (p x) (q x)) := by
  have hh := ext_smooth em hp hq (fun x hx =>
    (domain_window D (hm x hx) (hw x hx).1).mpr (hw x hx))
  exact hh.agree ho (fun x hx => log_agrees D (hm x hx) (hw x hx))

theorem dist_smooth (hp : RegMat B U p) (hq : RegMat B U q)
    (ho : IsOpen U) (hm : ∀ x ∈ U, p x ∈ image n K R)
    (hw : ∀ x ∈ U, Maps.Domain D (p x) (q x)) :
    Smooth U (fun x => dist D (p x) (q x)*dist D (p x) (q x)) := by
  have hh := square_smooth em hp hq (fun x hx =>
    (domain_window D (hm x hx) (hw x hx).1).mpr (hw x hx))
  exact agreeS hh ho (fun x hx => by rw [theta_dist D (hm x hx) (hw x hx).1])

end CutLocus47.ProjectiveNoChoice.Series

/- Source CutLocus/ProjectiveChartPairs.lean -/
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

def basePoint (i : I) (z : Z) := embed B i z.1
def endPoint (j : I) (z : Z) := embed B j z.2
def output (i : I) (d : Y → Y → M) (z : Z) :=
  Maps.exponential D (basePoint B i z) (d z.1 z.2)
def logVector (i j : I) (z : Z) :=
  Maps.logarithm D (basePoint B i z) (endPoint B j z)

def expPatch (i j : I) (d : Y → Y → M) : Set Z :=
  {z | 0 < pivot D j (output B i d z)}
def normalSource (i j : I) (d : Y → Y → M) : Set Z :=
  {z | z ∈ expPatch B i j d ∧ magnitude D (d z.1 z.2) < half (pi R)}
def normalTarget (i j : I) : Set Z := {z | endPoint B j z ∈ window D (basePoint B i z)}

def forward (i j : I) (d : Y → Y → M) (z : Z) : Z :=
  (z.1,direct B j (output B i d z))
def backward (i j : I) (r : M → M → Y) (z : Z) : Z :=
  (z.1,r (basePoint B i z) (logVector B i j z))

def PairSmooth (U : Set Z) (f : Z → Z) :=
  (∀ l, Smooth U (fun x => (f x).1 l)) ∧ (∀ l, Smooth U (fun x => (f x).2 l))

theorem fstReg {U : Set Z} (l : Fin n × J) : Regular U (fun z => z.1 l) :=
  .lin _ ((show Continuous (fun v : Y => v l) from ⟨entry_open (fun a (v : Y) => v a) l⟩).comp
    continuous_product_fst) (fun _ _ => rfl) (fun _ _ => rfl)

theorem sndReg {U : Set Z} (l : Fin n × J) : Regular U (fun z => z.2 l) :=
  .lin _ ((show Continuous (fun v : Y => v l) from ⟨entry_open (fun a (v : Y) => v a) l⟩).comp
    continuous_product_snd) (fun _ _ => rfl) (fun _ _ => rfl)

theorem reg_base (i : I) {U : Set Z} : RegMat B U (basePoint B i) :=
  fun a b l => (embed_reg B (U := Set.univ) i a b l).pull Prod.fst continuous_product_fst
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => trivial)
theorem reg_end (j : I) {U : Set Z} : RegMat B U (endPoint B j) :=
  fun a b l => (embed_reg B (U := Set.univ) j a b l).pull Prod.snd continuous_product_snd
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => trivial)

theorem reg_push (H : ChartDerivative B i d r) {U : Set Z} :
    RegMat B U (fun z => d z.1 z.2) := by
  intro a b l
  refine linear_eval (modelAxes R J n) (Regular U) Regular.const Regular.add Regular.sub Regular.mul
    (fun z v => (matAxes B n).read (a,b,l) (d z.1 v))
    (fun z v w => by rw [H.push.add _ trivial,Axes.plus])
    (fun z t v => by rw [H.push.scale _ trivial,Axes.scale]) ?_ Prod.snd (fun k => sndReg k)
  intro v
  exact (H.regular v a b l).pull Prod.fst continuous_product_fst
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => trivial)

theorem base_mem (i : I) (z : Z) : basePoint B i z ∈ image n K R := param_mem D i _
theorem end_mem (j : I) (z : Z) : endPoint B j z ∈ image n K R := param_mem D j _
theorem base_pos (i : I) (z : Z) : 0 < pivot D i (basePoint B i z) := param_pos D i _
theorem end_pos (j : I) (z : Z) : 0 < pivot D j (endPoint B j z) := param_pos D j _

theorem target_iff (i j : I) (z : Z) :
    z ∈ normalTarget B i j ↔ Maps.Domain D (basePoint B i z) (endPoint B j z) :=
  domain_window D (base_mem B i z) (end_mem B j z)

theorem target_cut (i j : I) (z : Z) :
    z ∈ normalTarget B i j ↔ ¬ Fields.CutLC B (basePoint B i z) (endPoint B j z) := by
  rw [target_iff,Fields.cut_iff B (base_mem B i z),Maps.Domain]
  exact and_iff_right (end_mem B j z)

end CutLocus47.ProjectiveNoChoice.Series

/- Source CutLocus/ProjectiveNormalCoordinates.lean -/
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

theorem open_pairs (i j : I) : IsOpen (normalTarget B i j) := by
  have hd := reg_difference (reg_end B j (U := Set.univ)) (reg_base B i)
  have hh : Regular (Set.univ : Set Z) (fun z => sq D (basePoint B i z) (endPoint B j z)) :=
    reg_form hd hd
  apply open_of_mem
  intro z hz
  exact hh.atPoint (x := z) trivial (upper_mem (show sq D _ _ < 1 from hz))

theorem pull_smooth {U : Set Z} {W : Z → M} (H : ChartDerivative B i d r)
    (hw : SM B U W) (l : Fin n × J) :
    Smooth U (fun z => r (basePoint B i z) (W z) l) := by
  refine evalS (matAxes B n) (fun z v => r (basePoint B i z) v l)
    (fun z v w => by rw [H.pull.add _ (base_pos B i z)];rfl)
    (fun z t v => by rw [H.pull.scale _ (base_pos B i z)];rfl) ?_ W hw
  intro v
  exact composeS (matAxes B n) (H.inverse_regular v l) (basePoint B i)
    (of_reg (reg_base B i)) (fun z _ => base_pos B i z)

variable (em : ∀ p : Prop, p ∨ ¬p)
include em

theorem smooth_output (H : ChartDerivative B i d r) :
    SM B Set.univ (output B i d) :=
  exp_smooth em (of_reg (reg_base B i)) (of_reg (reg_push B H))

theorem open_patch (j : I) (H : ChartDerivative B i d r) : IsOpen (expPatch B i j d) := by
  apply open_of_mem
  intro z hz
  exact (smooth_output B em H).cont (x := z) trivial (pivot_mem B j hz)

theorem open_normal (j : I) (H : ChartDerivative B i d r) : IsOpen (normalSource B i j d) := by
  have hh : SM B Set.univ (fun z : Z => d z.1 z.2) := of_reg (reg_push B H)
  apply open_of_mem
  intro z hz
  have hm : expPatch B i j d ∈ 𝓝 z := open_basis.mpr ⟨_,Set.Subset.rfl,open_patch B em j H,hz.1⟩
  exact inter_mem hm ((ca_mag B (hh.cont (x := z) trivial)) (upper_mem hz.2))

theorem forward_smooth (j : I) (H : ChartDerivative B i d r) {U : Set Z}
    (h : U ⊆ expPatch B i j d) : PairSmooth U (forward B i j d) :=
  ⟨fun l => (fstReg l).smooth, (SM.restrict (smooth_output B em H) (Set.subset_univ U)).chart j
    (fun _ hz => h hz)⟩

theorem vector_smooth (i j : I) : SM B (normalTarget B i j) (logVector B i j) :=
  log_smooth em (reg_base B i) (reg_end B j) (open_pairs B i j)
    (fun _ _ => base_mem B i _) (fun _ h => (target_iff B i j _).mp h)

theorem backward_smooth (j : I) (H : ChartDerivative B i d r) :
    PairSmooth (normalTarget B i j) (backward B i j r) :=
  ⟨fun l => (fstReg l).smooth,pull_smooth B H (vector_smooth B em i j)⟩

theorem squared_distance (i j : I) :
    Smooth (normalTarget B i j) (fun z =>
      dist D (basePoint B i z) (endPoint B j z) * dist D (basePoint B i z) (endPoint B j z)) :=
  dist_smooth em (reg_base B i) (reg_end B j) (open_pairs B i j)
    (fun _ _ => base_mem B i _) (fun _ h => (target_iff B i j _).mp h)

end CutLocus47.ProjectiveNoChoice.Series

/- Source CutLocus/ProjectiveNormalInverse.lean -/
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

variable {z : Model n J R × Model n J R}

theorem output_lc (H : ChartDerivative B i d r) (z : Z) (q : M) :
    Fields.ExpLC B (basePoint B i z) (d z.1 z.2) q ↔ output B i d z = q :=
  Fields.exp_formula B (base_mem B i z) (H.tangent z.1 z.2) q

theorem covered (H : ChartDerivative B i d r) (z : Z) : ∃ j, z ∈ expPatch B i j d :=
  cover D (Maps.exp_image D (base_mem B i z) (H.tangent _ _))

theorem represent (H : ChartDerivative B i d r) (h : z ∈ expPatch B i j d) :
    endPoint B j (forward B i j d z) = output B i d z :=
  embed_direct B j (Maps.exp_image D (base_mem B i z) (H.tangent _ _)) h

theorem along_forward (H : ChartDerivative B i d r) (h : z ∈ normalSource B i j d) :
    forward B i j d z ∈ normalTarget B i j ∧
    backward B i j r (forward B i j d z) = z := by
  have he := represent B H h.1
  have ha : Maps.Ball D (basePoint B i z) (d z.1 z.2) := ⟨H.tangent _ _,h.2⟩
  obtain ⟨ht,hk⟩ := Maps.log_exp D (base_mem B i z) ha
  constructor
  · apply (target_iff B i j _).mpr
    rw [he]
    exact ht
  · refine Prod.ext rfl ?_
    change r (basePoint B i z) (Maps.logarithm D (basePoint B i z)
      (endPoint B j (forward B i j d z))) = z.2
    rw [he,output,hk]
    exact H.left _ _

theorem along_backward (H : ChartDerivative B i d r) (h : z ∈ normalTarget B i j) :
    backward B i j r z ∈ normalSource B i j d ∧
    forward B i j d (backward B i j r z) = z := by
  have ht := (target_iff B i j z).mp h
  obtain ⟨ha,he,_⟩ := Maps.exp_log D (base_mem B i z) ht
  have hd : d (backward B i j r z).1 (backward B i j r z).2 = logVector B i j z :=
    H.right z.1 _ ha.1
  have hy : output B i d (backward B i j r z) = endPoint B j z := by
    rw [output,hd]
    exact he
  refine ⟨⟨?_,?_⟩,Prod.ext rfl ?_⟩
  · change 0 < pivot D j (output B i d (backward B i j r z))
    rw [hy]
    exact end_pos B j z
  · rw [hd];exact ha.2
  · change direct B j (output B i d (backward B i j r z)) = z.2
    rw [hy]
    exact direct_embed B j _

/-- In each pair of affine charts the normal exponential gives a bijection of
open subsets. The smoothness statements refer to the displayed representatives. -/
def coordinateEquiv (j : I) (H : ChartDerivative B i d r) :
    normalSource B i j d ≃ normalTarget B i j where
  toFun z := ⟨forward B i j d z.val,(along_forward B H z.property).1⟩
  invFun z := ⟨backward B i j r z.val,(along_backward B H z.property).1⟩
  left_inv z := Subtype.ext (along_forward B H z.property).2
  right_inv z := Subtype.ext (along_backward B H z.property).2

end CutLocus47.ProjectiveNoChoice.Series
