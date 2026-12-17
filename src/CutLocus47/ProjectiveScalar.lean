module
public import CutLocus47.ProjectiveNoChoice
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace CutLocus47.ProjectiveNoChoice.Scalar
open Filter Topology
open Reciprocal

/-! Only the least-upper-bound property for inhabited bounded sets is used.
The supremum is a supplied operation. No selection from examples of bounds. -/
class Complete (R : Type*) [ScalarOrder R] [SupSet R] : Prop where
  upper : ∀ {s : Set R}, (∃ b, ∀ t ∈ s, t ≤ b) → ∀ t ∈ s, t ≤ sSup s
  least : ∀ {s : Set R}, (∃ t, t ∈ s) → ∀ b, (∀ t ∈ s, t ≤ b) → sSup s ≤ b

section
variable {R : Type*} [ScalarOrder R] [SupSet R] [Complete R]

/-- A scalar conditional specified by its graph. Evaluating it in the
proof only requires a disjunction, with no boolean comparison. -/
def scalarBranch (p : Prop) (a b : R) :=
  sSup {x | (p ∧ x = a) ∨ (¬ p ∧ x = b)}

theorem branch_left {p : Prop} (hp : p) (a b : R) : scalarBranch p a b = a := by
  let U := {x | (p ∧ x = a) ∨ (¬ p ∧ x = b)}
  have hm : a ∈ U := .inl ⟨hp,rfl⟩
  have hb : ∀ t ∈ U, t ≤ a := by
    rintro _ (⟨_,rfl⟩|⟨hn,_⟩)
    · exact le_rfl
    · exact False.elim (hn hp)
  exact le_antisymm (Complete.least ⟨_,hm⟩ a hb) (Complete.upper ⟨_,hb⟩ a hm)

theorem branch_right {p : Prop} (hp : ¬ p) (a b : R) : scalarBranch p a b = b := by
  let U := {x | (p ∧ x = a) ∨ (¬ p ∧ x = b)}
  have hm : b ∈ U := .inr ⟨hp,rfl⟩
  have hb : ∀ t ∈ U, t ≤ b := by
    rintro _ (⟨hn,_⟩|⟨_,rfl⟩)
    · exact False.elim (hp hn)
    · exact le_rfl
  exact le_antisymm (Complete.least ⟨_,hm⟩ b hb) (Complete.upper ⟨_,hb⟩ b hm)

end

/-- Order topology in terms of open symmetric intervals. -/
class IntervalBasis (R : Type*) [CommRing R] [ScalarOrder R] [TopologicalSpace R] : Prop where
  mem : ∀ x : R, ∀ U : Set R,
    U ∈ 𝓝 x ↔ ∃ e : R, 0 < e ∧ ∀ z, |z-x| < e → z ∈ U

/- The weak and strict order laws are explicit. The generic conversion
from strict to weak order uses choice in the tested library. -/
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
section
variable {R : Type*} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R]

theorem one_pos : (0:R) < 1 := by
  have hle : (0:R) ≤ 1 := (IsStrictOrderedRing.toZeroLEOneClass (R := R)).zero_le_one
  apply lt_of_le_of_ne hle
  intro h
  obtain ⟨x,y,hxy⟩ := (IsStrictOrderedRing.toNontrivial (R := R)).exists_pair_ne
  apply hxy
  calc
    x = x * 1 := (mul_one x).symm
    _ = x * 0 := by rw [h]
    _ = y * 0 := by rw [mul_zero,mul_zero]
    _ = y * 1 := by rw [h]
    _ = y := mul_one _

theorem square_nonneg (x : R) : 0 ≤ x*x := by
  rcases totalLE 0 x with hx|hx
  · exact mul_nonneg hx hx
  · have hh := neg_nonneg.mpr hx
    rw [← neg_mul_neg]
    exact mul_nonneg hh hh

theorem square_strict {x y : R} (hx : 0 ≤ x) (h : x < y) : x*x < y*y :=
  (mul_le_mul_of_nonneg_right h.le hx).trans_lt (mul_lt_mul_of_pos_left h (hx.trans_lt h))

theorem square_unique {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x*x = y*y) : x = y := by
  rcases trichotomy x y with hl|he|hg
  · exact False.elim ((square_strict hx hl).ne h)
  · exact he
  · exact False.elim ((square_strict hy hg).ne h.symm)

variable [Reciprocal R]

theorem reciprocal_pos {x : R} (hx : 0 < x) : 0 < recip x := by
  apply noGe
  intro h
  have he := mul_le_mul_of_nonneg_right h hx.le
  rw [law _ hx.ne',zero_mul] at he
  exact not_le_of_gt one_pos he

theorem factor_small {e c : R} (he : 0 < e) (hc : 0 ≤ c) :
    ∃ d : R, 0 < d ∧ d*c < e := by
  have h : 0 < c+1 := add_pos_of_nonneg_of_pos hc one_pos
  let d := e * recip (c+1)
  have hd : 0 < d := mul_pos he (reciprocal_pos h)
  refine ⟨d,hd,?_⟩
  have hu := mul_lt_mul_of_pos_left (show c < c+1 from lt_add_of_pos_right _ one_pos) hd
  have h1 : d * (c+1) = e := by rw [show d = e * recip (c+1) from rfl, mul_assoc,law _ h.ne',mul_one]
  exact hu.trans_eq h1

theorem between {a b : R} (h : a < b) : ∃ c, a < c ∧ c < b := by
  obtain ⟨d,hd,hu⟩ := factor_small (sub_pos.mpr h) (show (0:R) ≤ 1 from one_pos.le)
  rw [mul_one] at hu
  exact ⟨d+a,lt_add_of_pos_left _ hd,lt_sub_iff_add_lt.mp hu⟩

variable [TopologicalSpace R] [IntervalBasis R]

theorem ball_mem (a : R) {e : R} (he : 0 < e) : {z | |z-a| < e} ∈ 𝓝 a :=
  (IntervalBasis.mem a _).mpr ⟨e,he,fun _ h => h⟩

theorem lower_mem {a b : R} (h : a < b) : {z | a < z} ∈ 𝓝 b := by
  refine (IntervalBasis.mem b _).mpr ⟨b-a,sub_pos.mpr h,?_⟩
  intro z hz
  have he := (absOpen.mp hz).1
  rw [neg_sub] at he
  exact (sub_lt_sub_iff_right b).mp he

theorem upper_mem {a b : R} (h : a < b) : {z | z < b} ∈ 𝓝 a := by
  refine (IntervalBasis.mem a _).mpr ⟨b-a,sub_pos.mpr h,?_⟩
  intro z hz
  exact (sub_lt_sub_iff_right a).mp (absOpen.mp hz).2

theorem near {U : Set R} (h : U ∈ 𝓝 (0:R)) :
    ∃ e : R, 0 < e ∧ ∀ t, -e < t → t < e → t ∈ U := by
  obtain ⟨e,he,hu⟩ := (IntervalBasis.mem 0 U).mp h
  exact ⟨e,he,fun t ht hk => hu _ (by rw [sub_zero]; exact absOpen.mpr ⟨ht,hk⟩)⟩

theorem cluster : ClusterZero R := by
  constructor
  intro s hs
  obtain ⟨e,he,hu⟩ := near hs
  obtain ⟨d,hd,hde⟩ := between he
  exact ⟨d,hu d ((neg_neg_of_pos he).trans hd) hde,hd.ne'⟩

theorem separated : Separated R := by
  constructor
  intro x y h
  rcases trichotomy x y with hxy|e|hyx
  · obtain ⟨z,hx,hy⟩ := between hxy
    obtain ⟨w,hw,hz⟩ := h _ (upper_mem hx) _ (lower_mem hy)
    exact False.elim (lt_irrefl w (lt_trans hw hz))
  · exact e
  · obtain ⟨z,hy,hx⟩ := between hyx
    obtain ⟨w,hw,hz⟩ := h _ (lower_mem hx) _ (upper_mem hy)
    exact False.elim (lt_irrefl w (lt_trans hz hw))

theorem small_input {f : R → R} (h : ContinuousAt f 0) {e : R} (he : 0 < e) :
    {z | |f z - f 0| < e} ∈ 𝓝 (0:R) := h (ball_mem (f 0) he)

theorem cont_add {f g : R → R} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) :
    ContinuousAt (fun z => f z + g z) 0 := by
  intro U hU
  obtain ⟨e,he,hu⟩ := (IntervalBasis.mem (f 0 + g 0) U).mp hU
  obtain ⟨d,hd,hde⟩ := factor_small he (add_nonneg (one_pos (R := R)).le one_pos.le)
  rw [mul_add,mul_one] at hde
  apply mem_of_superset (inter_mem (small_input hf hd) (small_input hg hd))
  rintro z ⟨hz,hw⟩
  apply hu
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans_lt ((add_lt_add hz hw).trans hde)

theorem cont_mul {f g : R → R} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) :
    ContinuousAt (fun z => f z * g z) 0 := by
  intro U hU
  obtain ⟨e,he,hu⟩ := (IntervalBasis.mem (f 0 * g 0) U).mp hU
  obtain ⟨d,hd,hde⟩ := factor_small he
    (add_nonneg (add_nonneg (abs_nonneg (g 0)) one_pos.le) (abs_nonneg (f 0)))
  apply mem_of_superset (inter_mem (small_input hf hd) (small_input hg (ltMeet hd one_pos)))
  rintro z ⟨hfz,hgz⟩
  have hf' : |f z - f 0| ≤ d := le_of_lt hfz
  have hg' : |g z - g 0| ≤ d := (le_of_lt hgz).trans (lowerLeft _ _)
  have hk : |g z| ≤ |g 0| + 1 := by
    have hh := abs_add_le (g 0) (g z - g 0)
    rw [add_sub_cancel] at hh
    exact hh.trans (add_le_add le_rfl ((le_of_lt hgz).trans (lowerRight _ _)))
  apply hu
  rw [show f z * g z - f 0 * g 0 =
    (f z - f 0) * g z + (g z - g 0) * f 0 by ring]
  apply (abs_add_le _ _).trans_lt
  rw [absProduct,absProduct]
  rw [mul_add] at hde
  refine lt_of_le_of_lt (add_le_add ?_ ?_) hde
  · exact (mul_le_mul_of_nonneg_right hf' (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left hk hd.le)
  · exact mul_le_mul_of_nonneg_right hg' (abs_nonneg _)

theorem scalar_actions : PathActions R R := ⟨fun h k => cont_add h k, fun h k => cont_mul h k⟩
theorem scalar_product : PathProduct R R := ⟨fun h k => cont_mul h k⟩

/-! A pointwise sign test and a least-upper-bound argument replace the
mean value theorem. The bound is valid on every closed interval. -/
variable {f v : R → R} {a b x : R}

theorem local_sign (hf : Derives f v) (hx : 0 < v x) :
    ∃ e : R, 0 < e ∧
      (∀ y, x-e < y → y < x → f y < f x) ∧
      (∀ y, x < y → y < x+e → f x < f y) := by
  obtain ⟨d,hd,h0,h⟩ := hf x
  have hh : 0 < d 0 := h0.symm ▸ hx
  obtain ⟨e,he,hp⟩ := near (hd (lower_mem hh))
  have eq (y : R) : f y = f x + (y-x)*d (y-x) := by
    simpa only [add_sub_cancel, add_zero,smul_eq_mul] using h (y-x)
  refine ⟨e,he,?_,?_⟩
  · intro y hl hu
    have hl' : -e < y-x := by
      rw [lt_sub_iff_add_lt,add_comm,← sub_eq_add_neg]
      exact hl
    have hu' : y-x < 0 := sub_neg.mpr hu
    rw [eq y]
    exact (add_lt_add_right (mul_neg_of_neg_of_pos hu' (hp _ hl' (hu'.trans he))) (f x)).trans_eq (add_zero _)
  · intro y hl hu
    have hl' : 0 < y-x := sub_pos.mpr hl
    have hu' : y-x < e := sub_lt_iff_lt_add.mpr (by rw [add_comm]; exact hu)
    rw [eq y]
    exact lt_add_of_pos_right _ (mul_pos hl' (hp _ ((neg_neg_of_pos he).trans hl') hu'))

theorem neg_derives (hf : Derives f v) : Derives (fun t => -f t) (fun t => -v t) := by
  let : PathActions R R := scalar_actions
  intro t
  simpa only [zero_smul,zero_add,neg_one_smul] using (slope_const R (-1:R)).scale (hf t)

theorem tilt (hf : Derives f v) (d : R) :
    Derives (fun t => f t + d*t) (fun t => v t+d) := by
  let : PathActions R R := scalar_actions
  intro x
  have h : Slope (fun t => d*(x+t)) d := by
    refine ⟨fun _ => d,const_cont,rfl,?_⟩
    intro t
    simp only [add_zero,mul_add,smul_eq_mul,mul_comm t d]
  exact (hf x).add h

variable [SupSet R] [Complete R]

theorem compare_pos (hf : Derives f v) (hab : a ≤ b)
    (hp : ∀ t, a ≤ t → t ≤ b → 0 < v t) : f a ≤ f b := by
  let B : Set R := {t | a ≤ t ∧ t ≤ b ∧ f a ≤ f t}
  have ha : a ∈ B := ⟨le_rfl,hab,le_rfl⟩
  have hb : ∀ t ∈ B, t ≤ b := fun _ h => h.2.1
  let s := sSup B
  have lo : a ≤ s := Complete.upper ⟨b,hb⟩ a ha
  have hi : s ≤ b := Complete.least ⟨a,ha⟩ b hb
  obtain ⟨e,he,hl,hr⟩ := local_sign hf (hp s lo hi)
  have hs : f a ≤ f s := by
    apply noGt
    intro hn
    have hh : s ≤ s-e := by
      refine Complete.least ⟨a,ha⟩ _ ?_
      intro t ht
      apply noGt
      intro hk
      have ht' : t ≤ s := Complete.upper ⟨b,hb⟩ t ht
      have hj : t < s := lt_of_le_of_ne ht' (fun eq => by
        have hfa : f a ≤ f t := ht.2.2
        rw [eq] at hfa
        exact (not_le_of_gt hn) hfa)
      exact (not_le_of_gt ((hl t hk hj).trans hn)) ht.2.2
    exact (not_le_of_gt (sub_lt_self _ he)) hh
  have hh : b ≤ s := by
    apply noGt
    intro hn
    obtain ⟨t,ht,hu⟩ := between (ltMeet hn (lt_add_of_pos_right s he))
    have ht' : t ∈ B := ⟨lo.trans ht.le,hu.le.trans (lowerLeft _ _),
      hs.trans (hr _ ht (hu.trans_le (lowerRight _ _))).le⟩
    exact (not_le_of_gt ht) (Complete.upper ⟨b,hb⟩ t ht')
  exact hs.trans_eq (congrArg f (le_antisymm hi hh))

theorem compare (hf : Derives f v) (hab : a ≤ b)
    (hp : ∀ t, a ≤ t → t ≤ b → 0 ≤ v t) : f a ≤ f b := by
  apply noGt
  intro hn
  obtain ⟨d,hd,hsmall⟩ := factor_small (sub_pos.mpr hn) (sub_nonneg.mpr hab)
  have h := compare_pos (tilt hf d) hab (fun t ht hu => add_pos_of_nonneg_of_pos (hp t ht hu) hd)
  change f a + d*a ≤ f b + d*b at h
  rw [mul_sub] at hsmall
  have h' : f a - f b ≤ d*b - d*a := by
    rw [sub_le_iff_le_add,sub_add_eq_add_sub,le_sub_iff_add_le,add_comm (d*b)]
    exact h
  exact not_le_of_gt hsmall h'

theorem compare_neg (hf : Derives f v) (hab : a ≤ b)
    (hp : ∀ t, a ≤ t → t ≤ b → v t ≤ 0) : f b ≤ f a :=
  by
    have he := compare (a := a) (b := b) (neg_derives hf) hab (fun t ht hu => neg_nonneg.mpr (hp t ht hu))
    exact neg_le_neg_iff.mp he

theorem constant_on (hf : Derives f (fun _ => 0)) (hab : a ≤ b) : f a = f b :=
  le_antisymm (compare hf hab (fun _ _ _ => le_rfl)) (compare_neg hf hab (fun _ _ _ => le_rfl))

theorem scalar_constancy : ScalarConstancy R := by
  intro f hf t
  rcases totalLE t 0 with h|h
  · exact constant_on hf h
  · exact (constant_on hf h).symm

/-! Harmonic motion. At this stage no angle, length of a quarter turn,
addition law, unit-circle law or inverse function has been supplied. -/
structure Oscillator (R : Type*) [CommRing R] [TopologicalSpace R] where
  C : R → R
  S : R → R
  c0 : C 0 = 1
  s0 : S 0 = 0
  dc : Derives C (fun t => -S t)
  ds : Derives S C

theorem shift (hf : Derives f v) (d : R) :
    Derives (fun t => f (d+t)) (fun t => v (d+t)) := by
  intro t
  simpa only [add_assoc] using hf (d+t)

theorem plus {g w : R → R} (hf : Derives f v) (hg : Derives g w) :
    Derives (fun t => f t + g t) (fun t => v t + w t) := by
  let : PathActions R R := scalar_actions
  exact fun t => (hf t).add (hg t)

theorem times {g w : R → R} (hf : Derives f v) (hg : Derives g w) :
    Derives (fun t => f t * g t) (fun t => v t * g t + f t * w t) := by
  let : PathActions R R := scalar_actions
  let : PathProduct R R := scalar_product
  exact hf.prod hg

variable (o : Oscillator R)

theorem add_cos (d t : R) :
    o.C (d+t) * o.C t + o.S (d+t) * o.S t = o.C d := by
  have he : Derives (fun t => o.C (d+t) * o.C t + o.S (d+t) * o.S t) (fun _ => 0) := by
    intro x
    have hh := (plus (times (shift o.dc d) o.dc) (times (shift o.ds d) o.ds)) x
    dsimp only at hh
    rw [show -o.S (d+x)*o.C x + o.C (d+x)* -o.S x +
      (o.C (d+x)*o.S x + o.S (d+x)*o.C x) = 0 by ring] at hh
    exact hh
  simpa only [add_zero,o.c0,o.s0,mul_one,mul_zero] using scalar_constancy _ he t

theorem diff_cos (s t : R) :
    o.C t * o.C s + o.S t * o.S s = o.C (t-s) := by
  simpa only [sub_add_cancel] using add_cos o (t-s) s

theorem unit (t : R) : o.C t * o.C t + o.S t * o.S t = 1 := by
  rw [diff_cos o,sub_self,o.c0]

/-! Supremum of the initial interval of positivity. -/
def initialSet (f : R → R) : Set R := {t | 0 ≤ t ∧ ∀ x, 0 ≤ x → x ≤ t → 0 < f x}

theorem neighbourhood (hf : Derives f v) {U : Set R} (h : U ∈ 𝓝 (f x)) :
    ∃ e : R, 0 < e ∧ ∀ y, x-e < y → y < x+e → f y ∈ U := by
  let : PathActions R R := scalar_actions
  have hc := (hf x).cont
  have hu : U ∈ 𝓝 (f (x+0)) := by rwa [add_zero]
  obtain ⟨e,he,hp⟩ := near (hc hu)
  refine ⟨e,he,?_⟩
  intro y hl hr
  have h1 : -e < y-x := by
    rw [lt_sub_iff_add_lt,add_comm,← sub_eq_add_neg]
    exact hl
  have h2 : y-x < e := by rw [sub_lt_iff_lt_add,add_comm]; exact hr
  have hh : f (x + (y-x)) ∈ U := hp _ h1 h2
  rwa [add_sub_cancel] at hh

theorem initial_pos (hf : Derives f v) (h0 : 0 < f 0) : ∃ t, t ∈ initialSet f ∧ 0 < t := by
  obtain ⟨e,he,h⟩ := neighbourhood hf (lower_mem h0)
  obtain ⟨t,ht,hte⟩ := between he
  refine ⟨t,⟨ht.le,?_⟩,ht⟩
  intro x hx hu
  exact h x ((sub_lt_self _ he).trans_le hx) (hu.trans_lt (by rwa [zero_add]))

theorem prefix_end (hf : Derives f v) (h0 : 0 < f 0)
    (hb : ∃ b, ∀ t ∈ initialSet f, t ≤ b) :
    let l := sSup (initialSet f)
    0 < l ∧ (∀ t, 0 ≤ t → t < l → 0 < f t) ∧ f l = 0 := by
  let l := sSup (initialSet f)
  obtain ⟨u,hu,hu'⟩ := initial_pos hf h0
  have hl : 0 < l := hu'.trans_le (Complete.upper hb u hu)
  have before : ∀ t, 0 ≤ t → t < l → 0 < f t := by
    intro t ht hs
    apply noGe
    intro hn
    have hj : l ≤ t := by
      refine Complete.least ⟨u,hu⟩ _ ?_
      intro y hy
      exact noGt (fun h => (not_le_of_gt (hy.2 t ht h.le)) hn)
    exact (not_le_of_gt hs) hj
  refine ⟨hl,before,le_antisymm ?_ ?_⟩
  · apply noGt
    intro h
    obtain ⟨e,he,hp⟩ := neighbourhood hf (lower_mem (show 0 < f l from h))
    obtain ⟨y,hy,hu'⟩ := between (lt_add_of_pos_right l he)
    have hmem : y ∈ initialSet f := by
      refine ⟨(hl.trans hy).le,?_⟩
      intro t ht hb'
      rcases ltGe t l with htl|htl
      · exact before _ ht htl
      · exact hp t ((sub_lt_self _ he).trans_le htl) (hb'.trans_lt hu')
    exact not_le_of_gt hy (Complete.upper hb _ hmem)
  · apply noGt
    intro h
    obtain ⟨e,he,hp⟩ := neighbourhood hf (upper_mem (show f l < 0 from h))
    obtain ⟨y,hy,hu'⟩ := between (joinLt hl (sub_lt_self l he))
    have hlt : f y < 0 := hp y ((upperRight _ _).trans_lt hy)
      (hu'.trans (lt_add_of_pos_right l he))
    exact (not_le_of_gt (before y ((upperLeft _ _).trans hy.le) hu')) hlt.le

theorem positive_start : 0 < o.C 0 := by rw [o.c0]; exact one_pos

theorem sine_grows : ∀ b : R, 0 < b → ∃ t, 0 < t ∧ t < b ∧ 0 < o.S t := by
  intro b hb
  obtain ⟨e,he,_,hr⟩ := local_sign o.ds (positive_start o)
  obtain ⟨t,ht,hu⟩ := between (ltMeet he hb)
  have hh := hr t ht (by rw [zero_add]; exact hu.trans_le (lowerLeft _ _))
  rw [o.s0] at hh
  exact ⟨t,ht,hu.trans_le (lowerRight _ _),hh⟩

theorem cosine_bounded : ∃ b, ∀ t ∈ initialSet o.C, t ≤ b := by
  obtain ⟨p,hp,hp0⟩ := initial_pos o.dc (positive_start o)
  obtain ⟨t,ht,htp,hs⟩ := sine_grows o p hp0
  have hc : 0 < o.C t := hp.2 t ht.le htp.le
  let d := recip (o.S t) * o.C t
  have hd : 0 < d := mul_pos (reciprocal_pos hs) hc
  refine ⟨t+d,?_⟩
  intro y hy
  rcases leGt y t with hyt|hyt
  · exact hyt.trans (lt_add_of_pos_right _ hd).le
  have hm : ∀ z, t ≤ z → z ≤ y → o.S t ≤ o.S z := by
    intro z hz hzy
    exact compare o.ds hz (fun u hu hu' => (hy.2 _ (ht.le.trans hu) (hu'.trans hzy)).le)
  have hh := compare_neg (tilt o.dc (o.S t)) hyt.le (by
    intro z hz hzy
    rw [add_comm,← sub_eq_add_neg,sub_nonpos]
    exact hm z hz hzy)
  change o.C y + o.S t * y ≤ o.C t + o.S t * t at hh
  have hl : o.S t * y ≤ o.C t + o.S t * t :=
    (lt_add_of_pos_left _ (hy.2 y hy.1 le_rfl)).le.trans hh
  apply noGt
  intro h
  have hu := mul_lt_mul_of_pos_left h hs
  have eq : o.S t * d = o.C t := by
    unfold d
    rw [← mul_assoc,mul_comm (o.S t),law _ hs.ne',one_mul]
  rw [mul_add,eq,add_comm] at hu
  exact not_le_of_gt hu hl

def quarter (o : Oscillator R) : R := sSup (initialSet o.C)

theorem quarter_spec : 0 < quarter o ∧
    (∀ t, 0 ≤ t → t < quarter o → 0 < o.C t) ∧ o.C (quarter o) = 0 :=
  prefix_end o.dc (positive_start o) (cosine_bounded o)

theorem cos_nonneg {t : R} (ht : 0 ≤ t) (hu : t ≤ quarter o) : 0 ≤ o.C t := by
  rcases ltGe t (quarter o) with h|h
  · exact ((quarter_spec o).2.1 t ht h).le
  · rw [le_antisymm hu h,(quarter_spec o).2.2]

theorem sin_pos {t : R} (ht : 0 < t) (hu : t ≤ quarter o) : 0 < o.S t := by
  obtain ⟨x,hx,hxt,hs⟩ := sine_grows o t ht
  exact hs.trans_le (compare o.ds hxt.le (fun _ hl hr => cos_nonneg o (hx.le.trans hl) (hr.trans hu)))

theorem sin_quarter : o.S (quarter o) = 1 := by
  have h := unit o (quarter o)
  rw [(quarter_spec o).2.2,zero_mul,zero_add] at h
  exact square_unique (sin_pos o (quarter_spec o).1 le_rfl).le one_pos.le (h.trans (one_mul _).symm)

theorem cos_strict {s t : R} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ quarter o) :
    o.C t < o.C s := by
  have hd := neg_derives o.dc
  obtain ⟨e,he,hl,_⟩ := local_sign hd
    (x := t) (by simpa only [neg_neg] using sin_pos o (hs.trans_lt hst) ht)
  obtain ⟨y,hy,hyt⟩ := between (joinLt hst (sub_lt_self _ he))
  have hty := neg_lt_neg_iff.mp (hl y ((upperRight _ _).trans_lt hy) hyt)
  refine hty.trans_le (compare_neg o.dc ((upperLeft _ _).trans hy.le) ?_)
  intro z hz hzy
  apply neg_nonpos.mpr
  rcases ltGe 0 z with h|h
  · exact (sin_pos o h ((hzy.trans hyt.le).trans ht)).le
  · rw [le_antisymm h (hs.trans hz),o.s0]

/-! Invert the squared cosine directly. The convention for q ≥ 1
makes this a total scalar function, including outside the unit interval. -/
theorem derivative_const (c : R) : Derives (fun _ : R => c) (fun _ => 0) :=
  fun _ => slope_const _ _

theorem derivative_id : Derives (fun t : R => t) (fun _ => 1) := by
  intro t
  exact ⟨fun _ => 1,const_cont,rfl,fun x => by
    simp only [add_zero,smul_eq_mul,mul_one]⟩

theorem subtract {g w : R → R} (hf : Derives f v) (hg : Derives g w) :
    Derives (fun t => f t - g t) (fun t => v t - w t) := by
  let : PathActions R R := scalar_actions
  exact hf.diff hg

theorem prefix_bound {g : R → R} {b : R} (hb : 0 ≤ b) (h : g b ≤ 0) :
    ∀ x ∈ initialSet g, x ≤ b :=
  fun _ hx => noGt (fun hl => not_le_of_gt (hx.2 b hb hl.le) h)

theorem sqrt_exists {q : R} (hq : 0 < q) : ∃ t, 0 < t ∧ t*t = q := by
  have hd := subtract (derivative_const q) (times derivative_id derivative_id)
  have he : 0 < q - 0*0 := by rw [zero_mul,sub_zero]; exact hq
  have hb : q ≤ (q+1)*(q+1) := by
    have hh := add_nonneg (square_nonneg q) (add_nonneg hq.le one_pos.le)
    exact sub_nonneg.mp (by rw [show (q+1)*(q+1)-q = q*q+(q+1) by ring]; exact hh)
  have hl := prefix_bound (g := fun x => q-x*x) (add_nonneg hq.le one_pos.le)
    (sub_nonpos.mpr hb)
  have hp := prefix_end hd he ⟨q+1,hl⟩
  exact ⟨_,hp.1,(sub_eq_zero.mp hp.2.2).symm⟩

def inverseSq (o : Oscillator R) (q : R) : R :=
  scalarBranch (q < 1) (sSup (initialSet (fun t => o.C t * o.C t - q))) 0

theorem inverse_spec {q : R} (hq : 0 ≤ q) (hu : q ≤ 1) :
    0 ≤ inverseSq o q ∧ inverseSq o q ≤ quarter o ∧
    o.C (inverseSq o q) * o.C (inverseSq o q) = q := by
  unfold inverseSq
  rcases ltGe q 1 with h|h
  · rw [branch_left h]
    let g := fun t => o.C t * o.C t - q
    have hd := subtract (times o.dc o.dc) (derivative_const q)
    have h0 : 0 < g 0 := by unfold g; rw [o.c0,one_mul]; exact sub_pos.mpr h
    have hl : g (quarter o) ≤ 0 := by
      unfold g
      rw [(quarter_spec o).2.2,zero_mul]
      exact sub_nonpos.mpr hq
    have hb := prefix_bound (quarter_spec o).1.le hl
    have he := prefix_end hd h0 ⟨quarter o,hb⟩
    obtain ⟨t,ht,_⟩ := initial_pos hd h0
    exact ⟨he.1.le,Complete.least ⟨t,ht⟩ _ hb,sub_eq_zero.mp he.2.2⟩
  · rw [branch_right h.not_gt]
    have e := le_antisymm hu h
    exact ⟨le_rfl,(quarter_spec o).1.le,by rw [o.c0,one_mul,e]⟩

theorem cos_sq_bound (t : R) : o.C t * o.C t ≤ 1 := by
  have h := unit o t
  exact (le_add_of_nonneg_right (square_nonneg (o.S t))).trans_eq h

theorem inverse_cos {t : R} (ht : 0 ≤ t) (hu : t ≤ quarter o) :
    inverseSq o (o.C t * o.C t) = t := by
  let r := inverseSq o (o.C t * o.C t)
  obtain ⟨hr,hl,he⟩ := inverse_spec o (square_nonneg _) (cos_sq_bound o t)
  have hc : o.C r = o.C t := square_unique (cos_nonneg o hr hl) (cos_nonneg o ht hu) he
  rcases trichotomy r t with h|h|h
  · exact False.elim ((cos_strict o hr h hu).ne hc.symm)
  · exact h
  · exact False.elim ((cos_strict o ht h hl).ne hc)

theorem inverse_zero {q : R} (hq : 0 ≤ q) : inverseSq o q = quarter o ↔ q = 0 := by
  constructor
  · intro h
    rcases leGt q 1 with hu|hu
    · have he := (inverse_spec o hq hu).2.2
      rw [h,(quarter_spec o).2.2,zero_mul] at he
      exact he.symm
    · rw [inverseSq,branch_right (not_lt_of_ge hu.le)] at h
      exact False.elim ((quarter_spec o).1.ne h)
  · rintro rfl
    have h := inverse_cos o (quarter_spec o).1.le le_rfl
    rwa [(quarter_spec o).2.2,zero_mul] at h

theorem inverse_range {q : R} (hq : 0 ≤ q) :
    0 ≤ inverseSq o q ∧ inverseSq o q ≤ quarter o := by
  rcases leGt q 1 with h|h
  · exact ⟨(inverse_spec o hq h).1,(inverse_spec o hq h).2.1⟩
  · rw [inverseSq,branch_right (not_lt_of_ge h.le)]
    exact ⟨le_rfl,(quarter_spec o).1.le⟩

/-! Squared norms and the finite-row Schwarz bound by orthogonal subtraction. -/
variable {K ι : Type*} [Ring K] [StarRing K] [Algebra R K]

structure SquareNorm (R K : Type*) [CommRing R] [ScalarOrder R]
    [Ring K] [StarRing K] [Algebra R K] where
  q : K → R
  nonzero : (1:K) ≠ 0
  nonneg : ∀ a, 0 ≤ q a
  definite : ∀ a, q a = 0 → a = 0
  left : ∀ a, star a * a = q a • (1:K)
  right : ∀ a, a * star a = q a • (1:K)
  conjugate : RealStar R K

variable (N : SquareNorm R K)

theorem scalar_faithful {a b : R} (e : a • (1:K) = b • (1:K)) (hne : (1:K) ≠ 0) : a = b := by
  let : Nontrivial K := ⟨1,0,hne⟩
  apply sub_eq_zero.mp
  apply vanish_one (K := K)
  rw [sub_smul,e,sub_self]

theorem norm_zero : N.q 0 = 0 := by
  apply scalar_faithful _ N.nonzero
  rw [← N.left,star_zero,zero_mul,zero_smul]

theorem norm_scalar (t : R) : N.q (t • (1:K)) = t*t := by
  apply scalar_faithful _ N.nonzero
  rw [← N.left,N.conjugate,star_one,smul_mul_assoc,one_mul,smul_smul]

include N in
theorem axes : ImaginaryAxes R K := by
  intro b
  rcases ltGe 0 (N.q b.val) with h|h
  · obtain ⟨t,ht,he⟩ := sqrt_exists h
    refine Or.inr ⟨t,recip t • b.val,?_,?_,?_⟩
    · rw [smul_smul,mul_comm,law _ ht.ne',one_smul]
    · rw [N.conjugate,b.property,smul_neg]
    · rw [N.conjugate,smul_mul_assoc,mul_smul_comm,N.left,← he,
        smul_smul (recip t) (t*t),← mul_assoc,law _ ht.ne',one_mul,
        smul_smul,law _ ht.ne',one_smul]
  · exact Or.inl (N.definite _ (le_antisymm h (N.nonneg _)))

theorem sum_bounds (g : ι → R) (h : ∀ i, 0 ≤ g i) (s : List ι) :
    0 ≤ (s.map g).sum ∧ ∀ i ∈ s, g i ≤ (s.map g).sum := by
  induction s with
  | nil =>
    rw [List.map_nil,List.sum_nil]
    exact ⟨le_rfl,fun _ hi => False.elim (List.not_mem_nil hi)⟩
  | cons a s ih =>
    rw [List.map_cons,List.sum_cons]
    refine ⟨add_nonneg (h a) ih.1,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with e|e
    · rw [e]; exact le_add_of_nonneg_right ih.1
    · exact (ih.2 i e).trans (le_add_of_nonneg_left (h a))

variable [Enumeration ι]

theorem row_square (z : ι → K) : corr z z = (total (fun i => N.q (z i))) • (1:K) := by
  simp only [corr,N.right,total_smul]

include N in
theorem row_definite (z : ι → K) (h : corr z z = 0) : z = 0 := by
  have hh : (total (fun i => N.q (z i))) = 0 := scalar_faithful
    ((row_square N z).symm.trans (h.trans (zero_smul R (1:K)).symm)) N.nonzero
  funext i
  have hb := sum_bounds (fun j => N.q (z j)) (fun j => N.nonneg (z j)) Enumeration.items
  exact N.definite _ (le_antisymm ((hb.2 i (Enumeration.covers _)).trans_eq hh) (N.nonneg _))

theorem residual {x y : ι → K} (hx : corr x x = 1) (hy : corr y y = 1) :
    let a := corr x y
    corr (y - phase a x) (y - phase a x) = (1-N.q a) • (1:K) := by
  let a := corr x y
  let z := y - phase a x
  have hp : corr x z = 0 := by rw [show z = y - phase a x from rfl,corr_sub,corr_phase,hx,mul_one,sub_self]
  have hr : corr z x = 0 := by rw [← corr_star,hp,star_zero]
  have he : corr y z = (1-N.q a) • (1:K) := by
    unfold z
    rw [corr_sub,hy,corr_phase,← corr_star x y,sub_smul,one_smul,← N.right]
  change corr z (y - phase a x) = _
  rw [corr_sub,corr_phase,hr,mul_zero,sub_zero,← corr_star,he,N.conjugate,star_one]

theorem schwarz {x y : ι → K} (hx : corr x x = 1) (hy : corr y y = 1) :
    N.q (corr x y) ≤ 1 := by
  let z := y - phase (corr x y) x
  have hh : (total (fun i => N.q (z i))) = 1 - N.q (corr x y) :=
    scalar_faithful ((row_square N z).symm.trans (residual N hx hy)) N.nonzero
  exact sub_nonneg.mp ((sum_bounds (fun i => N.q (z i)) (fun i => N.nonneg (z i)) Enumeration.items).1.trans_eq hh)

def angle (o : Oscillator R) (N : SquareNorm R K) : Angle R K where
  C := o.C
  S := o.S
  L := quarter o
  read a := inverseSq o (N.q a)
  unit := unit o
  c0 := o.c0
  s0 := o.s0
  cL := (quarter_spec o).2.2
  sL := sin_quarter o
  pos := (quarter_spec o).1
  folded t ht hu := by rw [norm_scalar]; exact inverse_cos o ht hu
  bound t := (inverse_range o (N.nonneg _)).2
  zero a := (inverse_zero o (N.nonneg a)).trans
    ⟨N.definite a,fun h => by rw [h,norm_zero]⟩

theorem trig : TrigSlopes (angle o N) := ⟨o.dc,o.ds⟩

theorem norm_laws : AngleNorm (angle o N) ι := by
  constructor
  · intro x y _ _
    exact inverse_range o (N.nonneg (corr x y))
  · intro x y hx hy
    let a := corr x y
    have hh := (inverse_spec o (N.nonneg a) (schwarz N hx hy)).2.2
    change star a * a = (o.C (inverseSq o (N.q a)) * o.C (inverseSq o (N.q a))) • (1:K) ∧
      a * star a = (o.C (inverseSq o (N.q a)) * o.C (inverseSq o (N.q a))) • (1:K)
    rw [N.left,N.right,hh]
    exact ⟨rfl,rfl⟩
  · intro a b h
    rw [N.left,N.left] at h
    exact congrArg (inverseSq o) (scalar_faithful h N.nonzero)
  · intro t ht hu
    exact (sin_pos o ht hu).ne'
end
section
variable {R : Type*} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R]


/-! Concrete coefficient formulas over the ordered scalar ring. -/
theorem square_zero {a : R} (h : a*a = 0) : a = 0 := by
  rcases trichotomy a 0 with hn|hz|hp
  · have hh := mul_pos (neg_pos.mpr hn) (neg_pos.mpr hn)
    rw [neg_mul_neg,h] at hh
    exact False.elim (lt_irrefl _ hh)
  · exact hz
  · exact False.elim ((mul_pos hp hp).ne h.symm)

theorem split_zero {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 0) :
    a = 0 ∧ b = 0 :=
  ⟨le_antisymm ((le_add_of_nonneg_right hb).trans_eq h) ha,
   le_antisymm ((le_add_of_nonneg_left ha).trans_eq h) hb⟩

theorem scalar_two (a : R) (h : a = -a) : a = 0 := by
  rcases trichotomy 0 a with hp|hz|hn
  · exact False.elim ((hp.trans_eq h).not_ge (neg_nonpos.mpr hp.le))
  · exact hz.symm
  · exact False.elim (((neg_pos.mpr hn).trans_eq h.symm).not_ge hn.le)

def realNorm (R : Type*) [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
    [AddLeftStrictMono R] [AddRightStrictMono R] [StarRing R] [TrivialStar R] : SquareNorm R R where
  q a := a*a
  nonzero := (one_pos (R := R)).ne'
  nonneg := square_nonneg
  definite _ h := square_zero h
  left a := by rw [star_trivial,smul_eq_mul,mul_one]
  right a := by rw [star_trivial,smul_eq_mul,mul_one]
  conjugate a x := by rw [star_trivial,star_trivial]

def complexSq (z : CPlane R) := z.re*z.re+z.im*z.im

theorem complex_product (z : CPlane R) : star z * z = complexSq z • (1:CPlane R) := by
  apply QuadraticAlgebra.ext <;>
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_star,
      QuadraticAlgebra.im_star,QuadraticAlgebra.re_smul,QuadraticAlgebra.im_smul,
      QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,smul_eq_mul,complexSq] <;> ring

def complexNorm (R : Type*) [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
    [AddLeftStrictMono R] [AddRightStrictMono R] : SquareNorm R (CPlane R) where
  q := complexSq
  nonzero h := (one_pos (R := R)).ne' (congrArg QuadraticAlgebra.re h)
  nonneg z := add_nonneg (square_nonneg _) (square_nonneg _)
  definite z h := by
    obtain ⟨hr,hi⟩ := split_zero (square_nonneg z.re) (square_nonneg z.im) h
    exact QuadraticAlgebra.ext (square_zero hr) (square_zero hi)
  left := complex_product
  right z := (mul_comm z (star z)).trans (complex_product z)
  conjugate t z := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_star,QuadraticAlgebra.im_star,QuadraticAlgebra.re_smul,
        QuadraticAlgebra.im_smul,smul_eq_mul] <;> ring

def quatSq (z : Quaternion R) :=
  (z.re*z.re+z.imI*z.imI)+(z.imJ*z.imJ+z.imK*z.imK)

theorem quat_product (z : Quaternion R) : star z * z = quatSq z • (1:Quaternion R) := by
  apply Quaternion.ext <;>
    simp only [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
      Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star,
      Quaternion.re_smul,Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul,
      Quaternion.re_one,Quaternion.imI_one,Quaternion.imJ_one,Quaternion.imK_one,
      smul_eq_mul,quatSq] <;> ring

def quaternionNorm (R : Type*) [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
    [AddLeftStrictMono R] [AddRightStrictMono R] : SquareNorm R (Quaternion R) where
  q := quatSq
  nonzero h := (one_pos (R := R)).ne' (congrArg (fun z : Quaternion R => z.re) h)
  nonneg z := add_nonneg (add_nonneg (square_nonneg _) (square_nonneg _))
    (add_nonneg (square_nonneg _) (square_nonneg _))
  definite z h := by
    obtain ⟨hr,hi⟩ := split_zero (add_nonneg (square_nonneg z.re) (square_nonneg z.imI))
      (add_nonneg (square_nonneg z.imJ) (square_nonneg z.imK)) h
    obtain ⟨hr,ha⟩ := split_zero (square_nonneg z.re) (square_nonneg z.imI) hr
    obtain ⟨hb,hc⟩ := split_zero (square_nonneg z.imJ) (square_nonneg z.imK) hi
    exact Quaternion.ext _ _ (square_zero hr) (square_zero ha) (square_zero hb) (square_zero hc)
  left := quat_product
  right z := by
    have hh := quat_product (star z)
    have hq : quatSq (star z) = quatSq z := by
      simp only [quatSq,Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,
        Quaternion.imK_star,neg_mul_neg]
    rwa [star_star,hq] at hh
  conjugate t z := by
    apply Quaternion.ext <;>
      simp only [Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star,
        Quaternion.re_smul,Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul,
        smul_eq_mul,mul_neg]
end

/-! Transfer to the geodesic statement of the preceding module. -/
variable {R : Type*} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R]
  [TopologicalSpace R] [IntervalBasis R] [SupSet R] [Complete R]
  {K ι : Type*} [Ring K] [StarRing K] [Algebra R K] [Enumeration ι]
  {x y u : ι → K}
  (o : Oscillator R) (N : SquareNorm R K)

theorem log_from_motion (hx : corr x x = 1) (hy : corr y y = 1)
    (hn : corr x y ≠ 0) (v : ι → K) :
    Short (angle o N) x y v ↔ v = logRow (angle o N) x y :=
  log_iff (norm_laws o N) N.conjugate (row_definite N) hx hy
    (fun h => hn ((cut_iff _ hx hy).mp h))

section CutTransfer
variable [TopologicalSpace K] [PathActions R K] [PathProduct R K] [ContinuousStar K]
  {A : Type*} [Ring A] [StarRing A] [Algebra R A] [TopologicalSpace A]
  [PathProduct R A] [PathActions R A] [Separated A] {G : Pairing A R}

theorem cut_from_motion (M : Coordinates R K ι A) (D : A → A → R)
    (dist : ∀ a b : ι → K, corr a a = 1 → corr b b = 1 →
      D (M.put (P a)) (M.put (P b)) = inverseSq o (N.q (corr a b)))
    (H : PairLaws G) (sa : RealStar R A) (hx : corr x x = 1) (hy : corr y y = 1) :
    (TangentCut M D x (M.put (P y)) ↔ corr x y = 0) ∧
    (TangentCut M D x (M.put (P y)) ↔ prod (P x) (P y) = 0) ∧
    (TangentCut M D x (M.put (P y)) ↔ D (M.put (P x)) (M.put (P y)) = quarter o) := by
  let : ClusterZero R := cluster
  let : PathActions R R := scalar_actions
  exact tangent_cut_iff M (angle o N) D N.conjugate dist (diff_cos o) (trig o N) H
    scalar_constancy sa hx hy
end CutTransfer

/-- The normalized pair is unique, even without supplying an ODE solver. -/
theorem oscillator_unique (p : Oscillator R) : o.C = p.C ∧ o.S = p.S := by
  let c := fun x => o.C x - p.C x
  let s := fun x => o.S x - p.S x
  have hd : Derives (fun x => c x * c x + s x * s x) (fun _ => 0) := by
    intro x
    have hc := subtract o.dc p.dc
    have hs := subtract o.ds p.ds
    have h := (plus (times hc hc) (times hs hs)) x
    dsimp only at h
    rw [show (-o.S x - -p.S x)*(o.C x-p.C x) + (o.C x-p.C x)*(-o.S x - -p.S x) +
      ((o.C x-p.C x)*(o.S x-p.S x) + (o.S x-p.S x)*(o.C x-p.C x)) = 0 by ring] at h
    exact h
  have hu (x : R) : c x * c x = 0 ∧ s x * s x = 0 := by
    apply split_zero (square_nonneg _) (square_nonneg _)
    have h := scalar_constancy _ hd x
    simpa only [c,s,o.c0,o.s0,p.c0,p.s0,sub_self,zero_mul,zero_add] using h
  exact ⟨funext (fun x => sub_eq_zero.mp (square_zero (hu x).1)),
    funext (fun x => sub_eq_zero.mp (square_zero (hu x).2))⟩

theorem shift_sin (d t : R) :
    o.S (d+t) * o.C t - o.C (d+t) * o.S t = o.S d := by
  have hd : Derives (fun t => o.S (d+t) * o.C t - o.C (d+t) * o.S t) (fun _ => 0) := by
    intro x
    have h := (subtract (times (shift o.ds d) o.dc) (times (shift o.dc d) o.ds)) x
    dsimp only at h
    rw [show o.C (d+x)*o.C x + o.S (d+x)* -o.S x -
      (-o.S (d+x)*o.S x + o.C (d+x)*o.C x) = 0 by ring] at h
    exact h
  simpa only [add_zero,o.c0,o.s0,mul_one,mul_zero,sub_zero] using scalar_constancy _ hd t

theorem reflected (t : R) : o.C (-t) = o.C t ∧ o.S (-t) = -o.S t := by
  constructor
  · simpa only [neg_add_cancel,o.c0,o.s0,one_mul,zero_mul,add_zero] using
      (add_cos o (-t) t).symm
  · simpa only [neg_add_cancel,o.c0,o.s0,one_mul,zero_mul,zero_sub] using
      (shift_sin o (-t) t).symm

theorem cos_add (s t : R) : o.C (s+t) = o.C s * o.C t - o.S s * o.S t := by
  have h := diff_cos o (-t) s
  rw [sub_neg_eq_add,(reflected o t).1,(reflected o t).2,mul_neg,← sub_eq_add_neg] at h
  exact h.symm

theorem sin_add (s t : R) : o.S (s+t) = o.S s * o.C t + o.C s * o.S t := by
  have h := shift_sin o (s+t) (-t)
  rw [add_neg_cancel_right,(reflected o t).1,(reflected o t).2,mul_neg,sub_neg_eq_add] at h
  exact h.symm

/-! Projective distance. First descend the angle to projectors. -/
variable {z w : ι → K}

def delta (a b : ι → K) := inverseSq o (N.q (corr a b))

theorem delta_range (a b : ι → K) : 0 ≤ delta o N a b ∧ delta o N a b ≤ quarter o :=
  inverse_range o (N.nonneg _)

theorem delta_symm (a b : ι → K) : delta o N a b = delta o N b a := by
  apply congrArg (inverseSq o)
  apply scalar_faithful _ N.nonzero
  rw [← N.left,← N.right (corr b a),corr_star,corr_star]

theorem delta_right (a : ι → K) (e : P x = P y) : delta o N a x = delta o N a y :=
  (norm_laws o N (ι := ι)).invariant _ _ (same_angle_square a e)

theorem delta_congr (e : P x = P y) (h : P z = P w) : delta o N x z = delta o N y w := by
  rw [delta_right o N x h,delta_symm o N x w,delta_right o N w e,delta_symm o N w y]

theorem delta_self (hx : corr x x = 1) : delta o N x x = 0 := by
  have hh := (angle o N).folded 0 le_rfl (quarter_spec o).1.le
  rw [(angle o N).c0,one_smul] at hh
  unfold delta
  rw [hx]
  exact hh

theorem delta_zero (hx : corr x x = 1) (hy : corr y y = 1) :
    delta o N x y = 0 ↔ P x = P y := by
  refine ⟨fun h => ?_,fun h => (delta_right o N x h.symm).trans (delta_self o N hx)⟩
  let g := angle o N
  have hd : g.read (corr x y) = 0 := h
  obtain ⟨hn,hr⟩ := (norm_laws o N).square x y hx hy
  have hc : g.C (g.read (corr x y)) ≠ 0 := by rw [hd,g.c0]; exact one_pos.ne'
  obtain ⟨a,e,ha,hc'⟩ := align N.conjugate hy hc hn hr
  rw [hd,g.c0,one_smul] at hc'
  exact (congrArg P (unit_aligned_eq (row_definite N) hx ha hc')).symm.trans e

theorem delta_ray (hx : corr x x = 1) (hy : corr y y = 1)
    (ht : 0 < delta o N x y) (hl : delta o N x y < quarter o) :
    ∃ a, Frame x a ∧ P (ray (angle o N) x a (delta o N x y)) = P y := by
  let g := angle o N
  let t := delta o N x y
  have hc : g.C (g.read (corr x y)) ≠ 0 := cos_interior (g := g) ht.le hl
  obtain ⟨hn,hr⟩ := (norm_laws o N).square x y hx hy
  obtain ⟨a,e,ha,h⟩ := align N.conjugate hy hc hn hr
  have hs : g.S t ≠ 0 := (sin_pos o ht hl.le).ne'
  refine ⟨axis x a (g.C t) (g.S t),axis_frame N.conjugate hx ha h (g.unit t) hs,?_⟩
  change P (turn x (axis x a (g.C t) (g.S t)) (g.C t) (g.S t)) = P y
  rw [turn_axis _ _ _ hs,e]

theorem trace_smul (v : K) :
    (N.q (1+v) - 1 - N.q v) • (1:K) = v + star v := by
  rw [sub_smul,sub_smul,← N.left,one_smul,← N.left,star_add,star_one,add_mul,mul_add,
    one_mul,one_mul,mul_add,mul_one]
  abel

theorem norm_expand (c s : R) (v : K) :
    N.q (c • (1:K) + s • v) = c*c + (c*s)*(N.q (1+v)-1-N.q v) + (s*s)*N.q v := by
  apply scalar_faithful _ N.nonzero
  rw [← N.left,star_add,N.conjugate,N.conjugate,star_one,add_mul,mul_add,mul_add,
    add_smul,add_smul,← smul_smul (c*s),trace_smul,smul_add]
  simp only [smul_mul_assoc,mul_smul_comm,one_mul,mul_one,N.left,smul_smul,mul_comm s c,mul_assoc]
  abel

theorem norm_bound {c s : R} {v : K} (hs : 0 ≤ s) (h : s ≤ c) (hv : N.q v ≤ 1) :
    (c-s)*(c-s) ≤ N.q (c • (1:K) + s • v) := by
  apply sub_nonneg.mp
  rw [norm_expand,show c*c + (c*s)*(N.q (1+v)-1-N.q v) + (s*s)*N.q v - (c-s)*(c-s) =
      (c*s)*N.q (1+v) + s*(c-s)*(1-N.q v) by ring]
  exact add_nonneg (mul_nonneg (mul_nonneg (hs.trans h) hs) (N.nonneg _))
    (mul_nonneg (mul_nonneg hs (sub_nonneg.mpr h)) (sub_nonneg.mpr hv))

include N in
theorem turn_pair (f : Frame x y) (g : Frame x z) (c s d t : R) :
    corr (turn x y c s) (turn x z d t) = (c*d) • (1:K) + (s*t) • corr y z := by
  have ha : corr (turn x y c s) x = c • (1:K) := by
    rw [← corr_star,f.fst,N.conjugate,star_one]
  have hb : corr (turn x y c s) z = s • corr y z := by
    rw [← corr_star,turn,corr_add,corr_scale,corr_scale,g.rev,smul_zero,zero_add,
      N.conjugate,corr_star]
  rw [show turn x z d t = d • x + t • z from rfl,corr_add,corr_scale,corr_scale,ha,hb,
    smul_smul,smul_smul,mul_comm d c,mul_comm t s]

theorem hinge (f : Frame x y) (g : Frame x z) {s t : R}
    (hs : 0 < s) (ht : 0 < t) (h : s+t ≤ quarter o) :
    delta o N (ray (angle o N) x y s) (ray (angle o N) x z t) ≤ s+t := by
  let a := ray (angle o N) x y s
  let b := ray (angle o N) x z t
  have ha : corr a a = 1 := ray_unit (angle o N) f N.conjugate s
  have hb : corr b b = 1 := ray_unit (angle o N) g N.conjugate t
  have hs' := (le_add_of_nonneg_right ht.le).trans h
  have ht' := (le_add_of_nonneg_left hs.le).trans h
  have hp := mul_nonneg (sin_pos o hs hs').le (sin_pos o ht ht').le
  have hc := cos_nonneg o (add_nonneg hs.le ht.le) h
  have lower : o.C (s+t)*o.C (s+t) ≤ N.q (corr a b) := by
    rw [cos_add o] at hc ⊢
    change _ ≤ N.q (corr (turn x y (o.C s) (o.S s)) (turn x z (o.C t) (o.S t)))
    rw [turn_pair N f g]
    exact norm_bound N hp (sub_nonneg.mp hc) (schwarz N f.axis g.axis)
  have he : o.C (delta o N a b)*o.C (delta o N a b) = N.q (corr a b) :=
    (inverse_spec o (N.nonneg _) (schwarz N ha hb)).2.2
  obtain ⟨hl,hu⟩ := delta_range o N a b
  apply noGt
  intro hh
  have hi := square_strict (cos_nonneg o hl hu) (cos_strict o (add_nonneg hs.le ht.le) hh hu)
  exact hi.not_ge (lower.trans_eq he.symm)

theorem triangle (hx : corr x x = 1) (hy : corr y y = 1) (hz : corr z z = 1) :
    delta o N x z ≤ delta o N x y + delta o N y z := by
  rw [delta_symm o N x y]
  rcases leGt (quarter o) (delta o N y x + delta o N y z) with hb|hb
  · exact (delta_range o N x z).2.trans hb
  rcases ltGe 0 (delta o N y x) with hs|hs
  · rcases ltGe 0 (delta o N y z) with ht|ht
    · obtain ⟨a,fa,ea⟩ := delta_ray o N hy hx hs ((le_add_of_nonneg_right ht.le).trans_lt hb)
      obtain ⟨b,fb,eb⟩ := delta_ray o N hy hz ht ((le_add_of_nonneg_left hs.le).trans_lt hb)
      rw [← delta_congr o N ea eb]
      exact hinge o N fa fb hs ht hb.le
    · have h := le_antisymm ht (delta_range o N y z).1
      rw [h,add_zero,← delta_right o N x ((delta_zero o N hy hz).mp h),delta_symm o N x y]
  · have h := le_antisymm hs (delta_range o N y x).1
    rw [h,zero_add,delta_symm o N x z,← delta_right o N z ((delta_zero o N hy hx).mp h),
      delta_symm o N z y]

/-! The norm is an entry sum. All products keep their order in K. -/
def frobSq (B : ι → ι → K) : R := total (fun i => total (fun j => N.q (B i j)))

theorem frob_rows (B : ι → ι → K) :
    frobSq N B • (1:K) = total (fun i => corr (B i) (B i)) := by
  simp only [frobSq,row_square N,total_smul]

include N in
theorem cyclic (a b : K) : a*b + star (a*b) = b*a + star (b*a) := by
  have he := (N.left (star a+b)).trans (N.right (star a+b)).symm
  rw [star_add,star_star,add_mul,mul_add,mul_add,add_mul,mul_add,mul_add,
    N.right a,N.left a,N.left b,N.right b] at he
  rw [star_mul,star_mul]
  calc
    _ = (N.q a • (1:K) + a*b + (star b * star a + N.q b • (1:K))) -
        (N.q a • (1:K) + N.q b • (1:K)) := by abel
    _ = _ := by rw [he]; abel

theorem phase_pair (a b : K) (v w : ι → K) :
    corr (phase a v) (phase b w) = b * corr v w * star a := by
  simp only [phase,corr,star_mul,mul_total,total_mul,mul_assoc]

include N in
theorem row_cross (a b : ι → K) (i : ι) :
    corr (P a i) (P b i) + corr (P b i) (P a i) =
    corr a b * (a i * star (b i)) + star (corr a b * (a i * star (b i))) := by
  rw [← corr_star (P a i) (P b i)]
  change corr (phase (star (a i)) a) (phase (star (b i)) b) +
    star (corr (phase (star (a i)) a) (phase (star (b i)) b)) = _
  rw [phase_pair,star_star,mul_assoc,cyclic N,mul_assoc]

include N in
theorem row_diag (a : ι → K) (ha : corr a a = 1) (i : ι) :
    corr (P a i) (P a i) = a i * star (a i) := by
  change corr (phase (star (a i)) a) (phase (star (a i)) a) = _
  rw [phase_pair,ha,mul_one,star_star,N.right,N.left]

theorem star_difference (a b : K) : star (a-b) = star a - star b := by
  apply eq_sub_of_add_eq
  rw [← star_add,sub_add_cancel]

theorem frob_sub (hx : corr x x = 1) (hy : corr y y = 1) :
    frobSq N (P x - P y) = (1-N.q (corr x y)) + (1-N.q (corr x y)) := by
  have h (i : ι) : corr ((P x - P y) i) ((P x - P y) i) =
      x i * star (x i) + y i * star (y i) -
      (corr x y * (x i * star (y i)) + star (corr x y * (x i * star (y i)))) := by
    change corr (P x i - P y i) (P x i - P y i) = _
    rw [corr_sub,← corr_star (P x i) (P x i - P y i),← corr_star (P y i) (P x i - P y i),
      corr_sub,corr_sub,star_difference,star_difference,corr_star,corr_star,corr_star,corr_star,
      row_diag N x hx,row_diag N y hy,← row_cross N]
    abel
  have hh : (total (fun i => corr x y * (x i * star (y i)))) = N.q (corr x y) • (1:K) := by
    rw [← mul_total]
    change corr x y * corr y x = _
    rw [← corr_star x y,N.right]
  apply scalar_faithful _ N.nonzero
  rw [frob_rows]
  simp only [h,total_sub,total_add,← star_total,hh]
  change corr x x + corr y y - _ = _
  rw [hx,hy,N.conjugate,star_one,add_smul,sub_smul,one_smul]
  exact (sub_add_sub_comm _ _ _ _).symm

theorem frob_tangent (hx : corr x x = 1) (hu : corr x u = 0) :
    frobSq N (DP x u) = (total (fun i => N.q (u i))) + (total (fun i => N.q (u i))) := by
  let d := total (fun i => N.q (u i))
  have he : corr u x = 0 := by rw [← corr_star,hu,star_zero]
  have h (i : ι) : corr (DP x u i) (DP x u i) =
      d • (x i * star (x i)) + u i * star (u i) := by
    let a := phase (star (x i)) u
    let b := phase (star (u i)) x
    have haa : corr a a = d • (x i * star (x i)) := by
      unfold a
      rw [phase_pair,star_star,row_square N,mul_smul_comm,mul_one,smul_mul_assoc,N.left,N.right]
    have hbb : corr b b = u i * star (u i) := by
      unfold b
      rw [phase_pair,hx,star_star,mul_one,N.left,N.right]
    have hab : corr a b = 0 := by unfold a b; rw [phase_pair,he,mul_zero,zero_mul]
    have hba : corr b a = 0 := by rw [← corr_star,hab,star_zero]
    change corr (a+b) (a+b) = _
    rw [corr_add,← corr_star a (a+b),← corr_star b (a+b),corr_add,corr_add,haa,hbb,hab,hba,
      add_zero,zero_add,N.conjugate,star_mul,star_mul,star_star,star_star]
  apply scalar_faithful _ N.nonzero
  rw [frob_rows]
  simp only [h,total_add,← smul_total]
  change d • corr x x + corr u u = _
  rw [hx,row_square N u,add_smul]

theorem chord_square (hx : corr x x = 1) (hy : corr y y = 1) :
    let r := o.S (delta o N x y)
    frobSq N (P x - P y) = r*r + r*r := by
  have hh : o.C (delta o N x y)*o.C (delta o N x y) = N.q (corr x y) :=
    (inverse_spec o (N.nonneg _) (schwarz N hx hy)).2.2
  have hu := unit o (delta o N x y)
  rw [hh] at hu
  have he : 1 - N.q (corr x y) = o.S (delta o N x y)*o.S (delta o N x y) := by
    rw [← hu,add_sub_cancel_left]
  rw [frob_sub N hx hy,he]

/-! Normalize a horizontal row without selecting a square root. -/
def radius (v : ι → K) :=
  sSup {r : R | 0 ≤ r ∧ r*r = total (fun i => N.q (v i))}

theorem radius_spec (v : ι → K) :
    0 ≤ radius N v ∧ radius N v * radius N v = total (fun i => N.q (v i)) := by
  let d := total (fun i => N.q (v i))
  let U : Set R := {r | 0 ≤ r ∧ r*r = d}
  have hh : ∃ t, t ∈ U := by
    rcases ltGe 0 d with h|h
    · obtain ⟨t,ht,he⟩ := sqrt_exists h
      exact ⟨t,ht.le,he⟩
    · have he : 0 ≤ d := (sum_bounds (fun i => N.q (v i)) (fun _ => N.nonneg _) Enumeration.items).1
      exact ⟨0,le_rfl,(zero_mul _).trans (le_antisymm he h)⟩
  obtain ⟨t,ht⟩ := hh
  have hb : ∀ r ∈ U, r ≤ t :=
    fun r hr => (square_unique hr.1 ht.1 (hr.2.trans ht.2.symm)).le
  have e : radius N v = t :=
    le_antisymm (Complete.least ⟨_,ht⟩ _ hb) (Complete.upper ⟨_,hb⟩ _ ht)
  rw [e]
  exact ht

theorem radius_corr (v : ι → K) : corr v v = (radius N v * radius N v) • (1:K) := by
  rw [row_square N,(radius_spec N v).2]

theorem radius_vanish {v : ι → K} (h : radius N v = 0) : v = 0 := by
  apply row_definite N
  rw [radius_corr N,h,zero_mul,zero_smul]

theorem unit_radius (hu : corr u u = 1) : radius N u = 1 := by
  apply square_unique (radius_spec N u).1 one_pos.le
  apply scalar_faithful _ N.nonzero
  rw [← radius_corr,hu,mul_one,one_smul]

theorem normalize_frame {v : ι → K} (hx : corr x x = 1) (hv : corr x v = 0)
    (hr : radius N v ≠ 0) : Frame x (recip (radius N v) • v) := by
  refine ⟨hx,?_,by rw [corr_scale,hv,smul_zero]⟩
  let r := radius N v
  change corr (recip r • v) (recip r • v) = 1
  rw [corr_scale,← corr_star v (recip r • v),corr_scale,radius_corr N]
  change recip r • star (recip r • ((r*r) • (1:K))) = 1
  rw [smul_smul (recip r) (r*r),← mul_assoc,law r hr,one_mul,N.conjugate,star_one,
    smul_smul,law r hr,one_smul]

theorem radius_length {V : ι → ι → K} (hx : corr x x = 1) (hV : MatrixTangent x V) :
    let r := radius N (row x V)
    frobSq N V = r*r + r*r := by
  obtain ⟨h,e⟩ := tangent_row hx hV
  have hh := frob_tangent N hx h
  rw [e,← (radius_spec N (row x V)).2] at hh
  exact hh

include N in
theorem no_two (a : K) (h : a = -a) : a = 0 := by
  apply cancel_scale (show (1:R)+1 ≠ 0 from (add_pos one_pos one_pos).ne')
  rw [add_smul,one_smul,smul_zero]
  exact (congrArg (a + ·) h).trans (add_neg_cancel a)

theorem radius_frame (f : Frame x u) {t : R} (ht : 0 ≤ t) : radius N (t • u) = t := by
  apply square_unique (radius_spec N _).1 ht
  apply scalar_faithful _ N.nonzero
  rw [← radius_corr,corr_scale,← corr_star u (t • u),corr_scale,f.axis,
    N.conjugate,star_one,smul_smul]

theorem radius_zero : radius N (0 : ι → K) = 0 := by
  apply square_zero
  rw [(radius_spec N _).2]
  simp only [Pi.zero_apply,norm_zero,total_zero]

theorem target_of_short {v : ι → K} (hx : corr x x = 1) (h : Short (angle o N) x y v) :
    corr x v = 0 ∧ radius N v = delta o N x y ∧
    P (ray (angle o N) x (recip (radius N v) • v) (radius N v)) = P y := by
  rcases h with ⟨rfl,e⟩ | ⟨u,t,f,ht,hu,rfl,e⟩
  · rw [radius_zero,ray_start,← delta_right o N x e,delta_self o N hx]
    exact ⟨by simp only [corr,Pi.zero_apply,zero_mul,total_zero],rfl,e⟩
  · have hh : delta o N x y = t := short_radius (norm_laws o N) f ht.le hu e
    rw [radius_frame N f ht.le,smul_smul,law _ ht.ne',one_smul,corr_scale,f.perp,smul_zero,hh]
    exact ⟨rfl,rfl,e⟩

section OrderTopology

/-- An explicit topology realizing the interval basis used above. -/
@[reducible] def intervalSpace (B : Type*) [CommRing B] [ScalarOrder B] [IsStrictOrderedRing B]
    [IsOrderedRing B] [AddLeftStrictMono B] [AddRightStrictMono B] : TopologicalSpace B where
  IsOpen U := ∀ x ∈ U, ∃ e : B, 0 < e ∧ ∀ z, |z-x| < e → z ∈ U
  isOpen_univ _ _ := ⟨1,one_pos,fun _ _ => Set.mem_univ _⟩
  isOpen_inter _ _ h g x hx := by
    obtain ⟨a,ha,ha'⟩ := h x hx.1
    obtain ⟨b,hb,hb'⟩ := g x hx.2
    exact ⟨a ⊓ b,ltMeet ha hb,fun z hz =>
      ⟨ha' z (hz.trans_le (lowerLeft _ _)),hb' z (hz.trans_le (lowerRight _ _))⟩⟩
  isOpen_sUnion _ h x hx := by
    obtain ⟨U,hU,hxU⟩ := hx
    obtain ⟨e,he,hb⟩ := h U hU x hxU
    exact ⟨e,he,fun z hz => ⟨U,hU,hb z hz⟩⟩

theorem interval_basis (B : Type*) [CommRing B] [ScalarOrder B] [IsStrictOrderedRing B]
    [IsOrderedRing B] [AddLeftStrictMono B] [AddRightStrictMono B] :
    letI := intervalSpace B
    IntervalBasis B := by
  let := intervalSpace B
  constructor
  intro x U
  constructor
  · intro h
    obtain ⟨V,hV,hopen,hx⟩ := open_basis.mp h
    obtain ⟨e,he,hb⟩ := hopen x hx
    exact ⟨e,he,fun z hz => hV (hb z hz)⟩
  · rintro ⟨e,he,hb⟩
    refine open_basis.mpr ⟨{z | |z-x| < e},fun z hz => hb z hz,?_,?_⟩
    · intro y hy
      change |y-x| < e at hy
      refine ⟨e-|y-x|,sub_pos.mpr hy,?_⟩
      intro z hz
      change |z-x| < e
      have hh := abs_add_le (z-y) (y-x)
      rw [sub_add_sub_cancel] at hh
      exact hh.trans_lt (lt_sub_iff_add_lt.mp hz)
    · change |x-x| < e
      rwa [sub_self,abs_zero]
end OrderTopology

/-! Descend the formula to the projectors, with no choice of representatives.
The extension to the ambient ring is zero if either argument is not a point. -/
variable [TopologicalSpace K] {A : Type*} [Ring A] [StarRing A] [Algebra R A] [TopologicalSpace A]
variable (M : Coordinates R K ι A)

def OnImage (p : A) := ∃ a : ι → K, corr a a = 1 ∧ M.put (P a) = p

def angular (p q : A) : R :=
  sSup {r | r = 0 ∨ ∃ a b : ι → K, corr a a = 1 ∧ corr b b = 1 ∧
    M.put (P a) = p ∧ M.put (P b) = q ∧ r = delta o N a b}

theorem angular_eval (a b : ι → K) (ha : corr a a = 1) (hb : corr b b = 1) :
    angular o N M (M.put (P a)) (M.put (P b)) = delta o N a b := by
  let S : Set R := {r | r = 0 ∨ ∃ i j : ι → K, corr i i = 1 ∧ corr j j = 1 ∧
    M.put (P i) = M.put (P a) ∧ M.put (P j) = M.put (P b) ∧ r = delta o N i j}
  have hm : delta o N a b ∈ S := Or.inr ⟨a,b,ha,hb,rfl,rfl,rfl⟩
  have hu : ∀ r ∈ S, r ≤ delta o N a b := by
    rintro r (rfl | ⟨i,j,_,_,ei,ej,rfl⟩)
    · exact (delta_range o N a b).1
    · exact (delta_congr o N (M.inj ei) (M.inj ej)).le
  exact le_antisymm (Complete.least ⟨_,hm⟩ _ hu) (Complete.upper ⟨_,hu⟩ _ hm)

theorem angular_metric {p q r : A} (hp : OnImage M p) (hq : OnImage M q) (hr : OnImage M r) :
    0 ≤ angular o N M p q ∧ angular o N M p q ≤ quarter o ∧
    (angular o N M p q = 0 ↔ p = q) ∧ angular o N M p q = angular o N M q p ∧
    angular o N M p r ≤ angular o N M p q + angular o N M q r := by
  obtain ⟨a,ha,rfl⟩ := hp
  obtain ⟨b,hb,rfl⟩ := hq
  obtain ⟨c,hc,rfl⟩ := hr
  rw [angular_eval o N M a b ha hb,angular_eval o N M b a hb ha,
    angular_eval o N M a c ha hc,angular_eval o N M b c hb hc]
  exact ⟨(delta_range o N a b).1,(delta_range o N a b).2,(delta_zero o N ha hb).trans
    ⟨congrArg M.put,fun h => M.inj h⟩,delta_symm o N a b,triangle o N ha hb hc⟩

theorem angular_segment (f : Frame x u) {T : R} (ht : 0 ≤ T) :
    Segment (angular o N M) (line M (angle o N) x u) T ↔ T ≤ quarter o :=
  segment_iff M (angle o N) _ N.conjugate (angular_eval o N M) (diff_cos o) f ht

theorem angular_last (f : Frame x u) (T : R) :
    LastUnit (angular o N M) (line M (angle o N) x u) T ↔ T = quarter o :=
  last_iff M (angle o N) _ N.conjugate (angular_eval o N M) (diff_cos o) f T

/-- All pairs are joined by isometric segments, including the cut pairs. -/
theorem angular_join {p q : A} (hp : OnImage M p) (hq : OnImage M q) :
    ∃ γ : R → A, γ 0 = p ∧ γ (angular o N M p q) = q ∧
      (∀ r, OnImage M (γ r)) ∧ Segment (angular o N M) γ (angular o N M p q) := by
  obtain ⟨a,ha,rfl⟩ := hp
  obtain ⟨b,hb,rfl⟩ := hq
  rw [angular_eval o N M a b ha hb]
  let g := angle o N
  let t := delta o N a b
  have hl : 0 ≤ t := (delta_range o N a b).1
  have hu : t ≤ quarter o := (delta_range o N a b).2
  rcases ltGe 0 t with ht|ht
  · have hh : ∃ v, Frame a v ∧ P (ray g a v t) = P b := by
      rcases ltGe t (quarter o) with h|h
      · exact delta_ray o N ha hb ht h
      · have he : t = g.L := le_antisymm hu h
        have hc : corr a b = 0 := (g.zero _).mp he
        exact ⟨b,⟨ha,hb,hc⟩,by rw [he,ray_limit]⟩
    obtain ⟨v,f,he⟩ := hh
    refine ⟨line M g a v,by rw [line,ray_start],congrArg M.put he,
      fun r => ⟨_,ray_unit g f N.conjugate r,rfl⟩,(angular_segment o N M f hl).mpr hu⟩
  · have h : delta o N a b = 0 := le_antisymm ht hl
    have e := (delta_zero o N ha hb).mp h
    rw [h]
    refine ⟨fun _ => M.put (P a),rfl,congrArg M.put e,fun _ => ⟨a,ha,rfl⟩,?_⟩
    intro s u hs hsu hu'
    have h1 := le_antisymm (hsu.trans hu') hs
    have h2 := le_antisymm hu' (hs.trans hsu)
    rw [angular_eval o N M a a ha ha,delta_self o N ha,h1,h2,sub_self]

section ExpTransfer
variable [PathActions R K] [PathProduct R K] [ContinuousStar K]
  [PathProduct R A] [PathActions R A] [Separated A] {G : Pairing A R}

include N in
theorem angular_exp (H : PairLaws G) (sa : RealStar R A) (f : Frame x u) (r : R) (q : A) :
    Exp R (M.put (P x)) (r • M.put (DP x u)) q ↔
      M.put (P (turn x u (o.C r) (o.S r))) = q := by
  let : ClusterZero R := cluster
  let : PathActions R R := scalar_actions
  exact exp_iff M (angle o N) (trig o N) N.conjugate H scalar_constancy sa f r q

theorem angular_cut (H : PairLaws G) (sa : RealStar R A) (hx : corr x x = 1) (hy : corr y y = 1) :
    (TangentCut M (angular o N M) x (M.put (P y)) ↔ corr x y = 0) ∧
    (TangentCut M (angular o N M) x (M.put (P y)) ↔ prod (P x) (P y) = 0) ∧
    (TangentCut M (angular o N M) x (M.put (P y)) ↔
     angular o N M (M.put (P x)) (M.put (P y)) = quarter o) :=
  cut_from_motion o N M _ (angular_eval o N M) H sa hx hy
end ExpTransfer

/-! Intrinsic length. A chord is defined directly by the entry sum, independently
of the angular distance and of the oscillator. A partition starts at zero,
ends at t and records the sum of its successive chords. -/
def Chord (p q : A) (r : R) : Prop :=
  0 ≤ r ∧ ∃ a b : ι → K, corr a a = 1 ∧ corr b b = 1 ∧
    M.put (P a) = p ∧ M.put (P b) = q ∧ frobSq N (P a - P b) = r*r + r*r

inductive Polygon (N : SquareNorm R K) (M : Coordinates R K ι A) (γ : R → A) : R → R → Prop
  | start : Polygon N M γ 0 0
  | step {s t B r} : Polygon N M γ s B → s ≤ t → Chord N M (γ s) (γ t) r →
      Polygon N M γ t (B+r)

/-- Continuity in the entry norm, relative to the parameter interval. -/
def PathOn (γ : R → A) (T : R) : Prop :=
  0 ≤ T ∧ (∀ t, 0 ≤ t → t ≤ T → OnImage M (γ t)) ∧
  ∀ s, 0 ≤ s → s ≤ T → ∀ e : R, 0 < e → ∃ d : R, 0 < d ∧
    ∀ t, 0 ≤ t → t ≤ T → s-d < t → t < s+d → ∀ r, Chord N M (γ s) (γ t) r → r < e

/-- A competitor with all full partition sums bounded by B. -/
def Budget (p q : A) (B : R) : Prop :=
  ∃ (T : R) (γ : R → A), PathOn N M γ T ∧ γ 0 = p ∧ γ T = q ∧
    ∀ c, Polygon N M γ T c → c ≤ B

theorem sine_le {t : R} (ht : 0 ≤ t) (hu : t ≤ quarter o) : o.S t ≤ t := by
  have h := subtract derivative_id o.ds
  have hh : 0 - o.S 0 ≤ t - o.S t := by
    apply compare h ht
    intro x hx hxt
    apply sub_nonneg.mpr
    rcases ltGe 0 x with hs|hs
    · exact (cos_strict o le_rfl hs (hxt.trans hu)).le.trans_eq o.c0
    · rw [le_antisymm hs hx,o.c0]
  rw [o.s0,sub_self] at hh
  exact sub_nonneg.mp hh

theorem sine_local {c : R} (hc : 1 < c) : ∃ ε : R, 0 < ε ∧
    ∀ r, 0 ≤ r → r ≤ quarter o → o.S r < ε → r ≤ c * o.S r := by
  have hd := subtract (times (derivative_const c) o.ds) derivative_id
  obtain ⟨e,he,_,hl⟩ := local_sign hd (x := 0)
    (by rw [o.c0,zero_mul,zero_add,mul_one]; exact sub_pos.mpr hc)
  obtain ⟨d,hp,hb⟩ := between (ltMeet he (quarter_spec o).1)
  have he' := hb.trans_le (lowerLeft _ _)
  have hq := (hb.trans_le (lowerRight _ _)).le
  refine ⟨o.S d,sin_pos o hp hq,?_⟩
  intro r hr hr' hs
  have hrd : r < d := by
    apply noGe
    intro h
    exact hs.not_ge (compare o.ds h (fun _ hx hu =>
      cos_nonneg o (hp.le.trans hx) (hu.trans hr')))
  rcases ltGe 0 r with hx|hx
  · have hh := hl r hx (by rw [zero_add]; exact hrd.trans he')
    rw [o.s0,mul_zero,sub_self] at hh
    exact sub_nonneg.mp hh.le
  · rw [le_antisymm hx hr,o.s0,mul_zero]

theorem chord_iff {p q : A} (hp : OnImage M p) (hq : OnImage M q) (r : R) :
    Chord N M p q r ↔ r = o.S (angular o N M p q) := by
  have hn : 0 ≤ o.S (angular o N M p q) := by
    obtain ⟨hl,hu,_⟩ := angular_metric o N M hp hq hq
    rcases ltGe 0 (angular o N M p q) with h|h
    · exact (sin_pos o h hu).le
    · rw [le_antisymm h hl,o.s0]
  constructor
  · rintro ⟨hr,a,b,ha,hb,rfl,rfl,he⟩
    rw [angular_eval o N M a b ha hb] at hn ⊢
    rw [chord_square o N ha hb] at he
    apply square_unique hr hn
    rcases trichotomy (r*r) (o.S (delta o N a b)*o.S (delta o N a b)) with h|h|h
    · exact False.elim ((add_lt_add h h).ne he.symm)
    · exact h
    · exact False.elim ((add_lt_add h h).ne he)
  · rintro rfl
    obtain ⟨a,ha,rfl⟩ := hp
    obtain ⟨b,hb,rfl⟩ := hq
    exact ⟨hn,a,b,ha,hb,rfl,rfl,by rw [angular_eval o N M a b ha hb]; exact chord_square o N ha hb⟩

/-- A local continuation principle. The endpoint predicate is stable under
double negation. This avoids extracting a sequence converging to a supremum. -/
theorem continue_interval {T : R} {F : R → Prop} (ht : 0 ≤ T)
    (start : F 0) (stable : ∀ t, (¬ ¬ F t) → F t)
    (step : ∀ s, 0 ≤ s → s ≤ T → ∃ d : R, 0 < d ∧
      (∀ r, 0 ≤ r → s-d < r → r ≤ s → F r → F s) ∧
      (∀ t, s ≤ t → t < s+d → t ≤ T → F s → F t)) : F T := by
  let U : Set R := {t | 0 ≤ t ∧ t ≤ T ∧ F t}
  have ha : (0:R) ∈ U := ⟨le_rfl,ht,start⟩
  have hb : ∀ t ∈ U, t ≤ T := fun _ h => h.2.1
  let s := sSup U
  have lo : 0 ≤ s := Complete.upper ⟨T,hb⟩ 0 ha
  have hi : s ≤ T := Complete.least ⟨0,ha⟩ T hb
  obtain ⟨d,hd,hl,hr⟩ := step s lo hi
  have hs : F s := by
    apply stable
    intro hn
    have hu : s ≤ s-d := by
      refine Complete.least ⟨0,ha⟩ _ ?_
      intro r h
      exact noGt (fun h' => hn (hl r h.1 h' (Complete.upper ⟨T,hb⟩ r h) h.2.2))
    exact (sub_lt_self s hd).not_ge hu
  have h : T ≤ s := by
    apply noGt
    intro hn
    obtain ⟨t,ht',hu⟩ := between (ltMeet hn (lt_add_of_pos_right s hd))
    have htT := (hu.trans_le (lowerLeft _ _)).le
    have hm : t ∈ U := ⟨lo.trans ht'.le,htT,hr _ ht'.le (hu.trans_le (lowerRight _ _)) htT hs⟩
    exact ht'.not_ge (Complete.upper ⟨T,hb⟩ t hm)
  exact (le_antisymm hi h) ▸ hs

theorem polygon_lower {γ : R → A} {T c : R} (h : PathOn N M γ T) (hc : 1 < c) (B : R)
    (hb : ∀ b, Polygon N M γ T b → b ≤ B) :
    angular o N M (γ 0) (γ T) ≤ c*B := by
  let D := angular o N M
  let F := fun t => ∀ L, (∀ b, Polygon N M γ t b → b ≤ L) → D (γ 0) (γ t) ≤ c*L
  obtain ⟨hT,im,cont⟩ := h
  have i0 := im 0 le_rfl hT
  obtain ⟨e,he,hsmall⟩ := sine_local o hc
  have extend (s t : R) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
      (hp : o.S (D (γ s) (γ t)) < e) (hf : F s) : F t := by
    intro L bound
    let r := o.S (D (γ s) (γ t))
    have is' := im s hs (hst.trans ht)
    have it := im t (hs.trans hst) ht
    have ch : Chord N M (γ s) (γ t) r := (chord_iff o N M is' it r).mpr rfl
    have hl := hf (L-r) (fun b h' => le_sub_iff_add_le.mpr (bound _ (.step h' hst ch)))
    obtain ⟨lo,hi,_⟩ := angular_metric o N M is' it it
    have hl' : D (γ s) (γ t) ≤ c*r := hsmall _ lo hi hp
    have hh := (angular_metric o N M i0 is' it).2.2.2.2
    exact (hh.trans (add_le_add hl hl')).trans_eq (by rw [← mul_add,sub_add_cancel])
  have all : F T := by
    apply continue_interval hT
    · intro L hh
      have hz := (angular_metric o N M i0 i0 i0).2.2.1.mpr rfl
      exact hz.trans_le (mul_nonneg (one_pos.trans hc).le (hh _ .start))
    · intro t h' L hh
      exact noGt (fun hn => h' (fun hf => hn.not_ge (hf L hh)))
    · intro s hs ht
      obtain ⟨d,hd,hδ⟩ := cont s hs ht e he
      have hnear (t : R) (hl : 0 ≤ t) (hu : t ≤ T) (h1 : s-d < t) (h2 : t < s+d) :
          o.S (D (γ s) (γ t)) < e :=
        hδ t hl hu h1 h2 _ ((chord_iff o N M (im s hs ht) (im t hl hu) _).mpr rfl)
      refine ⟨d,hd,?_,?_⟩
      · intro t hl h1 h2
        apply extend t s hl h2 ht
        rw [show D (γ t) (γ s) = D (γ s) (γ t) from
          (angular_metric o N M (im t hl (h2.trans ht)) (im s hs ht) i0).2.2.2.1]
        exact hnear t hl (h2.trans ht) h1 (h2.trans_lt (lt_add_of_pos_right s hd))
      · intro t h1 h2 hu
        exact extend s t hs h1 hu (hnear t (hs.trans h1) hu ((sub_lt_self s hd).trans_le h1) h2)
  exact all B hb

theorem budget_lower {p q : A} {B : R} (h : Budget N M p q B) : angular o N M p q ≤ B := by
  obtain ⟨T,γ,hγ,rfl,rfl,hb⟩ := h
  have hn := (angular_metric o N M (hγ.2.1 0 le_rfl hγ.1) (hγ.2.1 T hγ.1 le_rfl)
    (hγ.2.1 T hγ.1 le_rfl)).1
  have hp := polygon_lower o N M hγ (lt_add_of_pos_right 1 one_pos) B hb
  rw [add_mul,one_mul] at hp
  have hB : 0 ≤ B := by
    apply noGt
    intro hh
    exact (add_neg hh hh).not_ge (hn.trans hp)
  apply noGt
  intro hh
  obtain ⟨d,hd,hl⟩ := factor_small (sub_pos.mpr hh) hB
  have he := polygon_lower o N M hγ (lt_add_of_pos_left 1 hd) B hb
  rw [add_mul,one_mul] at he
  exact (lt_sub_iff_add_lt.mp hl).not_ge he

theorem chord_le {p q : A} (hp : OnImage M p) (hq : OnImage M q) {r : R}
    (h : Chord N M p q r) : r ≤ angular o N M p q := by
  obtain ⟨hl,hu,_⟩ := angular_metric o N M hp hq hp
  rw [(chord_iff o N M hp hq r).mp h]
  exact sine_le o hl hu

theorem polygon_nonneg {γ : R → A} {t b : R} (h : Polygon N M γ t b) : 0 ≤ t := by
  induction h with
  | start => exact le_rfl
  | step _ h _ ih => exact ih.trans h

theorem polygon_upper {γ : R → A} {T : R} (im : ∀ t, OnImage M (γ t))
    (h : Segment (angular o N M) γ T) {t b : R} (hp : Polygon N M γ t b) (ht : t ≤ T) :
    b ≤ t := by
  induction hp with
  | start => exact le_rfl
  | @step s t B r h' hst hc ih =>
    have hh := chord_le o N M (im s) (im t) hc
    rw [h s t (polygon_nonneg N M h') hst ht] at hh
    exact (add_le_add (ih (hst.trans ht)) hh).trans_eq (add_sub_cancel _ _)

theorem isometry_path {γ : R → A} {T : R} (hT : 0 ≤ T) (im : ∀ t, OnImage M (γ t))
    (h : Segment (angular o N M) γ T) : PathOn N M γ T := by
  refine ⟨hT,fun t _ _ => im t,?_⟩
  intro s hs hs' e he
  refine ⟨e,he,?_⟩
  intro t ht ht' hl hu r hc
  have hh := chord_le o N M (im s) (im t) hc
  rcases totalLE s t with hst|hst
  · rw [h s t hs hst ht'] at hh
    exact hh.trans_lt (sub_lt_iff_lt_add.mpr (by rw [add_comm]; exact hu))
  · rw [(angular_metric o N M (im s) (im t) (im t)).2.2.2.1,h t s ht hst hs'] at hh
    exact hh.trans_lt (sub_lt_iff_lt_add.mpr (by rw [add_comm]; exact sub_lt_iff_lt_add.mp hl))

theorem budget_attained {p q : A} (hp : OnImage M p) (hq : OnImage M q) :
    Budget N M p q (angular o N M p q) := by
  obtain ⟨γ,h0,ht,im,h⟩ := angular_join o N M hp hq
  exact ⟨_,γ,isometry_path o N M (angular_metric o N M hp hq hp).1 im h,h0,ht,
    fun _ hb => polygon_upper o N M im h hb le_rfl⟩

theorem least_budget {p q : A} (hp : OnImage M p) (hq : OnImage M q) (B : R) :
    Budget N M p q B ↔ angular o N M p q ≤ B := by
  refine ⟨budget_lower o N M,?_⟩
  intro h
  obtain ⟨T,γ,hγ,hs,he,hb⟩ := budget_attained o N M hp hq
  exact ⟨T,γ,hγ,hs,he,fun _ hh => (hb _ hh).trans h⟩

/-- The intrinsic distance from path lengths in the normalized entry norm.
It uses only the norm and coordinates and agrees with zero off the image. -/
def intrinsic (p q : A) :=
  sSup {r | r = 0 ∨ OnImage M p ∧ OnImage M q ∧ ∀ B, Budget N M p q B → r ≤ B}

theorem intrinsic_eq : intrinsic N M = angular o N M := by
  funext p q
  let L : Set R := {r | r = 0 ∨ OnImage M p ∧ OnImage M q ∧ ∀ B, Budget N M p q B → r ≤ B}
  let U : Set R := {r | r = 0 ∨ ∃ a b : ι → K, corr a a = 1 ∧ corr b b = 1 ∧
    M.put (P a) = p ∧ M.put (P b) = q ∧ r = delta o N a b}
  have l0 : (0:R) ∈ L := Or.inl rfl
  have u0 : (0:R) ∈ U := Or.inl rfl
  have hU : ∀ r ∈ U, r ≤ quarter o := by
    rintro r (rfl | ⟨a,b,_,_,_,_,rfl⟩)
    · exact (quarter_spec o).1.le
    · exact (delta_range o N a b).2
  have hL : ∀ r ∈ L, r ≤ angular o N M p q := by
    rintro r (rfl | ⟨hp,hq,h⟩)
    · exact Complete.upper ⟨_,hU⟩ _ u0
    · exact h _ (budget_attained o N M hp hq)
  apply le_antisymm (Complete.least ⟨_,l0⟩ _ hL)
  refine Complete.least ⟨_,u0⟩ _ ?_
  intro r hr
  apply Complete.upper ⟨_,hL⟩
  rcases hr with h | ⟨a,b,ha,hb,ea,eb,h⟩
  · exact Or.inl h
  · refine Or.inr ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩,?_⟩
    intro B hB
    have hh := budget_lower o N M hB
    rw [← ea,← eb,angular_eval o N M a b ha hb] at hh
    exact h.trans_le hh

theorem intrinsic_eval (a b : ι → K) (ha : corr a a = 1) (hb : corr b b = 1) :
    intrinsic N M (M.put (P a)) (M.put (P b)) = inverseSq o (N.q (corr a b)) := by
  rw [intrinsic_eq o N M]
  exact angular_eval o N M a b ha hb

theorem intrinsic_last (f : Frame x u) (T : R) :
    LastUnit (intrinsic N M) (line M (angle o N) x u) T ↔ T = quarter o := by
  rw [intrinsic_eq o N M]
  exact angular_last o N M f T

variable [PathActions R K] [PathProduct R K] [ContinuousStar K]
  [PathProduct R A] [PathActions R A] [Separated A] {G : Pairing A R}

/-- The last unit segment is measured with the intrinsic path distance
obtained by taking infima of upper bounds on normalized chord sums. -/
theorem intrinsic_cut (H : PairLaws G) (sa : RealStar R A) (hx : corr x x = 1) (hy : corr y y = 1) :
    (TangentCut M (intrinsic N M) x (M.put (P y)) ↔ corr x y = 0) ∧
    (TangentCut M (intrinsic N M) x (M.put (P y)) ↔ prod (P x) (P y) = 0) ∧
    (TangentCut M (intrinsic N M) x (M.put (P y)) ↔
     intrinsic N M (M.put (P x)) (M.put (P y)) = quarter o) := by
  rw [intrinsic_eq o N M]
  exact angular_cut o N M H sa hx hy

/-! The full time-one map, including the zero vector. Homogeneity of put
follows from its compatibility with derivatives on straight lines. -/
theorem put_scale (r : R) (V : ι → ι → K) : M.put (r • V) = r • M.put V := by
  let : ClusterZero R := cluster
  let : PathActions R R := scalar_actions
  have hd (W : ι → ι → K) : Slope (fun t : R => M.put (t • W)) (M.put W) := by
    apply M.slope
    intro i j
    refine ⟨fun _ => W i j,const_cont,rfl,?_⟩
    intro t
    simp only [zero_smul,zero_add,Pi.smul_apply]
  have hr : Slope (fun t : R => t*r) r :=
    ⟨fun _ => r,const_cont,rfl,fun _ => by simp only [zero_mul,zero_add,smul_eq_mul]⟩
  have h : Slope (fun t : R => M.put ((t*r) • V)) (r • M.put V) := by
    apply Slope.chain (f := fun t => M.put (t • V)) _ hr
    simpa only [zero_mul,zero_add] using hd V
  apply (hd (r • V)).unique
  simpa only [smul_smul] using h

theorem put_zero : M.put (0 : ι → ι → K) = 0 := by
  simpa only [zero_smul] using put_scale M (0:R) (0 : ι → ι → K)

include N in
theorem dp_scale (a b : ι → K) (r : R) : DP a (r • b) = r • DP a b := by
  funext i j
  simp only [DP,Pi.smul_apply,mul_smul_comm,smul_add]
  rw [N.conjugate,smul_mul_assoc]

theorem stationary (H : PairLaws G) (sa : RealStar R A) {p : A} (hp : Projector p) (q : A) :
    Exp R p 0 q ↔ p = q := by
  let : PathActions R R := scalar_actions
  have hs : Solution (fun _ : R => p) (fun _ => 0) (fun _ => 0) := by
    refine ⟨fun _ => hp,?_,?_,?_,fun _ => by simp only [mul_zero,zero_mul]⟩
    · exact fun _ => ⟨star_zero _,by rw [mul_zero,zero_mul,zero_add]⟩
    · exact fun _ => slope_const _ _
    · exact fun _ => slope_const _ _
  simpa only [smul_zero] using time_one H scalar_constancy sa hs (1:R) q

def endpoint (a v : ι → K) :=
  let r := radius N v
  M.put (P (turn a (recip r • v) (o.C r) (o.S r)))

def tangentExp (a : ι → K) (V : ι → ι → K) : A := endpoint o N M a (row a V)

theorem endpoint_iff (H : PairLaws G) (sa : RealStar R A) {v : ι → K}
    (hx : corr x x = 1) (hv : corr x v = 0) (q : A) :
    Exp R (M.put (P x)) (M.put (DP x v)) q ↔ endpoint o N M x v = q := by
  rcases ltGe 0 (radius N v) with hp|hp
  · have f := normalize_frame N hx hv hp.ne'
    have h := angular_exp o N M H sa f (radius N v) q
    rw [← put_scale,← dp_scale N,smul_smul,mul_comm,law _ hp.ne',one_smul] at h
    exact h
  · have hz := le_antisymm hp (radius_spec N v).1
    have he : DP x v = 0 := by
      rw [radius_vanish N hz]
      funext i j
      simp only [DP,Pi.zero_apply,star_zero,mul_zero,zero_mul,zero_add]
    rw [he,put_zero,stationary H sa (M.projector hx),endpoint,hz,o.c0,o.s0,turn,one_smul,
      zero_smul,add_zero]

theorem tangent_exp_iff (H : PairLaws G) (sa : RealStar R A) {V : ι → ι → K}
    (hx : corr x x = 1) (hV : MatrixTangent x V) (q : A) :
    Exp R (M.put (P x)) (M.put V) q ↔ tangentExp o N M x V = q := by
  obtain ⟨hv,he⟩ := tangent_row hx hV
  have h := endpoint_iff o N M H sa hx hv q
  rw [he] at h
  exact h

/-- Tangent logarithms of shortest length, defined without trigonometry. -/
def Minimal (a b : ι → K) (V : ι → ι → K) : Prop :=
  MatrixTangent a V ∧ Exp R (M.put (P a)) (M.put V) (M.put (P b)) ∧
  let d := intrinsic N M (M.put (P a)) (M.put (P b))
  frobSq N V = d*d + d*d

theorem minimal_iff (H : PairLaws G) (sa : RealStar R A) {V : ι → ι → K}
    (hx : corr x x = 1) (hy : corr y y = 1) :
    Minimal N M x y V ↔ ∃ v, Short (angle o N) x y v ∧ V = DP x v := by
  let g := angle o N
  have he : intrinsic N M (M.put (P x)) (M.put (P y)) = delta o N x y :=
    intrinsic_eval o N M x y hx hy
  constructor
  · rintro ⟨hv,he',hh⟩
    obtain ⟨h0,h1⟩ := tangent_row hx hv
    let v := row x V
    have hr : radius N v = delta o N x y := by
      dsimp only at hh
      rw [he,radius_length N hx hv] at hh
      apply square_unique (radius_spec N v).1 (delta_range o N x y).1
      rcases trichotomy (radius N v * radius N v) (delta o N x y * delta o N x y) with h|h|h
      · exact False.elim ((add_lt_add h h).ne hh)
      · exact h
      · exact False.elim ((add_lt_add h h).ne hh.symm)
    have ep : P (ray g x (recip (radius N v) • v) (radius N v)) = P y :=
      M.inj ((tangent_exp_iff o N M H sa hx hv _).mp he')
    refine ⟨v,?_,h1.symm⟩
    rcases ltGe 0 (radius N v) with hp|hp
    · have f := normalize_frame N hx h0 hp.ne'
      refine Or.inr ⟨_,_,f,hp,hr.trans_le (delta_range o N x y).2,?_,ep⟩
      rw [smul_smul,mul_comm,law _ hp.ne',one_smul]
    · have hz := le_antisymm hp (radius_spec N v).1
      exact Or.inl ⟨radius_vanish N hz,(delta_zero o N hx hy).mp (hr.symm.trans hz)⟩
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨h0,hr,ep⟩ := target_of_short o N hx hv
    refine ⟨horizontal_tangent hx h0,(endpoint_iff o N M H sa hx h0 _).mpr (congrArg M.put ep),?_⟩
    dsimp only
    rw [he,frob_tangent N hx h0,← (radius_spec N v).2,hr]

theorem minimal_log_iff (H : PairLaws G) (sa : RealStar R A) {V : ι → ι → K}
    (hx : corr x x = 1) (hy : corr y y = 1) (hn : corr x y ≠ 0) :
    Minimal N M x y V ↔ V = DP x (logRow (angle o N) x y) := by
  rw [minimal_iff o N M H sa hx hy]
  constructor
  · rintro ⟨v,h,hv⟩
    exact hv.trans (congrArg (DP x) ((log_from_motion o N hx hy hn v).mp h))
  · intro h
    exact ⟨_,(log_from_motion o N hx hy hn _).mpr rfl,h⟩

include o in
theorem multiple_minimal (H : PairLaws G) (sa : RealStar R A)
    (hx : corr x x = 1) (hy : corr y y = 1) :
    (∃ V W, Minimal N M x y V ∧ Minimal N M x y W ∧ V ≠ W) ↔
      TangentCut M (intrinsic N M) x (M.put (P y)) := by
  let : Nontrivial K := ⟨1,0,N.nonzero⟩
  have hh := multiple_short_iff (norm_laws o N) N.conjugate (no_two N) hx hy
  rw [(intrinsic_cut o N M H sa hx hy).1,← cut_iff (angle o N) hx hy,← hh]
  constructor
  · rintro ⟨V,W,hV,hW,hne⟩
    obtain ⟨v,hv,rfl⟩ := (minimal_iff o N M H sa hx hy).mp hV
    obtain ⟨w,hw,rfl⟩ := (minimal_iff o N M H sa hx hy).mp hW
    exact ⟨v,w,hv,hw,fun e => hne (congrArg (DP x) e)⟩
  · rintro ⟨v,w,hv,hw,hne⟩
    refine ⟨DP x v,DP x w,(minimal_iff o N M H sa hx hy).mpr ⟨v,hv,rfl⟩,
      (minimal_iff o N M H sa hx hy).mpr ⟨w,hw,rfl⟩,?_⟩
    intro e
    have ee := congrArg (row x) e
    rw [row_horizontal hx (target_of_short o N hx hv).1,
      row_horizontal hx (target_of_short o N hx hw).1] at ee
    exact hne ee

include N o in
theorem vertical_kernel [Separated K] (f : Frame x u) (r : R) (h : ι → K) :
    KernelVector x u r h ↔ FibreVelocity x u r h := by
  let : ClusterZero R := cluster
  let : PathActions R R := scalar_actions
  let : Nontrivial K := ⟨1,0,N.nonzero⟩
  exact kernel_realized (angle o N) (trig o N) N.conjugate (axes N) f r h

/-! Optimality among all tangent vectors with a prescribed endpoint. -/
include o in
theorem minimal_exists (H : PairLaws G) (sa : RealStar R A)
    (hx : corr x x = 1) (hy : corr y y = 1) : ∃ V, Minimal N M x y V := by
  let g := angle o N
  rcases ltGe (g.read (corr x y)) g.L with h|h
  · have hh := log_short (norm_laws o N) N.conjugate (row_definite N) hx hy h
    exact ⟨_,(minimal_iff o N M H sa hx hy).mpr ⟨_,hh,rfl⟩⟩
  · have he := le_antisymm ((norm_laws o N).range x y hx hy).2 h
    have f : Frame x y := ⟨hx,hy,(g.zero _).mp he⟩
    have hh : Short g x y (g.L • y) :=
      Or.inr ⟨y,g.L,f,g.pos,le_rfl,rfl,by rw [ray_limit]⟩
    exact ⟨_,(minimal_iff o N M H sa hx hy).mpr ⟨_,hh,rfl⟩⟩

theorem exp_radius (H : PairLaws G) (sa : RealStar R A) {V : ι → ι → K}
    (hx : corr x x = 1) (hy : corr y y = 1) (hV : MatrixTangent x V)
    (h : Exp R (M.put (P x)) (M.put V) (M.put (P y))) :
    intrinsic N M (M.put (P x)) (M.put (P y)) ≤ radius N (row x V) ∧
    (intrinsic N M (M.put (P x)) (M.put (P y)) = radius N (row x V) ↔
      radius N (row x V) ≤ quarter o) := by
  let g := angle o N
  let v := row x V
  have ep : P (ray g x (recip (radius N v) • v) (radius N v)) = P y :=
    M.inj ((tangent_exp_iff o N M H sa hx hV _).mp h)
  rw [intrinsic_eval o N M x y hx hy]
  change delta o N x y ≤ radius N v ∧ (delta o N x y = radius N v ↔ radius N v ≤ quarter o)
  have bound := (delta_range o N x y).2
  have eq (hl : radius N v ≤ quarter o) : delta o N x y = radius N v := by
    rcases ltGe 0 (radius N v) with hp|hp
    · exact short_radius (norm_laws o N) (normalize_frame N hx (tangent_row hx hV).1 hp.ne') hp.le hl ep
    · have hz := le_antisymm hp (radius_spec N v).1
      rw [hz,ray_start] at ep
      exact ((delta_zero o N hx hy).mpr ep).trans hz.symm
  refine ⟨?_,fun e => e.symm.trans_le bound,eq⟩
  rcases totalLE (radius N v) (quarter o) with hl|hl
  · exact (eq hl).le
  · exact bound.trans hl

theorem minimal_radius_iff (H : PairLaws G) (sa : RealStar R A) {V : ι → ι → K}
    (hx : corr x x = 1) (hy : corr y y = 1) (hV : MatrixTangent x V)
    (h : Exp R (M.put (P x)) (M.put V) (M.put (P y))) :
    Minimal N M x y V ↔ radius N (row x V) ≤ quarter o := by
  constructor
  · intro hm
    obtain ⟨v,hv,rfl⟩ := (minimal_iff o N M H sa hx hy).mp hm
    obtain ⟨h0,hr,_⟩ := target_of_short o N hx hv
    rw [row_horizontal hx h0,hr]
    exact (delta_range o N x y).2
  · intro hr
    refine ⟨hV,h,?_⟩
    dsimp only
    rw [(exp_radius o N M H sa hx hy hV h).2.mpr hr]
    exact radius_length N hx hV

/-- Set-theoretic normal ball theorem, including the origin. -/
theorem normal_ball (H : PairLaws G) (sa : RealStar R A) (hx : corr x x = 1) (hy : corr y y = 1) :
    (∃! V, MatrixTangent x V ∧ radius N (row x V) < quarter o ∧
      tangentExp o N M x V = M.put (P y)) ↔ corr x y ≠ 0 := by
  let g := angle o N
  have dist : intrinsic N M (M.put (P x)) (M.put (P y)) = g.read (corr x y) :=
    intrinsic_eval o N M x y hx hy
  constructor
  · rintro ⟨V,⟨hv,hr,he⟩,_⟩ hn
    have hm := (tangent_exp_iff o N M H sa hx hv _).mpr he
    have hh := (exp_radius o N M H sa hx hy hv hm).1
    rw [dist,(g.zero _).mpr hn] at hh
    exact hr.not_ge hh
  · intro hn
    have hlo : g.read (corr x y) < g.L :=
      lt_of_le_of_ne ((norm_laws o N).range x y hx hy).2 (fun h => hn ((g.zero _).mp h))
    let V := DP x (logRow g x y)
    have hV : Minimal N M x y V := (minimal_log_iff o N M H sa hx hy hn).mpr rfl
    have he := exp_radius o N M H sa hx hy hV.1 hV.2.1
    have hl := (minimal_radius_iff o N M H sa hx hy hV.1 hV.2.1).mp hV
    have hr : radius N (row x V) < quarter o := ((he.2.mpr hl).symm.trans dist).trans_lt hlo
    refine ⟨V,⟨hV.1,hr,(tangent_exp_iff o N M H sa hx hV.1 _).mp hV.2.1⟩,?_⟩
    rintro W ⟨hw,hw',he'⟩
    have hh := (tangent_exp_iff o N M H sa hx hw _).mpr he'
    exact (minimal_log_iff o N M H sa hx hy hn).mp
      ((minimal_radius_iff o N M H sa hx hy hw hh).mpr hw'.le)

theorem tangent_exp_image {V : ι → ι → K} (hx : corr x x = 1) (hV : MatrixTangent x V) :
    OnImage M (tangentExp o N M x V) := by
  let v := row x V
  let g := angle o N
  refine ⟨ray g x (recip (radius N v) • v) (radius N v),?_,rfl⟩
  rcases ltGe 0 (radius N v) with hp|hp
  · exact ray_unit g (normalize_frame N hx (tangent_row hx hV).1 hp.ne') N.conjugate _
  · rw [le_antisymm hp (radius_spec N v).1,ray_start,hx]

include o in
/-- Equality as subsets of the ambient algebra. In particular every cut
endpoint lies in the projective image. -/
theorem cut_set (H : PairLaws G) (sa : RealStar R A) (hx : corr x x = 1) :
    {q | TangentCut M (intrinsic N M) x q} =
      {q | ∃ y : ι → K, corr y y = 1 ∧ corr x y = 0 ∧ M.put (P y) = q} := by
  apply Set.ext
  intro q
  constructor
  · intro h
    obtain ⟨v,p,T,f,hp,_,hq⟩ := (tangent_cut M (intrinsic N M) hx q).mp h
    let a := ray (angle o N) x v T
    have ha : corr a a = 1 := ray_unit (angle o N) f N.conjugate T
    have he : M.put (P a) = q := ((angular_exp o N M H sa f T _).mp (hp T)).trans hq
    refine ⟨a,ha,(intrinsic_cut o N M H sa hx ha).1.mp ?_,he⟩
    rw [he]
    exact h
  · rintro ⟨a,ha,ho,rfl⟩
    exact (intrinsic_cut o N M H sa hx ha).1.mpr ho

end CutLocus47.ProjectiveNoChoice.Scalar
