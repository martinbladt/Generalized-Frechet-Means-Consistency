module
public import CutLocus47.ProjectiveScalar

@[expose] public noncomputable section
namespace CutLocus47.ProjectiveNoChoice.Rotation
open Filter Topology Reciprocal Scalar

/-! A rational unit rotation at a small step, followed by repeated squaring.
Every limit below is the supremum of an explicitly defined set. -/
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
variable {R : Type*} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R]

theorem abssq (x : R) : |x| * |x| = x*x := by
  rw [← absProduct,abs_of_nonneg (square_nonneg x)]

theorem of_sq {x y : R} (hy : 0 ≤ y) (h : x*x ≤ y*y) : |x| ≤ y := by
  apply noGt
  intro hi
  have hh := square_strict hy hi
  rw [abssq] at hh
  exact hh.not_ge h

theorem norm_le {x y : R} (h : x*x+y*y = 1) : |x| ≤ 1 := by
  apply of_sq Scalar.one_pos.le
  rw [one_mul,← h]
  exact le_add_of_nonneg_right (square_nonneg y)

theorem small_mul {x y b d : R} (hx : |x| ≤ b) (hy : |y| ≤ d) :
    |x*y| ≤ b*d := by
  rw [absProduct]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem small_add {x y b d : R} (hx : |x| ≤ b) (hy : |y| ≤ d) :
    |x+y| ≤ b+d := (abs_add_le x y).trans (add_le_add hx hy)

theorem small_sub {x y b d : R} (hx : |x| ≤ b) (hy : |y| ≤ d) :
    |x-y| ≤ b+d := by
  rw [sub_eq_add_neg]
  exact small_add hx (by rwa [abs_neg])

theorem double_pos : (0:R) < 1+1 := add_pos Scalar.one_pos Scalar.one_pos

def half (x : R) : R := recip (1+1) * x

theorem half_add (x : R) : half x + half x = x := by
  unfold half
  have h := law (1+1:R) double_pos.ne'
  rw [mul_add,mul_one] at h
  rw [← add_mul,h,one_mul]

theorem half_nonneg {x : R} (h : 0 ≤ x) : 0 ≤ half x :=
  mul_nonneg (reciprocal_pos double_pos).le h

theorem half_lt {x : R} (h : 0 < x) : half x < x := by
  have hh : 0 < half x := mul_pos (reciprocal_pos double_pos) h
  exact (lt_add_of_pos_right _ hh).trans_eq (half_add x)

theorem abs_half (x : R) : |half x| ≤ |x| := by
  have h : |half x| = half |x| := by
    unfold half
    rw [absProduct,abs_of_nonneg (reciprocal_pos double_pos).le]
  rw [h]
  exact (le_add_of_nonneg_right (half_nonneg (abs_nonneg _))).trans_eq (half_add _)

theorem half_sum (x y : R) : half (x+y) = half x + half y := mul_add _ _ _

structure Pair (R : Type*) where
  re : R
  im : R

variable {a b c : Pair R} {d e : R}

def circle (z : Pair R) := z.re*z.re + z.im*z.im = 1

def product (z w : Pair R) : Pair R :=
  ⟨z.re*w.re-z.im*w.im,z.im*w.re+z.re*w.im⟩

def twice (z : Pair R) := product z z

theorem product_circle (ha : circle a) (hb : circle b) : circle (product a b) := by
  unfold circle at *
  simp only [product]
  rw [show (a.re*b.re-a.im*b.im)*(a.re*b.re-a.im*b.im) +
      (a.im*b.re+a.re*b.im)*(a.im*b.re+a.re*b.im) =
      (a.re*a.re+a.im*a.im)*(b.re*b.re+b.im*b.im) by ring,ha,hb,one_mul]

theorem swap (a b : Pair R) : product a b = product b a := by
  simp only [product]
  congr 1 <;> ring

theorem square_product (a b : Pair R) : product (twice a) (twice b) = twice (product a b) := by
  simp only [twice,product]
  congr 1 <;> ring

/-- Projections in all unit directions control distances without extracting roots. -/
def Near (a b : Pair R) (d : R) : Prop :=
  ∀ x y : R, x*x + y*y = 1 → |(a.re-b.re)*x + (a.im-b.im)*y| ≤ d

theorem near_coords (h : Near a b d) : |a.re-b.re| ≤ d ∧ |a.im-b.im| ≤ d := by
  constructor
  · simpa only [mul_zero,mul_one,add_zero] using h 1 0 (by rw [one_mul,zero_mul,add_zero])
  · simpa only [mul_zero,mul_one,zero_add] using h 0 1 (by rw [zero_mul,one_mul,zero_add])

theorem near_of_coords (hr : |a.re-b.re| ≤ d) (hi : |a.im-b.im| ≤ e) :
    Near a b (d+e) := by
  intro x y h
  have hy : y*y+x*x = 1 := by rw [add_comm,h]
  exact small_add ((small_mul hr (norm_le h)).trans_eq (mul_one _))
    ((small_mul hi (norm_le hy)).trans_eq (mul_one _))

theorem near_trans (h : Near a b d) (k : Near b c e) : Near a c (d+e) := by
  intro x y hu
  rw [show (a.re-c.re)*x+(a.im-c.im)*y =
    ((a.re-b.re)*x+(a.im-b.im)*y) + ((b.re-c.re)*x+(b.im-c.im)*y) by ring]
  exact small_add (h x y hu) (k x y hu)

theorem near_rotate (h : Near a b d) (hc : circle c) :
    Near (product a c) (product b c) d := by
  intro x y hu
  have ht : (c.re*x+c.im*y)*(c.re*x+c.im*y)+(c.re*y-c.im*x)*(c.re*y-c.im*x) = 1 := by
    calc
      _ = (c.re*c.re+c.im*c.im)*(x*x+y*y) := by ring
      _ = 1 := by rw [hu,mul_one]; exact hc
  refine le_trans (le_of_eq ?_) (h _ _ ht)
  simp only [product]
  congr 1
  ring

theorem near_square (ha : circle a) (hb : circle b) (h : Near a b d) :
    Near (twice a) (twice b) (d+d) := by
  have h' := near_rotate h ha
  rw [swap b a] at h'
  exact near_trans h' (near_rotate h hb)

/-! Cayley rotation and uniform first order estimates. -/
def seed (x : R) : Pair R :=
  let u := half x
  let v := recip (1+u*u)*x
  ⟨1-u*v,v⟩

theorem seed_laws (x : R) :
    (seed x).re = 1-half x*(seed x).im ∧
    (seed x).im + half x*half x*(seed x).im = x := by
  refine ⟨rfl,?_⟩
  let u := half x
  let s := (seed x).im
  have hp := add_pos_of_pos_of_nonneg Scalar.one_pos (square_nonneg u)
  have he : (1+u*u)*s = x := by
    change (1+u*u)*(recip (1+u*u)*x) = x
    rw [← mul_assoc,mul_comm (1+u*u),law _ hp.ne',one_mul]
  rwa [add_mul,one_mul] at he

theorem seed_circle (x : R) : circle (seed x) := by
  let t := half x
  let s := (seed x).im
  have h : s+t*t*s = t+t := (seed_laws x).2.trans (half_add x).symm
  unfold circle
  rw [(seed_laws x).1]
  change (1-t*s)*(1-t*s)+s*s = 1
  calc
    _ = 1+(s+t*t*s-(t+t))*s := by ring
    _ = 1 := by rw [h,sub_self,zero_mul,add_zero]

def approx : ℕ → R → Pair R
  | 0, x => seed x
  | n+1, x => twice (approx n (half x))

theorem approx_circle (n : ℕ) (x : R) : circle (approx n x) := by
  induction n generalizing x with
  | zero => exact seed_circle x
  | succ n ih => exact product_circle (ih _) (ih _)

def chord2 (z : Pair R) := (z.re-1)*(z.re-1)+z.im*z.im

theorem chord_identity (h : circle a) : chord2 a = (1-a.re)+(1-a.re) := by
  calc
    _ = (a.re*a.re+a.im*a.im)+1-a.re-a.re := by unfold chord2; ring
    _ = _ := by unfold circle at h; rw [h]; ring

theorem chord_im (a : Pair R) : a.im*a.im ≤ chord2 a :=
  le_add_of_nonneg_left (square_nonneg _)

theorem chord_re (a : Pair R) : (a.re-1)*(a.re-1) ≤ chord2 a :=
  le_add_of_nonneg_right (square_nonneg _)

theorem chord_seed (x : R) : chord2 (seed x) ≤ x*x := by
  let s := (seed x).im
  have hs : |s| ≤ |x| := by
    have hu : 1 ≤ 1+half x*half x := le_add_of_nonneg_right (square_nonneg _)
    have ht : (1+half x*half x)*s = x := by
      rw [add_mul,one_mul]
      exact (seed_laws x).2
    have k := mul_le_mul_of_nonneg_right hu (abs_nonneg s)
    rw [one_mul] at k
    rw [← ht,absProduct,abs_of_nonneg (Scalar.one_pos.le.trans hu)]
    exact k
  rw [chord_identity (seed_circle x),(seed_laws x).1,sub_sub_cancel,← add_mul,half_add]
  exact (le_abs_self (x*s)).trans ((small_mul le_rfl hs).trans_eq (abssq _))

theorem chord_twice (h : circle a) : chord2 (twice a) = (a.im+a.im)*(a.im+a.im) := by
  rw [chord_identity (a := twice a) (product_circle h h)]
  simp only [twice,product]
  calc
    _ = (a.im+a.im)*(a.im+a.im) + ((1-(a.re*a.re+a.im*a.im))+(1-(a.re*a.re+a.im*a.im))) := by ring
    _ = _ := by unfold circle at h; rw [h,sub_self,zero_add,add_zero]

theorem chord_bound (n : ℕ) (x : R) : chord2 (approx n x) ≤ x*x := by
  induction n generalizing x with
  | zero => exact chord_seed x
  | succ n ih =>
    rw [approx,chord_twice (approx_circle _ _)]
    let a := approx n (half x)
    have hh := (chord_im a).trans (ih (half x))
    calc
      _ = (a.im*a.im+a.im*a.im)+(a.im*a.im+a.im*a.im) := by ring
      _ ≤ (half x*half x+half x*half x)+(half x*half x+half x*half x) :=
        add_le_add (add_le_add hh hh) (add_le_add hh hh)
      _ = x*x := by rw [← add_mul,half_add,← mul_add,half_add]

theorem im_linear (n : ℕ) (x : R) : |(approx n x).im| ≤ |x| :=
  of_sq (abs_nonneg _) (((chord_im _).trans (chord_bound n x)).trans_eq (abssq _).symm)

theorem re_linear (n : ℕ) (x : R) : |(approx n x).re-1| ≤ |x| :=
  of_sq (abs_nonneg _) (((chord_re _).trans (chord_bound n x)).trans_eq (abssq _).symm)

theorem re_quad (n : ℕ) (x : R) : |(approx n x).re-1| ≤ x*x := by
  have hc := approx_circle n x
  have hl := (le_abs_self _).trans (norm_le (show (approx n x).re*(approx n x).re+
    (approx n x).im*(approx n x).im = 1 from hc))
  have hh := chord_bound n x
  rw [chord_identity hc] at hh
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hl)]
  exact (le_add_of_nonneg_right (sub_nonneg.mpr hl)).trans hh

theorem im_quad (n : ℕ) (x : R) : |(approx n x).im-x| ≤ x*x := by
  induction n generalizing x with
  | zero =>
    have he : (seed x).im - x = half x * ((seed x).re - 1) := by
      have hh := (seed_laws x).2
      rw [(seed_laws x).1]
      calc
        _ = (seed x).im - ((seed x).im+half x*half x*(seed x).im) :=
          congrArg ((seed x).im - ·) hh.symm
        _ = _ := by ring
    rw [approx,he]
    exact (small_mul (abs_half x) (re_linear 0 x)).trans_eq (abssq _)
  | succ n ih =>
    let t := half x
    let a := approx n t
    have h : |a.im*(a.re-1)| ≤ t*t := (small_mul (im_linear n t) (re_linear n t)).trans_eq (abssq t)
    have e : (approx (n+1) x).im-x =
        ((a.im-t)+a.im*(a.re-1))+((a.im-t)+a.im*(a.re-1)) := by
      change a.im*a.re+a.re*a.im-x = _
      calc
        _ = a.im*a.re+a.re*a.im-(t+t) := by rw [show t+t=x from half_add x]
        _ = _ := by ring
    rw [e]
    have hn := small_add (ih t) h
    exact (small_add hn hn).trans_eq (by rw [← add_mul,show t+t=x from half_add x,← mul_add,show t+t=x from half_add x])

/-! Quantitative estimates. A single bound works for every longer tail. -/
def rate (R : Type*) [CommRing R] [Reciprocal R] : ℕ → R
  | 0 => 1
  | n+1 => half (rate R n)

theorem rate_nonneg (n : ℕ) : 0 ≤ rate R n := by
  induction n with
  | zero => exact Scalar.one_pos.le
  | succ n ih => exact half_nonneg ih

theorem rate_bound (n : ℕ) : rate R n ≤ 1 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact ((le_add_of_nonneg_right (rate_nonneg (R := R) (n+1))).trans_eq (half_add _)).trans ih

def four (x : R) := (x+x)+(x+x)

theorem four_sum (x y : R) : four (x+y) = four x + four y := by unfold four; ring

theorem four_half (x : R) : four (half x * half x) = x*x := by
  rw [four,← add_mul,half_add,← mul_add,half_add]

theorem amplify (n : ℕ) {u v : R} (h : four u = v) :
    rate R n*u + rate R n*u = rate R (n+1)*v := by
  rw [← h,four,rate,mul_add,← add_mul (half _),half_add,mul_add]

theorem pair_tail0 (m : ℕ) (x : R) :
    Near (approx 0 x) (approx m x) (four (x*x)) := by
  apply near_of_coords
  · have hh := small_sub (re_quad 0 x) (re_quad m x)
    rwa [sub_sub_sub_cancel_right] at hh
  · have hh := small_sub (im_quad 0 x) (im_quad m x)
    rwa [sub_sub_sub_cancel_right] at hh

theorem pair_tail (m n : ℕ) (x : R) :
    Near (approx n x) (approx (m+n) x) (rate R n * four (x*x)) := by
  induction n generalizing x with
  | zero => rw [rate,one_mul,Nat.add_zero]; exact pair_tail0 m x
  | succ n ih =>
    have hh := near_square (approx_circle _ _) (approx_circle _ _) (ih (half x))
    rw [amplify n (congrArg four (four_half x))] at hh
    exact hh

theorem cross_bound (x y : R) : |x| * |y| + |x| * |y| ≤ x*x + y*y := by
  apply sub_nonneg.mp
  rw [show x*x+y*y-(|x| * |y|+|x| * |y|) = (|x|-|y|)*(|x|-|y|) by
    calc
      _ = |x| * |x|+|y| * |y|-(|x| * |y|+|x| * |y|) := by rw [abssq,abssq]
      _ = _ := by ring]
  exact square_nonneg _

def defect (x y : R) := (x+y)*(x+y) + ((x*x+y*y)+(x*x+y*y))

theorem defect_scale (x y : R) : four (defect (half x) (half y)) = defect x y := by
  rw [defect,← half_sum,four_sum,four_half,four_sum,four_sum,four_half,four_half]
  rfl

theorem mul_re_bound (x y : R) {n : ℕ} :
    |(product (approx n x) (approx n y)).re-1| ≤ (x*x+y*y)+(x*x+y*y) := by
  let a := approx n x
  let b := approx n y
  have hc := small_sub (small_mul (re_linear n x) (re_linear n y))
    (small_mul (im_linear n x) (im_linear n y))
  have hh := small_add (small_add (re_quad n x) (re_quad n y)) (hc.trans (cross_bound x y))
  change |a.re*b.re-a.im*b.im-1| ≤ _
  rw [show a.re*b.re-a.im*b.im-1 =
    ((a.re-1)+(b.re-1))+((a.re-1)*(b.re-1)-a.im*b.im) by ring]
  exact hh

theorem mul_im_bound (x y : R) {n : ℕ} :
    |(product (approx n x) (approx n y)).im-(x+y)| ≤ (x*x+y*y)+(x*x+y*y) := by
  let a := approx n x
  let b := approx n y
  have hc := small_add (small_mul (im_linear n x) (re_linear n y))
    (small_mul (re_linear n x) (im_linear n y))
  have hh := small_add (small_add (im_quad n x) (im_quad n y)) (hc.trans (cross_bound x y))
  change |a.im*b.re+a.re*b.im-(x+y)| ≤ _
  rw [show a.im*b.re+a.re*b.im-(x+y) =
    ((a.im-x)+(b.im-y))+(a.im*(b.re-1)+(a.re-1)*b.im) by ring]
  exact hh

theorem near_addition (n : ℕ) (x y : R) :
    Near (approx n (x+y)) (product (approx n x) (approx n y))
      (rate R n * (defect x y + defect x y)) := by
  induction n generalizing x y with
  | zero =>
    rw [rate,one_mul]
    apply near_of_coords
    · have h := small_sub (re_quad 0 (x+y)) (mul_re_bound x y (n := 0))
      rw [sub_sub_sub_cancel_right] at h
      exact h
    · have h := small_sub (im_quad 0 (x+y)) (mul_im_bound x y (n := 0))
      rw [sub_sub_sub_cancel_right] at h
      exact h
  | succ n ih =>
    have h := near_square (approx_circle _ _) (product_circle (approx_circle _ _) (approx_circle _ _))
      (ih (half x) (half y))
    rw [amplify n (show four (defect (half x) (half y)+defect (half x) (half y)) =
      defect x y + defect x y by rw [four_sum,defect_scale]),← half_sum] at h
    rw [approx,approx,approx,square_product]
    exact h

/-! Limits by lower envelopes. Equality and inequalities pass to the limit
using the least upper bound of a family of shrinking error terms. -/
variable [SupSet R] [Scalar.Complete R]

theorem shrink {d k : R} (h : ∀ n : ℕ, d ≤ rate R n * k) : d ≤ 0 := by
  let U : Set R := {r | ∃ n : ℕ, r = -(rate R n*k)}
  have hm (n : ℕ) : -(rate R n*k) ∈ U := ⟨n,rfl⟩
  have hb : ∀ t ∈ U, t ≤ -d := by
    rintro _ ⟨n,rfl⟩
    exact neg_le_neg_iff.mpr (h n)
  let s := sSup U
  have hl : s ≤ -d := Scalar.Complete.least ⟨_,hm 0⟩ _ hb
  have hu : s ≤ s+s := by
    refine Scalar.Complete.least ⟨_,hm 0⟩ _ ?_
    rintro _ ⟨n,rfl⟩
    have hh := Scalar.Complete.upper ⟨_,hb⟩ _ (hm (n+1))
    have he := add_le_add hh hh
    rw [← neg_add,← add_mul,rate,half_add] at he
    exact he
  have hz : 0 ≤ s := by
    have he := sub_nonneg.mpr hu
    rwa [add_sub_cancel_right] at he
  exact neg_nonneg.mp (hz.trans hl)

def Tracks (f : ℕ → R) (x : R) : Prop :=
  ∃ k : R, ∀ n, |f n - x| ≤ rate R n*k

def envelope (f : ℕ → R) (k : R) :=
  sSup {z | ∃ n, z = f n - rate R n*k}

theorem tracks_envelope {f : ℕ → R} {k : R} (hk : 0 ≤ k)
    (hf : ∀ m n : ℕ, |f n - f (m+n)| ≤ rate R n * k) :
    Tracks f (envelope f k) := by
  let U : Set R := {z | ∃ n, z = f n - rate R n*k}
  have hm (n : ℕ) : f n - rate R n*k ∈ U := ⟨n,rfl⟩
  refine ⟨k,?_⟩
  intro n
  have hb : ∀ z ∈ U, z ≤ f n + rate R n * k := by
    rintro _ ⟨i,rfl⟩
    rcases Nat.le_total n i with h|h
    · obtain ⟨j,hj⟩ := Nat.le.dest h
      rw [Nat.add_comm] at hj
      have hh := hf j n
      rw [hj,abs_sub_comm] at hh
      refine (sub_le_self _ (mul_nonneg (rate_nonneg _) hk)).trans ?_
      rw [add_comm]
      exact sub_le_iff_le_add.mp ((le_abs_self _).trans hh)
    · obtain ⟨j,hj⟩ := Nat.le.dest h
      rw [Nat.add_comm] at hj
      have hh := hf j i
      rw [hj] at hh
      have he := sub_le_iff_le_add.mp ((le_abs_self _).trans hh)
      rw [add_comm] at he
      exact (sub_le_iff_le_add.mpr he).trans (le_add_of_nonneg_right (mul_nonneg (rate_nonneg _) hk))
  have hl : f n - rate R n*k ≤ envelope f k := Scalar.Complete.upper ⟨_,hb⟩ _ (hm n)
  have hu : envelope f k ≤ f n + rate R n*k := Scalar.Complete.least ⟨_,hm n⟩ _ hb
  apply absPair.mpr
  constructor
  · rw [le_sub_iff_add_le,neg_add_eq_sub]
    exact sub_le_iff_le_add.mpr hu
  · exact sub_le_iff_le_add.mpr (by rw [add_comm]; exact sub_le_iff_le_add.mp hl)

variable {f g : ℕ → R} {x y : R}

theorem Tracks.plus (hf : Tracks f x) (hg : Tracks g y) :
    Tracks (fun n => f n+g n) (x+y) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b,fun n => ?_⟩
  rw [mul_add,add_sub_add_comm]
  exact small_add (ha n) (hb n)

theorem Tracks.minus (hf : Tracks f x) (hg : Tracks g y) :
    Tracks (fun n => f n-g n) (x-y) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b,fun n => ?_⟩
  rw [mul_add,sub_sub_sub_comm]
  exact small_sub (ha n) (hb n)

theorem Tracks.times (hf : Tracks f x) (hg : Tracks g y) :
    Tracks (fun n => f n*g n) (x*y) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  have hn : 0 ≤ b := by
    have h := (abs_nonneg _).trans (hb 0)
    rwa [rate,one_mul] at h
  refine ⟨a*(b+ |y|)+b* |x|,fun n => ?_⟩
  have ht : |g n| ≤ b+ |y| := by
    have h := (hb n).trans ((mul_le_mul_of_nonneg_right (rate_bound n) hn).trans_eq (one_mul _))
    have hh := small_add h (le_refl |y|)
    rwa [sub_add_cancel] at hh
  dsimp only
  rw [show f n*g n-x*y = (f n-x)*g n+(g n-y)*x by ring,
    mul_add,← mul_assoc,← mul_assoc (rate R n) b |x|]
  exact small_add (small_mul (ha n) ht) (small_mul (hb n) le_rfl)

theorem Tracks.upper (hf : Tracks f x) (h : ∀ n, f n ≤ y) : x ≤ y := by
  obtain ⟨a,ha⟩ := hf
  apply sub_nonpos.mp
  apply shrink (k := a)
  intro n
  have hh := ha n
  rw [abs_sub_comm] at hh
  exact (sub_le_sub_left (h n) x).trans ((le_abs_self _).trans hh)

theorem Tracks.lower (hf : Tracks f x) (h : ∀ n, y ≤ f n) : y ≤ x := by
  obtain ⟨a,ha⟩ := hf
  exact sub_nonpos.mp (shrink (k := a) (fun n =>
    (sub_le_sub_right (h n) x).trans ((le_abs_self _).trans (ha n))))

theorem Tracks.abs_bound (hf : Tracks f x) (h : ∀ n, |f n| ≤ y) : |x| ≤ y :=
  absPair.mpr ⟨hf.lower (fun n => (absPair.mp (h n)).1),hf.upper (fun n => (absPair.mp (h n)).2)⟩

theorem tracks_const (x : R) : Tracks (fun _ => x) x :=
  ⟨0,fun _ => by simp only [sub_self,abs_zero,mul_zero,le_refl]⟩

theorem Tracks.eq (hf : Tracks f x) (hg : Tracks g y) {d : R}
    (h : ∀ n, |f n-g n| ≤ rate R n*d) : x = y := by
  obtain ⟨a,ha⟩ := hf.minus hg
  have he : |x-y| ≤ 0 := by
    apply shrink (k := d+a)
    intro n
    have hh := ha n
    rw [abs_sub_comm] at hh
    have hl := small_add (h n) hh
    rw [add_sub_cancel,← mul_add] at hl
    exact hl
  exact sub_eq_zero.mp (le_antisymm ((le_abs_self _).trans he) (by
    have h' := (absPair.mp he).1
    rwa [neg_zero] at h'))

/-! The limiting rotation is an exact one-parameter group. -/
def C (x : R) := envelope (fun n => (approx n x).re) (four (x*x))
def S (x : R) := envelope (fun n => (approx n x).im) (four (x*x))

theorem four_nonneg {x : R} (h : 0 ≤ x) : 0 ≤ four x :=
  add_nonneg (add_nonneg h h) (add_nonneg h h)

theorem cos_tracks (x : R) : Tracks (fun n => (approx n x).re) (C x) :=
  tracks_envelope (four_nonneg (square_nonneg x)) (fun m n => (near_coords (pair_tail m n x)).1)

theorem sin_tracks (x : R) : Tracks (fun n => (approx n x).im) (S x) :=
  tracks_envelope (four_nonneg (square_nonneg x)) (fun m n => (near_coords (pair_tail m n x)).2)

theorem cos_sum (x y : R) : C (x+y) = C x*C y-S x*S y := by
  apply (cos_tracks (x+y)).eq (((cos_tracks x).times (cos_tracks y)).minus
    ((sin_tracks x).times (sin_tracks y))) (d := defect x y+defect x y)
  exact fun n => (near_coords (near_addition n x y)).1

theorem sin_sum (x y : R) : S (x+y) = S x*C y+C x*S y := by
  apply (sin_tracks (x+y)).eq (((sin_tracks x).times (cos_tracks y)).plus
    ((cos_tracks x).times (sin_tracks y))) (d := defect x y+defect x y)
  exact fun n => (near_coords (near_addition n x y)).2

theorem cos_estimate (x : R) : |C x - 1| ≤ x*x :=
  ((cos_tracks x).minus (tracks_const 1)).abs_bound (fun n => re_quad n x)

theorem sin_estimate (x : R) : |S x - x| ≤ x*x :=
  ((sin_tracks x).minus (tracks_const x)).abs_bound (fun n => im_quad n x)

theorem eq_of_abs_small {x y : R} (h : |x-y| ≤ 0) : x = y := by
  obtain ⟨hl,hu⟩ := absPair.mp h
  rw [neg_zero] at hl
  exact sub_eq_zero.mp (le_antisymm hu hl)

theorem cos_origin : C (0:R) = 1 :=
  eq_of_abs_small ((cos_estimate (0:R)).trans_eq (zero_mul 0))

theorem sin_origin : S (0:R) = 0 :=
  eq_of_abs_small ((sin_estimate (0:R)).trans_eq (zero_mul 0))

variable [TopologicalSpace R] [IntervalBasis R]

/-- Divide the quadratic remainder by h away from zero and use the exact
linear coefficient at zero. The quotient has a continuous extension there. -/
theorem first_jet {g : R → R} {a : R}
    (h : ∀ t, |g t - (g 0 + t*a)| ≤ t*t) : Slope g a := by
  let r := fun t => g t - (g 0 + t*a)
  let d := fun t => a + recip t * r t
  have h0 : d 0 = a := by
    unfold d r
    rw [zero_mul,add_zero,sub_self,mul_zero,add_zero]
  have estimate (t : R) : |d t-a| ≤ |t| := by
    rcases ltGe 0 |t| with hp|hp
    · have ht : t ≠ 0 := fun he => by rw [he,abs_zero] at hp; exact lt_irrefl _ hp
      change |a+recip t*r t-a| ≤ |t|
      rw [add_sub_cancel_left,absProduct]
      have hv : |recip t| * |t| = 1 := by rw [← absProduct,law _ ht,absUnit]
      calc
        _ ≤ |recip t| * (|t| * |t|) :=
          mul_le_mul_of_nonneg_left ((h t).trans_eq (abssq _).symm) (abs_nonneg _)
        _ = |t| := by rw [← mul_assoc,hv,one_mul]
    · have he : t = 0 := eq_of_abs_small (by rw [sub_zero]; exact hp)
      rw [he,h0,sub_self]
  refine ⟨d,?_,h0,?_⟩
  · intro U hU
    obtain ⟨e,he,hb⟩ := (IntervalBasis.mem (d 0) U).mp hU
    apply mem_of_superset (ball_mem (0:R) he)
    intro t ht
    apply hb
    rw [h0]
    change |t-0| < e at ht
    rw [sub_zero] at ht
    exact (estimate t).trans_lt ht
  · intro t
    match EqCases.split t 0 with
    | Or.inl hz => rw [hz,zero_smul,add_zero]
    | Or.inr hz =>
      change g t = g 0 + t • (a+recip t*(g t-(g 0+t*a)))
      rw [smul_eq_mul,mul_add,← mul_assoc,mul_comm t (recip t),law _ hz,one_mul,← add_assoc,add_sub_cancel]

theorem cos_slope : Slope (C : R → R) 0 := by
  apply first_jet
  intro t
  rw [cos_origin,mul_zero,add_zero]
  exact cos_estimate t

theorem sin_slope : Slope (S : R → R) 1 := by
  apply first_jet
  intro t
  rw [sin_origin,mul_one,zero_add]
  exact sin_estimate t

theorem slope_times {f : R → R} {d : R} (k : R) (h : Slope f d) :
    Slope (fun t => k*f t) (k*d) := by
  let : PathActions R R := scalar_actions
  simpa only [smul_eq_mul,zero_mul,zero_add] using (slope_const R k).scale h

theorem cos_derivative : Derives (C : R → R) (fun x => -S x) := by
  let : PathActions R R := scalar_actions
  intro x
  have hh := (slope_times (C x) cos_slope).diff (slope_times (S x) sin_slope)
  rw [mul_zero,mul_one,zero_sub] at hh
  rw [show (fun t => C (x+t)) = (fun t => C x*C t-S x*S t) from funext (cos_sum x)]
  exact hh

theorem sin_derivative : Derives (S : R → R) C := by
  let : PathActions R R := scalar_actions
  intro x
  have hh := (slope_times (S x) cos_slope).add (slope_times (C x) sin_slope)
  rw [mul_zero,mul_one,zero_add] at hh
  rw [show (fun t => S (x+t)) = (fun t => S x*C t+C x*S t) from funext (sin_sum x)]
  exact hh

/-- Canonical normalized solution. The data are defined, not selected. -/
def oscillator (R : Type*) [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R]
    [IsOrderedRing R] [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R]
    [SupSet R] [Scalar.Complete R] [TopologicalSpace R] [IntervalBasis R] : Oscillator R :=
  ⟨C,S,cos_origin,sin_origin,cos_derivative,sin_derivative⟩

theorem unique (p : Oscillator R) : C = p.C ∧ S = p.S :=
  oscillator_unique (oscillator R) p

def L (R : Type*) [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R]
    [IsOrderedRing R] [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R]
    [SupSet R] [Scalar.Complete R] [TopologicalSpace R] [IntervalBasis R] :=
  quarter (oscillator R)

theorem first_zero : 0 < L R ∧ (∀ t, 0 ≤ t → t < L R → 0 < C t) ∧ C (L R) = 0 :=
  quarter_spec (oscillator R)

theorem at_quarter : S (L R) = 1 := sin_quarter (oscillator R)

theorem circle_law (x : R) : C x*C x+S x*S x = 1 := Scalar.unit (oscillator R) x

/-- Intrinsic normalization of π by the first positive sine zero. -/
def pi (R : Type*) [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R]
    [IsOrderedRing R] [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R]
    [SupSet R] [Scalar.Complete R] [TopologicalSpace R] [IntervalBasis R] := L R + L R

theorem half_pi : half (pi R) = L R := by rw [pi,half_sum,half_add]

theorem half_turn (x : R) : C (x+pi R) = -C x ∧ S (x+pi R) = -S x := by
  rw [pi,← add_assoc,cos_sum (x+L R),sin_sum (x+L R),cos_sum x,sin_sum x,at_quarter,first_zero.2.2]
  simp only [mul_zero,mul_one,zero_add,zero_sub]
  exact ⟨trivial,trivial⟩

theorem pi_spec : 0 < pi R ∧ (∀ t, 0 < t → t < pi R → 0 < S t) ∧ S (pi R) = 0 := by
  have hp := (first_zero (R := R)).1
  refine ⟨add_pos hp hp,?_,?_⟩
  · intro t ht hu
    rcases leGt t (L R) with h|h
    · exact sin_pos (oscillator R) ht h
    · have h' : t-L R < L R := sub_lt_iff_lt_add.mpr hu
      have hh := sin_sum (t-L R) (L R)
      rw [sub_add_cancel,first_zero.2.2,at_quarter,mul_zero,zero_add,mul_one] at hh
      rw [hh]
      exact first_zero.2.1 _ (sub_nonneg.mpr h.le) h'
  · have hh := (half_turn (0:R)).2
    rwa [zero_add,sin_origin,neg_zero] at hh

theorem period (x : R) :
    C (x+(pi R+pi R)) = C x ∧ S (x+(pi R+pi R)) = S x := by
  rw [← add_assoc,(half_turn _).1,(half_turn _).2,(half_turn x).1,(half_turn x).2,
    neg_neg,neg_neg]
  exact ⟨rfl,rfl⟩

/-! Transfer to the intrinsic statements. No harmonic solution is an input. -/
variable {K ι : Type*} [Ring K] [StarRing K] [Algebra R K] [Enumeration ι]
  {x y u : ι → K} (N : SquareNorm R K)

theorem projective_period (x u : ι → K) (t : R) :
    P (turn x u (C (t+pi R)) (S (t+pi R))) = P (turn x u (C t) (S t)) := by
  rw [(half_turn t).1,(half_turn t).2,turn,turn,neg_smul,neg_smul,← neg_add]
  funext i j
  simp only [P,Pi.neg_apply,star_neg,neg_mul_neg]

variable [TopologicalSpace K] {A : Type*} [Ring A] [StarRing A] [Algebra R A]
  [TopologicalSpace A] (M : Coordinates R K ι A)

theorem distance_law (hx : corr x x = 1) (hy : corr y y = 1) :
    let d := intrinsic N M (M.put (P x)) (M.put (P y))
    0 ≤ d ∧ d ≤ half (pi R) ∧ C d * C d = N.q (corr x y) := by
  dsimp only
  rw [intrinsic_eval (oscillator R) N M x y hx hy,half_pi]
  exact inverse_spec (oscillator R) (N.nonneg _) (schwarz N hx hy)

theorem first_cut_time (f : Frame x u) (T : R) :
    LastUnit (intrinsic N M) (fun t => M.put (P (turn x u (C t) (S t)))) T ↔
      T = half (pi R) := by
  rw [half_pi]
  exact intrinsic_last (oscillator R) N M f T

variable [PathActions R K] [PathProduct R K] [ContinuousStar K]
  [PathProduct R A] [PathActions R A] [Separated A] {G : Pairing A R}
  (H : PairLaws G) (sa : RealStar R A)

include H sa

theorem exponential (hx : corr x x = 1) {V : ι → ι → K} (hV : MatrixTangent x V) (q : A) :
    let v := row x V
    let r := radius N v
    Exp R (M.put (P x)) (M.put V) q ↔
      M.put (P (turn x (recip r • v) (C r) (S r))) = q :=
  tangent_exp_iff (oscillator R) N M H sa hx hV q

theorem cut_locus (hx : corr x x = 1) :
    {q | TangentCut M (intrinsic N M) x q} =
      {q | ∃ y : ι → K, corr y y = 1 ∧ corr x y = 0 ∧ M.put (P y) = q} :=
  cut_set (oscillator R) N M H sa hx

theorem cut_criteria (hx : corr x x = 1) (hy : corr y y = 1) :
    let cut := TangentCut M (intrinsic N M) x (M.put (P y))
    (cut ↔ corr x y = 0) ∧ (cut ↔ prod (P x) (P y) = 0) ∧
    (cut ↔ intrinsic N M (M.put (P x)) (M.put (P y)) = half (pi R)) ∧
    (cut ↔ ∃ V W, Minimal N M x y V ∧ Minimal N M x y W ∧ V ≠ W) := by
  obtain ⟨h₁,h₂,h₃⟩ := intrinsic_cut (oscillator R) N M H sa hx hy
  rw [half_pi]
  exact ⟨h₁,h₂,h₃,(multiple_minimal (oscillator R) N M H sa hx hy).symm⟩

theorem ball_inverse (hx : corr x x = 1) (hy : corr y y = 1) :
    (∃! V, MatrixTangent x V ∧ radius N (row x V) < half (pi R) ∧
      Exp R (M.put (P x)) (M.put V) (M.put (P y))) ↔ corr x y ≠ 0 := by
  rw [half_pi,← normal_ball (oscillator R) N M H sa hx hy]
  have he (V : ι → ι → K) : (MatrixTangent x V ∧ radius N (row x V) < L R ∧
      Exp R (M.put (P x)) (M.put V) (M.put (P y))) ↔
      (MatrixTangent x V ∧ radius N (row x V) < L R ∧
      tangentExp (oscillator R) N M x V = M.put (P y)) := by
    exact ⟨fun h => ⟨h.1,h.2.1,(tangent_exp_iff (oscillator R) N M H sa hx h.1 _).mp h.2.2⟩,
      fun h => ⟨h.1,h.2.1,(tangent_exp_iff (oscillator R) N M H sa hx h.1 _).mpr h.2.2⟩⟩
  exact existsUnique_congr he

end CutLocus47.ProjectiveNoChoice.Rotation
