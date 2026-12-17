module
public import CutLocus47.ProjectiveManifold
@[expose] public noncomputable section

/- Source CutLocus/ProjectiveSinc.lean -/
namespace CutLocus47.ProjectiveNoChoice.Jacobi
open Calculus Ambient Affine Scalar Reciprocal Rotation Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]

def sinc (x : R) := S x * recip x + (1 - x * recip x)
theorem sinc_zero : sinc (0:R) = 1 := by rw [sinc,sin_origin,zero_mul,sub_zero,zero_add]
theorem sinc_mul (x : R) : sinc x * x = S x := by
  rcases EqCases.split x 0 with h|h
  · rw [h,mul_zero,sin_origin]
  rw [sinc,mul_comm x,law _ h,sub_self,add_zero,mul_assoc,law _ h,mul_one]

theorem trig_reflect (x : R) : C (-x) = C x ∧ S (-x) = -S x := by
  have h := cos_sum x (-x)
  have k := sin_sum x (-x)
  rw [add_neg_cancel,cos_origin] at h
  rw [add_neg_cancel,sin_origin] at k
  constructor
  · calc
      C (-x) = (C x*C x+S x*S x)*C (-x) := by rw [circle_law,one_mul]
      _ = C x*(C x*C (-x)-S x*S (-x)) + S x*(S x*C (-x)+C x*S (-x)) := by ring
      _ = C x := by rw [← h,← k,mul_one,mul_zero,add_zero]
  · calc
      S (-x) = (C x*C x+S x*S x)*S (-x) := by rw [circle_law,one_mul]
      _ = C x*(S x*C (-x)+C x*S (-x)) - S x*(C x*C (-x)-S x*S (-x)) := by ring
      _ = -S x := by rw [← h,← k,mul_one,mul_zero,zero_sub]

theorem sinc_even (x : R) : sinc (-x) = sinc x := by
  rcases EqCases.split x 0 with h|h
  · rw [h,neg_zero]
  apply cancel_scale (neg_ne_zero.mpr h)
  rw [smul_eq_mul,smul_eq_mul,mul_comm _ (sinc (-x)),sinc_mul,neg_mul,mul_comm x,sinc_mul,(trig_reflect x).2]

theorem at_trig {v : R → R} {f : R → R} (h : Derives f v) (x : R) : ContinuousAt f x := by
  let : PathActions R R := scalar_actions
  have hh := (h x).cont
  intro U hu
  have hm : (fun t => f (x+t)) ⁻¹' U ∈ 𝓝 (0:R) := hh (by simpa only [add_zero] using hu)
  obtain ⟨e,he,hh'⟩ := (IntervalBasis.mem _ _).mp hm
  apply mem_of_superset (ball_mem x he)
  intro y hy
  have hj : f (x+(y-x)) ∈ U := hh' (y-x) (by rw [sub_zero];exact hy)
  rwa [add_sub_cancel] at hj

theorem at_sinc (x : R) : ContinuousAt sinc x := by
  have pos (y : R) (hy : 0 < y) : ContinuousAt sinc y := by
    have h := at_recip (self_cont (x := y)) hy
    unfold sinc
    exact at_add (at_mul (at_trig sin_derivative y) h)
      (by
        have h' : ContinuousAt (fun t => -(t * recip t)) y :=
          at_comp (g := fun z => -z) (at_of_cont neg_open _) (at_mul self_cont h)
        simp only [sub_eq_add_neg]
        exact at_add const_cont h')
  rcases trichotomy 0 x with h|h|h
  · exact pos x h
  · rw [← h]
    obtain ⟨q,hc,hq,he⟩ := sin_slope (R := R)
    have eq : sinc = q := by
      funext t
      rcases EqCases.split t 0 with ht|ht
      · rw [ht,sinc_zero,hq]
      apply cancel_scale ht
      rw [smul_eq_mul,mul_comm,sinc_mul,he t,sin_origin,zero_add]
    rwa [eq]
  · have hc : ContinuousAt (fun t : R => -t) x := at_of_cont neg_open x
    simpa only [sinc_even] using at_comp (g := sinc) (f := fun t => -t) (pos (-x) (neg_pos.mpr h)) hc

/-- A quadratic uniform remainder at zero obtained by comparison on an interval. -/
theorem sinc_estimate_pos {x : R} (hx : 0 < x) : |sinc x - 1| ≤ x*x := by
  have aux (t : R) (ht : 0 ≤ t) (h : t ≤ x) : |C t-1| ≤ x*x :=
    (cos_estimate t).trans (mul_le_mul h h ht hx.le)
  have h1 := Scalar.compare (tilt sin_derivative (x*x-1)) hx.le (by
    intro t ht h
    rw [show C t + (x*x-1) = C t-1 + x*x by ring]
    exact neg_le_iff_add_nonneg.mp (absPair.mp (aux t ht h)).1)
  have h2 := Scalar.compare_neg (tilt sin_derivative (-(x*x)-1)) hx.le (by
    intro t ht h
    rw [show C t + (-(x*x)-1) = C t-1 - x*x by ring]
    exact sub_nonpos.mpr (absPair.mp (aux t ht h)).2)
  simp only [sin_origin,mul_zero,zero_add,← sinc_mul x,← add_mul] at h1 h2
  apply absPair.mpr
  constructor
  · apply neg_le_iff_add_nonneg.mpr
    rw [show sinc x-1+x*x = sinc x+(x*x-1) by ring]
    apply noGt
    intro hn
    exact (mul_lt_mul_of_pos_right hn hx).not_ge (by rwa [zero_mul])
  · apply sub_nonpos.mp
    rw [show sinc x-1-x*x = sinc x+(-(x*x)-1) by ring]
    apply noGt
    intro hn
    exact (mul_pos hn hx).not_ge h2

theorem sinc_estimate (x : R) : |sinc x-1| ≤ x*x := by
  rcases trichotomy 0 x with h|h|h
  · exact sinc_estimate_pos h
  · rw [← h,sinc_zero,sub_self,abs_zero,zero_mul]
  · simpa only [sinc_even,neg_mul_neg] using sinc_estimate_pos (neg_pos.mpr h)

end CutLocus47.ProjectiveNoChoice.Jacobi

/- Source CutLocus/ProjectiveSecant.lean -/
namespace CutLocus47.ProjectiveNoChoice.Jacobi
open Calculus Ambient Affine Scalar Reciprocal Rotation Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]

/-- Two point coefficients for functions of the squared radius. The second
one needs only a uniform bound at the origin, where the differential of
the squared radius itself vanishes. -/
def alpha (r s : R) := -(half (sinc (half (s+r))) * sinc (half (s-r)))
def tau (r s : R) := C (half (s+r)) * sinc (half (s-r))
def beta (r s : R) := (tau r s + tau r s - (sinc s+sinc r)) * recip (s+r) * recip (s+r)

theorem mid (r s : R) : half (s+r) + half (s-r) = s ∧ half (s+r) + -half (s-r) = r := by
  constructor
  · rw [← half_sum,show s+r+(s-r) = s+s by ring,half_sum,half_add]
  · rw [show -half (s-r) = half (r-s) by rw [← neg_sub s r,half,half,mul_neg],
      ← half_sum,show s+r+(r-s) = r+r by ring,half_sum,half_add]

theorem cos_secant (r s : R) : C s - C r = alpha r s * (s*s-r*r) := by
  let a := half (s+r)
  let b := half (s-r)
  have h : C s = C a*C b-S a*S b := (congrArg Rotation.C (mid r s).1.symm).trans (cos_sum a b)
  have k : C r = C a*C b-S a*(-S b) := by
    rw [← (show a + -b = r from (mid r s).2),cos_sum,(trig_reflect b).1,(trig_reflect b).2]
  have e : s*s-r*r = (a+a)*(b+b) := by
    rw [show a+a = s+r from half_add _,show b+b = s-r from half_add _]; ring
  rw [h,k,e,← sinc_mul a,← sinc_mul b]
  change _ = -(half (sinc a) * sinc b)*_
  generalize sinc a = u
  conv => lhs;rw [← half_add u]
  ring

theorem sin_secant (r s : R) : S s - S r = tau r s * (s-r) := by
  let a := half (s+r)
  let b := half (s-r)
  have h : S s = S a*C b+C a*S b := (congrArg S (mid r s).1.symm).trans (sin_sum a b)
  have k : S r = S a*C b+C a*(-S b) := by
    rw [← (show a + -b = r from (mid r s).2),sin_sum,(trig_reflect b).1,(trig_reflect b).2]
  rw [h,k,← sinc_mul b]
  change _ = C a * sinc b * _
  rw [← (show b+b = s-r from half_add _)]
  ring

theorem sinc_secant {r s : R} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    sinc s - sinc r = beta r s * (s*s-r*r) := by
  rcases ltGe 0 (s+r) with h|h
  · have e := sin_secant r s
    rw [← sinc_mul s,← sinc_mul r] at e
    apply cancel_scale h.ne'
    rw [smul_eq_mul,smul_eq_mul,beta,show s*s-r*r = (s+r)*(s-r) by ring]
    calc
      _ = (sinc s*s-sinc r*r)+(sinc s*s-sinc r*r)-(sinc s+sinc r)*(s-r) := by ring
      _ = (tau r s + tau r s - (sinc s+sinc r))*(s-r) := by rw [e];ring
      _ = _ := by
        generalize tau r s + tau r s - (sinc s+sinc r) = u
        generalize s-r = v
        generalize he : s+r = w at *
        rw [show w * (u * recip w * recip w * (w*v)) = u*v * (recip w*w) * (recip w*w) by ring,
          law _ h.ne',mul_one,mul_one]
  have h1 := le_antisymm ((le_add_of_nonneg_right hr).trans h) hs
  have h2 := le_antisymm ((le_add_of_nonneg_left hs).trans h) hr
  rw [h1,h2,sub_self,sub_self,mul_zero]

theorem alpha_diag (r : R) : alpha r r + alpha r r = -sinc r := by
  rw [alpha,half_sum,half_add,sub_self,show half (0:R) = 0 from mul_zero _,sinc_zero,mul_one,← neg_add,half_add]

theorem beta_diag {r : R} (hr : 0 < r) :
    (beta r r + beta r r) * r * r = C r - sinc r := by
  have h : tau r r = C r := by rw [tau,half_sum,half_add,sub_self,half,mul_zero,sinc_zero,mul_one]
  have he := law (r+r) (add_pos hr hr).ne'
  rw [beta,h]
  calc
    _ = (C r - sinc r)*(recip (r+r)*(r+r))*(recip (r+r)*(r+r)) := by ring
    _ = _ := by rw [he,mul_one,mul_one]

theorem beta_bound {r s : R} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |beta r s| ≤ ((1+1)+(1+1))+(1+1) := by
  let m := s+r
  let a := half m
  let b := half (s-r)
  have hm : 0 ≤ m := add_nonneg hs hr
  have aux (t : R) (ht : |t| ≤ m) : t*t ≤ m*m := by
    rw [← abssq];exact mul_le_mul ht ht (abs_nonneg _) hm
  have ha : a*a ≤ m*m := aux a ((abs_half _).trans_eq (abs_of_nonneg hm))
  have hb : b*b ≤ m*m := aux b ((abs_half _).trans (small_sub (abs_of_nonneg hs).le (abs_of_nonneg hr).le))
  have ht : |tau r s - 1| ≤ m*m + m*m := by
    change |C a * sinc b - 1| ≤ _
    rw [show C a * sinc b - 1 = C a * (sinc b-1) + (C a-1) by ring]
    have hc := small_mul (norm_le (circle_law a)) ((sinc_estimate b).trans hb)
    rw [one_mul] at hc
    exact small_add hc ((cos_estimate a).trans ha)
  have hx := (sinc_estimate s).trans (aux s ((abs_of_nonneg hs).le.trans (le_add_of_nonneg_right hr)))
  have hy := (sinc_estimate r).trans (aux r ((abs_of_nonneg hr).le.trans (le_add_of_nonneg_left hs)))
  have h := small_sub (small_add ht ht) (small_add hx hy)
  rw [show (tau r s-1)+(tau r s-1)-((sinc s-1)+(sinc r-1)) =
    tau r s+tau r s-(sinc s+sinc r) by ring] at h
  let d : R := ((1+1)+(1+1))+(1+1)
  rw [show m*m+m*m+(m*m+m*m)+(m*m+m*m) = d*m*m by unfold d;ring] at h
  have hu := small_mul (small_mul h (le_refl |recip m|)) (le_refl |recip m|)
  refine hu.trans ?_
  rcases ltGe 0 m with hm'|hm'
  · rw [abs_of_nonneg (reciprocal_pos hm').le,
      show d*m*m*recip m*recip m = d*(recip m*m)*(recip m*m) by ring,law _ hm'.ne',mul_one,mul_one]
  · rw [le_antisymm hm' hm,mul_zero,zero_mul,zero_mul]
    exact (add_pos (add_pos double_pos double_pos) double_pos).le

end CutLocus47.ProjectiveNoChoice.Jacobi

/- Source CutLocus/ProjectiveRadial.lean -/
namespace CutLocus47.ProjectiveNoChoice.Jacobi
open Calculus Ambient Affine Scalar Reciprocal Rotation Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)

section ScalarContinuity
variable {X : Type} [TopologicalSpace X] {x : X} {f g b : X → R}

theorem ca_sub (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun z => f z - g z) x := by
  simp only [sub_eq_add_neg]
  exact at_add hf (at_comp (g := fun y => -y) (at_of_cont neg_open _) hg)

theorem ca_half (hf : ContinuousAt f x) : ContinuousAt (fun z => half (f z)) x :=
  at_mul const_cont hf

theorem ca_cos (hf : ContinuousAt f x) : ContinuousAt (fun z => C (f z)) x :=
  at_comp (g := Rotation.C) (at_trig cos_derivative _) hf

theorem ca_sinc (hf : ContinuousAt f x) : ContinuousAt (fun z => sinc (f z)) x :=
  at_comp (g := sinc) (at_sinc _) hf

theorem ca_alpha (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun z => alpha (f z) (g z)) x :=
  at_comp (g := fun y => -y) (at_of_cont neg_open _)
    (at_mul (ca_half (ca_sinc (ca_half (at_add hg hf)))) (ca_sinc (ca_half (ca_sub hg hf))))

theorem ca_beta (hf : ContinuousAt f x) (hg : ContinuousAt g x) (h : 0 < g x + f x) :
    ContinuousAt (fun z => beta (f z) (g z)) x := by
  have ht : ContinuousAt (fun z => tau (f z) (g z)) x :=
    at_mul (ca_cos (ca_half (at_add hg hf))) (ca_sinc (ca_half (ca_sub hg hf)))
  have hi := at_recip (at_add hg hf) h
  exact at_mul (at_mul (ca_sub (at_add ht ht) (at_add (ca_sinc hg) (ca_sinc hf))) hi) hi

theorem ca_beta_product (hf : ContinuousAt f x) (hg : ContinuousAt g x) (hb : ContinuousAt b x)
    (hn : ∀ z, 0 ≤ f z) (hm : ∀ z, 0 ≤ g z) (hz : f x = 0 → g x = 0 → b x = 0) :
    ContinuousAt (fun z => beta (f z) (g z) * b z) x := by
  rcases ltGe 0 (g x+f x) with h|h
  · exact at_mul (ca_beta hf hg h) hb
  have h0 := hz (le_antisymm ((le_add_of_nonneg_left (hm x)).trans h) (hn x))
    (le_antisymm ((le_add_of_nonneg_right (hn x)).trans h) (hm x))
  intro U hu
  obtain ⟨e,he,hw⟩ := (IntervalBasis.mem _ _).mp hu
  obtain ⟨d,hd,hde⟩ := factor_small he (add_pos (add_pos double_pos double_pos) double_pos).le
  apply mem_of_superset (near_input hb hd)
  intro z hz'
  apply hw
  change |b z - b x| < d at hz'
  rw [h0,sub_zero] at hz'
  dsimp only
  rw [h0,mul_zero,sub_zero,mul_comm]
  exact (small_mul hz'.le (beta_bound (hn z) (hm z))).trans_lt hde

theorem ca_root (hf : ContinuousAt f x) (hg : ∀ z, 0 ≤ g z) (hs : ∀ z, g z*g z = f z) :
    ContinuousAt g x := by
  intro U hu
  obtain ⟨e,he,hw⟩ := (IntervalBasis.mem _ _).mp hu
  obtain ⟨d,hd,hde⟩ := between he
  apply mem_of_superset (near_input hf (mul_pos hd hd))
  intro y hy
  apply hw
  change |f y - f x| < d*d at hy
  rw [← hs y,← hs x] at hy
  obtain ⟨hl,hr⟩ := absOpen.mp hy
  have hh := neg_lt_neg_iff.mpr hl
  rw [neg_sub,neg_neg] at hh
  apply lt_of_le_of_lt _ hde
  apply absPair.mpr
  constructor
  · rw [← neg_le_neg_iff,neg_sub,neg_neg]
    exact sub_le_iff_le_add.mpr (by rw [add_comm];exact root_estimate (hg y) hd hh)
  · exact sub_le_iff_le_add.mpr (by rw [add_comm];exact root_estimate (hg x) hd hr)

end ScalarContinuity

theorem pair_at {X A F : Type} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace F]
    {x : X} {f : X → A} {g : X → F} (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun z => (f z,g z)) x := by
  intro U hu
  obtain ⟨W,hW,ho,hw⟩ := open_basis.mp hu
  obtain ⟨W₁,N,hm,hn,hm',hn',hsub⟩ := ho _ hw
  have h1 : f ⁻¹' W₁ ∈ 𝓝 x := hf (open_basis.mpr ⟨W₁,Set.Subset.rfl,hm,hm'⟩)
  have h2 : g ⁻¹' N ∈ 𝓝 x := hg (open_basis.mpr ⟨N,Set.Subset.rfl,hn,hn'⟩)
  change (fun t => (f t,g t)) ⁻¹' U ∈ 𝓝 x
  exact mem_of_superset (inter_mem h1 h2) (fun t h => hW (hsub (show (f t,g t) ∈ Set.prod W₁ N from ⟨h.1,h.2⟩)))

variable {X : Type} [TopologicalSpace X] {x : X} {f g : X → Mat (Fin (n+1)) K} {s : X → R}
include B

theorem ca_plus (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun z => f z+g z) x := by
  apply assemble_cont atIndex
  intro ij
  apply B.assemble
  intro k
  simp only [atIndex,entry_add,B.add]
  exact at_add (at_comp (g := B.get k) (at_of_cont (B.cont k) _) (at_comp (g := atIndex ij)
    (entry_cont atIndex ij _) hf)) (at_comp (g := B.get k) (at_of_cont (B.cont k) _)
    (at_comp (g := atIndex ij) (entry_cont atIndex ij _) hg))

theorem ca_scale (hs : ContinuousAt s x) (hf : ContinuousAt f x) :
    ContinuousAt (fun z => s z • f z) x := by
  apply assemble_cont atIndex
  intro ij
  apply B.assemble
  intro k
  simp only [atIndex,entry_smul,B.scale]
  exact at_mul hs (at_comp (g := B.get k) (at_of_cont (B.cont k) _)
    (at_comp (g := atIndex ij) (entry_cont atIndex ij _) hf))

theorem reg_pair : RegMat B (Set.univ : Set (M × M)) Prod.fst ∧
    RegMat B (Set.univ : Set (M × M)) Prod.snd := by
  constructor
  · exact fun i j k => (entry_reg B (U := Set.univ) i j k).pull Prod.fst continuous_product_fst
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => trivial)
  · exact fun i j k => (entry_reg B (U := Set.univ) i j k).pull Prod.snd continuous_product_snd
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => trivial)

variable [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
theorem ca_form (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun z => form D (f z) (g z)) x :=
  by
    have hp := reg_pair B (n := n)
    have hq : Regular (Set.univ : Set (M × M)) (fun p => form D p.1 p.2) :=
      Affine.reg_form (B := B) (f := Prod.fst) (g := Prod.snd) hp.1 hp.2
    have hk := hq.atPoint (Set.mem_univ (f x,g x))
    exact at_comp (f := fun y => (f y,g y)) (g := fun p : M × M => form D p.1 p.2) hk (pair_at hf hg)

theorem ca_mag (hf : ContinuousAt f x) : ContinuousAt (fun z => magnitude D (f z)) x :=
  ca_root (ca_form B hf hf) (fun _ => (magnitude_spec D _).1) (fun _ => (magnitude_spec D _).2)

theorem ca_product [Collect J] [Listing J] [DecidableEq J]
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun z => f z*g z) x := by
  have hp := reg_pair B (n := n)
  have hh : SmoothMap (matAxes B n) (fun z : M × M => z.1 * z.2) :=
    Fields.mul_smooth B (f := Prod.fst) (g := Prod.snd)
      (fun l => (hp.1 l.1 l.2.1 l.2.2).smooth) (fun l => (hp.2 l.1 l.2.1 l.2.2).smooth)
  apply at_comp (g := fun z : M × M => z.1 * z.2) _ (pair_at hf hg)
  apply (matAxes B n).cont
  intro l
  exact (hh l 0) _ (Set.mem_univ _)
end CutLocus47.ProjectiveNoChoice.Jacobi

/- Source CutLocus/ProjectiveExpStep.lean -/
namespace CutLocus47.ProjectiveNoChoice.Jacobi
open Calculus Ambient Affine Scalar Reciprocal Rotation Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
variable [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]

variable (D)
theorem g_scale (u v : M) (t : R) : form D u (t • v) = t * form D u v := by
  rw [form_symm,form_symm D u v]
  exact (frob_laws D).scale t v u

theorem g_zero (v : M) : form D 0 v = 0 := by
  rw [form_symm]
  exact map_zero ((frobenius D).g v)

theorem mag_zero (v : M) : magnitude D v = 0 ↔ v = 0 := by
  obtain ⟨hn,he⟩ := magnitude_spec D v
  constructor
  · intro h
    apply (frobenius D).separating
    exact he.symm.trans (by rw [h,zero_mul])
  · intro h
    subst v
    rw [g_zero] at he
    exact square_zero he

def rise (v w : M) (t : R) := form D (v+t • w) w + form D v w

theorem rise_spec (v w : M) (t : R) :
    magnitude D (v+t • w) * magnitude D (v+t • w) - magnitude D v * magnitude D v = t * rise D v w t := by
  rw [(magnitude_spec D _).2,(magnitude_spec D _).2,rise,form_add,form_symm D (v+t • w) v,form_add,
    g_scale,g_scale]
  ring

def factor (p v : M) := C (magnitude D v) • p + sinc (magnitude D v) • (p*v)

theorem factor_spec (p v : M) : Maps.exponential D p v = star (factor D p v) * factor D p v := by
  have h : S (magnitude D v) • (recip (magnitude D v) • (p*v)) = sinc (magnitude D v) • (p*v) := by
    rcases EqCases.split (magnitude D v) 0 with h|h
    · rw [(mag_zero D _).mp h,mul_zero,smul_zero,smul_zero,smul_zero]
    rw [smul_smul,sinc,mul_comm (magnitude D v),law _ h,sub_self,add_zero]
  unfold Maps.exponential factor
  dsimp only
  rw [h]

/-- First divided difference of the unprojected factor, before taking A* A. -/
def changeA (p v w : M) (t : R) :=
  let r := magnitude D v
  let s := magnitude D (v+t • w)
  let b := rise D v w t
  (alpha r s * b) • p + (beta r s * b) • (p*v) + sinc s • (p*w)

theorem factor_step (p v w : M) (t : R) :
    factor D p (v+t • w) = factor D p v + t • changeA D p v w t := by
  let r := magnitude D v
  let s := magnitude D (v+t • w)
  have hc : C s = C r + t * (alpha r s * rise D v w t) := by
    have h := cos_secant r s
    rw [show s*s-r*r = _ from rise_spec D v w t] at h
    exact sub_eq_iff_eq_add'.mp (h.trans (by ring))
  have hs : sinc s = sinc r + t * (beta r s * rise D v w t) := by
    have h := sinc_secant (magnitude_spec D v).1 (magnitude_spec D (v+t • w)).1
    rw [rise_spec] at h
    exact sub_eq_iff_eq_add'.mp (h.trans (by ring))
  change C s • p + sinc s • (p*(v+t • w)) =
    C r • p + sinc r • (p*v) + t • ((alpha r s * rise D v w t) • p +
    (beta r s * rise D v w t) • (p*v) + sinc s • (p*w))
  rw [mul_add,mul_smul_comm,smul_add,smul_comm (sinc s) t,hc]
  conv => lhs;arg 2;arg 1;rw [hs]
  simp only [smul_add,add_smul,smul_smul]
  abel

def quotient (p v w : M) (t : R) :=
  star (changeA D p v w t) * factor D p (v+t • w) + star (factor D p v) * changeA D p v w t

def dexp (p v w : M) := quotient D p v w 0

theorem exp_step (p v w : M) (t : R) :
    Maps.exponential D p (v+t • w) = Maps.exponential D p v + t • quotient D p v w t := by
  rw [factor_spec,factor_spec,quotient,factor_step,star_add,matRealStar D.norm.conjugate,add_mul,
    smul_mul_assoc,mul_add,mul_smul_comm,smul_add]
  abel
end CutLocus47.ProjectiveNoChoice.Jacobi

/- Source CutLocus/ProjectiveDexp.lean -/
namespace CutLocus47.ProjectiveNoChoice.Jacobi
open Calculus Ambient Affine Scalar Reciprocal Rotation Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
variable [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
variable [Collect J] [Listing J] [DecidableEq J]

variable (D)
def radialRate (v w : M) := form D v w + form D v w

theorem change_zero (p v w : M) :
    changeA D p v w 0 =
      (alpha (magnitude D v) (magnitude D v) * radialRate D v w) • p +
      (beta (magnitude D v) (magnitude D v) * radialRate D v w) • (p*v) +
      sinc (magnitude D v) • (p*w) := by
  simp only [changeA,zero_smul,add_zero,rise,radialRate]

theorem change_plus (p v w u : M) :
    changeA D p v (w+u) 0 = changeA D p v w 0 + changeA D p v u 0 := by
  have hh : radialRate D v (w+u) = radialRate D v w + radialRate D v u := by
    rw [radialRate,form_add,add_add_add_comm];rfl
  simp only [change_zero,hh,mul_add,add_smul,smul_add]
  abel

theorem change_scale (p v w : M) (t : R) :
    changeA D p v (t • w) 0 = t • changeA D p v w 0 := by
  have hh : radialRate D v (t • w) = t * radialRate D v w := by
    rw [radialRate,g_scale,← mul_add];rfl
  simp only [change_zero,hh,mul_smul_comm,smul_add,smul_smul,mul_left_comm _ t, mul_comm _ t]

theorem dexp_formula (p v w : M) :
    dexp D p v w = star (changeA D p v w 0) * factor D p v +
      star (factor D p v) * changeA D p v w 0 := by
  rw [dexp,quotient,zero_smul,add_zero]

theorem dexp_add (p v w u : M) : dexp D p v (w+u) = dexp D p v w + dexp D p v u := by
  rw [dexp_formula,change_plus,star_add,add_mul,mul_add,add_add_add_comm,dexp_formula,dexp_formula]

theorem dexp_scale (p v w : M) (t : R) : dexp D p v (t • w) = t • dexp D p v w := by
  rw [dexp_formula,change_scale,matRealStar D.norm.conjugate,smul_mul_assoc,mul_smul_comm,← smul_add,dexp_formula]

theorem at_origin {p w : M} (hp : Projector p) (hw : Tangent p w) : dexp D p 0 w = w := by
  have hz : magnitude D (0:M) = 0 := (mag_zero D _).mpr rfl
  rw [dexp_formula,change_zero,radialRate,g_zero,zero_add,mul_zero,mul_zero,zero_smul,zero_smul,
    zero_add,zero_add,factor,hz,cos_origin,sinc_zero,one_smul,one_smul,mul_zero,smul_zero,add_zero,
    star_mul,hw.herm,hp.herm,mul_assoc,hp.idem,← mul_assoc,hp.idem]
  exact (add_comm _ _).trans hw.lin

variable {D}
include B
theorem quotient_cont (p : M) (z : M × M × R) :
    ContinuousAt (fun z : M × M × R => quotient D p z.1 z.2.1 z.2.2) z := by
  have hf : ContinuousAt (fun y : M × M × R => y.1) z := at_of_cont continuous_product_fst _
  have hg : ContinuousAt (fun y : M × M × R => y.2.1) z :=
    at_of_cont (continuous_product_fst.comp continuous_product_snd) _
  have ht : ContinuousAt (fun y : M × M × R => y.2.2) z :=
    at_of_cont (continuous_product_snd.comp continuous_product_snd) _
  have hp : ContinuousAt (fun _ : M × M × R => p) z := const_cont
  have hj := ca_plus B hf (ca_scale B ht hg)
  have hr := ca_mag B hf
  have hs := ca_mag B hj
  have hb : ContinuousAt (fun y : M × M × R => rise D y.1 y.2.1 y.2.2) z :=
    at_add (ca_form B hj hg) (ca_form B hf hg)
  have hk := ca_beta_product hr hs hb (fun _ => (magnitude_spec D _).1)
    (fun _ => (magnitude_spec D _).1) (by
      intro h k
      dsimp only [rise]
      rw [(mag_zero D _).mp k,(mag_zero D _).mp h,g_zero,zero_add])
  have hq : ContinuousAt (fun y : M × M × R => changeA D p y.1 y.2.1 y.2.2) z :=
    ca_plus B (ca_plus B (ca_scale B (at_mul (ca_alpha hr hs) hb) hp)
      (ca_scale B hk (ca_product B hp hf))) (ca_scale B (ca_sinc hs) (ca_product B hp hg))
  have h1 : ContinuousAt (fun y : M × M × R => factor D p y.1) z :=
    ca_plus B (ca_scale B (ca_cos hr) hp) (ca_scale B (ca_sinc hr) (ca_product B hp hf))
  have h2 : ContinuousAt (fun y : M × M × R => factor D p (y.1+y.2.2 • y.2.1)) z :=
    ca_plus B (ca_scale B (ca_cos hs) hp) (ca_scale B (ca_sinc hs) (ca_product B hp hj))
  exact ca_plus B (ca_product B (star_cont hq) h2) (ca_product B (star_cont h1) hq)

/-- A genuine simultaneous differential on the whole ambient vector space.
Its restriction differentiates the time-one map at every initial velocity. -/
theorem differential (p : M) :
    Differential R Set.univ (Maps.exponential D p) (dexp D p) :=
  ⟨fun _ _ => dexp_add D p _, fun _ _ a v => dexp_scale D p _ v a,
    _, fun z _ => quotient_cont B p z, fun _ _ _ => rfl, fun v w t _ => exp_step D p v w t⟩

theorem dexp_curve (p : M) {v : R → M} {w : M} (hv : Slope v w) :
    Slope (fun t => Maps.exponential D p (v t)) (dexp D p (v 0) w) :=
  (differential B p).curve hv univ_mem

omit B in
include D in
theorem tangent_step {p v w : M} (hv : Tangent p v) (hw : Tangent p w) (t : R) :
    Tangent p (v+t • w) :=
  ⟨by rw [star_add,matRealStar D.norm.conjugate,hv.herm,hw.herm],
   by rw [mul_add,add_mul,add_add_add_comm,hv.lin,mul_smul_comm,smul_mul_assoc,← smul_add,hw.lin]⟩

theorem target {p v w : M} (hp : p ∈ image n K R) (hv : Tangent p v) (hw : Tangent p w) :
    Tangent (Maps.exponential D p v) (dexp D p v w) := by
  have h := dexp_curve B p (straight (R := R) v w)
  have k := tangent_of_curve (D := D) h (fun t => Maps.exp_image D hp (tangent_step (D := D) hv hw t))
  simpa only [zero_smul,add_zero] using k

end CutLocus47.ProjectiveNoChoice.Jacobi

/- Source CutLocus/ProjectivePolar.lean -/
namespace CutLocus47.ProjectiveNoChoice.Jacobi
open Calculus Ambient Affine Scalar Reciprocal Rotation Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
variable [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]

open Maps
variable (D) {x u h : Fin (n+1) → K} {r : R}

include D in
theorem jet_scale (x u : I → K) (r : R) : put (DP x (r • u)) = r • put (DP x u) := by
  rw [← outer_jet,outer_scale,matRealStar D.norm.conjugate,← smul_add,outer_jet]

theorem jet_add (x u h : I → K) : put (DP x (u+h)) = put (DP x u) + put (DP x h) := by
  rw [← outer_jet,outer_add,star_add,add_add_add_comm,outer_jet,outer_jet]

theorem jet_tangent (hx : corr x x = 1) (hh : corr x h = 0) :
    Tangent (put (P x)) (put (DP x h)) := (tangent_iff x _).mpr (horizontal_tangent hx hh)

theorem jet_zero (hx : corr x x = 1) (hh : corr x h = 0) :
    put (DP x h) = 0 ↔ h = 0 := by
  refine ⟨fun he => DP_horizontal_inj hx hh (congrArg entry he),?_⟩
  rintro rfl
  exact Ambient.ext (fun i j => by change star (x i)*0 + star (0:K)*x j = 0
                                   rw [star_zero,mul_zero,zero_mul,zero_add])

include D in
theorem radial_tangent (f : Frame x u) (r : R) :
    Tangent (put (P x)) (r • put (DP x u)) := by
  rw [← jet_scale (D := D)]
  exact jet_tangent f.base (by rw [corr_scale,f.perp,smul_zero])

theorem radial_norm (f : Frame x u) (hr : 0 ≤ r) :
    magnitude D (r • put (DP x u)) = r := by
  have h : corr x (r • u) = 0 := by rw [corr_scale,f.perp,smul_zero]
  rw [← jet_scale (D := D),mag_eq D f.base (jet_tangent f.base h)]
  change radius D.norm (row x (DP x (r • u))) = r
  rw [row_horizontal f.base h,radius_frame D.norm f hr]

theorem polar_factor (f : Frame x u) (hr : 0 ≤ r) :
    factor D (put (P x)) (r • put (DP x u)) = outer x (turn x u (C r) (S r)) := by
  have he : put (P x) * put (DP x u) = outer x u :=
    (outer_mul x (put (DP x u))).symm.trans (congrArg (outer x) (row_horizontal f.base f.perp))
  rw [factor,radial_norm D f hr,mul_smul_comm,he,smul_smul,sinc_mul,turn,outer_add,outer_scale,outer_scale]
  rfl

theorem endpoint (f : Frame x u) (hr : 0 ≤ r) :
    Maps.exponential D (put (P x)) (r • put (DP x u)) = put (P (turn x u (C r) (S r))) := by
  rw [factor_spec,polar_factor D f hr,outer_square f.base]

theorem mixed_outer (hx : corr x x = 1) (u h : I → K) :
    star (outer x u) * outer x h = outer u h := by
  apply Ambient.ext
  intro i j
  change total (fun k => star (star (x k)*u i) * (star (x k)*h j)) = star (u i)*h j
  calc
    _ = star (u i) * corr x x * h j := by
      simp only [star_mul,star_star,corr,mul_total,total_mul,mul_assoc]
    _ = _ := by rw [hx,mul_one]

theorem polar_rate (v w : M) (r : R) :
    radialRate D (r • v) w = r * form D v w + r * form D v w := by
  have h : form D (r • v) w = r * form D v w := (frob_laws D).scale r v w
  rw [radialRate,h]

theorem alpha_rate (r a : R) :
    alpha r r * (r*a+r*a) = -(a*S r) := by
  rw [← add_mul,show alpha r r * ((r+r)*a) = (alpha r r+alpha r r)*r*a by ring,
    alpha_diag,neg_mul,sinc_mul,neg_mul,mul_comm]

theorem beta_rate (hr : 0 < r) (a : R) :
    beta r r * (r*a+r*a) * r = a*C r - sinc r*a := by
  rw [show beta r r * (r*a+r*a) * r = (beta r r+beta r r)*r*r*a by ring,beta_diag hr];ring

def angular (u h : I → K) (r a : R) := recip r • (h - a • u)

theorem angular_horizontal (f : Frame x u) (hh : corr x h = 0) (r a : R) :
    corr x (angular u h r a) = 0 := by
  rw [angular,corr_scale,corr_sub,hh,corr_scale,f.perp,smul_zero,sub_zero,smul_zero]

theorem reconstruct (u h : I → K) (hr : 0 < r) (a : R) :
    sourceVar u (angular u h r a) r a = h := by
  rw [sourceVar,angular,smul_smul,mul_comm r,law _ hr.ne',one_smul,add_sub_cancel]

theorem polar_change (f : Frame x u) (hh : corr x h = 0) (hr : 0 < r)
    {a : R} (ha : form D (put (DP x u)) (put (DP x h)) = a) :
    changeA D (put (P x)) (r • put (DP x u)) (put (DP x h)) 0 =
      outer x (liftVar x u (angular u h r a) (C r) (S r) a) := by
  have hu : put (P x) * put (DP x u) = outer x u :=
    (outer_mul x (put (DP x u))).symm.trans (congrArg (outer x) (row_horizontal f.base f.perp))
  have hw : put (P x) * put (DP x h) = outer x h :=
    (outer_mul x (put (DP x h))).symm.trans (congrArg (outer x) (row_horizontal f.base hh))
  have ht : S r • angular u h r a = sinc r • (h-a • u) := by
    rw [angular,← sinc_mul r,smul_smul,mul_assoc,mul_comm r,law _ hr.ne',mul_one]
  rw [change_zero,radial_norm D f hr.le,polar_rate,ha,alpha_rate,mul_smul_comm,
    hu,hw,smul_smul,beta_rate hr,liftVar,ht,outer_add,outer_scale,outer_add,
    outer_scale,outer_scale,outer_sub,outer_scale,smul_sub,smul_smul,sub_smul]
  change _ = (-(a*S r)) • put (P x) + _
  abel

/-- The polar formula now holds for every horizontal tangent increment h. -/
theorem polar (f : Frame x u) (hh : corr x h = 0) (hr : 0 < r)
    {a : R} (ha : form D (put (DP x u)) (put (DP x h)) = a) :
    dexp D (put (P x)) (r • put (DP x u)) (put (DP x h)) =
      put (expVar x u (angular u h r a) (C r) (S r) a) := by
  rw [dexp_formula,polar_change D f hh hr ha,polar_factor D f hr.le,
    mixed_outer f.base,mixed_outer f.base,expVar]
  apply Ambient.ext
  intro i j
  exact add_comm _ _

end CutLocus47.ProjectiveNoChoice.Jacobi

/- Source CutLocus/ProjectiveKernel.lean -/
namespace CutLocus47.ProjectiveNoChoice.Jacobi
open Calculus Ambient Affine Scalar Reciprocal Rotation Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
variable [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
variable (D) {x u h : Fin (n+1) → K} {r : R}

theorem square_jet (hx : corr x x = 1) (hh : corr x h = 0) :
    form D (put (DP x h)) (put (DP x h)) = D.re (corr h h) := by
  rw [tangent_norm D hx (horizontal_tangent hx hh),row_horizontal hx hh,radius_corr D.norm,re_scalar]

theorem metric_row (hx : corr x x = 1) (hu : corr x u = 0) (hh : corr x h = 0) :
    form D (put (DP x u)) (put (DP x h)) = D.re (corr u h) := by
  have ep : corr x (u+h) = 0 := by rw [corr_add,hu,hh,zero_add]
  have e := square_jet D hx ep
  have k : corr (u+h) (u+h) = corr u u + corr h h + (corr u h + star (corr u h)) := by
    rw [corr_add,← corr_star u (u+h),← corr_star h (u+h),corr_add,corr_add,
      star_add,star_add,corr_star u u,corr_star h u,corr_star h h]
    abel
  rw [jet_add,k,re_add,re_add,re_add,re_star,form_add,form_symm D _ (put (DP x u)),
    form_add,form_symm D (put (DP x u) + put (DP x h)) (put (DP x h)),form_add,form_symm D (put (DP x h)) (put (DP x u)),
    square_jet D hx hu,square_jet D hx hh] at e
  apply twice_injective
  apply add_left_cancel (a := D.re (corr u u)+D.re (corr h h))
  exact Eq.trans (by abel) e

theorem skew_re {b : K} (hb : star b = -b) : D.re b = 0 := by
  have h := D.image b
  rw [hb,add_neg_cancel] at h
  apply twice_injective
  rw [zero_add]
  exact scalar_faithful (h.trans (zero_smul R (1:K)).symm) D.norm.nonzero

theorem jet_rep {w : Mat (Fin (n+1)) K} (hx : corr x x = 1) (hw : Tangent (put (P x)) w) :
    ∃ h, corr x h = 0 ∧ put (DP x h) = w := by
  obtain ⟨hh,he⟩ := tangent_row hx ((tangent_iff x w).mp hw)
  exact ⟨_,hh,congrArg put he⟩

theorem away_kernel (f : Frame x u) (hr : 0 < r) (hc : C r ≠ 0) (hs : S r ≠ 0)
    {w : Mat (Fin (n+1)) K} (hw : Tangent (put (P x)) w)
    (he : dexp D (put (P x)) (r • put (DP x u)) w = 0) : w = 0 := by
  let : Nontrivial K := ⟨1,0,D.norm.nonzero⟩
  obtain ⟨h,hh,rfl⟩ := jet_rep f.base hw
  rw [polar D f hh hr rfl] at he
  have e := regular_before_cut f D.norm.conjugate (no_two D.norm) (angular_horizontal f hh r _)
    (circle_law r) hc hs (congrArg entry he) r
  rw [reconstruct u h hr] at e
  exact (jet_zero f.base hh).mpr e

theorem phase_zero (u : I → K) : phase 0 u = 0 := funext (fun i => zero_mul (u i))

theorem phase_scale (u : I → K) (b : K) (t : R) : t • phase b u = phase (t • b) u :=
  funext (fun i => (smul_mul_assoc t b (u i)).symm)

/-- At any positive zero of sine precisely the variations perpendicular
to the initial ray lie in the kernel. -/
theorem sine_kernel (f : Frame x u) (hh : corr x h = 0) (hr : 0 < r) (hs : S r = 0) :
    dexp D (put (P x)) (r • put (DP x u)) (put (DP x h)) = 0 ↔ D.re (corr u h) = 0 := by
  have hc := circle_law r
  rw [hs,zero_mul,add_zero] at hc
  rw [polar D f hh hr (metric_row D f.base f.perp hh),hs,expVar,liftVar,turn,
    mul_zero,neg_zero,zero_smul,zero_smul,zero_smul,add_zero,zero_add,add_zero]
  have e : put (DP (C r • x) ((D.re (corr u h)*C r) • u)) =
      put (DP x (D.re (corr u h) • u)) := by
    rw [← Maps.outer_jet,← Maps.outer_jet]
    have ho : Maps.outer (C r • x) ((D.re (corr u h)*C r) • u) = Maps.outer x (D.re (corr u h) • u) := by
      apply Ambient.ext
      intro i j
      change star (C r • x i) * ((D.re (corr u h)*C r) • u j) = star (x i) * (D.re (corr u h) • u j)
      rw [D.norm.conjugate,smul_mul_assoc,mul_smul_comm,mul_smul_comm,smul_smul,
        mul_left_comm,hc,mul_one]
    rw [ho]
  rw [e,jet_zero f.base (by rw [corr_scale,f.perp,smul_zero])]
  constructor
  · intro he
    have h' := congrArg (corr u) he
    rw [corr_scale,f.axis,show corr u 0 = 0 by simp only [corr,Pi.zero_apply,zero_mul,total_zero]] at h'
    exact scalar_faithful (h'.trans (zero_smul R (1:K)).symm) D.norm.nonzero
  · intro ha
    rw [ha,zero_smul]
end CutLocus47.ProjectiveNoChoice.Jacobi

/- Source CutLocus/ProjectiveSingular.lean -/
namespace CutLocus47.ProjectiveNoChoice.Jacobi
open Calculus Ambient Affine Scalar Reciprocal Rotation Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
variable [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
variable (D) {x u h : Fin (n+1) → K} {r : R}

include D in
theorem dp_common (x u : I → K) {s : R} (hs : s*s = 1) : DP (s • x) (s • u) = DP x u := by
  have he (a b : K) : star (s • a)*(s • b) = star a*b := by
    rw [D.norm.conjugate,smul_mul_assoc,mul_smul_comm,smul_smul,hs,one_smul]
  funext i j
  exact congrArg₂ (· + ·) (he (x i) (u j)) (he (u i) (x j))

include D in
theorem cosine_var (x u k : I → K) {s : R} (hs : s*s = 1) (a : R) :
    expVar x u k 0 s a = expVar x u k (0:R) 1 a := by
  rw [expVar,expVar,turn,zero_smul,zero_add,turn_cut,liftVar_at_cut,liftVar,mul_zero,zero_smul,zero_add,
    ← dp_common D u ((-a) • x+k) hs,smul_add,smul_smul,mul_neg,mul_comm s a]

theorem cosine_kernel (f : Frame x u) (hh : corr x h = 0) (hr : 0 < r) (hc : C r = 0) :
    dexp D (put (P x)) (r • put (DP x u)) (put (DP x h)) = 0 ↔ ∃ b : Skew K, h = phase b.val u := by
  let : Nontrivial K := ⟨1,0,D.norm.nonzero⟩
  have hs := circle_law r
  rw [hc,zero_mul,zero_add] at hs
  rw [polar D f hh hr (metric_row D f.base f.perp hh),hc,cosine_var D _ _ _ hs]
  change expVar x u (angular u h r (D.re (corr u h))) (0:R) 1 (D.re (corr u h)) = 0 ↔ _
  rw [cut_kernel_iff f (angular_horizontal f hh _ _)]
  constructor
  · rintro ⟨ha,hb,hk⟩
    let k := angular u h r (D.re (corr u h))
    refine ⟨⟨r • corr u k,?_⟩,?_⟩
    · rw [D.norm.conjugate,hb,smul_neg]
    · change h = phase (r • corr u k) u
      rw [← phase_scale,← (show k = _ from hk)]
      have e := reconstruct u h hr (D.re (corr u h))
      change D.re (corr u h) • u + r • k = h at e
      rw [ha,zero_smul,zero_add] at e
      exact e.symm
  · rintro ⟨b,rfl⟩
    have e : corr u (phase b.val u) = b.val := by rw [corr_phase,f.axis,mul_one]
    rw [e,skew_re D b.property,angular,zero_smul,sub_zero,phase_scale,corr_phase,f.axis,mul_one,
      D.norm.conjugate,b.property,smul_neg]
    exact ⟨rfl,rfl,rfl⟩

/-- The kernel at the first cut radius in unscaled row coordinates. -/
theorem quarter_kernel (f : Frame x u) (hh : corr x h = 0) :
    dexp D (put (P x)) (L R • put (DP x u)) (put (DP x h)) = 0 ↔
      ∃ b : Skew K, h = phase b.val u :=
  cosine_kernel D f hh first_zero.1 first_zero.2.2

/-- Degeneracy concerns only the restriction to the actual tangent space. -/
def Singular (p v : M) := ∃ w, Tangent p w ∧ w ≠ 0 ∧ dexp D p v w = 0

def Imaginary (K : Type) [Ring K] [StarRing K] := ∃ b : Skew K, b.val ≠ 0
def Transverse (x u : I → K) := ∃ h, corr x h = 0 ∧ h ≠ 0 ∧ D.re (corr u h) = 0

theorem phase_exists (f : Frame x u) (hr : 0 < r) (hc : C r = 0) :
    Singular D (put (P x)) (r • put (DP x u)) ↔ Imaginary K := by
  constructor
  · rintro ⟨w,hw,hn,he⟩
    obtain ⟨h,hh,rfl⟩ := jet_rep f.base hw
    obtain ⟨b,rfl⟩ := (cosine_kernel D f hh hr hc).mp he
    refine ⟨b,fun h => hn ((jet_zero f.base hh).mpr ?_)⟩
    rw [h,phase_zero]
  · rintro ⟨b,hb⟩
    have hh : corr x (phase b.val u) = 0 := by rw [corr_phase,f.perp,mul_zero]
    refine ⟨_,jet_tangent f.base hh,?_,(cosine_kernel D f hh hr hc).mpr ⟨b,rfl⟩⟩
    intro he
    exact hb (phase_inj f.axis (((jet_zero f.base hh).mp he).trans (phase_zero u).symm))

theorem transverse_exists (f : Frame x u) (hr : 0 < r) (hs : S r = 0) :
    Singular D (put (P x)) (r • put (DP x u)) ↔ Transverse D x u := by
  constructor
  · rintro ⟨w,hw,hn,he⟩
    obtain ⟨h,hh,rfl⟩ := jet_rep f.base hw
    exact ⟨h,hh,fun e => hn ((jet_zero f.base hh).mpr e),(sine_kernel D f hh hr hs).mp he⟩
  · rintro ⟨h,hh,hn,he⟩
    exact ⟨_,jet_tangent f.base hh,fun e => hn ((jet_zero f.base hh).mp e),(sine_kernel D f hh hr hs).mpr he⟩

theorem classification (f : Frame x u) (hr : 0 < r) :
    Singular D (put (P x)) (r • put (DP x u)) ↔
    (C r = 0 ∧ Imaginary K) ∨ (S r = 0 ∧ Transverse D x u) := by
  constructor
  · intro he
    rcases EqCases.split (C r) 0 with h|h
    · exact .inl ⟨h,(phase_exists D f hr h).mp he⟩
    rcases EqCases.split (S r) 0 with k|k
    · exact .inr ⟨k,(transverse_exists D f hr k).mp he⟩
    obtain ⟨_,hw,hn,hk⟩ := he
    exact False.elim (hn (away_kernel D f hr h k hw hk))
  · rintro (⟨hc,h⟩|⟨hs,h⟩)
    · exact (phase_exists D f hr hc).mpr h
    · exact (transverse_exists D f hr hs).mpr h

theorem imaginary_transverse (f : Frame x u) (hi : Imaginary K) : Transverse D x u := by
  obtain ⟨b,hb⟩ := hi
  refine ⟨phase b.val u,by rw [corr_phase,f.perp,mul_zero],
    fun he => hb (phase_inj f.axis (he.trans (phase_zero u).symm)),?_⟩
  rw [corr_phase,f.axis,mul_one,skew_re D b.property]

theorem nonreal_times (hi : Imaginary K) (f : Frame x u) (hr : 0 < r) :
    Singular D (put (P x)) (r • put (DP x u)) ↔ C r = 0 ∨ S r = 0 := by
  rw [classification D f hr]
  exact or_congr (and_iff_left hi) (and_iff_left (imaginary_transverse D f hi))

end CutLocus47.ProjectiveNoChoice.Jacobi

/- Source CutLocus/ProjectiveRealRays.lean -/
namespace CutLocus47.ProjectiveNoChoice.Jacobi
open Calculus Ambient Affine Scalar Reciprocal Rotation Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]

variable [StarRing R] [TrivialStar R] {n : ℕ} {x u : Fin (n+1) → R}
local notation "I" => Fin (n+1)

theorem total_ones (R : Type) [CommRing R] (m : ℕ) :
    total (fun _ : Fin m => (1:R)) = m • (1:R) := by
  change ((List.finRange m).map (fun _ => (1:R))).sum = _
  rw [List.map_const',List.length_finRange,List.sum_replicate]

theorem nat_pos (m : ℕ) : 0 < (m+1) • (1:R) := by
  induction m with
  | zero => rw [Nat.zero_add,one_smul];exact Scalar.one_pos
  | succ _ ih => rw [succ_nsmul];exact add_pos ih Scalar.one_pos

theorem total_detect {g : I → R} (h : total g ≠ 0) : ∃ i, g i ≠ 0 := by
  unfold total at h
  generalize (Enumeration.items (ι := I)) = s at h
  induction s with
  | nil => exact False.elim (h rfl)
  | cons i l ih =>
    rcases EqCases.split (g i) 0 with hi|hi
    · rw [List.map_cons,List.sum_cons,hi,zero_add] at h
      exact ih h
    · exact ⟨i,hi⟩

theorem corr_axis (x : I → R) (i : I) : corr x (Affine.axis R i) = x i := by
  rw [← corr_star,axis_eval,star_trivial]

theorem unit_sum (hx : corr x x = 1) : total (fun i => x i*x i) = 1 := by
  simpa only [corr,star_trivial] using hx

theorem exists_frame (hx : corr x x = 1) (hn : 1 ≤ n) : ∃ u, Frame x u := by
  have h : total (fun i => 1 - x i*x i) ≠ 0 := by
    rw [total_sub,total_ones,unit_sum hx,succ_nsmul,add_sub_cancel_right]
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hn)
    | succ m => exact (nat_pos m).ne'
  obtain ⟨i,hi⟩ := total_detect h
  let y := Affine.axis R i - x i • x
  have hp : corr x y = 0 := by unfold y;rw [corr_sub,corr_axis,corr_scale,hx,smul_eq_mul,mul_one,sub_self]
  have hy : y ≠ 0 := by
    intro he
    apply hi
    have e := congrFun he i
    simpa only [y,Pi.sub_apply,show Affine.axis R i i = 1 from if_pos rfl,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using e
  exact ⟨_,normalize_frame (realNorm R) hx hp (fun e => hy (radius_vanish _ e))⟩

def residualAxis (x u : I → R) (i : I) := Affine.axis R i - x i • x - u i • u

theorem residual_perp (f : Frame x u) (i : I) :
    corr x (residualAxis x u i) = 0 ∧ corr u (residualAxis x u i) = 0 := by
  simp only [residualAxis,corr_sub,corr_axis,corr_scale,f.base,f.axis,f.perp,f.rev,
    smul_eq_mul,mul_one,mul_zero,sub_zero,sub_self,and_self]

theorem residual_diag (x u : I → R) (i : I) :
    residualAxis x u i i = 1 - x i*x i - u i*u i := by
  simp only [residualAxis,Pi.sub_apply,show Affine.axis R i i = 1 from if_pos rfl,Pi.smul_apply,smul_eq_mul]

theorem residual_sq (f : Frame x u) (i : I) :
    corr (residualAxis x u i) (residualAxis x u i) = 1-x i*x i-u i*u i := by
  let y := residualAxis x u i
  have hh := residual_perp f i
  have ha : corr y x = 0 := by rw [← corr_star,show corr x y = 0 from hh.1,star_zero]
  have hb : corr y u = 0 := by rw [← corr_star,show corr u y = 0 from hh.2,star_zero]
  change corr y (Affine.axis R i - x i • x - u i • u) = _
  rw [corr_sub,corr_sub,corr_axis,corr_scale,corr_scale,ha,hb,smul_zero,smul_zero,sub_zero,sub_zero]
  exact residual_diag _ _ _

theorem trace_rest (f : Frame x u) :
    total (fun i => 1-x i*x i-u i*u i) = n • (1:R) - 1 := by
  rw [total_sub,total_sub,total_ones,unit_sum f.base,unit_sum f.axis,succ_nsmul,add_sub_cancel_right]

theorem residual_nn (f : Frame x u) (i : I) : 0 ≤ 1-x i*x i-u i*u i := by
  rw [← residual_sq f i]
  simp only [corr,star_trivial]
  exact (sum_bounds (fun j => residualAxis x u i j * residualAxis x u i j)
    (fun _ => square_nonneg _) Enumeration.items).1

/-- The orthogonal complement of x,u is nonzero exactly in dimensions
n ≥ 2. Its coordinate projections have total squared length n-1. -/
theorem real_transverse (f : Frame x u) : Transverse realParts x u ↔ 2 ≤ n := by
  constructor
  · rintro ⟨h,hh,hn,hk⟩
    change corr u h = 0 at hk
    rcases Nat.lt_or_ge n 2 with hl|hl
    · have hle : n • (1:R) - 1 ≤ 0 := by
        cases n with
        | zero => rw [zero_smul,zero_sub];exact neg_nonpos.mpr Scalar.one_pos.le
        | succ m =>
          have he : m = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hl))
          rw [he,Nat.zero_add,one_smul,sub_self]
      exfalso
      apply hn
      funext i
      have hb := sum_bounds _ (residual_nn f) Enumeration.items
      have hz : 1-x i*x i-u i*u i = 0 := le_antisymm
        ((hb.2 i (Enumeration.covers _)).trans ((trace_rest f).le.trans hle)) (residual_nn f i)
      have hy := row_definite (realNorm R) _ ((residual_sq f i).trans hz)
      have hc : corr h (residualAxis x u i) = 0 := by
        rw [hy];simp only [corr,Pi.zero_apply,zero_mul,total_zero]
      have hx : corr h x = 0 := by rw [← corr_star,hh,star_zero]
      have hu : corr h u = 0 := by rw [← corr_star,hk,star_zero]
      rw [residualAxis,corr_sub,corr_sub,corr_axis,corr_scale,corr_scale,hx,hu,smul_zero,smul_zero,
        sub_zero,sub_zero] at hc
      exact hc
    · exact hl
  · intro hn
    have hn' : n • (1:R) - 1 ≠ 0 := by
      rcases n with _|(_|m)
      · exact False.elim (Nat.not_succ_le_zero _ hn)
      · exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hn))
      · rw [succ_nsmul,add_sub_cancel_right]; exact (nat_pos m).ne'
    obtain ⟨i,hi⟩ := total_detect (fun h => hn' ((trace_rest f).symm.trans h))
    refine ⟨_,(residual_perp f i).1,?_,(residual_perp f i).2⟩
    intro he
    exact hi ((residual_diag x u i).symm.trans (congrFun he i))

theorem real_no_phase : ¬Imaginary R := by
  rintro ⟨b,hb⟩
  exact hb (no_two (realNorm R) _ ((star_trivial b.val).symm.trans b.property))

variable [PathActions R R] [PathProduct R R] [ContinuousStar R] [Separated R]
theorem real_times (f : Frame x u) {r : R} (hr : 0 < r) :
    Singular realParts (put (P x)) (r • put (DP x u)) ↔ S r = 0 ∧ 2 ≤ n := by
  rw [classification realParts f hr,real_transverse f]
  exact or_iff_right (fun h => real_no_phase h.2)
end CutLocus47.ProjectiveNoChoice.Jacobi

/- Source CutLocus/ProjectiveConjugate.lean -/
namespace CutLocus47.ProjectiveNoChoice.Jacobi
open Calculus Ambient Affine Scalar Reciprocal Rotation Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
variable [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
variable [Collect J] [Listing J] [DecidableEq J]

variable (D)
def UnitSpeed (p v : M) := Tangent p v ∧ form D v v = 1
def FirstTime (p v : M) (t : R) := 0 < t ∧ Singular D p (t • v) ∧
  ∀ s, 0 < s → s < t → ¬ Singular D p (s • v)
variable {D}
def firstLocus (p : M) : Set M := {q | ∃ v t, UnitSpeed D p v ∧ FirstTime D p v t ∧
  Fields.ExpLC B p (t • v) q}

variable (D) {x u : Fin (n+1) → K} {p v : Mat (Fin (n+1)) K} {t : R}

theorem unit_frame (f : Frame x u) : UnitSpeed D (put (P x)) (put (DP x u)) := by
  refine ⟨jet_tangent f.base f.perp,?_⟩
  rw [metric_row D f.base f.perp f.perp,f.axis]
  exact (congrArg D.re (one_smul R (1:K)).symm).trans (re_scalar D 1)

theorem frame_rep (hx : corr x x = 1) (hv : UnitSpeed D (put (P x)) v) :
    ∃ u, Frame x u ∧ put (DP x u) = v := by
  obtain ⟨u,hu,rfl⟩ := jet_rep hx hv.1
  have he := (tangent_unit D hx (horizontal_tangent hx hu)).mp hv.2
  rw [row_horizontal hx hu] at he
  exact ⟨u,⟨hx,he,hu⟩,rfl⟩

theorem split_velocity (hx : corr x x = 1) (hv : Tangent (put (P x)) v)
    (hr : 0 < magnitude D v) : ∃ u, Frame x u ∧ magnitude D v • put (DP x u) = v := by
  obtain ⟨h,hh,rfl⟩ := jet_rep hx hv
  have e := Maps.mag_eq D hx hv
  change magnitude D (put (DP x h)) = radius D.norm (row x (DP x h)) at e
  rw [row_horizontal hx hh] at e
  rw [e] at hr ⊢
  refine ⟨_,normalize_frame D.norm hx hh hr.ne',?_⟩
  rw [jet_scale D,smul_smul,mul_comm,law _ hr.ne',one_smul]

theorem unique_first (h : FirstTime D p v t) {s : R} (k : FirstTime D p v s) : t = s := by
  rcases trichotomy t s with h1|h1|h1
  · exact False.elim (k.2.2 _ h.1 h1 h.2.1)
  · exact h1
  · exact False.elim (h.2.2 _ k.1 h1 k.2.1)

theorem before (f : Frame x u) (ht : 0 < t) (hl : t < L R) :
    ¬ Singular D (put (P x)) (t • put (DP x u)) := by
  rintro ⟨w,hw,hn,he⟩
  have hc := first_zero.2.1 t ht.le hl
  have hs := pi_spec.2.1 t ht (hl.trans (lt_add_of_pos_right _ first_zero.1))
  exact hn (away_kernel D f ht hc.ne' hs.ne' hw he)

theorem normal_regular (hp : p ∈ image n K R) (hv : Maps.Ball D p v) : ¬ Singular D p v := by
  obtain ⟨x,hx,rfl⟩ := hp
  rcases ltGe 0 (magnitude D v) with h|h
  · obtain ⟨u,f,he⟩ := split_velocity D hx hv.1 h
    have hl := hv.2
    rw [half_pi] at hl
    have k := before D f h hl
    rwa [he] at k
  · have e := (mag_zero D v).mp (le_antisymm h (magnitude_spec D v).1)
    rintro ⟨w,hw,hn,he⟩
    change dexp D (put (P x)) v w = 0 at he
    rw [e,at_origin D (Symmetry.project hx) hw] at he
    exact hn he

theorem normal_injective (hp : p ∈ image n K R) (hv : Maps.Ball D p v)
    {a b : Mat (Fin (n+1)) K} (ha : Tangent p a) (hb : Tangent p b)
    (he : dexp D p v a = dexp D p v b) : a = b := by
  have h : dexp D p v (a-b) = 0 := by
    rw [sub_eq_add_neg,← neg_one_smul R b,dexp_add,dexp_scale,neg_one_smul,he,add_neg_cancel]
  have h' := fun hn => normal_regular D hp hv ⟨_,ha.sub hb,hn,h⟩
  have he' : form D (a-b) (a-b) = 0 := by
    rcases EqCases.split (form D (a-b) (a-b)) 0 with k|k
    · exact k
    · exact False.elim (h' (fun e => k (by rw [e,g_zero])))
  exact sub_eq_zero.mp ((frobenius D).separating _ he')

theorem nonreal_first (hi : Imaginary K) (f : Frame x u) :
    FirstTime D (put (P x)) (put (DP x u)) t ↔ t = L R := by
  have hh : FirstTime D (put (P x)) (put (DP x u)) (L R) :=
    ⟨first_zero.1,(phase_exists D f first_zero.1 first_zero.2.2).mpr hi,
      fun _ h k => before D f h k⟩
  exact ⟨fun e => unique_first D e hh,fun e => e.symm ▸ hh⟩

theorem endpoint_quarter (f : Frame x u) :
    Maps.exponential D (put (P x)) (L R • put (DP x u)) = put (P u) := by
  rw [endpoint D f first_zero.1.le,first_zero.2.2,at_quarter,turn_cut]

theorem endpoint_pi (f : Frame x u) :
    Maps.exponential D (put (P x)) (pi R • put (DP x u)) = put (P x) := by
  have hc := (half_turn (0:R)).1
  rw [zero_add,cos_origin] at hc
  rw [endpoint D f pi_spec.1.le,hc,pi_spec.2.2,turn,zero_smul,add_zero,neg_one_smul]
  apply Ambient.ext
  intro i j
  change star (-x i) * (-x j) = star (x i) * x j
  rw [star_neg,neg_mul_neg]

variable {D}
theorem nonreal_locus (hi : Imaginary K) (hx : corr x x = 1) :
    firstLocus B (put (P x)) = {q | Fields.CutLC B (put (P x)) q} := by
  rw [Fields.full_cut B hx]
  have hp : put (P x) ∈ image n K R := ⟨x,hx,rfl⟩
  apply Set.ext
  intro q
  constructor
  · rintro ⟨w,t,hw,ht,he⟩
    obtain ⟨u,f,rfl⟩ := frame_rep D hx hw
    rw [(nonreal_first D hi f).mp ht] at he
    exact ⟨u,f.axis,f.perp,(endpoint_quarter D f).symm.trans
      ((Fields.exp_formula B hp (radial_tangent D f _) q).mp he)⟩
  · rintro ⟨y,hy,hxy,rfl⟩
    have f : Frame x y := ⟨hx,hy,hxy⟩
    exact ⟨_,_,unit_frame D f,(nonreal_first D hi f).mpr rfl,
      (Fields.exp_formula B hp (radial_tangent D f _) _).mpr (endpoint_quarter D f)⟩

section Real
variable [StarRing R] [TrivialStar R] [PathActions R R] [PathProduct R R] [ContinuousStar R] [Separated R]
  {z w : Fin (n+1) → R}
theorem real_first (f : Frame z w) :
    FirstTime realParts (put (P z)) (put (DP z w)) t ↔ 2 ≤ n ∧ t = pi R := by
  have h (hn : 2 ≤ n) : FirstTime realParts (put (P z)) (put (DP z w)) (pi R) :=
    ⟨pi_spec.1,(real_times f pi_spec.1).mpr ⟨pi_spec.2.2,hn⟩,fun r hr hb he =>
      (pi_spec.2.1 r hr hb).ne' ((real_times f hr).mp he).1⟩
  constructor
  · intro he
    have hn := ((real_times f he.1).mp he.2.1).2
    exact ⟨hn,unique_first _ he (h hn)⟩
  · rintro ⟨hn,rfl⟩
    exact h hn

theorem real_locus (hz : corr z z = 1) :
    firstLocus (realComponents R) (put (P z)) = {q | 2 ≤ n ∧ q = put (P z)} := by
  have hp : put (P z) ∈ image n R R := ⟨z,hz,rfl⟩
  apply Set.ext
  intro q
  constructor
  · rintro ⟨v,t,hv,ht,he⟩
    obtain ⟨w,f,rfl⟩ := frame_rep realParts hz hv
    obtain ⟨hn,rfl⟩ := (real_first f).mp ht
    exact ⟨hn,((Fields.exp_formula (realComponents R) hp (radial_tangent realParts f _) q).mp he).symm.trans
      (endpoint_pi realParts f)⟩
  · rintro ⟨hn,rfl⟩
    obtain ⟨w,f⟩ := exists_frame hz (Nat.le_trans (by decide) hn)
    exact ⟨_,_,unit_frame realParts f,(real_first f).mpr ⟨hn,rfl⟩,
      (Fields.exp_formula (realComponents R) hp (radial_tangent realParts f _) _).mpr (endpoint_pi realParts f)⟩
end Real
end CutLocus47.ProjectiveNoChoice.Jacobi

/- Source CutLocus/ProjectiveInverseAngle.lean -/
namespace CutLocus47.ProjectiveNoChoice.Jacobi
open Calculus Ambient Affine Scalar Reciprocal Rotation Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]

/-- Distance recovered from the squared chord. Only 0 ≤ a < 1 is used. -/
def arc (a : R) := inverseSq (oscillator R) (1-a)
def chord (r : R) := 1 - C r * C r
def gate (r : R) := sinc r * C r

theorem arc_spec {a : R} (ha : 0 ≤ a) (hb : a < 1) :
    0 ≤ arc a ∧ arc a < L R ∧ chord (arc a) = a := by
  have hp := sub_pos.mpr hb
  obtain ⟨h,k,e⟩ := inverse_spec (oscillator R) hp.le (sub_le_self _ ha)
  have hl := lt_of_le_of_ne k (fun he => hp.ne' ((inverse_zero (oscillator R) hp.le).mp he))
  exact ⟨h,hl,by unfold chord;rw [show C (arc a)*C (arc a) = 1-a from e,sub_sub_cancel]⟩

theorem chord_strict {s t : R} (hs : 0 ≤ s) (h : s < t) (ht : t ≤ L R) :
    chord s < chord t :=
  sub_lt_sub_left (square_strict (cos_nonneg (oscillator R) (hs.trans h.le) ht)
    (cos_strict (oscillator R) hs h ht)) _

theorem chord_mono {s t : R} (hs : 0 ≤ s) (h : s ≤ t) (ht : t ≤ L R) :
    chord s ≤ chord t := by
  rcases ltGe s t with h'|h'
  · exact (chord_strict hs h' ht).le
  rw [le_antisymm h h']

theorem arc_cont {X : Type} [TopologicalSpace X] {f : X → R} {x : X} (hf : ContinuousAt f x)
    (hn : ∀ y, 0 ≤ f y) (hx : f x < 1) : ContinuousAt (fun z => arc (f z)) x := by
  obtain ⟨ha,hb,hc⟩ := arc_spec (hn x) hx
  intro U hu
  obtain ⟨e,he,hU⟩ := (IntervalBasis.mem (arc (f x)) U).mp hu
  have hu₀ : {z | f z < 1} ∈ 𝓝 x := hf (upper_mem hx)
  let r := arc (f x)
  have lo : {z | r-e < arc (f z)} ∈ 𝓝 x := by
    rcases ltGe (r-e) 0 with h|h
    · apply mem_of_superset hu₀
      intro z hz
      exact h.trans_le (arc_spec (hn z) hz).1
    have h' : chord (r-e) < f x := (chord_strict h (sub_lt_self r he) hb.le).trans_eq hc
    apply mem_of_superset (inter_mem hu₀ (show {z | chord (r-e) < f z} ∈ 𝓝 x from hf (lower_mem h')))
    rintro z ⟨hz,hs⟩
    obtain ⟨h1,_,h3⟩ := arc_spec (hn z) hz
    apply noGe
    intro k
    exact (show chord (r-e) < f z from hs).not_ge (h3.symm.le.trans
      (chord_mono h1 k ((sub_lt_self r he).le.trans hb.le)))
  have hi : {z | arc (f z) < r+e} ∈ 𝓝 x := by
    rcases leGt (L R) (r+e) with h|h
    · apply mem_of_superset hu₀
      intro z hz
      exact (arc_spec (hn z) hz).2.1.trans_le h
    have h' : f x < chord (r+e) := hc.symm.trans_lt (chord_strict ha (lt_add_of_pos_right r he) h.le)
    apply mem_of_superset (inter_mem hu₀ (show {z | f z < chord (r+e)} ∈ 𝓝 x from hf (upper_mem h')))
    rintro z ⟨hz,hs⟩
    obtain ⟨_,h2,h3⟩ := arc_spec (hn z) hz
    apply noGe
    intro k
    exact (show f z < chord (r+e) from hs).not_ge
      ((chord_mono (add_nonneg ha he.le) k h2.le).trans_eq h3)
  apply mem_of_superset (inter_mem lo hi)
  rintro z ⟨hz,hw⟩
  apply hU
  apply absOpen.mpr
  constructor
  · rw [lt_sub_iff_add_lt,add_comm,← sub_eq_add_neg];exact hz
  · rw [sub_lt_iff_lt_add,add_comm];exact hw

theorem sinc_positive {r : R} (h : 0 ≤ r) (k : r ≤ L R) : 0 < sinc r := by
  rcases ltGe 0 r with hh|hh
  · apply noGe
    intro hn
    have he := mul_le_mul_of_nonneg_right hn h
    rw [sinc_mul,zero_mul] at he
    exact (sin_pos (oscillator R) hh k).not_ge he
  rw [le_antisymm hh h,sinc_zero];exact Scalar.one_pos

theorem gate_positive {r : R} (h : 0 ≤ r) (k : r < L R) : 0 < gate r :=
  mul_pos (sinc_positive h k.le) (first_zero.2.1 _ h k)

def gap (r s : R) := -alpha r s * (C s+C r)

theorem gap_positive {r s : R} (hr : 0 ≤ r) (hs : 0 ≤ s) (h : r < L R) (k : s < L R) :
    0 < gap r s := by
  have hm : half (s+r) ≤ L R := by
    apply noGt
    intro he
    have hh := add_lt_add he he
    rw [half_add] at hh
    exact hh.not_ge (add_le_add k.le h.le)
  have hd : |half (s-r)| ≤ L R := by
    have e : |s-r| ≤ L R := absPair.mpr ⟨by
      rw [le_sub_iff_add_le,neg_add_eq_sub]; exact (sub_nonpos.mpr h.le).trans hs,
      (sub_le_self _ hr).trans k.le⟩
    exact (abs_half _).trans e
  have hy : 0 < sinc (half (s-r)) := by
    rcases totalLE 0 (half (s-r)) with ha|ha
    · exact sinc_positive ha ((le_abs_self _).trans hd)
    · rw [← sinc_even]
      exact sinc_positive (neg_nonneg.mpr ha) ((neg_le_abs _).trans hd)
  have hx := sinc_positive (half_nonneg (add_nonneg hs hr)) hm
  unfold gap alpha
  rw [neg_neg]
  exact mul_pos (mul_pos (mul_pos (reciprocal_pos double_pos) hx) hy)
    (add_pos (first_zero.2.1 _ hs k) (first_zero.2.1 _ hr h))

theorem chord_step (r s : R) : chord s - chord r = gap r s * (s*s-r*r) := by
  unfold gap chord
  calc
    _ = -(C s-C r)*(C s+C r) := by ring
    _ = _ := by rw [cos_secant];ring

theorem gate_step (r s : R) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    gate s - gate r = (sinc s * alpha r s + C r * beta r s) * (s*s-r*r) := by
  unfold gate
  calc
    _ = sinc s * (C s - C r) + C r * (sinc s-sinc r) := by ring
    _ = _ := by rw [cos_secant,sinc_secant hr hs];ring

end CutLocus47.ProjectiveNoChoice.Jacobi

/- Source CutLocus/ProjectiveLogModel.lean -/
namespace CutLocus47.ProjectiveNoChoice.Jacobi
open Calculus Ambient Affine Scalar Reciprocal Rotation Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
variable [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
variable [Collect J] [Listing J] [DecidableEq J]

variable (D) {p q : Mat (Fin (n+1)) K}
def sq (p q : M) := form D (q-p) (q-p)
def window (p : M) : Set M := {q | sq D p q < 1}
def theta (p q : M) := arc (sq D p q)
def denom (p q : M) := gate (theta D p q)
def raw (p q : M) := p*q - (1-sq D p q) • p
def numer (p q : M) := raw D p q + star (raw D p q)
def logExt (p q : M) := recip (denom D p q) • numer D p q

theorem sq_nn (p q : M) : 0 ≤ sq D p q := form_nn D _
theorem theta_spec (hq : q ∈ window D p) :
    0 ≤ theta D p q ∧ theta D p q < L R ∧ chord (theta D p q) = sq D p q := arc_spec (sq_nn D p q) hq

theorem denom_pos (hq : q ∈ window D p) : 0 < denom D p q :=
  gate_positive (theta_spec D hq).1 (theta_spec D hq).2.1

theorem sq_vanish (h : theta D p q = 0) (hq : q ∈ window D p) : q-p = 0 := by
  have he := (theta_spec D hq).2.2
  rw [h,chord,cos_origin,one_mul,sub_self] at he
  exact (frobenius D).separating _ he.symm

theorem chord_dist (hp : p ∈ image n K R) (hq : q ∈ image n K R) :
    sq D p q = chord (dist D p q) ∧ 0 ≤ dist D p q ∧ dist D p q ≤ L R := by
  obtain ⟨x,hx,rfl⟩ := hp
  obtain ⟨y,hy,rfl⟩ := hq
  obtain ⟨ha,hb,he⟩ := (geometry D).distance x y hx hy
  rw [half_pi] at hb
  refine ⟨?_,ha,hb⟩
  change form D (put (P y)-put (P x)) (put (P y)-put (P x)) =
    1-C (dist D (put (P x)) (put (P y))) * C (dist D (put (P x)) (put (P y)))
  rw [he,frob_norm]
  change half (frobSq D.norm (P y-P x)) = _
  rw [frob_sub D.norm hy hx,half_sum,half_add,← corr_star x y]
  have h : D.norm.q (star (corr x y)) = D.norm.q (corr x y) := by
    apply scalar_faithful _ D.norm.nonzero
    rw [← D.norm.left,star_star,D.norm.right]
  rw [h]

theorem domain_window (hp : p ∈ image n K R) (hq : q ∈ image n K R) :
    q ∈ window D p ↔ Maps.Domain D p q := by
  obtain ⟨he,ha,hb⟩ := chord_dist D hp hq
  have hh : chord (L R) = 1 := by rw [chord,first_zero.2.2,zero_mul,sub_zero]
  change sq D p q < 1 ↔ _
  rw [he,Maps.Domain,Maps.cut_iff D hp hq,half_pi]
  constructor
  · intro h
    exact ⟨hq,fun e => h.ne ((congrArg chord e).trans hh)⟩
  · intro h
    exact (chord_strict ha (lt_of_le_of_ne hb h.2) le_rfl).trans_eq hh

theorem theta_dist (hp : p ∈ image n K R) (hq : q ∈ image n K R) :
    theta D p q = dist D p q := by
  obtain ⟨h,ha,hb⟩ := chord_dist D hp hq
  rw [theta,arc,h,chord,sub_sub_cancel]
  exact inverse_cos (oscillator R) ha hb

theorem log_agrees (hp : p ∈ image n K R) (hq : Maps.Domain D p q) :
    logExt D p q = Maps.logarithm D p q := by
  have hw := (domain_window D hp hq.1).mpr hq
  let r := theta D p q
  obtain ⟨hr,hl,he⟩ := theta_spec D hw
  have hc : 0 < C r := first_zero.2.1 _ hr hl
  have hb : 1-sq D p q = C r*C r := by rw [← he,chord,sub_sub_cancel]
  have ha : recip (gate r) • raw D p q =
      r • (recip (S r) • (recip (C r) • (p*q) - C r • p)) := by
    rcases ltGe 0 r with h|h
    · apply cancel_scale (gate_positive hr hl).ne'
      have hs : 0 < S r := sin_pos (oscillator R) h hl.le
      rw [smul_smul,mul_comm (gate r),law _ (gate_positive hr hl).ne',one_smul,smul_smul,smul_smul,
        show gate r*r*recip (S r) = C r by
          unfold gate
          rw [mul_comm (sinc r),mul_assoc (C r) (sinc r),sinc_mul,mul_assoc,mul_comm (S r),law _ hs.ne',mul_one],
        smul_sub,smul_smul,mul_comm (C r),law _ hc.ne',one_smul,smul_smul,raw,hb]
    · have e := le_antisymm h hr
      have hqp := sub_eq_zero.mp (sq_vanish D e hw)
      have hz : raw D p q = 0 := by
        rw [raw,hb,e,cos_origin,one_mul,one_smul,hqp,(Fields.projector hp).idem,sub_self]
      rw [hz,smul_zero,e,zero_smul]
  rw [logExt,numer,smul_add,← matRealStar D.norm.conjugate,denom,Maps.logarithm]
  rw [← theta_dist D hp hq.1,ha]

variable {D}
include B
theorem ca_minus {X : Type} [TopologicalSpace X] {x : X} {f g : X → Mat (Fin (n+1)) K}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) : ContinuousAt (fun z => f z-g z) x := by
  have h := ca_scale B (s := fun _ => (-1:R)) const_cont hg
  simpa only [neg_one_smul,sub_eq_add_neg] using ca_plus B hf h

theorem sq_cont (p q : M) : ContinuousAt (sq D p) q := by
  have h : ContinuousAt (fun z : M => z-p) q := ca_minus B self_cont const_cont
  exact ca_form B h h

theorem window_mem (hq : q ∈ window D p) : window D p ∈ 𝓝 q := (sq_cont B p q) (upper_mem hq)

theorem theta_cont (hq : q ∈ window D p) : ContinuousAt (theta D p) q :=
  arc_cont (sq_cont B p q) (sq_nn D p) hq

theorem denom_cont (hq : q ∈ window D p) : ContinuousAt (denom D p) q :=
  at_mul (ca_sinc (theta_cont B hq)) (ca_cos (theta_cont B hq))

theorem log_cont (hq : q ∈ window D p) : ContinuousAt (logExt D p) q := by
  have h : ContinuousAt (raw D p) q := ca_minus B (ca_product B const_cont self_cont)
    (ca_scale B (ca_sub const_cont (sq_cont B p q)) const_cont)
  exact ca_scale B (at_recip (denom_cont B hq) (denom_pos D hq)) (ca_plus B h (star_cont h))

end CutLocus47.ProjectiveNoChoice.Jacobi

/- Source CutLocus/ProjectiveLogStep.lean -/
namespace CutLocus47.ProjectiveNoChoice.Jacobi
open Calculus Ambient Affine Scalar Reciprocal Rotation Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
variable [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
variable [Collect J] [Listing J] [DecidableEq J]

def kRate (r s b : R) := (sinc s * alpha r s + C r * beta r s) * recip (gap r s) * b

theorem gate_diff {r s : R} (hr : 0 ≤ r) (hl : r < L R) (hs : 0 ≤ s) (hk : s < L R)
    {b t : R} (h : chord s - chord r = t*b) : gate s = gate r + t*kRate r s b := by
  rw [chord_step] at h
  have e := congrArg (recip (gap r s) * ·) h
  rw [← mul_assoc,law _ (gap_positive hr hs hl hk).ne',one_mul] at e
  apply sub_eq_iff_eq_add'.mp
  rw [gate_step r s hr hs,e,kRate];ring

variable (D) {p q : Mat (Fin (n+1)) K}
def diffN (p w : M) (b : R) := (p*w+b • p)+star (p*w+b • p)
def changeLog (p q w : M) (t : R) :=
  let a := q+t • w
  let b := rise D (q-p) w t
  let k := kRate (theta D p q) (theta D p a) b
  recip (denom D p a) • (diffN p w b - k • logExt D p q)

def dlog (p q w : M) := changeLog D p q w 0

theorem sq_step (p q w : M) (t : R) :
    sq D p (q+t • w)-sq D p q = t*rise D (q-p) w t := by
  rw [← rise_spec,(magnitude_spec D _).2,(magnitude_spec D _).2,sq,sq,add_sub_right_comm]

theorem num_step (p q w : M) (t : R) :
    numer D p (q+t • w) = numer D p q + t • diffN p w (rise D (q-p) w t) := by
  have h := sub_eq_iff_eq_add'.mp (sq_step D p q w t)
  have e : raw D p (q+t • w) = raw D p q + t • (p*w + rise D (q-p) w t • p) := by
    rw [raw,raw,h,mul_add,mul_smul_comm,← sub_sub,sub_smul (1-sq D p q),smul_add,smul_smul]
    abel
  rw [numer,numer,e,star_add,matRealStar D.norm.conjugate,add_add_add_comm,← smul_add,diffN]

theorem denom_step (w : M) (t : R) (hq : q ∈ window D p) (hz : q+t • w ∈ window D p) :
    denom D p (q+t • w) = denom D p q +
    t * kRate (theta D p q) (theta D p (q+t • w)) (rise D (q-p) w t) := by
  obtain ⟨ha,hb,hc⟩ := theta_spec D hq
  obtain ⟨hd,he,hf⟩ := theta_spec D hz
  exact gate_diff ha hb hd he (by rw [hf,hc,sq_step])

theorem denom_log (hq : q ∈ window D p) : denom D p q • logExt D p q = numer D p q := by
  rw [logExt,smul_smul,mul_comm,law _ (denom_pos D hq).ne',one_smul]

theorem log_step (w : M) (t : R) (hq : q ∈ window D p) (hz : q+t • w ∈ window D p) :
    logExt D p (q+t • w) = logExt D p q + t • changeLog D p q w t := by
  apply cancel_scale (denom_pos D hz).ne'
  rw [denom_log D hz,num_step,smul_add,smul_comm _ t]
  unfold changeLog
  dsimp only
  rw [smul_smul (denom D p (q+t • w)),mul_comm (denom D p (q+t • w)),law _ (denom_pos D hz).ne',
    one_smul,denom_step D w t hq hz,add_smul,denom_log D hq,smul_sub,smul_smul]
  abel

theorem dlog_formula (p q w : M) :
    dlog D p q w = recip (denom D p q) • (diffN p w (radialRate D (q-p) w) -
      kRate (theta D p q) (theta D p q) (radialRate D (q-p) w) • logExt D p q) := by
  simp only [dlog,changeLog,rise,zero_smul,add_zero,radialRate]

theorem dlog_add (p q w u : M) : dlog D p q (w+u) = dlog D p q w + dlog D p q u := by
  have h : radialRate D (q-p) (w+u) = radialRate D (q-p) w + radialRate D (q-p) u := by
    rw [radialRate,form_add,add_add_add_comm];rfl
  have e (a b : R) : diffN p (w+u) (a+b) = diffN p w a + diffN p u b := by
    rw [diffN,mul_add,add_smul,add_add_add_comm,star_add,add_add_add_comm,diffN,diffN]
  rw [dlog_formula,dlog_formula,dlog_formula,h,e]
  simp only [kRate,mul_add,add_smul,smul_sub,smul_add]
  abel

theorem dlog_scale (p q w : M) (t : R) : dlog D p q (t • w) = t • dlog D p q w := by
  have h : radialRate D (q-p) (t • w) = t*radialRate D (q-p) w := by
    rw [radialRate,g_scale,← mul_add];rfl
  have e (a : R) : diffN p (t • w) (t*a) = t • diffN p w a := by
    rw [diffN,mul_smul_comm,← smul_smul,← smul_add,matRealStar D.norm.conjugate,← smul_add,diffN]
  have k (r a : R) : kRate r r (t*a) = t*kRate r r a := by unfold kRate;ring
  rw [dlog_formula,dlog_formula,h,e,k,← smul_smul t,← smul_sub,smul_comm _ t]

end CutLocus47.ProjectiveNoChoice.Jacobi

/- Source CutLocus/ProjectiveDlog.lean -/
namespace CutLocus47.ProjectiveNoChoice.Jacobi
open Calculus Ambient Affine Scalar Reciprocal Rotation Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
variable [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
variable [Collect J] [Listing J] [DecidableEq J]

theorem rate_cont {X : Type} [TopologicalSpace X] {x : X} {f g b : X → R}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (hb : ContinuousAt b x)
    {U : Set X} (hu : U ∈ 𝓝 x) (hn : ∀ z ∈ U, 0 ≤ f z ∧ 0 ≤ g z)
    (hl : f x < L R) (hk : g x < L R) (hz : f x = 0 → g x = 0 → b x = 0) :
    ContinuousAt (fun z => kRate (f z) (g z) (b z)) x := by
  obtain ⟨hp,hq⟩ := hn x (center hu)
  have ha := ca_alpha hf hg
  have hi : ContinuousAt (fun z => recip (gap (f z) (g z))) x :=
    at_recip (at_mul (at_comp (g := fun t => -t) (at_of_cont neg_open _) ha)
      (at_add (ca_cos hg) (ca_cos hf))) (gap_positive hp hq hl hk)
  have hd : ContinuousAt (fun z => beta (f z) (g z)*b z) x := by
    rcases ltGe 0 (g x+f x) with h|h
    · exact at_mul (ca_beta hf hg h) hb
    have h0 := hz (le_antisymm ((le_add_of_nonneg_left hq).trans h) hp)
      (le_antisymm ((le_add_of_nonneg_right hp).trans h) hq)
    intro V hv
    obtain ⟨e,he,hw⟩ := (IntervalBasis.mem _ _).mp hv
    obtain ⟨d,hd,hde⟩ := factor_small he (add_pos (add_pos double_pos double_pos) double_pos).le
    apply mem_of_superset (inter_mem hu (near_input hb hd))
    rintro z ⟨hzu,hz'⟩
    apply hw
    change |b z - b x| < d at hz'
    rw [h0,sub_zero] at hz'
    dsimp only
    rw [h0,mul_zero,sub_zero,mul_comm]
    exact (small_mul hz'.le (beta_bound (hn z hzu).1 (hn z hzu).2)).trans_lt hde
  have k (r s v : R) : kRate r s v =
      (sinc s * alpha r s * v + C r * (beta r s * v)) * recip (gap r s) := by unfold kRate; ring
  simp only [k]
  exact at_mul (at_add (at_mul (at_mul (ca_sinc hg) ha) hb) (at_mul (ca_cos hf) hd)) hi

include B
set_option maxHeartbeats 620000 in
theorem log_quotient_cont (p : M) {z : M × M × R} (hz : z ∈ steps R (window D p)) :
    ContinuousAt (fun y : M × M × R => changeLog D p y.1 y.2.1 y.2.2) z := by
  have hf : ContinuousAt (fun y : M × M × R => y.1) z := at_of_cont continuous_product_fst _
  have hg : ContinuousAt (fun y : M × M × R => y.2.1) z :=
    at_of_cont (continuous_product_fst.comp continuous_product_snd) _
  have ht : ContinuousAt (fun y : M × M × R => y.2.2) z :=
    at_of_cont (continuous_product_snd.comp continuous_product_snd) _
  have hp : ContinuousAt (fun _ : M × M × R => p) z := const_cont
  have hj := ca_plus B hf (ca_scale B ht hg)
  have hx := ca_minus B hf hp
  have hb : ContinuousAt (fun y : M × M × R => rise D (y.1-p) y.2.1 y.2.2) z :=
    at_add (ca_form B (ca_plus B hx (ca_scale B ht hg)) hg) (ca_form B hx hg)
  have hu : steps R (window D p) ∈ 𝓝 z := by
    have h1 : {y : M × M × R | y.1 ∈ window D p} ∈ 𝓝 z := hf (window_mem B hz.1)
    have h2 : {y : M × M × R | y.1+y.2.2 • y.2.1 ∈ window D p} ∈ 𝓝 z := hj (window_mem B hz.2)
    exact inter_mem h1 h2
  have hr : ContinuousAt (fun y : M × M × R => theta D p y.1) z :=
    at_comp (f := Prod.fst) (g := theta D p) (theta_cont B hz.1) hf
  have hs : ContinuousAt (fun y : M × M × R => theta D p (y.1+y.2.2 • y.2.1)) z :=
    at_comp (f := fun y : M × M × R => y.1+y.2.2 • y.2.1) (g := theta D p) (theta_cont B hz.2) hj
  have hq := rate_cont hr hs hb hu
    (fun y hy => ⟨(theta_spec D hy.1).1,(theta_spec D hy.2).1⟩)
    (theta_spec D hz.1).2.1 (theta_spec D hz.2).2.1 (by
      intro h k
      dsimp only [rise]
      rw [← add_sub_right_comm z.1 (z.2.2 • z.2.1) p, sq_vanish D k hz.2,sq_vanish D h hz.1,g_zero,zero_add])
  have hn := ca_plus B (ca_product B hp hg) (ca_scale B hb hp)
  have hd := at_comp (f := fun y : M × M × R => y.1+y.2.2 • y.2.1) (g := denom D p) (denom_cont B hz.2) hj
  exact ca_scale B (at_recip hd (denom_pos D hz.2)) (ca_minus B (ca_plus B hn (star_cont hn))
    (ca_scale B hq (at_comp (f := Prod.fst) (g := logExt D p) (log_cont B hz.1) hf)))

theorem log_differential (p : M) : Differential R (window D p) (logExt D p) (dlog D p) :=
  ⟨fun _ _ => dlog_add D p _,fun _ _ a w => dlog_scale D p _ w a,
   _,fun _ hz => log_quotient_cont B p hz,fun _ _ _ => rfl,
   fun _ w t h => log_step D w t h.1 h.2⟩

end CutLocus47.ProjectiveNoChoice.Jacobi

/- Source CutLocus/ProjectiveNormal.lean -/
namespace CutLocus47.ProjectiveNoChoice.Jacobi
open Calculus Ambient Affine Scalar Reciprocal Rotation Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
variable [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
variable [Collect J] [Listing J] [DecidableEq J]

local instance (priority := 2100) subSpace {X : Type} [TopologicalSpace X] (T : Set X) :
    TopologicalSpace T := subspaceTopology T

variable {p q v w : Mat (Fin (n+1)) K}
include D in
theorem fixed_space {f : R → M} (hf : Slope f w) {U : Set R} (hu : U ∈ 𝓝 (0:R))
    (h : ∀ t ∈ U, Tangent p (f t)) : Tangent p w := by
  let : ClusterZero R := cluster
  refine ⟨local_unique (hf.conjugate (matRealStar D.norm.conjugate)) hf hu (fun t ht => (h t ht).herm),?_⟩
  have hp := slope_const R p
  have hh := (hp.product hf).add (hf.product hp)
  simp only [zero_mul,mul_zero,zero_add,add_zero] at hh
  exact local_unique hh hf hu (fun t ht => (h t ht).lin)

include B
theorem right_log (hp : p ∈ image n K R) (hq : Maps.Domain D p q) (hw : Tangent q w) :
    Tangent p (dlog D p q w) ∧ dexp D p (Maps.logarithm D p q) (dlog D p q w) = w := by
  let : ClusterZero R := cluster
  obtain ⟨g,rfl,hg,hm⟩ := realize_tangent B hq.1 hw
  have hu := window_mem B ((domain_window D hp hq.1).mpr hq)
  have hk : g ⁻¹' window D p ∈ 𝓝 (0:R) := hg.cont hu
  have h : ∀ t ∈ g ⁻¹' window D p, Tangent p (logExt D p (g t)) ∧
      Maps.exponential D p (logExt D p (g t)) = g t := by
    intro t ht
    have he := (domain_window D hp (hm t)).mp ht
    rw [log_agrees D hp he]
    have ha := Maps.exp_log D hp he
    exact ⟨ha.1.1,ha.2.1⟩
  have hd := (log_differential B p).curve hg hu
  have he := local_unique (dexp_curve B p hd) hg hk (fun t ht => (h t ht).2)
  rw [log_agrees D hp hq] at he
  exact ⟨fixed_space (D := D) hd hk (fun t ht => (h t ht).1),he⟩

theorem left_log (hp : p ∈ image n K R) (hv : Maps.Ball D p v) (hw : Tangent p w) :
    dlog D p (Maps.exponential D p v) (dexp D p v w) = w := by
  obtain ⟨hq,he⟩ := Maps.log_exp D hp hv
  obtain ⟨ht,hk⟩ := right_log B hp hq (target B hp hv.1 hw)
  rw [he] at hk
  exact normal_injective D hp hv ht hw hk

theorem exp_cont (p : M) : Continuous (Maps.exponential D p) := by
  apply of_at
  intro v
  have hc : ContinuousAt (fun _ : M => p) v := const_cont
  have hi : ContinuousAt (fun y : M => y) v := self_cont
  have hm := ca_mag B hi
  have ha : ContinuousAt (factor D p) v :=
    ca_plus B (ca_scale B (ca_cos hm) hc) (ca_scale B (ca_sinc hm) (ca_product B hc hi))
  rw [show Maps.exponential D p = fun y => star (factor D p y)*factor D p y from funext (factor_spec D p)]
  exact ca_product B (star_cont ha) ha

def normalBall (D : Parts R K) (p : M) : Set M := {v | Maps.Ball D p v}
def normalDomain (D : Parts R K) (p : M) : Set M := {q | Maps.Domain D p q}

theorem log_restrict (hp : p ∈ image n K R) :
    Continuous (fun z : normalDomain D p => Maps.logarithm D p z.val) := by
  have he : (fun z : normalDomain D p => Maps.logarithm D p z.val) =
      (fun z : normalDomain D p => logExt D p z.val) :=
    funext (fun z => (log_agrees D hp z.property).symm)
  rw [he]
  apply of_at
  intro z
  have ha := z.property
  change Maps.Domain D p z.val at ha
  exact at_comp (f := fun z : normalDomain D p => z.val) (g := logExt D p)
    (log_cont B ((domain_window D hp ha.1).mpr ha))
    (at_of_cont (subspaceInclusion (normalDomain D p)).continuous z)

/-- Inverse continuous maps with the topology inherited from the matrix space. -/
def normalHomeomorph (B : Components D J) (hp : p ∈ image n K R) :
    normalBall D p ≃ₜ normalDomain D p where
  toFun v := ⟨Maps.exponential D p v.val,(Maps.log_exp D hp v.property).1⟩
  invFun q := ⟨Maps.logarithm D p q.val,(Maps.exp_log D hp q.property).1⟩
  left_inv v := Subtype.ext (Maps.log_exp D hp v.property).2
  right_inv q := Subtype.ext (Maps.exp_log D hp q.property).2.1
  continuous_toFun := (subspace_continuous_iff _ _).mpr
    ((exp_cont B p).comp (subspaceInclusion (normalBall D p)).continuous)
  continuous_invFun := (subspace_continuous_iff _ _).mpr (log_restrict B hp)

theorem ball_open (p : M) :
    IsOpen {v : {w : M | Tangent p w} | Maps.Ball D p v.val} := by
  have hu : IsOpen {w : M | magnitude D w < half (pi R)} :=
    open_of_mem (fun w hw => (ca_mag B (show ContinuousAt (fun y => y) w from self_cont)) (upper_mem hw))
  have hh := (subspaceInclusion {w : M | Tangent p w}).continuous.isOpen_preimage _ hu
  have he : {v : {w : M | Tangent p w} | Maps.Ball D p v.val} =
      Subtype.val ⁻¹' {w : M | magnitude D w < half (pi R)} :=
    Set.ext (fun v => and_iff_right v.property)
  rw [he]; exact hh

theorem domain_open (hp : p ∈ image n K R) :
    IsOpen {z : image n K R | Maps.Domain D p z.val} := by
  have he : {z : image n K R | Maps.Domain D p z.val} = Subtype.val ⁻¹' window D p :=
    Set.ext (fun z => (domain_window D hp z.property).symm)
  rw [he]
  exact (subspaceInclusion (image n K R)).continuous.isOpen_preimage _
    (open_of_mem (fun _ h => window_mem B h))

end CutLocus47.ProjectiveNoChoice.Jacobi

/- Source CutLocus/ProjectiveMultiplicity.lean -/
namespace CutLocus47.ProjectiveNoChoice.Jacobi
open Calculus Ambient Affine Scalar Reciprocal Rotation Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
variable [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
variable [Collect J] [Listing J] [DecidableEq J]

variable {p v w : Mat (Fin (n+1)) K} {x u : Fin (n+1) → K} {r : R}
/-- A variation through genuine time-one LC endpoints, with the base held fixed. -/
def VanishingVariation (p v : M) := ∃ (w : M) (q : R → M), Tangent p w ∧ w ≠ 0 ∧
    (∀ t, Fields.ExpLC B p (v+t • w) (q t)) ∧ Slope q 0

theorem variation_iff (hp : p ∈ image n K R) (hv : Tangent p v) :
    Singular D p v ↔ VanishingVariation B p v := by
  let : ClusterZero R := cluster
  constructor
  · rintro ⟨y,hy,hn,he⟩
    refine ⟨y,fun t => Maps.exponential D p (v+t • y),hy,hn,
      fun t => (Fields.exp_formula B hp (tangent_step (D := D) hv hy t) _).mpr rfl,?_⟩
    simpa only [zero_smul,add_zero,he] using dexp_curve B p (straight (R := R) v y)
  · rintro ⟨y,q,hy,hn,hq,hs⟩
    refine ⟨y,hy,hn,?_⟩
    have he : (fun t : R => Maps.exponential D p (v+t • y)) = q :=
      funext (fun t => (Fields.exp_formula B hp (tangent_step (D := D) hv hy t) _).mp (hq t))
    have hd := dexp_curve B p (straight (R := R) v y)
    simp only [zero_smul,add_zero,he] at hd
    exact hd.unique hs

/-- Linear coordinates on the kernel in the ambient matrix realization. -/
structure KernelCoordinates (D : Parts R K) (p v : M) (V : Type) [Add V] [SMul R V] where
  param : V → M
  inj : Function.Injective param
  plus : ∀ a b, param (a+b) = param a + param b
  scale : ∀ (t : R) a, param (t • a) = t • param a
  range : ∀ w, (Tangent p w ∧ dexp D p v w = 0) ↔ ∃ a, param a = w

variable (D)
def phaseCoordinates (f : Frame x u) (hr : 0 < r) (hc : C r = 0)
    {V : Type} [Add V] [SMul R V] (e : Skew K ≃ V)
    (ha : ∀ a b, (e.symm (a+b)).val = (e.symm a).val + (e.symm b).val)
    (hs : ∀ (t : R) a, (e.symm (t • a)).val = t • (e.symm a).val) :
    KernelCoordinates D (put (P x)) (r • put (DP x u)) V := by
  let y := fun a : V => phase (e.symm a).val u
  have hh (a : V) : corr x (y a) = 0 := by unfold y;rw [corr_phase,f.perp,mul_zero]
  refine ⟨fun a => put (DP x (y a)),?_,?_,?_,?_⟩
  · intro a b hab
    have he : y a = y b := by
      rw [← row_horizontal f.base (hh a),← row_horizontal f.base (hh b),show DP x (y a) = DP x (y b) from congrArg entry hab]
    exact e.symm.injective (Subtype.ext (phase_inj f.axis he))
  · intro a b
    have he : y (a+b) = y a + y b := funext (fun j => by simp only [y,phase,ha,add_mul,Pi.add_apply])
    rw [he,jet_add]
  · intro t a
    have he : y (t • a) = t • y a := by unfold y;rw [hs,phase_scale]
    rw [he,jet_scale D]
  · intro w
    constructor
    · rintro ⟨hw,hd⟩
      obtain ⟨h,hx,rfl⟩ := jet_rep f.base hw
      obtain ⟨b,rfl⟩ := (cosine_kernel D f hx hr hc).mp hd
      exact ⟨e b,by simp only [y,e.symm_apply_apply]⟩
    · rintro ⟨a,rfl⟩
      exact ⟨jet_tangent f.base (hh a),(cosine_kernel D f (hh a) hr hc).mpr ⟨e.symm a,rfl⟩⟩

theorem scalar_skew (a : R) (h : a = -a) : a = 0 := by
  apply twice_injective
  rw [zero_add]
  exact (congrArg (a + ·) h).trans (add_neg_cancel _)

section Complex
attribute [local instance] complexSpace quaternionSpace

theorem complex_imaginary : Imaginary (CPlane R) := by
  refine ⟨(skewComplex scalar_skew).symm 1,fun h => (Scalar.one_pos (R := R)).ne' ?_⟩
  exact congrArg QuadraticAlgebra.im h

theorem quaternion_imaginary : Imaginary (Quaternion R) := by
  refine ⟨(skewQuaternion scalar_skew).symm (1,0,0),fun h => (Scalar.one_pos (R := R)).ne' ?_⟩
  exact congrArg (fun z : Quaternion R => z.imI) h

section
variable [ContinuousStar (CPlane R)] [Separated (CPlane R)]
  [PathActions R (CPlane R)] [PathProduct R (CPlane R)]
def complex_coordinates {z y : Fin (n+1) → CPlane R} (f : Frame z y) (hr : 0 < r) (hc : C r = 0) :
    KernelCoordinates complexParts (put (P z)) (r • put (DP z y)) R := by
  apply phaseCoordinates complexParts f hr hc (skewComplex scalar_skew)
  · intro a b
    exact QuadraticAlgebra.ext (zero_add (0:R)).symm rfl
  · intro t b
    exact QuadraticAlgebra.ext (smul_zero t : t • (0:R) = 0).symm rfl
end
section
variable [ContinuousStar (Quaternion R)] [Separated (Quaternion R)]
  [PathActions R (Quaternion R)] [PathProduct R (Quaternion R)]
def quaternion_coordinates {z y : Fin (n+1) → Quaternion R} (f : Frame z y) (hr : 0 < r) (hc : C r = 0) :
    KernelCoordinates quaternionParts (put (P z)) (r • put (DP z y)) (R × R × R) := by
  apply phaseCoordinates quaternionParts f hr hc (skewQuaternion scalar_skew)
  · intro a b
    exact Quaternion.ext _ _ (zero_add (0:R)).symm rfl rfl rfl
  · intro t b
    exact Quaternion.ext _ _ (smul_zero t : t • (0:R) = 0).symm rfl rfl rfl
end
end Complex
end CutLocus47.ProjectiveNoChoice.Jacobi

/- Source CutLocus/ProjectiveIndex.lean -/
namespace CutLocus47.ProjectiveNoChoice
open Calculus Ambient Affine Scalar Reciprocal Rotation Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
namespace Jacobi
section General
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J)

variable [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
variable [Collect J] [Listing J] [DecidableEq J]

attribute [local instance 2100] Jacobi.subSpace

/-- The first differentials are given by continuous divided differences on
ambient open sets. All inverse and singularity statements use tangent spaces. -/
structure Laws (n : ℕ) : Prop where
  exponential : ∀ p : Mat (Fin (n+1)) K, Differential R Set.univ (Maps.exponential D p) (dexp D p)
  logarithm : ∀ p : Mat (Fin (n+1)) K, Differential R (window D p) (logExt D p) (dlog D p)
  normal_open : ∀ p : Mat (Fin (n+1)) K, IsOpen {v : {w : Mat (Fin (n+1)) K | Tangent p w} | Maps.Ball D p v.val}
  image_open : ∀ p ∈ image n K R, IsOpen {z : image n K R | Maps.Domain D p z.val}
  extension : ∀ p ∈ image n K R, ∀ q, Maps.Domain D p q → logExt D p q = Maps.logarithm D p q
  homeo : ∀ p ∈ image n K R, ∃ e : normalBall D p ≃ₜ normalDomain D p,
    (∀ v, (e v).val = Maps.exponential D p v.val) ∧ (∀ q, (e.symm q).val = Maps.logarithm D p q.val)
  identity : ∀ p ∈ image n K R, ∀ w, Tangent p w → dexp D p 0 w = w
  push : ∀ p ∈ image n K R, ∀ v w, Tangent p v → Tangent p w →
    Tangent (Maps.exponential D p v) (dexp D p v w)
  left : ∀ p ∈ image n K R, ∀ v, Maps.Ball D p v → ∀ w, Tangent p w →
    dlog D p (Maps.exponential D p v) (dexp D p v w) = w
  right : ∀ p ∈ image n K R, ∀ q, Maps.Domain D p q → ∀ w, Tangent q w →
    Tangent p (dlog D p q w) ∧ dexp D p (Maps.logarithm D p q) (dlog D p q w) = w
  regular : ∀ p ∈ image n K R, ∀ v, Maps.Ball D p v → ¬ Singular D p v
  variation : ∀ p ∈ image n K R, ∀ v, Tangent p v → (Singular D p v ↔ VanishingVariation B p v)
  phase : ∀ x u : Fin (n+1) → K, Frame x u → ∀ r : R, 0 < r → C r = 0 → ∀ h, corr x h = 0 →
    (dexp D (put (P x)) (r • put (DP x u)) (put (DP x h)) = 0 ↔ ∃ b : Skew K, h = CutLocus47.ProjectiveNoChoice.phase b.val u)
  perpendicular : ∀ x u : Fin (n+1) → K, Frame x u → ∀ r : R, 0 < r → S r = 0 → ∀ h, corr x h = 0 →
    (dexp D (put (P x)) (r • put (DP x u)) (put (DP x h)) = 0 ↔ D.re (corr u h) = 0)

structure PhaseIndex (n : ℕ) (V : Type) [Add V] [SMul R V] : Prop where
  all_times : ∀ x : Fin (n+1) → K, corr x x = 1 → ∀ v, UnitSpeed D (put (P x)) v → ∀ t : R, 0 < t →
    (Singular D (put (P x)) (t • v) ↔ C t = 0 ∨ S t = 0)
  first : ∀ x : Fin (n+1) → K, corr x x = 1 → ∀ v, UnitSpeed D (put (P x)) v → ∀ t,
    (FirstTime D (put (P x)) v t ↔ t = half (pi R))
  locus : ∀ x : Fin (n+1) → K, corr x x = 1 →
    firstLocus B (put (P x)) = {q | Fields.CutLC B (put (P x)) q}
  multiplicity : ∀ x : Fin (n+1) → K, corr x x = 1 → ∀ v, UnitSpeed D (put (P x)) v → ∀ t : R, 0 < t → C t = 0 →
    Nonempty (KernelCoordinates D (put (P x)) (t • v) V)

structure RealIndex (R : Type) [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
    [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
    [TopologicalSpace R] [IntervalBasis R] [StarRing R] [TrivialStar R] (n : ℕ) : Prop where
  all_times : ∀ x : Fin (n+1) → R, corr x x = 1 → ∀ v, UnitSpeed realParts (put (P x)) v → ∀ t : R, 0 < t →
    (Singular realParts (put (P x)) (t • v) ↔ S t = 0 ∧ 2 ≤ n)
  first : ∀ x : Fin (n+1) → R, corr x x = 1 → ∀ v, UnitSpeed realParts (put (P x)) v → ∀ t,
    (FirstTime realParts (put (P x)) v t ↔ 2 ≤ n ∧ t = pi R)
  locus : ∀ x : Fin (n+1) → R, corr x x = 1 →
    firstLocus (realComponents R) (put (P x)) = {q | 2 ≤ n ∧ q = put (P x)}

theorem laws (n : ℕ) : Laws B n :=
  ⟨differential B,log_differential B,ball_open B,fun _ => domain_open B,
   fun _ hp _ hq => log_agrees D hp hq,
   fun _ hp => ⟨normalHomeomorph B hp,fun _ => rfl,fun _ => rfl⟩,
   fun _ hp _ hw => at_origin D (Fields.projector hp) hw,
   fun _ hp _ _ hv hw => target B hp hv hw,fun _ hp _ hv _ hw => left_log B hp hv hw,
   fun _ hp _ hq _ hw => right_log B hp hq hw,fun _ hp _ hv => normal_regular D hp hv,
   fun _ hp _ hv => variation_iff B hp hv,fun _ _ f _ hr hc _ hh => cosine_kernel D f hh hr hc,
   fun _ _ f _ hr hs _ hh => sine_kernel D f hh hr hs⟩

theorem phase_index (n : ℕ) (V : Type) [Add V] [SMul R V] (hi : Imaginary K)
    (hc : ∀ {x u : Fin (n+1) → K} {r : R}, Frame x u → 0 < r → C r = 0 →
      Nonempty (KernelCoordinates D (put (P x)) (r • put (DP x u)) V)) : PhaseIndex B n V := by
  refine ⟨?_,?_,fun _ hx => nonreal_locus B hi hx,?_⟩
  · intro x hx v hv t ht
    obtain ⟨u,f,rfl⟩ := frame_rep D hx hv
    exact nonreal_times D hi f ht
  · intro x hx v hv t
    obtain ⟨u,f,rfl⟩ := frame_rep D hx hv
    rw [half_pi];exact nonreal_first D hi f
  · intro x hx v hv t ht he
    obtain ⟨u,f,rfl⟩ := frame_rep D hx hv
    exact hc f ht he

end General
section Families
variable (R : Type) [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R]
  [IsOrderedRing R] [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R]
  [SupSet R] [Scalar.Complete R]



theorem real_rays (n : ℕ) :
    letI := intervalSpace R
    letI := interval_basis R
    letI : StarRing R := starRingOfComm
    letI : TrivialStar R := ⟨fun _ => rfl⟩
    letI := finEnumeration (n+1)
    Laws (realComponents R) n ∧ RealIndex R n := by
  let := intervalSpace R
  let := interval_basis R
  let : StarRing R := starRingOfComm
  let : TrivialStar R := ⟨fun _ => rfl⟩
  let := finEnumeration (n+1)
  let : ContinuousStar R := ⟨⟨fun _ h => h⟩⟩
  let : Separated R := separated
  let : PathActions R R := scalar_actions
  let : PathProduct R R := scalar_product
  refine ⟨laws (realComponents R) n,?_,?_,fun _ hz => real_locus hz⟩
  · intro x hx v hv t ht
    obtain ⟨u,f,rfl⟩ := frame_rep realParts hx hv
    exact real_times f ht
  · intro x hx v hv t
    obtain ⟨u,f,rfl⟩ := frame_rep realParts hx hv
    exact real_first f

theorem complex_rays (n : ℕ) :
    letI := intervalSpace R
    letI := interval_basis R
    letI := complexSpace (R := R)
    letI := finEnumeration (n+1)
    Laws (complexComponents R) n ∧ PhaseIndex (complexComponents R) n R := by
  let := intervalSpace R
  let := interval_basis R
  let := complexSpace (R := R)
  let := finEnumeration (n+1)
  let : ContinuousStar (CPlane R) := complex_star
  let : Separated (CPlane R) := complex_sep
  let : PathActions R (CPlane R) := complex_actions
  let : PathProduct R (CPlane R) := complex_product_cont
  exact ⟨laws (complexComponents R) n, phase_index (complexComponents R) n R complex_imaginary
    (fun f hr hc => ⟨complex_coordinates f hr hc⟩)⟩

theorem quaternion_rays (n : ℕ) :
    letI := intervalSpace R
    letI := interval_basis R
    letI := quaternionSpace (R := R)
    letI := finEnumeration (n+1)
    Laws (quaternionComponents R) n ∧ PhaseIndex (quaternionComponents R) n (R × R × R) := by
  let := intervalSpace R
  let := interval_basis R
  let := quaternionSpace (R := R)
  let := finEnumeration (n+1)
  let : ContinuousStar (Quaternion R) := quaternion_star
  let : Separated (Quaternion R) := quaternion_sep
  let : PathActions R (Quaternion R) := quaternion_actions
  let : PathProduct R (Quaternion R) := quaternion_product_cont
  exact ⟨laws (quaternionComponents R) n, phase_index (quaternionComponents R) n (R × R × R)
    quaternion_imaginary (fun f hr hc => ⟨quaternion_coordinates f hr hc⟩)⟩

end Families
end Jacobi

namespace RealModel
open Jacobi
open PhiMeans.ChoiceFree
local notation "C" => CutReal
variable (em : ∀ p : Prop, p ∨ ¬ p)

/-- Normal C¹ coordinates, differential, kernel classification and the
first conjugate loci on the three concrete cut-real projective manifolds. -/
theorem projective_conjugacy (n : ℕ) :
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
    (Jacobi.Laws (realComponents C) n ∧ RealIndex C n) ∧
    (Jacobi.Laws (complexComponents C) n ∧ PhaseIndex (complexComponents C) n C) ∧
    (Jacobi.Laws (quaternionComponents C) n ∧ PhaseIndex (quaternionComponents C) n (C × C × C)) := by
  let := order em
  let := strict em
  let := supSet em
  let := complete em
  let := left_strict (R := C)
  let := right_strict (R := C)
  let := weak_order (R := C)
  let := inverse RealModel.split
  exact ⟨real_rays C n,complex_rays C n,quaternion_rays C n⟩

end RealModel
end CutLocus47.ProjectiveNoChoice
