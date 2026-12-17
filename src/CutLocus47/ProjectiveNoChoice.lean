module
public import CutLocus47.ProjectiveOrder

public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Topology.Algebra.Star
public import Mathlib.Algebra.Quaternion
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Abel

@[expose] public noncomputable section

/-! Coordinate geometry over a scalar ring. No quotient representatives are
selected. The phase acts on the left. -/
namespace CutLocus47.ProjectiveNoChoice

/-! Finite coordinates and open neighbourhoods. On the pinned toolchain,
the standard membership proofs for finite sets use classical decidability.
A finite index set is presented by an exhaustive list without repetitions. -/
class Enumeration (ι : Type*) where
  items : List ι
  nodup : items.Nodup
  covers : ∀ i : ι, i ∈ items

theorem native_nodup_finRange (n : ℕ) : (List.finRange n).Nodup := by
  induction n with
  | zero => rw [List.finRange_zero]; exact List.nodup_nil
  | succ n ih =>
    rw [List.finRange_succ]
    refine List.nodup_cons.mpr ⟨?_, ih.map (Fin.succ_injective n)⟩
    intro h
    obtain ⟨j, _, hj⟩ := List.mem_map.mp h
    exact Fin.succ_ne_zero j hj

@[reducible] def finEnumeration (n : ℕ) : Enumeration (Fin n) :=
  ⟨List.finRange n,native_nodup_finRange n,List.mem_finRange⟩

section
variable {ι E : Type*} [Enumeration ι] [AddCommMonoid E]

def total (g : ι → E) := ((Enumeration.items (ι := ι)).map g).sum

theorem total_add (g h : ι → E) :
    total (fun i => g i + h i) = total g + total h := by
  unfold total
  induction (Enumeration.items (ι := ι)) with
  | nil => simp only [List.map_nil,List.sum_nil,add_zero]
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih]; exact add_add_add_comm _ _ _ _

theorem total_zero : total (fun _ : ι => (0:E)) = 0 := by
  unfold total
  induction (Enumeration.items (ι := ι)) with
  | nil => exact List.sum_nil
  | cons _ _ ih => rw [List.map_cons,List.sum_cons,ih,zero_add]

theorem total_sub {V : Type*} [AddCommGroup V] (g h : ι → V) :
    total (fun i => g i - h i) = total g - total h := by
  unfold total
  induction (Enumeration.items (ι := ι)) with
  | nil => simp only [List.map_nil,List.sum_nil,sub_self]
  | cons _ _ ih => rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,
      List.map_cons,List.sum_cons,sub_add_sub_comm]

variable {B : Type*} [Ring B]

theorem total_mul (g : ι → B) (b : B) : total g * b = total (fun i => g i * b) := by
  unfold total
  induction (Enumeration.items (ι := ι)) with
  | nil => simp only [List.map_nil,List.sum_nil,zero_mul]
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,add_mul,ih]

theorem mul_total (b : B) (g : ι → B) : b * total g = total (fun i => b * g i) := by
  unfold total
  induction (Enumeration.items (ι := ι)) with
  | nil => simp only [List.map_nil,List.sum_nil,mul_zero]
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,mul_add,ih]

theorem star_total [StarRing B] (g : ι → B) :
    star (total g) = total (fun i => star (g i)) := by
  unfold total
  induction (Enumeration.items (ι := ι)) with
  | nil => simp only [List.map_nil,List.sum_nil,star_zero]
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,star_add,ih]

theorem smul_total [Module B E] (b : B) (g : ι → E) :
    b • total g = total (fun i => b • g i) := by
  unfold total
  induction (Enumeration.items (ι := ι)) with
  | nil => simp only [List.map_nil,List.sum_nil,smul_zero]
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,smul_add,ih]

theorem total_smul [Module B E] (g : ι → B) (v : E) :
    total g • v = total (fun i => g i • v) := by
  unfold total
  induction (Enumeration.items (ι := ι)) with
  | nil => simp only [List.map_nil,List.sum_nil,zero_smul]
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,add_smul,ih]

end

open Filter Topology
section
variable {X Y : Type*}

theorem lower_filter {I : Sort*} (f : I → Filter X) (i : I) : (⨅ j, f j) ≤ f i :=
  (Filter.isGLB_sInf (Set.range f)).1 (Set.mem_range_self i)

theorem filter_bound {I : Sort*} {f : I → Filter X} {g : Filter X}
    (h : ∀ i, g ≤ f i) : g ≤ ⨅ j, f j :=
  (Filter.isGLB_sInf (Set.range f)).2 (by rintro _ ⟨i,rfl⟩; exact h i)

variable [TopologicalSpace X] [TopologicalSpace Y]

theorem open_basis {x : X} {U : Set X} :
    U ∈ 𝓝 x ↔ ∃ V ⊆ U, IsOpen V ∧ x ∈ V := by
  let F : Filter X := {
    sets := {s | ∃ V ⊆ s, IsOpen V ∧ x ∈ V}
    univ_sets := ⟨_,Set.Subset.rfl,isOpen_univ,Set.mem_univ _⟩
    sets_of_superset := by
      rintro s t ⟨V,hV,ho,hx⟩ h
      exact ⟨V,fun _ hz => h (hV hz),ho,hx⟩
    inter_sets := by
      rintro s t ⟨V,hV,ho,hx⟩ ⟨W,hW,ho',hy⟩
      exact ⟨V ∩ W,fun _ h => ⟨hV h.1,hW h.2⟩,ho.inter ho',hx,hy⟩ }
  rw [nhds_def]
  constructor
  · have h : F ≤ (⨅ s ∈ {s : Set X | x ∈ s ∧ IsOpen s}, 𝓟 s) := by
      apply filter_bound
      intro s
      apply filter_bound
      intro hs
      exact Filter.le_principal_iff.mpr ⟨s,Set.Subset.rfl,hs.2,hs.1⟩
    exact fun hU => h hU
  · rintro ⟨V,hV,ho,hx⟩
    have h : (⨅ s ∈ {s : Set X | x ∈ s ∧ IsOpen s}, 𝓟 s) ≤ 𝓟 V :=
      (lower_filter _ V).trans (lower_filter _ (show V ∈ {s : Set X | x ∈ s ∧ IsOpen s} from ⟨hx,ho⟩))
    exact mem_of_superset (Filter.le_principal_iff.mp h) hV

theorem const_cont {x : X} {y : Y} : ContinuousAt (fun _ : X => y) x := by
  intro U hU
  obtain ⟨V,hV,_,hy⟩ := open_basis.mp hU
  have hh : y ∈ U := hV hy
  change (fun _ : X => y) ⁻¹' U ∈ 𝓝 x
  exact mem_of_superset univ_mem (fun _ _ => hh)

theorem self_cont {x : X} : ContinuousAt (fun t => t) x := fun _ h => h

theorem star_cont [Star Y] [ContinuousStar Y] {x : X} {f : X → Y} (h : ContinuousAt f x) :
    ContinuousAt (fun t => star (f t)) x := by
  intro U hU
  obtain ⟨V,hV,ho,hy⟩ := open_basis.mp hU
  have hh : star ⁻¹' U ∈ 𝓝 (f x) := open_basis.mpr
    ⟨star ⁻¹' V,fun _ hh' => hV hh',ContinuousStar.continuous_star.isOpen_preimage _ ho,hy⟩
  exact h hh
end

variable {K ι : Type*} [Ring K] [StarRing K] [Enumeration ι]

def corr (x y : ι → K) : K := total (fun i => y i * star (x i))
def phase (a : K) (z : ι → K) : ι → K := fun i => a * z i
def P (z : ι → K) : ι → ι → K := fun i j => star (z i) * z j
def DP (z h : ι → K) : ι → ι → K :=
  fun i j => star (z i) * h j + star (h i) * z j
def row (x : ι → K) (B : ι → ι → K) : ι → K := fun j => total (fun i => x i * B i j)

theorem corr_star (x y : ι → K) : star (corr x y) = corr y x := by
  simp only [corr,star_total,star_mul,star_star]

theorem corr_add (x y z : ι → K) : corr x (y+z) = corr x y + corr x z := by
  simp only [corr,Pi.add_apply,add_mul,total_add]

theorem corr_sub (x y z : ι → K) : corr x (y-z) = corr x y - corr x z := by
  simp only [corr,Pi.sub_apply,sub_mul,total_sub]

theorem corr_phase (x y : ι → K) (a : K) : corr x (phase a y) = a * corr x y := by
  simp only [corr,phase,mul_total,mul_assoc]

theorem row_P (x y : ι → K) : row x (P y) = phase (corr y x) y := by
  funext j
  simp only [row,P,phase,corr,total_mul,mul_assoc]

theorem row_DP (x z h : ι → K) :
    row x (DP z h) = phase (corr z x) h + phase (corr h x) z := by
  funext j
  simp only [row,DP,phase,corr,Pi.add_apply,mul_add,total_add,
    total_mul,mul_assoc]

omit [Enumeration ι] in
theorem DP_phase (z : ι → K) (a : K) (ha : star a = -a) :
    DP z (phase a z) = 0 := by
  funext i j
  simp only [DP,phase,star_mul,ha,mul_neg,neg_mul,mul_assoc,add_neg_cancel,Pi.zero_apply]

theorem phase_inj {x : ι → K} (hx : corr x x = 1) {a b : K}
    (h : phase a x = phase b x) : a = b := by
  have hh := congrArg (corr x) h
  rwa [corr_phase,corr_phase,hx,mul_one,mul_one] at hh

theorem DP_zero_iff {z : ι → K} (hz : corr z z = 1) (h : ι → K) :
    DP z h = 0 ↔ star (corr z h) = -corr z h ∧ h = phase (corr z h) z := by
  constructor
  · intro hd
    have hh := row_DP z z h
    rw [hd,hz] at hh
    have ht : h = phase (-corr h z) z := by
      funext i
      have he := congrFun hh i
      simp only [row,Pi.zero_apply,mul_zero,total_zero,Pi.add_apply,phase,one_mul] at he
      exact (eq_neg_of_add_eq_zero_left he.symm).trans (neg_mul _ _).symm
    have hb := congrArg (corr z) ht
    rw [corr_phase,hz,mul_one] at hb
    exact ⟨(corr_star z h).trans (neg_eq_iff_eq_neg.mp hb.symm),by rw [← hb] at ht; exact ht⟩
  · rintro ⟨ha,he⟩
    exact (congrArg (DP z) he).trans (DP_phase z _ ha)

theorem DP_horizontal_inj {z h : ι → K} (hz : corr z z = 1) (hh : corr z h = 0)
    (hd : DP z h = 0) : h = 0 := by
  have he := ((DP_zero_iff hz h).mp hd).2
  rw [hh] at he
  funext i
  exact (congrFun he i).trans (zero_mul _)

def Skew (K : Type*) [Ring K] [StarRing K] := {a : K // star a = -a}

/-- Recover the vertical scalar by correlation. -/
def verticalEquiv {z : ι → K} (hz : corr z z = 1) :
    Skew K ≃ {h : ι → K // DP z h = 0} where
  toFun a := ⟨phase a.val z,DP_phase z _ a.property⟩
  invFun h := ⟨corr z h.val,((DP_zero_iff hz h.val).mp h.property).1⟩
  left_inv a := by
    apply Subtype.ext
    change corr z (phase a.val z) = a.val
    rw [corr_phase,hz,mul_one]
  right_inv h := Subtype.ext ((DP_zero_iff hz h.val).mp h.property).2.symm

/-- A rank one projector determines the lift as soon as the phase is fixed. -/
theorem same_lift {x z w : ι → K} {a : K}
    (hz : corr z x = a) (hw : corr w x = a)
    (ha : ∀ b c : K, a * b = a * c → b = c) (he : P z = P w) : z = w := by
  have h := congrArg (row x) he
  rw [row_P,row_P,hz,hw] at h
  funext i
  exact ha _ _ (congrFun h i)

end CutLocus47.ProjectiveNoChoice

namespace CutLocus47.ProjectiveNoChoice
variable {R K ι : Type*} [CommRing R] [Ring K] [StarRing K] [Algebra R K] [Enumeration ι]

theorem corr_scale (x y : ι → K) (a : R) : corr x (a • y) = a • corr x y := by
  simp only [corr,Pi.smul_apply,smul_mul_assoc,smul_total]

omit [StarRing K] [Enumeration ι] in
theorem phase_scalar (a : R) (y : ι → K) : phase (a • (1:K)) y = a • y := by
  funext i
  exact (smul_mul_assoc a (1:K) (y i)).trans (congrArg (a • ·) (one_mul _))

/-- Explicit reciprocal operation. We only use its nonzero cancellation law. -/
class Reciprocal (R : Type*) [CommRing R] where
  recip : R → R
  law : ∀ a : R, a ≠ 0 → recip a * a = 1

open Reciprocal
section
variable [Reciprocal R]

theorem cancel_scale {V : Type*} [AddCommGroup V] [Module R V]
    {a : R} (ha : a ≠ 0) {v w : V} (h : a • v = a • w) : v = w := by
  have e := congrArg (fun z : V => (recip a) • z) h
  simpa only [smul_smul,law _ ha,one_smul] using e

end

def turn (x u : ι → K) (c s : R) : ι → K := c • x + s • u

structure Frame (x u : ι → K) : Prop where
  base : corr x x = 1
  axis : corr u u = 1
  perp : corr x u = 0

def RealStar (R K : Type*) [CommRing R] [Ring K] [StarRing K] [Algebra R K] : Prop :=
  ∀ (r : R) (a : K), star (r • a) = r • star a

variable {x u k : ι → K} {c s a r : R}

theorem Frame.rev (f : Frame x u) : corr u x = 0 := by
  rw [← corr_star,f.perp,star_zero]

theorem Frame.fst (f : Frame x u) (c s : R) :
    corr x (turn x u c s) = c • (1 : K) := by
  rw [turn,corr_add,corr_scale,corr_scale,f.base,f.perp,smul_zero,add_zero]

theorem Frame.snd (f : Frame x u) (c s : R) :
    corr u (turn x u c s) = s • (1 : K) := by
  rw [turn,corr_add,corr_scale,corr_scale,f.axis,f.rev,smul_zero,zero_add]

theorem Frame.dot (f : Frame x u) (st : RealStar R K) (c s d t : R) :
    corr (turn x u c s) (turn x u d t) = (d*c + t*s) • (1 : K) := by
  have h₁ : corr (turn x u c s) x = c • (1 : K) := by
    rw [← corr_star,f.fst,st,star_one]
  have h₂ : corr (turn x u c s) u = s • (1 : K) := by
    rw [← corr_star,f.snd,st,star_one]
  rw [show turn x u d t = d • x + t • u from rfl, corr_add,corr_scale,corr_scale,
    h₁,h₂,smul_smul,smul_smul,add_smul]

theorem Frame.unit (f : Frame x u) (st : RealStar R K) (h : c*c+s*s=1) :
    corr (turn x u c s) (turn x u c s) = 1 := by
  rw [f.dot st,h,one_smul]

/-- At a positive radius these are the variations of r u and of its spherical lift. -/
def sourceVar (u k : ι → K) (r a : R) := a • u + r • k

def liftVar (x u k : ι → K) (c s a : R) :=
  (-(a*s)) • x + ((a*c) • u + s • k)

def expVar (x u k : ι → K) (c s a : R) := DP (turn x u c s) (liftVar x u k c s a)

theorem liftVar_base (f : Frame x u) (hk : corr x k = 0) (c s a : R) :
    corr x (liftVar x u k c s a) = (-(a*s)) • (1:K) := by
  simp only [liftVar,corr_add,corr_scale,f.base,f.perp,hk,smul_zero,add_zero]

omit [StarRing K] [Enumeration ι] in
theorem liftVar_at_cut (x u k : ι → K) (a : R) :
    liftVar x u k (0:R) 1 a = (-a) • x + k := by
  simp only [liftVar,mul_one,mul_zero,zero_smul,one_smul,zero_add]

omit [StarRing K] [Enumeration ι] in
theorem turn_cut (x u : ι → K) : turn x u (0:R) 1 = u := by
  rw [turn,zero_smul,one_smul,zero_add]

variable [Reciprocal R] [EqCases R]

omit [StarRing K] in
theorem vanish_one [Nontrivial K] {a : R} (h : a • (1:K) = 0) : a = 0 := by
  match EqCases.split a 0 with
  | Or.inl e => exact e
  | Or.inr e => exact False.elim (one_ne_zero (cancel_scale e (h.trans (smul_zero a).symm)))

/-- At the cut both the radial part and the horizontal part of the
angular variation must vanish. The remaining direction is the phase. -/
theorem cut_kernel_iff [Nontrivial K] (f : Frame x u) (hk : corr x k = 0) (a : R) :
    expVar x u k (0:R) 1 a = 0 ↔
      a = 0 ∧ star (corr u k) = -corr u k ∧ k = phase (corr u k) u := by
  rw [expVar,turn_cut,liftVar_at_cut]
  constructor
  · intro hd
    have e := ((DP_zero_iff f.axis _).mp hd).2
    have h := congrArg (corr x) e
    rw [corr_add,corr_scale,f.base,hk,add_zero,corr_phase,f.perp,mul_zero] at h
    have ha := neg_eq_zero.mp (vanish_one h)
    rw [ha,neg_zero,zero_smul,zero_add] at hd
    exact ⟨ha,(DP_zero_iff f.axis k).mp hd⟩
  · rintro ⟨rfl,h⟩
    rw [neg_zero,zero_smul,zero_add]
    exact (DP_zero_iff f.axis k).mpr h

/-- Write a vertical output as b z. The base coordinate yields a real
scalar on one side and a purely imaginary scalar on the other. -/
theorem interior_kernel [Nontrivial K] (f : Frame x u) (st : RealStar R K)
    (htwo : ∀ b : K, b = -b → b = 0)
    (hk : corr x k = 0) (hu : c*c+s*s=1) (hc : c ≠ 0) (hs : s ≠ 0)
    (hd : expVar x u k c s a = 0) : a = 0 ∧ k = 0 := by
  let z := turn x u c s
  let h := liftVar x u k c s a
  obtain ⟨hb,he⟩ := (DP_zero_iff (f.unit st hu) h).mp hd
  have hcoord := congrArg (corr x) he
  change corr x (liftVar x u k c s a) = corr x (phase (corr z h) (turn x u c s)) at hcoord
  rw [liftVar_base f hk,corr_phase,f.fst,mul_smul_comm,mul_one] at hcoord
  have hb' : c • corr z h = 0 := by
    apply htwo
    calc
      c • corr z h = star (c • corr z h) := by rw [← hcoord,st,star_one]
      _ = -(c • corr z h) := by rw [st,hb,smul_neg]
  have ha : a = 0 := by
    have hmul := neg_eq_zero.mp (vanish_one (hcoord.trans hb'))
    exact cancel_scale hs (v := a) (w := 0) (by rw [smul_eq_mul,mul_comm,hmul,smul_zero])
  have hz : corr z h = 0 := cancel_scale hc (hb'.trans (smul_zero c).symm)
  have he' : h = 0 := by
    rw [he,hz]
    funext j
    exact zero_mul _
  change liftVar x u k c s a = 0 at he'
  rw [liftVar,ha,zero_mul,zero_mul,neg_zero,zero_smul,zero_smul,zero_add,zero_add] at he'
  exact ⟨ha,cancel_scale hs (he'.trans (smul_zero s).symm)⟩

/-- For nonzero sine and cosine the polar derivative is injective at zero. -/
theorem regular_before_cut [Nontrivial K] (f : Frame x u) (st : RealStar R K)
    (htwo : ∀ b : K, b = -b → b = 0)
    (hk : corr x k = 0) (hu : c*c+s*s=1) (hc : c ≠ 0) (hs : s ≠ 0)
    (hd : expVar x u k c s a = 0) (r : R) : sourceVar u k r a = 0 := by
  obtain ⟨ha,hk'⟩ := interior_kernel f st htwo hk hu hc hs hd
  rw [sourceVar,ha,hk',zero_smul,smul_zero,zero_add]

end CutLocus47.ProjectiveNoChoice

/-! First derivatives are continuous divided differences at the origin.
The witness is local to the proposition. No derivative operator chooses one. -/
namespace CutLocus47.ProjectiveNoChoice
open Filter Topology
variable {R : Type*} [CommRing R] [TopologicalSpace R]
variable {E : Type*} [AddCommGroup E] [Module R E] [TopologicalSpace E]

/-- Continuity laws evaluated only on pairs of curves at zero. -/
class PathActions (R E : Type*) [Zero R] [Add E] [SMul R E]
    [TopologicalSpace R] [TopologicalSpace E] : Prop where
  plus : ∀ {d e : R → E}, ContinuousAt d 0 → ContinuousAt e 0 →
    ContinuousAt (fun t => d t + e t) 0
  scale : ∀ {d : R → R} {e : R → E}, ContinuousAt d 0 → ContinuousAt e 0 →
    ContinuousAt (fun t => d t • e t) 0

class PathProduct (R E : Type*) [Zero R] [Mul E]
    [TopologicalSpace R] [TopologicalSpace E] : Prop where
  times : ∀ {d e : R → E}, ContinuousAt d 0 → ContinuousAt e 0 →
    ContinuousAt (fun t => d t * e t) 0

def Slope (f : R → E) (v : E) : Prop :=
  ∃ d : R → E, ContinuousAt d 0 ∧ d 0 = v ∧ ∀ t, f t = f 0 + t • d t

variable {f g : R → E} {v w : E}

theorem slope_const (R : Type*) [CommRing R] [TopologicalSpace R] [Module R E] (x : E) :
    Slope (fun _ : R => x) 0 :=
  ⟨fun _ => 0,const_cont,rfl,fun _ => by rw [smul_zero,add_zero]⟩

theorem slope_id : Slope (fun t : R => t) 1 :=
  ⟨fun _ => 1,const_cont,rfl,fun t => by simp only [smul_eq_mul,mul_one,zero_add]⟩

theorem Slope.add [PathActions R E] (hf : Slope f v) (hg : Slope g w) :
    Slope (fun t => f t + g t) (v + w) := by
  obtain ⟨d,hd,rfl,h⟩ := hf
  obtain ⟨e,he,rfl,k⟩ := hg
  refine ⟨fun t => d t + e t,PathActions.plus hd he,rfl,?_⟩
  intro t
  change f t + g t = f 0 + g 0 + t • (d t + e t)
  rw [h t,k t,smul_add,add_add_add_comm]

theorem Slope.cont [PathActions R E] (hf : Slope f v) :
    ContinuousAt f 0 := by
  obtain ⟨d,hd,_,h⟩ := hf
  have he : f = fun t => f 0 + t • d t := funext h
  exact he.symm ▸ (show ContinuousAt (fun t => f 0 + t • d t) 0 from
    PathActions.plus const_cont (PathActions.scale self_cont hd))

theorem Slope.scale [PathActions R E]
    {a : R → R} {b : R} (ha : Slope a b) (hf : Slope f v) :
    Slope (fun t => a t • f t) (b • f 0 + a 0 • v) := by
  have hc := hf.cont
  obtain ⟨d,hd,rfl,h⟩ := ha
  obtain ⟨e,he,rfl,k⟩ := hf
  refine ⟨fun t => d t • f t + a 0 • e t,PathActions.plus (PathActions.scale hd hc) (PathActions.scale const_cont he),rfl,?_⟩
  intro t
  change a t • f t = a 0 • f 0 + t • (d t • f t + a 0 • e t)
  rw [h t,add_smul,smul_add,smul_comm t (a 0),← mul_smul]
  rw [← add_assoc,add_right_comm,← smul_add,← k t,smul_eq_mul]

variable {K ι : Type*} [Ring K] [Algebra R K] [TopologicalSpace K]
variable {u z : R → K} {a b : K}

theorem Slope.product [PathProduct R K] [PathActions R K]
    (hu : Slope u a) (hz : Slope z b) :
    Slope (fun t => u t * z t) (a * z 0 + u 0 * b) := by
  have hc := hz.cont
  obtain ⟨d,hd,rfl,h⟩ := hu
  obtain ⟨e,he,rfl,k⟩ := hz
  refine ⟨fun t => d t * z t + u 0 * e t,PathActions.plus (PathProduct.times hd hc) (PathProduct.times const_cont he),rfl,?_⟩
  intro t
  change u t * z t = u 0 * z 0 + t • (d t * z t + u 0 * e t)
  rw [h t,add_mul,smul_mul_assoc,smul_add,← add_assoc,add_right_comm,
    ← mul_smul_comm t (u 0) (e t),← mul_add,← k t]

variable [StarRing K]

theorem Slope.conjugate [ContinuousStar K] (st : RealStar R K) (hu : Slope u a) :
    Slope (fun t => star (u t)) (star a) := by
  obtain ⟨d,hd,rfl,h⟩ := hu
  refine ⟨fun t => star (d t),star_cont hd,rfl,?_⟩
  intro t
  change star (u t) = star (u 0) + t • star (d t)
  rw [h t,star_add,st]

def RowSlope (z : R → ι → K) (h : ι → K) : Prop :=
  ∀ i, Slope (fun t => z t i) (h i)

def MatrixSlope (A : R → ι → ι → K) (D : ι → ι → K) : Prop :=
  ∀ i j, Slope (fun t => A t i j) (D i j)

variable [PathProduct R K] [PathActions R K]

theorem d_project [ContinuousStar K] (st : RealStar R K)
    {y : R → ι → K} {h : ι → K} (hy : RowSlope y h) :
    MatrixSlope (fun t => P (y t)) (DP (y 0) h) := by
  intro i j
  have hd := ((Slope.conjugate st (hy i)).product (hy j))
  rw [DP,add_comm]
  exact hd

omit [StarRing K] [PathProduct R K] in
theorem d_polar (x : ι → K) {y : R → ι → K} {k : ι → K}
    {C S ρ : R → R} {a : R}
    (hy : RowSlope y k) (hr : Slope ρ a)
    (hc : Slope C (-(a * S 0))) (hs : Slope S (a * C 0)) :
    RowSlope (fun t => ρ t • y t) (sourceVar (y 0) k (ρ 0) a) ∧
    RowSlope (fun t => turn x (y t) (C t) (S t)) (liftVar x (y 0) k (C 0) (S 0) a) := by
  constructor
  · intro i
    exact hr.scale (hy i)
  · intro i
    have h := (hc.scale (slope_const R (x i))).add (hs.scale (hy i))
    simpa only [smul_zero,add_zero] using! h

theorem d_exp_polar [ContinuousStar K] (st : RealStar R K)
    (x : ι → K) {y : R → ι → K} {k : ι → K}
    {C S ρ : R → R} {a : R}
    (hy : RowSlope y k) (hr : Slope ρ a)
    (hc : Slope C (-(a * S 0))) (hs : Slope S (a * C 0)) :
    RowSlope (fun t => ρ t • y t) (sourceVar (y 0) k (ρ 0) a) ∧
    MatrixSlope (fun t => P (turn x (y t) (C t) (S t)))
      (expVar x (y 0) k (C 0) (S 0) a) :=
  ⟨(d_polar x hy hr hc hs).1,d_project st (d_polar x hy hr hc hs).2⟩

theorem d_exp_origin [ContinuousStar K] (st : RealStar R K)
    (x : ι → K) {y : R → ι → K} {k : ι → K}
    {C S : R → R} {b : R} (hy : RowSlope y k) (h0 : y 0 = 0)
    (hc : Slope C 0) (hs : Slope S b) (hc0 : C 0 = 1) (hs0 : S 0 = 1) :
    MatrixSlope (fun t => P (turn x (y t) (C t) (S t))) (DP x k) := by
  have hh : RowSlope (fun t => turn x (y t) (C t) (S t)) k := by
    intro i
    have h := (hc.scale (slope_const R (x i))).add (hs.scale (hy i))
    simpa only [zero_smul,smul_zero,zero_add,h0,hs0,one_smul,Pi.zero_apply] using! h
  have he := d_project st hh
  have ht : turn x (y 0) (C 0) (S 0) = x := by rw [turn,h0,hc0,one_smul,smul_zero,add_zero]
  rw [ht] at he
  exact he

end CutLocus47.ProjectiveNoChoice

/-! The Levi-Civita rule at a projector. A field jet supplies its value
and the actual directional derivatives in ambient coordinates. The two
jet equations are obtained by differentiating Y* = Y and AY + YA = Y.
We allow even non-linear directional data, giving a stronger uniqueness
statement. -/
namespace CutLocus47.ProjectiveNoChoice
variable {A B : Type*} [Ring A] [StarRing A] [AddCommGroup B]

theorem star_diff (a b : A) : star (a - b) = star a - star b := by
  rw [sub_eq_add_neg,star_add,star_neg,sub_eq_add_neg]

theorem map_diff {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (f : V →+ W) (a b : V) : f (a - b) = f a - f b := by
  rw [sub_eq_add_neg,map_add,map_neg,sub_eq_add_neg]

structure Projector (p : A) : Prop where
  herm : star p = p
  idem : p*p = p

structure Tangent (p v : A) : Prop where
  herm : star v = v
  lin : p*v+v*p = v

def off (p v : A) : A := (p*v - p*v*p) + (v*p - p*v*p)

structure Pairing (A B : Type*) [Ring A] [StarRing A] [AddCommGroup B] where
  g : A →+ A →+ B
  symm : ∀ a b, g a b = g b a
  separating : ∀ a, g a a = 0 → a = 0
  left : ∀ a b c, g (a*b) c = g b (star a*c)
  right : ∀ a b c, g (a*b) c = g a (c*star b)

variable {p v w : A}
theorem Tangent.sub (hv : Tangent p v) (hw : Tangent p w) : Tangent p (v-w) := by
  constructor
  · rw [star_diff,hv.herm,hw.herm]
  · rw [mul_sub,sub_mul,sub_add_sub_comm,hv.lin,hw.lin]

theorem Tangent.sandwich (hv : Tangent p v) (hp : Projector p) : p*v*p = 0 := by
  have he := congrArg (p * ·) hv.lin
  simp only [mul_add,← mul_assoc,hp.idem] at he
  exact add_left_cancel (he.trans (add_zero _).symm)

theorem off_left (hp : Projector p) (v : A) : p * off p v = p*v - p*v*p := by
  simp only [off,mul_add,mul_sub,← mul_assoc,hp.idem,sub_self,add_zero]

theorem off_right (hp : Projector p) (v : A) : off p v * p = v*p - p*v*p := by
  simp only [off,add_mul,sub_mul,mul_assoc,hp.idem,sub_self,zero_add]

theorem off_tangent (hp : Projector p) (hv : star v = v) : Tangent p (off p v) := by
  constructor
  · simp only [off,star_add,star_diff,star_mul,hp.herm,hv,mul_assoc]
    exact add_comm _ _
  · rw [off_left hp,off_right hp]; rfl

theorem off_fixed (hp : Projector p) (hv : Tangent p v) : off p v = v := by
  rw [off,hv.sandwich hp,sub_zero,sub_zero,hv.lin]

omit [StarRing A] in
theorem off_sub (p v w : A) : off p (v-w) = off p v - off p w := by
  simp only [off,mul_sub,sub_mul]
  abel

theorem off_zero_iff (hp : Projector p) (v : A) : off p v = 0 ↔ p*v = v*p := by
  constructor
  · intro h
    have hl := off_left hp v
    have hr := off_right hp v
    rw [h,mul_zero] at hl
    rw [h,zero_mul] at hr
    exact (sub_eq_zero.mp hl.symm).trans (sub_eq_zero.mp hr.symm).symm
  · intro h
    have he : p*v*p = p*v := by rw [mul_assoc,← h,← mul_assoc,hp.idem]
    rw [off,he,← h,sub_self,add_zero]

theorem Pairing.projection (G : Pairing A B) (hp : Projector p)
    (v : A) (hw : Tangent p w) : G.g (off p v) w = G.g v w := by
  have hz : G.g (p*v*p) w = 0 := by
    rw [G.right,G.left,hp.herm,← mul_assoc,hw.sandwich hp,map_zero]
  rw [off,map_add,AddMonoidHom.add_apply,map_diff,map_diff,AddMonoidHom.sub_apply,
    AddMonoidHom.sub_apply,hz,sub_zero,sub_zero,G.left,G.right,hp.herm,← map_add,hw.lin]

theorem Pairing.normal_iff (G : Pairing A B) (hp : Projector p) (hv : star v = v) :
    (∀ w, Tangent p w → G.g v w = 0) ↔ off p v = 0 := by
  constructor
  · intro h
    apply G.separating
    rw [G.projection hp v (off_tangent hp hv)]
    exact h _ (off_tangent hp hv)
  · intro h w hw
    rw [← G.projection hp v hw,h,map_zero,AddMonoidHom.zero_apply]

theorem acceleration_iff (G : Pairing A B) (hp : Projector p) (hv : star v = v) :
    (∀ w, Tangent p w → G.g v w = 0) ↔ p*v = v*p :=
  (G.normal_iff hp hv).trans (off_zero_iff hp v)

structure FieldJet (p : A) where
  val : A
  tan : Tangent p val
  d : A → A
  herm : ∀ x, Tangent p x → star (d x) = d x
  diff : ∀ x, Tangent p x → p*d x+d x*p+(x*val+val*x) = d x

def comm (a b : A) := a*b - b*a

omit [StarRing A] in
theorem comm_prod (a b c : A) : comm a (b*c) = comm a b*c + b*comm a c := by
  simp only [comm,mul_sub,sub_mul,mul_assoc]
  abel

theorem comm_recover (hp : Projector p) (hv : Tangent p v) :
    comm (comm v p) p = v := by
  rw [comm,comm,sub_mul,mul_sub,mul_assoc v p p,← mul_assoc p v p,
    hv.sandwich hp,← mul_assoc p p v,hp.idem,sub_zero,zero_sub,sub_neg_eq_add,add_comm,hv.lin]

/-- Every tangent vector has a field jet, avoiding an extension axiom. -/
def extendJet (hp : Projector p) (hv : Tangent p v) : FieldJet p where
  val := v
  tan := hv
  d x := comm (comm x p) v
  herm x hx := by
    have h : star (comm x p) = -comm x p := by
      rw [comm,star_diff,star_mul,star_mul,hp.herm,hx.herm,neg_sub]
    change star (comm (comm x p) v) = _
    rw [comm,star_diff,star_mul,star_mul,h,hv.herm,mul_neg,neg_mul,neg_sub_neg]
  diff x hx := by
    have h := congrArg (comm (comm x p)) hv.lin
    have add : ∀ a b c : A, comm a (b+c) = comm a b + comm a c := by
      intro a b c
      rw [comm,comm,comm,mul_add,add_mul,add_sub_add_comm]
    rw [add,comm_prod,comm_prod,comm_recover hp hx] at h
    refine Eq.trans ?_ h
    abel

def nabla (X Y : FieldJet p) : A := off p (Y.d X.val)

def bracketJet (X Y : FieldJet p) : A := Y.d X.val - X.d Y.val

theorem bracket_tangent (X Y : FieldJet p) : Tangent p (bracketJet X Y) := by
  constructor
  · rw [bracketJet,star_diff,Y.herm _ X.tan,X.herm _ Y.tan]
  · have hy := Y.diff _ X.tan
    have hx := X.diff _ Y.tan
    rw [add_comm (Y.val*X.val)] at hx
    rw [bracketJet,mul_sub,sub_mul,sub_add_sub_comm]
    have hd := congrArg₂ (fun a b : A => a - b) hy hx
    simpa only [add_sub_add_right_eq_sub] using hd

structure LeviCivita (G : Pairing A B) (p : A)
    (C : FieldJet p → FieldJet p → A) : Prop where
  tangent : ∀ X Y, Tangent p (C X Y)
  torsion : ∀ X Y, C X Y - C Y X = bracketJet X Y
  metric : ∀ X Y Z, G.g (C X Y) Z.val + G.g (C X Z) Y.val =
    G.g (Y.d X.val) Z.val + G.g (Z.d X.val) Y.val

theorem nabla_lc (G : Pairing A B) (hp : Projector p) : LeviCivita G p nabla := by
  constructor
  · exact fun X Y => off_tangent hp (Y.herm _ X.tan)
  · intro X Y
    rw [nabla,nabla,← off_sub]
    exact off_fixed hp (bracket_tangent X Y)
  · intro X Y Z
    rw [nabla,nabla,G.projection hp _ Z.tan,G.projection hp _ Y.tan]

/-- Compare two connections. Symmetry and skew symmetry force the difference
to vanish, by testing it against a jet with that prescribed value. -/
theorem nabla_unique (G : Pairing A B) (hp : Projector p)
    (ht : ∀ b : B, b = -b → b = 0)
    {C : FieldJet p → FieldJet p → A} (h : LeviCivita G p C) : C = nabla := by
  let D := fun X Y => C X Y - nabla X Y
  let T := fun X Y Z : FieldJet p => G.g (D X Y) Z.val
  have H := nabla_lc G hp
  have sym : ∀ X Y Z, T X Y Z = T Y X Z := by
    intro X Y Z
    have e : D X Y = D Y X := by
      unfold D
      have hm := sub_eq_sub_iff_add_eq_add.mp ((h.torsion X Y).trans (H.torsion X Y).symm)
      apply sub_eq_sub_iff_add_eq_add.mpr
      exact hm.trans (add_comm _ _)
    unfold T
    rw [e]
  have skew : ∀ X Y Z, T X Y Z = -T X Z Y := by
    intro X Y Z
    apply eq_neg_of_add_eq_zero_left
    unfold T D
    rw [map_diff,map_diff,AddMonoidHom.sub_apply,AddMonoidHom.sub_apply,sub_add_sub_comm,
      h.metric,H.metric,sub_self]
  have vanish : ∀ X Y Z, T X Y Z = 0 := by
    intro X Y Z
    apply ht
    calc
      T X Y Z = T Y X Z := sym _ _ _
      _ = -T Y Z X := skew _ _ _
      _ = -T Z Y X := congrArg Neg.neg (sym _ _ _)
      _ = T Z X Y := by rw [skew Z Y X,neg_neg]
      _ = T X Z Y := sym _ _ _
      _ = -T X Y Z := skew _ _ _
  funext X Y
  have hd : Tangent p (D X Y) := (h.tangent X Y).sub (H.tangent X Y)
  exact sub_eq_zero.mp (G.separating _ (vanish X Y (extendJet hp hd)))

end CutLocus47.ProjectiveNoChoice

namespace CutLocus47.ProjectiveNoChoice
variable {R K ι : Type*} [CommRing R] [Ring K] [StarRing K] [Algebra R K] [Enumeration ι]
open Reciprocal
variable [Reciprocal R]
variable {x u y : ι → K} {c s r : R}

/-- The log at fixed radius uses only a row of the endpoint projector. -/
def logAt (x : ι → K) (c s r : R) (B : ι → ι → K) : ι → K :=
  r • ((recip s) • ((recip c) • row x B - c • x))

omit [Reciprocal R] in
theorem Frame.row_turn (f : Frame x u) (st : RealStar R K) (c s : R) :
    row x (P (turn x u c s)) = c • turn x u c s := by
  rw [row_P,← corr_star,f.fst,st,star_one,phase_scalar]

theorem log_turn (f : Frame x u) (st : RealStar R K) (hc : c ≠ 0) (hs : s ≠ 0) (r : R) :
    logAt x c s r (P (turn x u c s)) = r • u := by
  rw [logAt,f.row_turn st,smul_smul (recip c) c,law _ hc,one_smul,turn,add_sub_cancel_left,
    smul_smul (recip s) s,law _ hs,one_smul]

theorem turn_injective (f : Frame x u) (g : Frame x y) (st : RealStar R K)
    (hc : c ≠ 0) (hs : s ≠ 0) (e : P (turn x u c s) = P (turn x y c s)) : u = y := by
  have h := congrArg (logAt x c s (1:R)) e
  rwa [log_turn f st hc hs,log_turn g st hc hs,one_smul,one_smul] at h

/-- Decompose the aligned unit representative of an arbitrary endpoint. -/
def axis (x y : ι → K) (c s : R) : ι → K := (recip s) • (y - c • x)

omit [StarRing K] [Enumeration ι] in
theorem turn_axis (x y : ι → K) (c : R) (hs : s ≠ 0) :
    turn x (axis x y c s) c s = y := by
  rw [turn,axis,smul_smul,mul_comm s (recip s),law _ hs,one_smul,add_sub_cancel]

theorem axis_frame (st : RealStar R K) (hx : corr x x = 1) (hy : corr y y = 1)
    (hc : corr x y = c • (1:K)) (h : c*c+s*s=1) (hs : s ≠ 0) :
    Frame x (axis x y c s) := by
  have hp : corr x (axis x y c s) = 0 := by
    rw [axis,corr_scale,corr_sub,hc,corr_scale,hx,sub_self,smul_zero]
  have hr : corr (axis x y c s) x = 0 := by rw [← corr_star,hp,star_zero]
  have e : y = c • x + s • axis x y c s := (turn_axis x y c hs).symm
  have hd : corr y (axis x y c s) = s • corr (axis x y c s) (axis x y c s) := by
    rw [← corr_star]
    conv_lhs => arg 1; arg 2; rw [e]
    rw [corr_add,corr_scale,corr_scale,hr,smul_zero,zero_add,st,corr_star]
  have hc' : corr y x = c • (1:K) := by rw [← corr_star,hc,st,star_one]
  have he := hy
  conv_lhs at he => arg 2; rw [e]
  rw [corr_add,corr_scale,corr_scale,hc',hd,smul_smul,smul_smul] at he
  have he' : (c*c) • (1:K) + (s*s) • (1:K) = 1 := by rw [← add_smul,h,one_smul]
  have hd := add_left_cancel (he.trans he'.symm)
  rw [← smul_smul,← smul_smul] at hd
  exact ⟨hx,cancel_scale hs (cancel_scale hs hd),hp⟩

theorem log_inverse (st : RealStar R K) (hx : corr x x = 1) (hy : corr y y = 1)
    (ha : corr x y = c • (1:K)) (h : c*c+s*s=1) (hc : c ≠ 0) (hs : s ≠ 0) (hr : r ≠ 0) :
    P (turn x ((recip r) • logAt x c s r (P y)) c s) = P y := by
  have hf := axis_frame st hx hy ha h hs
  have hl := log_turn hf st hc hs r
  rw [turn_axis x y c hs] at hl
  rw [hl,smul_smul,law _ hr,one_smul,turn_axis x y c hs]

omit [Reciprocal R] [Enumeration ι] in
theorem P_phase (y : ι → K) (a : K) (ha : star a * a = 1) :
    P (phase a y) = P y := by
  funext i j
  simp only [P,phase,star_mul,mul_assoc]
  rw [← mul_assoc (star a) a,ha,one_mul]

omit [Reciprocal R] in
/-- At the boundary the entire fibre of unit directions is one phase orbit. -/
theorem boundary_fibre (f : Frame x u) (g : Frame x y) :
    P (turn x u (0:R) 1) = P (turn x y (0:R) 1) ↔
      ∃ b : K, star b * b = 1 ∧ y = phase b u := by
  rw [turn_cut,turn_cut]
  constructor
  · intro h
    have hh := congrArg (row y) h
    rw [row_P,row_P,g.axis] at hh
    have he : y = phase (corr u y) u := by
      funext i
      exact (one_mul _).symm.trans (congrFun hh i).symm
    have hx := congrArg (row u) h
    rw [row_P,row_P,f.axis] at hx
    have hu := congrArg (corr u) hx
    rw [corr_phase,corr_phase,f.axis,one_mul,← corr_star u y] at hu
    exact ⟨_,hu.symm,he⟩
  · rintro ⟨b,hb,rfl⟩
    exact (P_phase _ _ hb).symm

end CutLocus47.ProjectiveNoChoice

namespace CutLocus47.ProjectiveNoChoice
variable {R : Type*} [CommRing R]

/-- The extension R[i] with i² = -1 is the complex coefficient model. -/
abbrev CPlane (R : Type*) [CommRing R] := QuadraticAlgebra R (-1) 0

def skewReal [StarRing R] [TrivialStar R] (ht : ∀ a : R, a = -a → a = 0) :
    Skew R ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨0,by rw [star_zero,neg_zero]⟩
  left_inv a := Subtype.ext (ht a.val ((star_trivial a.val).symm.trans a.property)).symm
  right_inv _ := rfl

def skewComplex (ht : ∀ a : R, a = -a → a = 0) : Skew (CPlane R) ≃ R where
  toFun a := a.val.im
  invFun t := ⟨⟨0,t⟩,by
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_star,zero_mul,add_zero,QuadraticAlgebra.re_neg,neg_zero]
    · rfl⟩
  left_inv a := by
    have hh := congrArg QuadraticAlgebra.re a.property
    simp only [QuadraticAlgebra.re_star,zero_mul,add_zero,QuadraticAlgebra.re_neg] at hh
    exact Subtype.ext (QuadraticAlgebra.ext (ht _ hh).symm rfl)
  right_inv _ := rfl

def skewQuaternion (ht : ∀ a : R, a = -a → a = 0) :
    Skew (Quaternion R) ≃ (R × R × R) where
  toFun a := (a.val.imI,a.val.imJ,a.val.imK)
  invFun t := ⟨⟨0,t.1,t.2.1,t.2.2⟩,by
    apply Quaternion.ext
    · rw [Quaternion.re_star,Quaternion.re_neg,neg_zero]
    · rfl
    · rfl
    · rfl⟩
  left_inv a := by
    have hh := congrArg (fun q : Quaternion R => q.re) a.property
    change (star a.val).re = (-a.val).re at hh
    rw [Quaternion.re_star,Quaternion.re_neg] at hh
    exact Subtype.ext (Quaternion.ext _ _ (ht _ hh).symm rfl rfl rfl)
  right_inv _ := rfl

variable {ι : Type*} [Enumeration ι]

def realVertical [StarRing R] [TrivialStar R] (ht : ∀ a : R, a = -a → a = 0)
    {z : ι → R} (hz : corr z z = 1) :
    {h : ι → R // DP z h = 0} ≃ Unit := (verticalEquiv hz).symm.trans (skewReal ht)

def complexVertical (ht : ∀ a : R, a = -a → a = 0)
    {z : ι → CPlane R} (hz : corr z z = 1) :
    {h : ι → CPlane R // DP z h = 0} ≃ R := (verticalEquiv hz).symm.trans (skewComplex ht)

def quaternionVertical (ht : ∀ a : R, a = -a → a = 0)
    {z : ι → Quaternion R} (hz : corr z z = 1) :
    {h : ι → Quaternion R // DP z h = 0} ≃ (R × R × R) :=
  (verticalEquiv hz).symm.trans (skewQuaternion ht)

end CutLocus47.ProjectiveNoChoice

/-! Parameterize all polar kernel directions. This includes the zero vector.
The radial variation a is forced to vanish. -/
namespace CutLocus47.ProjectiveNoChoice
variable {R K ι : Type*} [CommRing R] [EqCases R] [Reciprocal R] [Ring K] [StarRing K] [Algebra R K] [Enumeration ι]
variable {x u : ι → K}

def PolarKernel (R : Type*) [CommRing R] [Algebra R K] (x u : ι → K) :=
  {p : R × (ι → K) // corr x p.2 = 0 ∧ star (corr u p.2) = -corr u p.2 ∧
    expVar x u p.2 (0 : R) 1 p.1 = 0}

def kernelEquiv [Nontrivial K] (R : Type*) [CommRing R] [EqCases R] [Reciprocal R] [Algebra R K] (f : Frame x u) :
    Skew K ≃ PolarKernel R x u where
  toFun b := by
    refine ⟨(0,phase b.val u),?_,?_,?_⟩
    · change corr x (phase b.val u) = 0
      rw [corr_phase,f.perp,mul_zero]
    · change star (corr u (phase b.val u)) = -corr u (phase b.val u)
      rw [corr_phase,f.axis,mul_one,b.property]
    · change expVar x u (phase b.val u) (0:R) 1 0 = 0
      rw [expVar,turn_cut,liftVar_at_cut,neg_zero,zero_smul,zero_add]
      exact DP_phase u _ b.property
  invFun v := ⟨corr u v.val.2,v.property.2.1⟩
  left_inv b := by
    apply Subtype.ext
    change corr u (phase b.val u) = b.val
    rw [corr_phase,f.axis,mul_one]
  right_inv v := by
    have hh := (cut_kernel_iff f v.property.1 v.val.1).mp v.property.2.2
    exact Subtype.ext (Prod.ext hh.1.symm hh.2.2.symm)

theorem kernel_source [Nontrivial K] (f : Frame x u) (r : R) (b : Skew K) :
    let v := (kernelEquiv R f b).val
    sourceVar u v.2 r v.1 = r • phase b.val u := by
  change (0:R) • u + r • phase b.val u = _
  rw [zero_smul,zero_add]

omit [EqCases R] in
theorem kernel_source_injective [Nontrivial K] (f : Frame x u)
    {r : R} (hr : r ≠ 0) {b d : Skew K} (he : r • phase b.val u = r • phase d.val u) : b = d :=
  Subtype.ext (phase_inj f.axis (cancel_scale hr he))

def realCutCoordinates [Nontrivial R] [StarRing R] [TrivialStar R] (ht : ∀ a : R, a = -a → a = 0)
    {z v : ι → R} (f : Frame z v) : PolarKernel R z v ≃ Unit :=
  (kernelEquiv R f).symm.trans (skewReal ht)

def complexCutCoordinates [Nontrivial R] (ht : ∀ a : R, a = -a → a = 0)
    {z v : ι → CPlane R} (f : Frame z v) : PolarKernel R z v ≃ R :=
  (kernelEquiv R f).symm.trans (skewComplex ht)

def quaternionCutCoordinates [Nontrivial R] (ht : ∀ a : R, a = -a → a = 0)
    {z v : ι → Quaternion R} (f : Frame z v) : PolarKernel R z v ≃ (R × R × R) := by
  let : Nontrivial (Quaternion R) := ⟨0,1,fun h => zero_ne_one (α := R) (congrArg (fun q : Quaternion R => q.re) h)⟩
  exact (kernelEquiv R f).symm.trans (skewQuaternion ht)

end CutLocus47.ProjectiveNoChoice

/-! Transfer from scalar angle identities. No choice of a tangent direction
at a general endpoint is required to define the first cut relation. -/
namespace CutLocus47.ProjectiveNoChoice
variable {R K ι : Type*} [CommRing R] [ScalarOrder R] [Ring K] [StarRing K] [Algebra R K] [Enumeration ι]

structure Angle (R K : Type*) [CommRing R] [ScalarOrder R] [Ring K] [Algebra R K] where
  C : R → R
  S : R → R
  L : R
  read : K → R
  unit : ∀ t, C t * C t + S t * S t = 1
  c0 : C 0 = 1
  s0 : S 0 = 0
  cL : C L = 0
  sL : S L = 1
  pos : 0 < L
  folded : ∀ t, 0 ≤ t → t ≤ L → read (C t • (1:K)) = t
  bound : ∀ t, read (C t • (1:K)) ≤ L
  zero : ∀ a, read a = L ↔ a = 0

def ray (g : Angle R K) (x u : ι → K) (t : R) := turn x u (g.C t) (g.S t)

def First (g : Angle R K) (x u : ι → K) (T : R) : Prop :=
  0 < T ∧ (∀ t, 0 ≤ t → t ≤ T → g.read (corr x (ray g x u t)) = t) ∧
  ∀ t, T < t → g.read (corr x (ray g x u t)) < t

def Cut (g : Angle R K) (x y : ι → K) : Prop :=
  ∃ (u : ι → K) (T : R), Frame x u ∧ First g x u T ∧ P (ray g x u T) = P y

variable (g : Angle R K) {x u y : ι → K}

omit [StarRing K] [Enumeration ι] in
theorem ray_start (x u : ι → K) : ray g x u 0 = x := by
  rw [ray,turn,g.c0,g.s0,one_smul,zero_smul,add_zero]

theorem ray_unit (f : Frame x u) (st : RealStar R K) (t : R) :
    corr (ray g x u t) (ray g x u t) = 1 := f.unit st (g.unit t)

omit [StarRing K] [Enumeration ι] in
theorem ray_limit (x u : ι → K) : ray g x u g.L = u := by
  rw [ray,g.cL,g.sL,turn_cut]

theorem first_iff (f : Frame x u) (T : R) : First g x u T ↔ T = g.L := by
  have hc : ∀ t, corr x (ray g x u t) = g.C t • (1:K) := fun _ => f.fst _ _
  constructor
  · rintro ⟨ht,he,hs⟩
    have hh := he T ht.le le_rfl
    rw [hc] at hh
    have hl := hh.symm.trans_le (g.bound T)
    exact le_antisymm hl (noGt (fun h => by
      have hk := hs g.L h
      rw [hc,g.folded _ g.pos.le le_rfl] at hk
      exact lt_irrefl _ hk))
  · rintro rfl
    refine ⟨g.pos,?_,?_⟩
    · intro t ht hb
      rw [hc]
      exact g.folded t ht hb
    · intro t ht
      rw [hc]
      exact (g.bound t).trans_lt ht

theorem cut_iff (hx : corr x x = 1) (hy : corr y y = 1) :
    Cut g x y ↔ corr x y = 0 := by
  constructor
  · rintro ⟨u,T,f,h,e⟩
    rw [(first_iff g f T).mp h,ray_limit] at e
    have hr := congrArg (row y) e
    rw [row_P,row_P,hy] at hr
    have hd := congrArg (corr x) hr
    rw [corr_phase,corr_phase,f.perp,mul_zero,one_mul] at hd
    exact hd.symm
  · intro h
    have f : Frame x y := ⟨hx,hy,h⟩
    exact ⟨y,g.L,f,(first_iff g f _).mpr rfl,congrArg P (ray_limit g x y)⟩

theorem cut_level (hx : corr x x = 1) (hy : corr y y = 1) :
    Cut g x y ↔ g.read (corr x y) = g.L :=
  (cut_iff g hx hy).trans (g.zero _).symm

end CutLocus47.ProjectiveNoChoice

namespace CutLocus47.ProjectiveNoChoice
open Filter Topology
variable {R : Type*} [CommRing R] [TopologicalSpace R]
variable {E : Type*} [AddCommGroup E] [Module R E] [TopologicalSpace E]

/-- Every neighbourhood of zero has another point. -/
class ClusterZero (R : Type*) [Zero R] [TopologicalSpace R] : Prop where
  point : ∀ s ∈ 𝓝 (0:R), ∃ t ∈ s, t ≠ (0:R)

/-- Neighbourhood form of Hausdorff separation. -/
class Separated (E : Type*) [TopologicalSpace E] : Prop where
  eq : ∀ x y : E, (∀ U ∈ 𝓝 x, ∀ V ∈ 𝓝 y, ∃ z, z ∈ U ∧ z ∈ V) → x = y

variable [Reciprocal R]

theorem Slope.unique [Separated E] [ClusterZero R]
    {f : R → E} {v w : E} (hv : Slope f v) (hw : Slope f w) : v = w := by
  obtain ⟨d,hd,rfl,h⟩ := hv
  obtain ⟨e,he,rfl,k⟩ := hw
  apply Separated.eq
  intro U hU V hV
  obtain ⟨t,⟨ht,hu⟩,hne⟩ := ClusterZero.point _ (inter_mem (hd hU) (he hV))
  have hh : d t = e t := cancel_scale hne (add_left_cancel ((h t).symm.trans (k t)))
  exact ⟨d t,ht,hh.symm ▸ (show e t ∈ V from hu)⟩

omit [Reciprocal R] in
theorem Slope.chain [PathActions R R] [PathActions R E]
    {f : R → E} {g : R → R} {v : E} {b : R}
    (hf : Slope (fun t => f (g 0 + t)) v) (hg : Slope g b) :
    Slope (fun t => f (g t)) (b • v) := by
  obtain ⟨d,hd,rfl,h⟩ := hf
  obtain ⟨e,he,rfl,k⟩ := hg
  have hk : ContinuousAt (fun t => d (t * e t)) 0 := by
    have ha : ContinuousAt (fun t => t * e t) 0 := PathActions.scale self_cont he
    have hb : ContinuousAt d ((fun t => t * e t) 0) := by simpa only [zero_mul] using hd
    exact ContinuousAt.comp (f := fun t => t * e t) hb ha
  refine ⟨fun t => e t • d (t * e t),PathActions.scale he hk,by simp only [zero_mul],?_⟩
  intro t
  change f (g t) = f (g 0) + t • e t • d (t*e t)
  rw [k t,smul_eq_mul,← mul_smul]
  simpa only [add_zero] using h (t*e t)

variable {K ι : Type*} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]

omit [StarRing K] in
theorem matrix_slope_unique [Separated K] [ClusterZero R]
    {A : R → ι → ι → K} {D E : ι → ι → K}
    (h : MatrixSlope A D) (g : MatrixSlope A E) : D = E := by
  funext i j
  exact (h i j).unique (g i j)

variable [Enumeration ι] [ScalarOrder R] [PathActions R R] [PathProduct R K]
  [PathActions R K] [ContinuousStar K]

/-- Only one-dimensional differential identities are needed. -/
structure TrigSlopes (g : Angle R K) : Prop where
  cos : ∀ t, Slope (fun h => g.C (t+h)) (-g.S t)
  sin : ∀ t, Slope (fun h => g.S (t+h)) (g.C t)

omit [Reciprocal R] [Enumeration ι] in
theorem differential (g : Angle R K) (dg : TrigSlopes g) (st : RealStar R K)
    (x : ι → K) {y : R → ι → K} {k : ι → K}
    {ρ : R → R} {a : R} (hy : RowSlope y k) (hr : Slope ρ a) :
    RowSlope (fun t => ρ t • y t) (sourceVar (y 0) k (ρ 0) a) ∧
    MatrixSlope (fun t => P (ray g x (y t) (ρ t)))
      (expVar x (y 0) k (g.C (ρ 0)) (g.S (ρ 0)) a) := by
  have hc := Slope.chain (f := g.C) (dg.cos (ρ 0)) hr
  have hs := Slope.chain (f := g.S) (dg.sin (ρ 0)) hr
  rw [smul_eq_mul,mul_neg] at hc
  rw [smul_eq_mul] at hs
  exact d_exp_polar st x hy hr hc hs

/-- Zero output derivative at first cut, for every differentiable polar variation. -/
theorem cut_stationary_iff [Nontrivial K] [Separated K] [ClusterZero R]
    (g : Angle R K) (dg : TrigSlopes g) (st : RealStar R K)
    {x : ι → K} {y : R → ι → K} {k : ι → K} {ρ : R → R} {a : R}
    (f : Frame x (y 0)) (hk : corr x k = 0)
    (hy : RowSlope y k) (hr : Slope ρ a) (h0 : ρ 0 = g.L) :
    MatrixSlope (fun t => P (ray g x (y t) (ρ t))) 0 ↔
      a = 0 ∧ star (corr (y 0) k) = -corr (y 0) k ∧ k = phase (corr (y 0) k) (y 0) := by
  have hd := (differential g dg st x hy hr).2
  rw [h0,g.cL,g.sL] at hd
  rw [← cut_kernel_iff f hk a]
  constructor
  · intro h
    exact matrix_slope_unique hd h
  · intro h
    rw [h] at hd
    exact hd

end CutLocus47.ProjectiveNoChoice

namespace CutLocus47.ProjectiveNoChoice
variable {K ι : Type*} [Ring K] [StarRing K] [Enumeration ι]

def prod (A B : ι → ι → K) (i j : ι) := total (fun k => A i k * B k j)

def acceleration (z w : ι → K) := (P w - P z) + (P w - P z)

theorem product_orthogonal {z w : ι → K} (h : corr w z = 0) : prod (P z) (P w) = 0 := by
  funext i j
  have he : prod (P z) (P w) i j = star (z i) * corr w z * w j := by
    simp only [prod,P,corr,total_mul,mul_total,mul_assoc]
  rw [he,h,mul_zero,zero_mul]
  rfl

theorem acceleration_commutes {z w : ι → K} (h : corr w z = 0) :
    prod (P z) (acceleration z w) = prod (acceleration z w) (P z) := by
  have h' : corr z w = 0 := by rw [← corr_star,h,star_zero]
  have hl := product_orthogonal h
  have hr := product_orthogonal h'
  funext i j
  have e : prod (P z) (P w) i j = prod (P w) (P z) i j := by rw [hl,hr]
  simp only [prod,acceleration,Pi.add_apply,Pi.sub_apply,mul_add,add_mul,mul_sub,sub_mul,
    total_add,total_sub]
  unfold prod at e
  rw [e]

variable {R : Type*} [CommRing R] [TopologicalSpace R] [Algebra R K] [TopologicalSpace K]
  [PathProduct R K] [PathActions R K] [ContinuousStar K]

omit [Enumeration ι] in
theorem d_velocity (st : RealStar R K) {z w : R → ι → K}
    (hz : RowSlope z (w 0)) (hw : RowSlope w (-(z 0))) :
    MatrixSlope (fun t => DP (z t) (w t)) (acceleration (z 0) (w 0)) := by
  intro i j
  have hd := (((hz i).conjugate st).product (hw j)).add
    (((hw i).conjugate st).product (hz j))
  change Slope (fun t => star (z t i) * w t j + star (w t i) * z t j) _
  refine Eq.mp (congrArg (Slope (fun t => star (z t i) * w t j + star (w t i) * z t j)) ?_) hd
  simp only [acceleration,P,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,star_neg,neg_mul,mul_neg]
  abel

variable [ScalarOrder R] [PathActions R R]
variable (g : Angle R K) (dg : TrigSlopes g) (st : RealStar R K)

def tangentRay (x u : ι → K) (t : R) := turn x u (-g.S t) (g.C t)

include dg in
omit [StarRing K] [Enumeration ι] [PathProduct R K] [ContinuousStar K] [PathActions R R] in
theorem d_ray (x u : ι → K) (t : R) :
    RowSlope (fun h => ray g x u (t+h)) (tangentRay g x u t) := by
  intro i
  have h := ((dg.cos t).scale (slope_const R (x i))).add
    ((dg.sin t).scale (slope_const R (u i)))
  simpa only [smul_zero,add_zero] using! h

include dg in
omit [StarRing K] [Enumeration ι] [PathProduct R K] [ContinuousStar K] in
theorem d_tangentRay (x u : ι → K) (t : R) :
    RowSlope (fun h => tangentRay g x u (t+h)) (-(ray g x u t)) := by
  have hs : Slope (fun h => -g.S (t+h)) (-g.C t) := by
    simpa only [zero_smul,zero_add,neg_one_smul] using (slope_const R (-1:R)).scale (dg.sin t)
  intro i
  have hh := (hs.scale (slope_const R (x i))).add ((dg.cos t).scale (slope_const R (u i)))
  simpa only [neg_smul,smul_zero,add_zero,← neg_add,Pi.neg_apply,ray,turn,Pi.add_apply,
    Pi.smul_apply,tangentRay] using hh

include st dg in
theorem ray_equation {x u : ι → K} (f : Frame x u) (t : R) :
    let z := fun h => ray g x u (t+h)
    let w := fun h => tangentRay g x u (t+h)
    MatrixSlope (fun h => P (z h)) (DP (z 0) (w 0)) ∧
    MatrixSlope (fun h => DP (z h) (w h)) (acceleration (z 0) (w 0)) ∧
    prod (P (z 0)) (acceleration (z 0) (w 0)) =
      prod (acceleration (z 0) (w 0)) (P (z 0)) := by
  let z := fun h => ray g x u (t+h)
  let w := fun h => tangentRay g x u (t+h)
  have hz : RowSlope z (w 0) := by simpa only [z,w,add_zero] using d_ray g dg x u t
  have hw : RowSlope w (-(z 0)) := by simpa only [z,w,add_zero] using d_tangentRay g dg x u t
  refine ⟨d_project st hz,d_velocity st hz hw,acceleration_commutes ?_⟩
  change corr (turn x u (-g.S (t+0)) (g.C (t+0))) (turn x u (g.C (t+0)) (g.S (t+0))) = 0
  rw [f.dot st,mul_neg,mul_comm (g.S (t+0)),neg_add_cancel,zero_smul]

end CutLocus47.ProjectiveNoChoice

/-! Uniqueness of geodesics on the whole parameter line. The one-variable
input is the zero-derivative criterion for scalar functions. -/
namespace CutLocus47.ProjectiveNoChoice
variable {R A : Type*} [CommRing R] [TopologicalSpace R]
  [Ring A] [Algebra R A] [TopologicalSpace A]

def Derives (f v : R → A) : Prop := ∀ t, Slope (fun h => f (t+h)) (v t)

def ScalarConstancy (R : Type*) [CommRing R] [TopologicalSpace R] : Prop :=
  ∀ f : R → R, Derives f (fun _ => 0) → ∀ t, f t = f 0

variable [PathActions R A] [PathActions R R] [PathProduct R A]
  {f g v w : R → A}

omit [PathActions R R] [PathProduct R A] in
theorem Slope.diff {a b : A} (hf : Slope f a) (hg : Slope g b) :
    Slope (fun t => f t - g t) (a-b) := by
  have hh := hf.add ((slope_const R (-1:R)).scale hg)
  simpa only [zero_smul,zero_add,neg_one_smul,sub_eq_add_neg] using hh

omit [PathActions R R] [PathProduct R A] in
theorem Derives.diff (hf : Derives f v) (hg : Derives g w) :
    Derives (fun t => f t - g t) (fun t => v t - w t) :=
  fun t => (hf t).diff (hg t)

omit [PathActions R R] in
theorem Derives.prod (hf : Derives f v) (hg : Derives g w) :
    Derives (fun t => f t * g t) (fun t => v t * g t + f t * w t) := by
  intro t
  simpa only [add_zero] using (hf t).product (hg t)

variable [StarRing A]

structure PairLaws (G : Pairing A R) : Prop where
  scale : ∀ (r : R) x y, G.g (r • x) y = r * G.g x y
  cont : ∀ {d e : R → A}, ContinuousAt d 0 → ContinuousAt e 0 →
    ContinuousAt (fun h => G.g (d h) (e h)) 0

variable {G : Pairing A R}

omit [PathProduct R A] in
theorem PairLaws.slope (H : PairLaws G) {a b : A} (hf : Slope f a) (hg : Slope g b) :
    Slope (fun t => G.g (f t) (g t)) (G.g a (g 0) + G.g (f 0) b) := by
  have hc := hg.cont
  obtain ⟨d,hd,rfl,h⟩ := hf
  obtain ⟨e,he,rfl,k⟩ := hg
  refine ⟨fun t => G.g (d t) (g t) + G.g (f 0) (e t),
    PathActions.plus (H.cont hd hc) (H.cont const_cont he),rfl,?_⟩
  intro t
  change G.g (f t) (g t) = G.g (f 0) (g 0) + t • (G.g (d t) (g t) + G.g (f 0) (e t))
  have hr : G.g (f 0) (t • e t) = t * G.g (f 0) (e t) := by
    rw [G.symm,H.scale,G.symm (e t)]
  rw [h t,map_add,AddMonoidHom.add_apply,H.scale,smul_eq_mul,mul_add,
    ← add_assoc,add_right_comm,← hr,← map_add,← k t]

omit [PathProduct R A] in
theorem PairLaws.derives (H : PairLaws G) (hf : Derives f v) (hg : Derives g w) :
    Derives (fun t => G.g (f t) (g t)) (fun t => G.g (v t) (g t) + G.g (f t) (w t)) := by
  intro t
  simpa only [add_zero] using H.slope (hf t) (hg t)

omit [PathProduct R A] in
theorem PairLaws.constant (H : PairLaws G) (mvt : ScalarConstancy R)
    (hf : Derives f (fun _ => 0)) (t : R) : f t = f 0 := by
  let z := f t - f 0
  have hz : Derives (fun _ : R => z) (fun _ => 0) := fun _ => slope_const R _
  have hh := H.derives hf hz
  simp only [map_zero,AddMonoidHom.zero_apply,add_zero] at hh
  apply sub_eq_zero.mp
  apply G.separating
  change G.g (f t - f 0) z = 0
  rw [map_diff G.g,AddMonoidHom.sub_apply]
  exact sub_eq_zero.mpr (mvt _ hh t)

structure Solution (p v j : R → A) : Prop where
  base : ∀ t, Projector (p t)
  tan : ∀ t, Tangent (p t) (v t)
  vel : Derives p v
  acc : Derives v j
  normal : ∀ t, p t * j t = j t * p t

variable {p q j k : R → A}

omit [PathActions R R] in
theorem Solution.momentum (sol : Solution p v j) :
    Derives (fun t => comm (v t) (p t)) (fun _ => 0) := by
  intro t
  have h := ((sol.acc.prod sol.vel).diff (sol.vel.prod sol.acc)) t
  dsimp only at h
  rw [sol.normal t,add_comm (v t * v t),sub_self] at h
  exact h

theorem Solution.evolution (H : PairLaws G) (mvt : ScalarConstancy R)
    (sol : Solution p v j) (t : R) : v t = comm (comm (v 0) (p 0)) (p t) := by
  have h := H.constant mvt sol.momentum t
  change comm (v t) (p t) = comm (v 0) (p 0) at h
  rw [← h,comm_recover (sol.base t) (sol.tan t)]

omit [TopologicalSpace R] [Algebra R A] [TopologicalSpace A] [PathActions R A] [PathActions R R] [PathProduct R A] in
theorem Pairing.skew_comm (G : Pairing A R) {m : A} (hm : star m = -m) (z : A) :
    G.g (comm m z) z + G.g z (comm m z) = 0 := by
  rw [comm,map_diff,AddMonoidHom.sub_apply,map_diff,G.left,G.right z m,hm,neg_mul,mul_neg,
    map_neg,map_neg]
  abel

theorem solution_unique (H : PairLaws G) (mvt : ScalarConstancy R)
    (s : Solution p v j) (b : Solution q w k) (h : p 0 = q 0) (e : v 0 = w 0) :
    p = q := by
  let m := comm (v 0) (p 0)
  have hm : star m = -m := by
    rw [show m = comm (v 0) (p 0) from rfl,comm,star_diff,star_mul,star_mul,
      (s.base 0).herm,(s.tan 0).herm,neg_sub]
  let z := fun t => p t - q t
  have hz : Derives z (fun t => comm m (z t)) := by
    intro t
    have hh := (s.vel.diff b.vel) t
    dsimp only at hh
    rw [Solution.evolution H mvt s t,Solution.evolution H mvt b t,← h,← e] at hh
    have he : comm m (p t - q t) = comm m (p t) - comm m (q t) := by
      rw [comm,comm,comm,mul_sub,sub_mul,sub_sub_sub_comm]
    change Slope (fun h => z (t+h)) (comm m (z t))
    rw [show z t = p t - q t from rfl,he]
    exact hh
  have hd : Derives (fun t => G.g (z t) (z t)) (fun _ => 0) := by
    intro t
    have hh := (H.derives hz hz) t
    dsimp only at hh
    rw [G.skew_comm hm] at hh
    exact hh
  funext t
  apply sub_eq_zero.mp
  apply G.separating
  have hh := mvt _ hd t
  have hz0 : z 0 = 0 := sub_eq_zero.mpr h
  simpa only [hz0,map_zero,AddMonoidHom.zero_apply] using! hh

end CutLocus47.ProjectiveNoChoice

/-! Time-one characterization. The ambient matrix representation only has to
respect matrix products, conjugate symmetry and coordinatewise derivatives. -/
namespace CutLocus47.ProjectiveNoChoice
variable {R A : Type*} [CommRing R] [TopologicalSpace R]
  [Ring A] [Algebra R A] [TopologicalSpace A]
  [PathActions R R] [PathActions R A]

theorem Derives.speed {p v : R → A} (h : Derives p v) (r : R) :
    Derives (fun t => p (r*t)) (fun t => r • v (r*t)) := by
  intro t
  have hr : Slope (fun s => r * (t+s)) r := by
    refine ⟨fun _ => r,const_cont,rfl,?_⟩
    intro s
    simp only [mul_add,add_zero,smul_eq_mul,mul_comm s r]
  apply Slope.chain (f := p) _ hr
  simpa only [add_zero] using h (r*t)

omit [PathActions R R] in
theorem Derives.constScale {p v : R → A} (h : Derives p v) (r : R) :
    Derives (fun t => r • p t) (fun t => r • v t) := by
  intro t
  simpa only [zero_smul,zero_add] using (slope_const R r).scale (h t)

variable [StarRing A]

theorem Solution.speed {p v j : R → A} (st : RealStar R A) (s : Solution p v j) (r : R) :
    Solution (fun t => p (r*t)) (fun t => r • v (r*t)) (fun t => r • r • j (r*t)) := by
  refine ⟨fun t => s.base _,?_,s.vel.speed r,(s.acc.speed r).constScale r,?_⟩
  · intro t
    have hv := s.tan (r*t)
    constructor
    · rw [st,hv.herm]
    · rw [mul_smul_comm,smul_mul_assoc,← smul_add,hv.lin]
  · intro t
    simp only [smul_mul_assoc,mul_smul_comm,s.normal]

def Exp (R : Type*) [CommRing R] [TopologicalSpace R] [Algebra R A] (p d q : A) : Prop :=
  ∃ x v j : R → A, Solution x v j ∧ x 0 = p ∧ v 0 = d ∧ x 1 = q

variable [PathProduct R A] {G : Pairing A R}

theorem time_one (H : PairLaws G) (mvt : ScalarConstancy R) (st : RealStar R A)
    {p v j : R → A} (s : Solution p v j) (r : R) (q : A) :
    Exp R (p 0) (r • v 0) q ↔ p r = q := by
  have h := s.speed st r
  constructor
  · rintro ⟨a,b,c,ha,h₀,h₁,hq⟩
    have he := solution_unique H mvt h ha (by simpa only [mul_zero] using h₀.symm)
      (by simpa only [mul_zero] using h₁.symm)
    have ht := congrFun he 1
    simpa only [mul_one,hq] using ht
  · intro e
    exact ⟨_,_,_,h,by simp only [mul_zero],by simp only [mul_zero],by simpa only [mul_one] using e⟩

variable {K ι : Type*} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K] [Enumeration ι]

structure Coordinates (R K ι A : Type*) [CommRing R] [TopologicalSpace R]
    [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K] [Enumeration ι]
    [Ring A] [StarRing A] [Algebra R A] [TopologicalSpace A] where
  put : (ι → ι → K) → A
  inj : Function.Injective put
  mult : ∀ B D, put (prod B D) = put B * put D
  herm : ∀ B, (∀ i j, star (B j i) = B i j) → star (put B) = put B
  slope : ∀ {f : R → ι → ι → K} {v}, MatrixSlope f v → Slope (fun h => put (f h)) (put v)

omit [TopologicalSpace K] in
theorem prod_idem {x : ι → K} (hx : corr x x = 1) : prod (P x) (P x) = P x := by
  funext i j
  have e : prod (P x) (P x) i j = star (x i) * corr x x * x j := by
    simp only [prod,P,corr,total_mul,mul_total,mul_assoc]
  rw [e,hx,mul_one]
  rfl

variable (M : Coordinates R K ι A)

omit [PathActions R R] [PathActions R A] [PathProduct R A] in
theorem Coordinates.projector {x : ι → K} (hx : corr x x = 1) : Projector (M.put (P x)) := by
  constructor
  · exact M.herm _ (fun i j => by simp only [P,star_mul,star_star])
  · rw [← M.mult,prod_idem hx]

variable [ScalarOrder R] [Reciprocal R] [ClusterZero R] [Separated A]
  [PathProduct R K] [PathActions R K] [ContinuousStar K]
  (g : Angle R K) (dg : TrigSlopes g) (st : RealStar R K)

def line (x u : ι → K) (t : R) := M.put (P (ray g x u t))
def speedVec (x u : ι → K) (t : R) := M.put (DP (ray g x u t) (tangentRay g x u t))
def accelVec (x u : ι → K) (t : R) := M.put (acceleration (ray g x u t) (tangentRay g x u t))

include dg st in
theorem line_solution {x u : ι → K} (f : Frame x u) :
    Solution (line M g x u) (speedVec M g x u) (accelVec M g x u) := by
  have hp := fun t => M.projector (ray_unit g f st t)
  have he := fun t => ray_equation g dg st f t
  simp only [add_zero] at he
  have hv : Derives (line M g x u) (speedVec M g x u) := fun t => M.slope (he t).1
  refine ⟨hp,?_,hv,fun t => M.slope (he t).2.1,?_⟩
  · intro t
    constructor
    · exact M.herm _ (fun i j => by simp only [DP,star_add,star_mul,star_star]; exact add_comm _ _)
    · have h := (hv.prod hv) t
      have hi : ∀ t, line M g x u t * line M g x u t = line M g x u t := fun t => (hp t).idem
      simp only [hi] at h
      rw [add_comm]
      exact h.unique (hv t)
  · intro t
    unfold line accelVec
    rw [← M.mult,← M.mult,(he t).2.2]

include dg st in
theorem exp_iff (H : PairLaws G) (mvt : ScalarConstancy R) (sa : RealStar R A)
    {x u : ι → K} (f : Frame x u) (r : R) (q : A) :
    Exp R (M.put (P x)) (r • M.put (DP x u)) q ↔ M.put (P (ray g x u r)) = q := by
  have h := time_one H mvt sa (line_solution M g dg st f) r q
  have ht : tangentRay g x u 0 = u := by rw [tangentRay,g.s0,g.c0,neg_zero,turn_cut]
  simpa only [line,speedVec,ray_start,ht] using h

end CutLocus47.ProjectiveNoChoice

/-! Linear coordinates on the actual source variations in the polar kernel. -/
namespace CutLocus47.ProjectiveNoChoice
variable {R K ι : Type*} [CommRing R] [Ring K] [StarRing K] [Algebra R K] [Enumeration ι]
  {x u : ι → K}

def KernelVector (x u : ι → K) (r : R) (h : ι → K) : Prop :=
  ∃ p : PolarKernel R x u, sourceVar u p.val.2 r p.val.1 = h

structure LinearParameters (x u : ι → K) (r : R) (V : Type*) [Add V] [SMul R V] where
  param : V → ι → K
  injective : Function.Injective param
  range : ∀ h, KernelVector x u r h ↔ ∃ z, param z = h
  add : ∀ a b, param (a+b) = param a + param b
  scale : ∀ t : R, ∀ b, param (t • b) = t • param b

variable [EqCases R] [Reciprocal R]

theorem kernel_vector_iff [Nontrivial K] (f : Frame x u) (r : R) (h : ι → K) :
    KernelVector x u r h ↔ ∃ b : Skew K, r • phase b.val u = h := by
  constructor
  · rintro ⟨p,hp⟩
    let b := (kernelEquiv R f).symm p
    have e := kernel_source f r b
    have he : kernelEquiv R f b = p := (kernelEquiv R f).apply_symm_apply p
    rw [he] at e
    exact ⟨b,e.symm.trans hp⟩
  · rintro ⟨b,rfl⟩
    exact ⟨kernelEquiv R f b,kernel_source f r b⟩

def linearParameters [Nontrivial K] (f : Frame x u) {r : R} (hr : r ≠ 0)
    {V : Type*} [Add V] [SMul R V] (e : Skew K ≃ V)
    (ha : ∀ a b, (e.symm (a+b)).val = (e.symm a).val + (e.symm b).val)
    (hs : ∀ t : R, ∀ b, (e.symm (t • b)).val = t • (e.symm b).val) :
    LinearParameters x u r V where
  param a := r • phase (e.symm a).val u
  injective := fun _ _ h => e.symm.injective (kernel_source_injective f hr h)
  range h := by
    rw [kernel_vector_iff f]
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨e b,by simpa only [e.symm_apply_apply] using hb⟩
    · rintro ⟨a,ha'⟩
      exact ⟨e.symm a,ha'⟩
  add a b := by
    funext j
    simp only [Pi.smul_apply,Pi.add_apply,phase,ha,add_mul,smul_add]
  scale t b := by
    funext j
    simp only [Pi.smul_apply,phase,hs,smul_mul_assoc]
    exact smul_comm _ _ _

variable [Nontrivial R] (ht : ∀ a : R, a = -a → a = 0)

include ht in
theorem real_kernel_zero [StarRing R] [TrivialStar R] {z w : ι → R} (f : Frame z w)
    (r : R) (h : ι → R) : KernelVector z w r h ↔ h = 0 := by
  rw [kernel_vector_iff f]
  constructor
  · rintro ⟨b,rfl⟩
    have e := ht b.val ((star_trivial b.val).symm.trans b.property)
    funext i
    simp only [Pi.smul_apply,phase,e,zero_mul,smul_zero,Pi.zero_apply]
  · rintro rfl
    refine ⟨⟨0,by rw [star_zero,neg_zero]⟩,?_⟩
    funext i
    exact (congrArg (r • ·) (zero_mul (w i))).trans (smul_zero r)

def complex_kernel (ht : ∀ a : R, a = -a → a = 0)
    {z w : ι → CPlane R} (f : Frame z w) {r : R} (hr : r ≠ 0) :
    LinearParameters z w r R := by
  apply linearParameters f hr (skewComplex ht)
  · intro a b
    exact QuadraticAlgebra.ext (zero_add (0:R)).symm rfl
  · intro t b
    exact QuadraticAlgebra.ext (smul_zero t : t • (0:R) = 0).symm rfl

def quaternion_kernel (ht : ∀ a : R, a = -a → a = 0)
    {z w : ι → Quaternion R} (f : Frame z w) {r : R} (hr : r ≠ 0) :
    LinearParameters z w r (R × R × R) := by
  let : Nontrivial (Quaternion R) := ⟨0,1,fun h => zero_ne_one (α := R) (congrArg (fun q : Quaternion R => q.re) h)⟩
  apply linearParameters f hr (skewQuaternion ht)
  · intro a b
    exact Quaternion.ext _ _ (zero_add (0:R)).symm rfl rfl rfl
  · intro t b
    exact Quaternion.ext _ _ (smul_zero t : t • (0:R) = 0).symm rfl rfl rfl

end CutLocus47.ProjectiveNoChoice

/-! Recovering the shortest velocity from an arbitrary endpoint. -/
namespace CutLocus47.ProjectiveNoChoice
open Reciprocal
variable {R K ι : Type*} [CommRing R] [Ring K] [StarRing K] [Algebra R K] [Enumeration ι]
  {x y u : ι → K}

theorem corr_self_phase (hy : corr y y = 1) (a : K) :
    corr (phase a y) (phase a y) = a * star a := by
  rw [corr_phase,← corr_star y (phase a y),corr_phase,hy,mul_one]

theorem same_angle_square (x : ι → K) (e : P y = P u) :
    star (corr x y) * corr x y = star (corr x u) * corr x u := by
  have hh := congrArg (fun A => corr x (row x A)) e
  simpa only [row_P,corr_phase,corr_star] using hh

theorem unit_aligned_eq (definite : ∀ z : ι → K, corr z z = 0 → z = 0)
    (hx : corr x x = 1) (hy : corr y y = 1) (he : corr x y = 1) : y = x := by
  apply sub_eq_zero.mp
  apply definite
  have h : corr y x = 1 := by rw [← corr_star,he,star_one]
  rw [corr_sub,← corr_star y (y-x),← corr_star x (y-x),corr_sub,corr_sub,
    hx,hy,he,h,sub_self]

variable [Reciprocal R]

theorem align (st : RealStar R K) (hy : corr y y = 1) {c : R} (hc : c ≠ 0)
    (hn : star (corr x y) * corr x y = (c*c) • (1:K))
    (hr : corr x y * star (corr x y) = (c*c) • (1:K)) :
    ∃ z, P z = P y ∧ corr z z = 1 ∧ corr x z = c • (1:K) := by
  let a := corr x y
  let b := recip c • star a
  have h : recip c • ((c*c) • (1:K)) = c • (1:K) := by
    rw [smul_smul,← mul_assoc,law _ hc,one_mul]
  have h₁ : b * star b = 1 := by
    unfold b a
    rw [st,star_star,smul_mul_assoc,mul_smul_comm,hn,h,smul_smul,law _ hc,one_smul]
  have h₂ : star b * b = 1 := by
    unfold b a
    rw [st,star_star,smul_mul_assoc,mul_smul_comm,hr,h,smul_smul,law _ hc,one_smul]
  refine ⟨phase b y,P_phase _ _ h₂,(corr_self_phase hy b).trans h₁,?_⟩
  rw [corr_phase,show b = recip c • star (corr x y) from rfl,smul_mul_assoc,hn,h]

variable [ScalarOrder R]

/-- Scalar normalizations for the angle on a unit sphere. -/
structure AngleNorm (g : Angle R K) (ι : Type*) [Enumeration ι] : Prop where
  range : ∀ x y : ι → K, corr x x = 1 → corr y y = 1 →
    0 ≤ g.read (corr x y) ∧ g.read (corr x y) ≤ g.L
  square : ∀ x y : ι → K, corr x x = 1 → corr y y = 1 →
    let a := corr x y
    let c := g.C (g.read a)
    star a * a = (c*c) • (1:K) ∧ a * star a = (c*c) • (1:K)
  invariant : ∀ a b, star a * a = star b * b → g.read a = g.read b
  sin_ne : ∀ t, 0 < t → t ≤ g.L → g.S t ≠ 0

def Short (g : Angle R K) (x y v : ι → K) : Prop :=
  (v = 0 ∧ P x = P y) ∨ ∃ u t, Frame x u ∧ 0 < t ∧ t ≤ g.L ∧
    v = t • u ∧ P (ray g x u t) = P y

def logRow (g : Angle R K) (x y : ι → K) : ι → K :=
  let t := g.read (corr x y)
  logAt x (g.C t) (g.S t) t (P y)

variable {g : Angle R K} {v : ι → K}

omit [Reciprocal R] [StarRing K] in
theorem cos_interior {t : R} (ht : 0 ≤ t) (hl : t < g.L) : g.C t ≠ 0 := by
  intro e
  have h := g.folded t ht hl.le
  rw [e,zero_smul,(g.zero 0).mpr rfl] at h
  exact hl.ne h.symm

omit [Reciprocal R] in
theorem short_radius (H : AngleNorm g ι) (f : Frame x u)
    {t : R} (ht : 0 ≤ t) (hl : t ≤ g.L) (e : P (ray g x u t) = P y) :
    g.read (corr x y) = t := by
  rw [H.invariant _ _ (same_angle_square x e.symm),ray,f.fst,g.folded t ht hl]

theorem short_log (H : AngleNorm g ι) (st : RealStar R K) (hx : corr x x = 1)
    (hl : g.read (corr x y) < g.L) (hv : Short g x y v) : v = logRow g x y := by
  rcases hv with ⟨rfl,e⟩ | ⟨u,t,f,ht,htl,rfl,e⟩
  · have h := H.invariant _ _ (same_angle_square x e.symm)
    have h0 := g.folded 0 le_rfl g.pos.le
    rw [g.c0,one_smul] at h0
    rw [logRow,h,hx,h0,logAt,zero_smul]
  · have h := short_radius H f ht.le htl e
    rw [h] at hl
    rw [logRow,h,← e,ray,log_turn f st (cos_interior ht.le hl) (H.sin_ne t ht htl)]

theorem log_short (H : AngleNorm g ι) (st : RealStar R K)
    (definite : ∀ z : ι → K, corr z z = 0 → z = 0)
    (hx : corr x x = 1) (hy : corr y y = 1) (hl : g.read (corr x y) < g.L) :
    Short g x y (logRow g x y) := by
  let t := g.read (corr x y)
  have ht := (H.range x y hx hy).1
  have hc := cos_interior ht hl
  obtain ⟨hn,hr⟩ := H.square x y hx hy
  obtain ⟨z,e,hz,h⟩ := align st hy hc hn hr
  match EqCases.split (0:R) (g.read (corr x y)) with
  | Or.inl he =>
    rw [← he,g.c0,one_smul] at h
    exact Or.inl ⟨by rw [logRow,← he,logAt,zero_smul],
      (congrArg P (unit_aligned_eq definite hx hz h)).symm.trans e⟩
  | Or.inr hne =>
    have hp := lt_of_le_of_ne ht hne
    have hs := H.sin_ne t hp hl.le
    let u := axis x z (g.C t) (g.S t)
    have f : Frame x u := axis_frame st hx hz h (g.unit t) hs
    have hu : P (ray g x u t) = P y := by rw [ray,show u = axis x z (g.C t) (g.S t) from rfl,turn_axis _ _ _ hs,e]
    exact Or.inr ⟨u,t,f,hp,hl.le,(short_log H st hx hl (Or.inr ⟨u,t,f,hp,hl.le,rfl,hu⟩)).symm,hu⟩

theorem log_iff (H : AngleNorm g ι) (st : RealStar R K)
    (definite : ∀ z : ι → K, corr z z = 0 → z = 0)
    (hx : corr x x = 1) (hy : corr y y = 1) (hn : ¬ Cut g x y) :
    Short g x y v ↔ v = logRow g x y := by
  have hl := lt_of_le_of_ne (H.range x y hx hy).2 (fun h => hn ((cut_level g hx hy).mpr h))
  exact ⟨short_log H st hx hl,fun e => e.symm ▸ log_short H st definite hx hy hl⟩

end CutLocus47.ProjectiveNoChoice

/-! The first cut via the time-one map. A unit-speed segment minimizes
between every pair of its parameter values precisely when it is isometric. -/
namespace CutLocus47.ProjectiveNoChoice
variable {R A : Type*} [CommRing R] [ScalarOrder R]

def Segment (D : A → A → R) (p : R → A) (T : R) : Prop :=
  ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → D (p s) (p t) = t-s

def LastUnit (D : A → A → R) (p : R → A) (T : R) : Prop :=
  0 < T ∧ Segment D p T ∧ ∀ t, T < t → ¬ Segment D p t

variable [TopologicalSpace R] [Ring A] [StarRing A] [Algebra R A] [TopologicalSpace A]
  {K ι : Type*} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K] [Enumeration ι]

def ExpCut (M : Coordinates R K ι A) (D : A → A → R) (x : ι → K) (q : A) : Prop :=
  ∃ (u : ι → K) (p : R → A) (T : R), Frame x u ∧
    (∀ t, Exp R (M.put (P x)) (t • M.put (DP x u)) (p t)) ∧ LastUnit D p T ∧ p T = q

variable (M : Coordinates R K ι A) (g : Angle R K) (D : A → A → R)
  (st : RealStar R K)
  (dist : ∀ a b : ι → K, corr a a = 1 → corr b b = 1 →
    D (M.put (P a)) (M.put (P b)) = g.read (corr a b))
  (diffcos : ∀ s t, g.C t * g.C s + g.S t * g.S s = g.C (t-s))
  [IsOrderedAddMonoid R] {x u y : ι → K}

include st dist diffcos in
theorem segment_iff (f : Frame x u) {T : R} (ht : 0 ≤ T) :
    Segment D (line M g x u) T ↔ T ≤ g.L := by
  have h : ∀ s t, D (line M g x u s) (line M g x u t) =
      g.read (g.C (t-s) • (1:K)) := by
    intro s t
    rw [line,line,dist _ _ (ray_unit g f st s) (ray_unit g f st t),ray,ray,f.dot st,diffcos]
  constructor
  · intro hs
    have hh := hs 0 T le_rfl ht le_rfl
    rw [h,sub_zero] at hh
    exact hh.symm.trans_le (g.bound _)
  · intro hT s t hs hst htT
    rw [h]
    exact g.folded _ (sub_nonneg.mpr hst) ((sub_le_self t hs).trans (htT.trans hT))

include st dist diffcos in
theorem last_iff (f : Frame x u) (T : R) : LastUnit D (line M g x u) T ↔ T = g.L := by
  constructor
  · rintro ⟨ht,hs,hm⟩
    exact le_antisymm ((segment_iff M g D st dist diffcos f ht.le).mp hs)
      (noGt (fun h => hm g.L h ((segment_iff M g D st dist diffcos f g.pos.le).mpr le_rfl)))
  · rintro rfl
    refine ⟨g.pos,(segment_iff M g D st dist diffcos f g.pos.le).mpr le_rfl,?_⟩
    intro t ht hs
    exact (not_le_of_gt ht) ((segment_iff M g D st dist diffcos f (g.pos.trans ht).le).mp hs)

variable [Reciprocal R] [ClusterZero R] [Separated A] [PathActions R R]
  [PathProduct R K] [PathActions R K] [ContinuousStar K]
  [PathProduct R A] [PathActions R A] {G : Pairing A R}
  (dg : TrigSlopes g) (H : PairLaws G) (mvt : ScalarConstancy R) (sa : RealStar R A)

include st dist diffcos dg H mvt sa in
theorem exp_cut_iff (hx : corr x x = 1) (hy : corr y y = 1) :
    ExpCut M D x (M.put (P y)) ↔ corr x y = 0 := by
  rw [← cut_iff g hx hy]
  constructor
  · rintro ⟨u,p,T,f,hp,ht,he⟩
    have hh : line M g x u = p := funext (fun t => (exp_iff M g dg st H mvt sa f t _).mp (hp t))
    rw [← hh] at ht he
    exact ⟨u,T,f,(first_iff g f T).mpr ((last_iff M g D st dist diffcos f T).mp ht),M.inj he⟩
  · rintro ⟨u,T,f,ht,he⟩
    exact ⟨u,line M g x u,T,f,fun t => (exp_iff M g dg st H mvt sa f t _).mpr rfl,
      (last_iff M g D st dist diffcos f T).mpr ((first_iff g f T).mp ht),congrArg M.put he⟩

end CutLocus47.ProjectiveNoChoice

/-! Realization of infinitesimal phase directions by actual curves. -/
namespace CutLocus47.ProjectiveNoChoice
variable {R K ι : Type*} [CommRing R] [Ring K] [StarRing K] [Algebra R K] [Enumeration ι]
  {x u : ι → K}

/-- Every nonzero imaginary coefficient is a scalar times a unit imaginary. -/
def ImaginaryAxes (R K : Type*) [CommRing R] [Ring K] [StarRing K] [Algebra R K] : Prop :=
  ∀ b : Skew K, b.val = 0 ∨ ∃ (a : R) (c : K), b.val = a • c ∧ star c = -c ∧ star c * c = 1

omit [Enumeration ι] [StarRing K] in
theorem phase_product {b c : K} (hn : b = -c) (hb : b*c=1)
    {d s : R} (h : d*d+s*s=1) :
    (d • (1:K) + s • b) * (d • (1:K) + s • c) = 1 := by
  rw [add_mul,mul_add,mul_add,smul_mul_assoc,one_mul,smul_mul_assoc,one_mul,
    smul_mul_assoc,mul_smul_comm,mul_one,smul_mul_assoc,mul_smul_comm,hb,
    hn,smul_neg,smul_neg,smul_comm s d c]
  have e : (d*d) • (1:K) + (s*s) • (1:K) = 1 := by rw [← add_smul,h,one_smul]
  rw [← smul_smul,← smul_smul] at e
  exact Eq.trans (by abel) e

theorem phase_ray_frame (st : RealStar R K) (f : Frame x u)
    {c : K} (hc : star c = -c) (hb : star c * c = 1) {d s : R} (h : d*d+s*s=1) :
    Frame x (turn u (phase c u) d s) ∧ P (turn u (phase c u) d s) = P u := by
  let b := d • (1:K) + s • c
  have he : turn u (phase c u) d s = phase b u := by
    funext j
    simp only [turn,Pi.add_apply,Pi.smul_apply,phase,b,add_mul,smul_mul_assoc,one_mul]
  have hh : star b = d • (1:K) + s • star c := by rw [show b = d • (1:K) + s • c from rfl,
    star_add,st,st,star_one]
  have hr : c * star c = 1 := by rw [hc,mul_neg,← neg_mul,← hc,hb]
  rw [he]
  refine ⟨⟨f.base,?_,?_⟩,P_phase _ _ ?_⟩
  · rw [corr_self_phase f.axis,hh]
    exact phase_product (by rw [hc,neg_neg]) hr h
  · rw [corr_phase,f.perp,mul_zero]
  · rw [hh]
    exact phase_product hc hb h

variable [ScalarOrder R] [TopologicalSpace R] [TopologicalSpace K]
  [PathActions R R] [PathActions R K]

omit [StarRing K] [Enumeration ι] in
theorem scaled_ray_slope (g : Angle R K) (dg : TrigSlopes g)
    (u v : ι → K) (a : R) : RowSlope (fun t => ray g u v (a*t)) (a • v) := by
  intro i
  have h : Derives (fun t => ray g u v t i) (fun t => tangentRay g u v t i) :=
    fun t => d_ray g dg u v t i
  have he := h.speed a 0
  have hz : tangentRay g u v 0 = v := by rw [tangentRay,g.s0,g.c0,neg_zero,turn_cut]
  simpa only [zero_add,mul_zero,hz,Pi.smul_apply] using he

def FibreVelocity (x u : ι → K) (r : R) (h : ι → K) : Prop :=
  ∃ (v : R → ι → K) (k : ι → K), v 0 = u ∧
    (∀ t, Frame x (v t) ∧ P (v t) = P u) ∧ RowSlope v k ∧ h = r • k

theorem phase_curve (g : Angle R K) (dg : TrigSlopes g) (st : RealStar R K)
    (axes : ImaginaryAxes R K) (f : Frame x u) (b : Skew K) (r : R) :
    FibreVelocity x u r (r • phase b.val u) := by
  rcases axes b with e|⟨a,c,h,hc,hb⟩
  · refine ⟨fun _ => u,0,rfl,fun _ => ⟨f,rfl⟩,fun i => slope_const R (u i),?_⟩
    have hz : phase b.val u = 0 := by
      funext i
      rw [phase,e,zero_mul]
      rfl
    rw [hz]
  · refine ⟨fun t => ray g u (phase c u) (a*t),a • phase c u,by simp only [mul_zero,ray_start],
      fun t => phase_ray_frame st f hc hb (g.unit (a*t)),scaled_ray_slope g dg _ _ a,?_⟩
    funext i
    simp only [Pi.smul_apply,phase,h,smul_mul_assoc]

variable [Reciprocal R] [Nontrivial K] [PathProduct R K] [ContinuousStar K]
  [Separated K] [ClusterZero R]

theorem kernel_realized (g : Angle R K) (dg : TrigSlopes g) (st : RealStar R K)
    (axes : ImaginaryAxes R K) (f : Frame x u) (r : R) (h : ι → K) :
    KernelVector x u r h ↔ FibreVelocity x u r h := by
  rw [kernel_vector_iff f]
  constructor
  · rintro ⟨b,rfl⟩
    exact phase_curve g dg st axes f b r
  · rintro ⟨v,k,h0,hv,hk,rfl⟩
    have hd := d_project st hk
    have he : (fun t => P (v t)) = (fun _ : R => P u) := funext (fun t => (hv t).2)
    rw [h0,he] at hd
    have hz : MatrixSlope (fun _ : R => P u) 0 := fun i j => slope_const R (P u i j)
    obtain ⟨hs,hh⟩ := (DP_zero_iff f.axis k).mp (matrix_slope_unique hd hz)
    exact ⟨⟨corr u k,hs⟩,congrArg (r • ·) hh.symm⟩

end CutLocus47.ProjectiveNoChoice

namespace CutLocus47.ProjectiveNoChoice
variable {R K ι : Type*} [CommRing R] [ScalarOrder R] [Reciprocal R]
  [Ring K] [StarRing K] [Algebra R K] [Enumeration ι]
  {x y : ι → K} {g : Angle R K}

theorem multiple_short_iff (H : AngleNorm g ι) (st : RealStar R K)
    (ht : ∀ a : K, a = -a → a = 0)
    (hx : corr x x = 1) (hy : corr y y = 1) [Nontrivial K] :
    (∃ v w, Short g x y v ∧ Short g x y w ∧ v ≠ w) ↔ Cut g x y := by
  constructor
  · rintro ⟨v,w,hv,hw,hn⟩
    match EqCases.split (g.read (corr x y)) g.L with
    | Or.inl e => exact (cut_level g hx hy).mpr e
    | Or.inr e =>
      have hl := lt_of_le_of_ne (H.range x y hx hy).2 e
      exact False.elim (hn ((short_log H st hx hl hv).trans (short_log H st hx hl hw).symm))
  · intro hc
    have h := (cut_iff g hx hy).mp hc
    let z := phase (-1:K) y
    have hz : corr z z = 1 := by rw [show z = phase (-1:K) y from rfl,corr_self_phase hy,
      star_neg,star_one,neg_mul_neg,one_mul]
    have hp : corr x z = 0 := by rw [show z = phase (-1:K) y from rfl,corr_phase,h,mul_zero]
    have he : P z = P y := P_phase y _ (by rw [star_neg,star_one,neg_mul_neg,one_mul])
    refine ⟨g.L • y,g.L • z,Or.inr ⟨y,g.L,⟨hx,hy,h⟩,g.pos,le_rfl,rfl,by rw [ray_limit]⟩,
      Or.inr ⟨z,g.L,⟨hx,hz,hp⟩,g.pos,le_rfl,rfl,by rw [ray_limit,he]⟩,?_⟩
    intro hv
    have hd := congrArg (corr y) (cancel_scale g.pos.ne' hv)
    rw [show z = phase (-1:K) y from rfl,corr_phase,hy,mul_one] at hd
    exact one_ne_zero (ht 1 hd)

end CutLocus47.ProjectiveNoChoice

/-! Recover both differentiated projector equations from actual paths. -/
namespace CutLocus47.ProjectiveNoChoice
variable {R A : Type*} [CommRing R] [TopologicalSpace R]
  [Ring A] [StarRing A] [Algebra R A] [TopologicalSpace A]
  [Reciprocal R] [ClusterZero R] [Separated A] [ContinuousStar A]
  {p v j : R → A}

theorem herm_derivative (sa : RealStar R A) (hp : ∀ t, star (p t) = p t)
    (hv : Derives p v) (t : R) : star (v t) = v t := by
  have hh := Slope.conjugate sa (hv t)
  simp only [hp] at hh
  exact hh.unique (hv t)

variable [PathActions R A] [PathProduct R A]

theorem path_tangent (sa : RealStar R A) (hp : ∀ t, Projector (p t))
    (hv : Derives p v) (t : R) : Tangent (p t) (v t) := by
  refine ⟨herm_derivative sa (fun t => (hp t).herm) hv t,?_⟩
  have hh := (hv.prod hv) t
  have hi : ∀ t, p t * p t = p t := fun t => (hp t).idem
  simp only [hi] at hh
  rw [add_comm]
  exact hh.unique (hv t)

theorem solution_metric_iff (G : Pairing A R) (sa : RealStar R A) :
    Solution p v j ↔ (∀ t, Projector (p t)) ∧ Derives p v ∧ Derives v j ∧
    ∀ t w, Tangent (p t) w → G.g (j t) w = 0 := by
  constructor
  · intro s
    refine ⟨s.base,s.vel,s.acc,?_⟩
    intro t
    have hj := herm_derivative sa (fun t => (s.tan t).herm) s.acc t
    exact (acceleration_iff G (s.base t) hj).mpr (s.normal t)
  · rintro ⟨hp,hv,hj,hn⟩
    have ht := path_tangent sa hp hv
    refine ⟨hp,ht,hv,hj,?_⟩
    intro t
    have he := herm_derivative sa (fun t => (ht t).herm) hj t
    exact (acceleration_iff G (hp t) he).mp (hn t)

end CutLocus47.ProjectiveNoChoice

/-! All formal tangent matrices are recovered from their horizontal rows. -/
namespace CutLocus47.ProjectiveNoChoice
variable {K ι : Type*} [Ring K] [StarRing K] [Enumeration ι]
  {x v : ι → K} {D : ι → ι → K}

def MatrixTangent (x : ι → K) (D : ι → ι → K) : Prop :=
  (∀ i j, star (D j i) = D i j) ∧ prod (P x) D + prod D (P x) = D

theorem split_product (x : ι → K) (hd : ∀ i j, star (D j i) = D i j) :
    prod (P x) D + prod D (P x) = DP x (row x D) := by
  funext i j
  simp only [prod,P,Pi.add_apply,DP,row,star_total,total_mul,mul_total,
    star_mul,hd,mul_assoc]

theorem row_horizontal (hx : corr x x = 1) (hv : corr x v = 0) : row x (DP x v) = v := by
  have hh : corr v x = 0 := by rw [← corr_star,hv,star_zero]
  rw [row_DP,hx,hh]
  funext j
  simp only [Pi.add_apply,phase,one_mul,zero_mul,add_zero]

theorem tangent_row (hx : corr x x = 1) (hd : MatrixTangent x D) :
    corr x (row x D) = 0 ∧ DP x (row x D) = D := by
  have he := (split_product x hd.1).symm.trans hd.2
  refine ⟨?_,he⟩
  have hh := congrArg (row x) he
  rw [row_DP,hx] at hh
  have e : phase (corr (row x D) x) x = phase 0 x := by
    funext j
    have eq := congrFun hh j
    simp only [Pi.add_apply,phase,one_mul] at eq
    exact (add_left_cancel (eq.trans (add_zero _).symm)).trans (zero_mul _).symm
  rw [← corr_star,phase_inj hx e,star_zero]

theorem horizontal_tangent (hx : corr x x = 1) (hv : corr x v = 0) :
    MatrixTangent x (DP x v) := by
  have h : ∀ i j, star (DP x v j i) = DP x v i j := by
    intro i j
    simp only [DP,star_add,star_mul,star_star]
    exact add_comm _ _
  exact ⟨h,(split_product x h).trans (congrArg (DP x) (row_horizontal hx hv))⟩

def horizontalEquiv (hx : corr x x = 1) :
    {v : ι → K // corr x v = 0} ≃ {D : ι → ι → K // MatrixTangent x D} where
  toFun w := ⟨DP x w.val,horizontal_tangent hx w.property⟩
  invFun A := ⟨row x A.val,(tangent_row hx A.property).1⟩
  left_inv w := Subtype.ext (row_horizontal hx w.property)
  right_inv A := Subtype.ext (tangent_row hx A.property).2

variable {R A : Type*} [CommRing R] [ScalarOrder R] [TopologicalSpace R]
  [Ring A] [StarRing A] [Algebra R A] [TopologicalSpace A] [Algebra R K] [TopologicalSpace K]

def TangentCut (M : Coordinates R K ι A) (D : A → A → R) (x : ι → K) (q : A) : Prop :=
  ∃ (V : ι → ι → K) (p : R → A) (T : R), MatrixTangent x V ∧
    corr (row x V) (row x V) = 1 ∧
    (∀ t, Exp R (M.put (P x)) (t • M.put V) (p t)) ∧ LastUnit D p T ∧ p T = q

theorem tangent_cut (M : Coordinates R K ι A) (D : A → A → R) (hx : corr x x = 1) (q : A) :
    TangentCut M D x q ↔ ExpCut M D x q := by
  constructor
  · rintro ⟨V,p,T,hv,hu,he,ht,hq⟩
    obtain ⟨hh,hd⟩ := tangent_row hx hv
    refine ⟨row x V,p,T,⟨hx,hu,hh⟩,?_,ht,hq⟩
    rw [hd]
    exact he
  · rintro ⟨u,p,T,f,he,ht,hq⟩
    exact ⟨DP x u,p,T,horizontal_tangent hx f.perp,by rw [row_horizontal hx f.perp,f.axis],
      he,ht,hq⟩

end CutLocus47.ProjectiveNoChoice

namespace CutLocus47.ProjectiveNoChoice
variable {K ι : Type*} [Ring K] [StarRing K] [Enumeration ι] {x y : ι → K}

theorem orthogonal_product_iff (hx : corr x x = 1) (hy : corr y y = 1) :
    prod (P x) (P y) = 0 ↔ corr x y = 0 := by
  constructor
  · intro h
    have e : phase (corr y x) y = phase 0 y := by
      funext j
      have hh : ∀ i, x i * star (x i) * (corr y x * y j) = 0 := by
        intro i
        have hprod : prod (P x) (P y) i j = star (x i) * corr y x * y j := by
          simp only [prod,P,corr,total_mul,mul_total,mul_assoc]
        rw [h] at hprod
        rw [mul_assoc,← mul_assoc (star (x i)),← hprod]
        exact mul_zero _
      have ht : corr x x * (corr y x * y j) = 0 := by
        rw [corr,total_mul]
        rw [funext hh,total_zero]
      rw [hx,one_mul] at ht
      exact ht.trans (zero_mul _).symm
    rw [← corr_star,phase_inj hy e,star_zero]
  · intro h
    exact product_orthogonal (by rw [← corr_star,h,star_zero])

variable {R A : Type*} [CommRing R] [ScalarOrder R] [TopologicalSpace R]
  [Ring A] [StarRing A] [Algebra R A] [TopologicalSpace A] [Algebra R K] [TopologicalSpace K]
  [IsOrderedAddMonoid R] [Reciprocal R] [ClusterZero R] [Separated A] [PathActions R R]
  [PathProduct R K] [PathActions R K] [ContinuousStar K]
  [PathProduct R A] [PathActions R A] {G : Pairing A R}

/-- The initial data range over the entire horizontal-unit tangent sphere. -/
theorem tangent_cut_iff (M : Coordinates R K ι A) (g : Angle R K) (D : A → A → R)
    (st : RealStar R K)
    (dist : ∀ a b : ι → K, corr a a = 1 → corr b b = 1 →
      D (M.put (P a)) (M.put (P b)) = g.read (corr a b))
    (diffcos : ∀ s t, g.C t * g.C s + g.S t * g.S s = g.C (t-s))
    (dg : TrigSlopes g) (H : PairLaws G) (mvt : ScalarConstancy R) (sa : RealStar R A)
    (hx : corr x x = 1) (hy : corr y y = 1) :
    (TangentCut M D x (M.put (P y)) ↔ corr x y = 0) ∧
    (TangentCut M D x (M.put (P y)) ↔ prod (P x) (P y) = 0) ∧
    (TangentCut M D x (M.put (P y)) ↔ D (M.put (P x)) (M.put (P y)) = g.L) := by
  have he := (tangent_cut M D hx (M.put (P y))).trans
    (exp_cut_iff M g D st dist diffcos dg H mvt sa hx hy)
  refine ⟨he,he.trans (orthogonal_product_iff hx hy).symm,?_⟩
  rw [dist x y hx hy]
  exact he.trans (g.zero _).symm

end CutLocus47.ProjectiveNoChoice
