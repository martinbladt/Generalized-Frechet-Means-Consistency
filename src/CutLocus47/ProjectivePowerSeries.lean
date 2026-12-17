module
public import CutLocus47.ProjectiveJacobiFields
@[expose] public noncomputable section

/- Source CutLocus/ProjectiveHorner.lean -/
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

/-- A scalar recursion with an inhomogeneous term. The zeroth term is g. -/
def iterateH (f g : E → R) (a : ℕ → E → R) : ℕ → E → R
  | 0 => g
  | n+1 => fun x => f x * iterateH f g a n x + a n x

/-- Sequences built from finitely many scalar coefficient functions by linear
recurrences. The recurrence length and the number of derivatives are independent. -/
inductive Family (k : ℕ) (U : Set E) : (ℕ → E → R) → Prop
  | zero : Family k U (fun _ _ => 0)
  | sum {a b : ℕ → E → R} : Family k U a → Family k U b →
      Family k U (fun n x => a n x + b n x)
  | scale {h : E → R} {a : ℕ → E → R} : C k U h → Family k U a →
      Family k U (fun n x => h x * a n x)
  | advance {h g : E → R} {a : ℕ → E → R} : C k U h → C k U g → Family k U a →
      Family k U (iterateH h g a)

def powers (f : E → R) := iterateH f (fun _ => 1) (fun _ _ => 0)
def divided (f g : E → R) := iterateH g (fun _ => 0) (powers f)

theorem powers_eval (f : E → R) (n : ℕ) (x : E) : powers f n x = f x ^ n := by
  induction n with
  | zero => exact (pow_zero _).symm
  | succ n ih =>
    change f x * powers f n x + 0 = _
    rw [ih,add_zero,pow_succ']

theorem divided_eval (f g : E → R) (n : ℕ) (x : E) :
    (g x - f x) * divided f g n x = g x ^ n - f x ^ n := by
  induction n with
  | zero => change _ * 0 = _; rw [mul_zero,pow_zero,pow_zero,sub_self]
  | succ n ih =>
    change _ * (g x * divided f g n x + powers f n x) = _
    rw [powers_eval,pow_succ',pow_succ' (f x)]
    calc
      _ = g x * ((g x-f x) * divided f g n x) + (g x-f x)*f x^n := by ring
      _ = _ := by rw [ih];ring

theorem divided_diag (f : E → R) (n : ℕ) (x : E) :
    divided f f (n+1) x = ((n:R)+1) * f x ^ n := by
  induction n with
  | zero =>
    change f x * 0 + 1 = _
    rw [mul_zero,zero_add,Nat.cast_zero,zero_add,pow_zero,one_mul]
  | succ n ih =>
    change f x * divided f f (n+1) x + powers f (n+1) x = _
    rw [ih,powers_eval,Nat.cast_succ,pow_succ];ring

theorem family_powers (hf : C k U f) : Family k U (powers f) :=
  .advance hf ((Regular.const 1).smooth k) .zero

theorem family_divided (hf : C k U f) (hg : C k U g) : Family k U (divided f g) :=
  .advance hg ((Regular.const 0).smooth k) (family_powers hf)

end CutLocus47.ProjectiveNoChoice.Series

/- Source CutLocus/ProjectiveOrders.lean -/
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

theorem weaker (h : C (k+1) U f) : C k U f := by
  induction k generalizing E with
  | zero => exact h.1
  | succ k ih =>
    obtain ⟨hc,q,he,hl,hq⟩ := h
    exact ⟨hc,q,he,hl,ih hq⟩

theorem baseC {u : F → E} (h : C k U f) (hm : ∀ x ∈ V, u x ∈ U)
    (hc : Continuous u) (ha : ∀ x y, u (x+y) = u x+u y)
    (hs : ∀ (t : R) x, u (t • x) = t • u x) : C k V (fun x => f (u x)) := by
  induction k generalizing E F with
  | zero => exact fun x hx => at_comp (h _ (hm x hx)) (at_of_cont hc x)
  | succ k ih =>
    obtain ⟨hf,q,he,hq,hr⟩ := h
    let lift (z : F × F × R) := (u z.1,u z.2.1,z.2.2)
    have ct : Continuous lift :=
      continuous_product_pair _ _ (hc.comp continuous_product_fst)
        (continuous_product_pair _ _ (hc.comp (continuous_product_fst.comp continuous_product_snd))
          (continuous_product_snd.comp continuous_product_snd))
    have h1 : ∀ x y, lift (x+y) = lift x + lift y := by
      intro x y
      exact Prod.ext (ha _ _) (Prod.ext (ha _ _) rfl)
    have h2 : ∀ (t : R) x, lift (t • x) = t • lift x := by
      intro t x
      exact Prod.ext (hs _ _) (Prod.ext (hs _ _) rfl)
    have h3 : ∀ z ∈ steps R V, lift z ∈ steps R U := by
      rintro ⟨x,v,t⟩ hz
      refine ⟨hm x hz.1,?_⟩
      simpa only [ha,hs,lift] using hm (x+t • v) hz.2
    refine ⟨fun x hx => at_comp (hf _ (hm x hx)) (at_of_cont hc x),fun z => q (lift z),?_,?_,
      ih hr h3 ct h1 h2⟩
    · intro x y t h
      dsimp only [lift]
      rw [ha,hs]
      exact he _ _ _ (h3 _ h)
    · intro x hx
      constructor
      · intro v w
        dsimp only [lift]
        rw [ha]
        exact (hq _ (hm x hx)).1 _ _
      · intro t v
        dsimp only [lift]
        rw [hs]
        exact (hq _ (hm x hx)).2 _ _

theorem startC (h : C k U f) : C k (steps R U) (fun z => f z.1) :=
  baseC (u := Prod.fst) h (fun _ h => h.1) continuous_product_fst
    (fun _ _ => rfl) (fun _ _ => rfl)

theorem cst (a : R) : C k U (fun _ => a) := (Regular.const a).smooth k

theorem point (h : C k U f) {x : E} (hx : x ∈ U) : ContinuousAt f x := by
  cases k with
  | zero => exact h x hx
  | succ => exact h.1 x hx

theorem sumC (a : C k U f) (b : C k U g) : C k U (fun x => f x + g x) := by
  induction k generalizing E with
  | zero => exact fun x h => at_add (a x h) (b x h)
  | succ k ih =>
    obtain ⟨hf,q,he,hq,hr⟩ := a
    obtain ⟨hg,p,hd,hp,hs⟩ := b
    refine ⟨fun x h => at_add (hf x h) (hg x h),fun z => q z + p z,?_,?_,ih hr hs⟩
    · intro x v t h
      dsimp only
      rw [he _ _ _ h,hd _ _ _ h];ring
    · intro x hx
      constructor
      · intro v w
        dsimp only
        rw [(hq x hx).1,(hp x hx).1];ring
      · intro r v
        dsimp only
        rw [(hq x hx).2,(hp x hx).2];ring

theorem prodC (a : C k U f) (b : C k U g) : C k U (fun x => f x * g x) := by
  induction k generalizing E with
  | zero => exact fun x h => at_mul (a x h) (b x h)
  | succ k ih =>
    have la := weaker a
    have lb := weaker b
    obtain ⟨hf,q,he,hq,hr⟩ := a
    obtain ⟨hg,p,hd,hp,hs⟩ := b
    have ht : C k (steps R U) (fun z => z.2.2) := time_reg.smooth k
    refine ⟨fun x h => at_mul (hf x h) (hg x h),
      fun z => q z * g z.1 + (f z.1 + z.2.2 * q z) * p z,?_,?_,
      sumC (ih hr (startC lb)) (ih (sumC (startC la) (ih ht hr)) hs)⟩
    · intro x v t h
      dsimp only
      rw [he _ _ _ h,hd _ _ _ h];ring
    · intro x hx
      constructor
      · intro v w
        dsimp only
        rw [(hq x hx).1,(hp x hx).1];ring
      · intro r v
        dsimp only
        rw [(hq x hx).2,(hp x hx).2];ring

theorem negC (a : C k U f) : C k U (fun x => -f x) := by
  simpa only [neg_one_mul] using prodC (cst (-1:R)) a

theorem invC (h : C k U f) (pos : ∀ x ∈ U, 0 < f x) :
    C k U (fun x => recip (f x)) := by
  induction k generalizing E with
  | zero => exact fun x hx => at_recip (h x hx) (pos x hx)
  | succ k ih =>
    have hh := weaker h
    obtain ⟨hc,q,eq,lq,hq⟩ := h
    have ht := sumC (startC hh) (prodC (time_reg.smooth k) hq)
    have hp : ∀ z ∈ steps R U, 0 < f z.1 + z.2.2 * q z := by
      rintro ⟨x,v,t⟩ h
      exact (pos _ h.2).trans_eq (eq x v t h)
    refine ⟨fun x hx => at_recip (hc x hx) (pos x hx),
      fun z => -q z * recip (f z.1 + z.2.2 * q z) * recip (f z.1),?_,?_,
      prodC (prodC (negC hq) (ih ht hp)) (startC (ih hh pos))⟩
    · intro x v t hu
      have ht' := inv_diff (pos x hu.1).ne' (pos (x+t • v) hu.2).ne'
      dsimp only; rw [eq x v t hu] at ht' ⊢
      exact sub_eq_iff_eq_add'.mp (ht'.trans (by ring))
    · intro x hx
      constructor
      · intro v w
        dsimp only; rw [(lq x hx).1];simp only [zero_mul,add_zero]; ring
      · intro r v
        dsimp only; rw [(lq x hx).2];simp only [zero_mul,add_zero]; ring

theorem endpoint (h : Regular U f) : Regular (steps R U) (fun z => f (z.1 + z.2.2 • z.2.1)) := by
  induction h with
  | const => exact .const _
  | lin g hc ha hs =>
    simp only [ha,hs]
    exact (Regular.lin g hc ha hs).base.add (time_reg.mul
      (.lin _ (hc.comp (continuous_product_fst.comp continuous_product_snd))
        (fun _ _ => ha _ _) (fun _ _ => hs _ _)))
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | inv _ h a => exact a.inv (fun _ hz => h _ hz.2)

end CutLocus47.ProjectiveNoChoice.Series

/- Source CutLocus/ProjectiveQuotients.lean -/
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

variable {a b : ℕ → E → R}
def startSeq (a : ℕ → E → R) : ℕ → E × E × R → R := fun n z => a n z.1

theorem start_iter (f g : E → R) (a : ℕ → E → R) :
    startSeq (iterateH f g a) =
      iterateH (fun z => f z.1) (fun z => g z.1) (startSeq a) := by
  funext n z
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold startSeq at *
    simp only [iterateH,ih]

theorem start_family (h : Family (k+1) U a) : Family k (steps R U) (startSeq a) := by
  induction h with
  | zero => exact .zero
  | sum _ _ ha hb => exact .sum ha hb
  | scale hh _ ih => exact .scale (startC (weaker hh)) ih
  | advance hh hg _ ih =>
    rw [start_iter]
    exact .advance (startC (weaker hh)) (startC (weaker hg)) ih

variable {p q : E × E × R → R}

theorem linSum (hp : LinearAtZero U p) (hq : LinearAtZero U q) :
    LinearAtZero U (fun z => p z + q z) := by
  intro x hx
  constructor
  · intro v w
    dsimp only
    rw [(hp x hx).1,(hq x hx).1];ring
  · intro t v
    dsimp only
    rw [(hp x hx).2,(hq x hx).2];ring

theorem linProd (hp : LinearAtZero U p) (_hq : LinearAtZero U q)
    {b : E × E × R → R} (hb : LinearAtZero U b) :
    LinearAtZero U (fun z => p z * g z.1 + ((f z.1 + z.2.2 * q z) * b z)) := by
  intro x hx
  constructor
  · intro v w
    simp only [zero_mul,add_zero,(hp x hx).1,(hb x hx).1];ring
  · intro t v
    simp only [zero_mul,add_zero,(hp x hx).2,(hb x hx).2];ring

theorem extSum (hp : Extends U f p) (hq : Extends U g q) :
    Extends U (fun x => f x + g x) (fun z => p z + q z) := by
  intro x v t h
  dsimp only
  rw [hp x v t h,hq x v t h];ring

theorem extProd (hp : Extends U f p) (hq : Extends U g q) :
    Extends U (fun x => f x * g x)
      (fun z => p z * g z.1 + ((f z.1 + z.2.2 * p z) * q z)) := by
  intro x v t h
  dsimp only
  rw [hp x v t h,hq x v t h];ring

/-- One finite quotient for each scalar coefficient suffices for all indices n. -/
theorem family_step (h : Family (k+1) U a) :
    ∃ d, Family k (steps R U) d ∧
      ∀ n, Extends U (a n) (d n) ∧ LinearAtZero U (d n) := by
  induction h with
  | zero =>
    refine ⟨fun _ _ => 0,.zero,fun n => ⟨?_,?_⟩⟩
    · intro x v t _
      rw [mul_zero,add_zero]
    · intro x _
      exact ⟨fun _ _ => (zero_add _).symm,fun _ _ => (mul_zero _).symm⟩
  | sum _ _ ih ik =>
    obtain ⟨p,hp,ep⟩ := ih
    obtain ⟨q,hq,eq⟩ := ik
    exact ⟨_,.sum hp hq,fun n =>
      ⟨extSum (ep n).1 (eq n).1,linSum (ep n).2 (eq n).2⟩⟩
  | @scale f a hf ha ih =>
    obtain ⟨d,hd,ed⟩ := ih
    have fl := startC (weaker hf)
    obtain ⟨_,q,he,hl,hq⟩ := hf
    have fe := sumC fl (prodC (time_reg.smooth k) hq)
    exact ⟨_,.sum (.scale hq (start_family ha)) (.scale fe hd),fun n =>
      ⟨extProd he (ed n).1,linProd (f := f) (g := a n) hl hl (ed n).2⟩⟩
  | @advance f g a hf hg ha ih =>
    obtain ⟨d,hd,ed⟩ := ih
    have fl := startC (weaker hf)
    have hA := start_family (Family.advance hf hg ha)
    obtain ⟨_,q,he,hl,hq⟩ := hf
    obtain ⟨_,p,ee,el,hp⟩ := hg
    let c := fun z : E × E × R => f z.1 + z.2.2 * q z
    have fe : C k (steps R U) c := sumC fl (prodC (time_reg.smooth k) hq)
    let A := iterateH f g a
    let b := fun n (z : E × E × R) => q z * A n z.1 + d n z
    have hb : Family k (steps R U) b := .sum (.scale hq hA) hd
    refine ⟨iterateH c p b,.advance fe hp hb,?_⟩
    intro n
    induction n with
    | zero => exact ⟨ee,el⟩
    | succ n ih =>
      have hh := extSum (extProd he ih.1) (ed n).1
      have ll := linSum (linProd (f := f) (g := A n) hl hl ih.2) (ed n).2
      have ident : iterateH c p b (n+1) =
          fun z => (q z * A n z.1 + c z * iterateH c p b n z) + d n z := by
        funext z
        rw [iterateH]
        unfold b
        ring
      rw [ident]
      exact ⟨hh,ll⟩

end CutLocus47.ProjectiveNoChoice.Series

/- Source CutLocus/ProjectiveGrowth.lean -/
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

theorem powMono {a b : R} (ha : 0 ≤ a) (hb : a ≤ b) (n : ℕ) : 0 ≤ a^n ∧ a^n ≤ b^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact ⟨Scalar.one_pos.le,le_rfl⟩
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact ⟨mul_nonneg ih.1 ha,mul_le_mul ih.2 hb ha (ih.1.trans ih.2)⟩

theorem powNN {a : R} (ha : 0 ≤ a) (n : ℕ) : 0 ≤ a^n := (powMono ha le_rfl n).1

theorem boundedAt {x : E} (hf : ContinuousAt f x) :
    ∃ b : R, 0 ≤ b ∧ ∃ V ∈ 𝓝 x, ∀ z ∈ V, |f z| ≤ b := by
  refine ⟨|f x|+1,add_nonneg (abs_nonneg _) Scalar.one_pos.le,_,near_input hf Scalar.one_pos,?_⟩
  intro z hz
  have hh := small_add (le_refl |f x|) (show |f z-f x| ≤ 1 from le_of_lt hz)
  rwa [add_sub_cancel] at hh

variable {a : ℕ → E → R} {x : E}
def Growth (a : ℕ → E → R) (x : E) :=
  ∃ b : R, 0 ≤ b ∧ ∃ V ∈ 𝓝 x, ∀ z ∈ V, ∀ n : ℕ, |a n z| ≤ b^(n+1)

theorem family_cont (h : Family k U a) (hx : x ∈ U) (n : ℕ) : ContinuousAt (a n) x := by
  induction h generalizing n with
  | zero => exact const_cont
  | sum _ _ ih ik => exact at_add (ih n) (ik n)
  | scale hh _ ih => exact at_mul (point hh hx) (ih n)
  | advance hh hg _ ih =>
    induction n with
    | zero => exact point hg hx
    | succ n hn => exact at_add (at_mul (point hh hx) hn) (ih n)

theorem growth (h : Family k U a) (hx : x ∈ U) : Growth a x := by
  induction h with
  | zero =>
    refine ⟨0,le_rfl,Set.univ,univ_mem,fun _ _ n => ?_⟩
    rw [abs_zero];exact powNN le_rfl _
  | sum _ _ ih ik =>
    obtain ⟨b,hb,V,hv,eb⟩ := ih
    obtain ⟨d,hd,W,hw,ed⟩ := ik
    refine ⟨b+d,add_nonneg hb hd,_,inter_mem hv hw,fun z hz n => ?_⟩
    apply (small_add (eb z hz.1 n) (ed z hz.2 n)).trans
    rw [pow_succ,pow_succ,pow_succ,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (powMono hb (le_add_of_nonneg_right hd) n).2 hb)
      (mul_le_mul_of_nonneg_right (powMono hd (le_add_of_nonneg_left hb) n).2 hd)
  | scale hh _ ih =>
    obtain ⟨b,hb,V,hv,eb⟩ := ih
    obtain ⟨d,hd,W,hw,ed⟩ := boundedAt (point hh hx)
    have hdb := mul_nonneg hd hb
    refine ⟨b+d*b,add_nonneg hb hdb,_,inter_mem hv hw,fun z hz n => ?_⟩
    apply (small_mul (ed z hz.2) (eb z hz.1 n)).trans
    rw [pow_succ,pow_succ,← mul_assoc,mul_comm d,mul_assoc]
    exact mul_le_mul (powMono hb (le_add_of_nonneg_right hdb) n).2
      (le_add_of_nonneg_left hb) hdb (powNN (add_nonneg hb hdb) _)
  | advance hh hg _ ih =>
    obtain ⟨b,hb,V,hv,eb⟩ := ih
    obtain ⟨d,hd,W,hw,ed⟩ := boundedAt (point hh hx)
    obtain ⟨g,hg',T,ht,eg⟩ := boundedAt (point hg hx)
    let M := b+g+(d+1)
    have h1 := add_nonneg hb hg'
    have h2 := add_nonneg hd Scalar.one_pos.le
    have hm : 0 ≤ M := add_nonneg h1 h2
    have hb' : b ≤ M := (le_add_of_nonneg_right hg').trans (le_add_of_nonneg_right h2)
    refine ⟨M,hm,_,inter_mem hv (inter_mem hw ht),fun z hz n => ?_⟩
    induction n with
    | zero =>
      rw [pow_one]
      exact (eg z hz.2.2).trans ((le_add_of_nonneg_left hb).trans (le_add_of_nonneg_right h2))
    | succ n hn =>
      rw [iterateH]
      apply (small_add (small_mul (ed z hz.2.1) hn) (eb z hz.1 n)).trans
      calc
        _ ≤ d*M^(n+1) + M^(n+1) := add_le_add le_rfl (powMono hb hb' _).2
        _ = (d+1)*M^(n+1) := by rw [add_mul,one_mul]
        _ ≤ M^(n+1+1) := by
          rw [pow_succ' M (n+1)]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h1) (powNN hm _)

end CutLocus47.ProjectiveNoChoice.Series

/- Source CutLocus/ProjectiveTails.lean -/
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

def limit (s : ℕ → R) := sSup {x | Tracks s x}

theorem tracked {s : ℕ → R} {x : R} (h : Tracks s x) : limit s = x := by
  have le : ∀ y ∈ {y | Tracks s y}, y ≤ x := by
    intro y hy
    have hh : Tracks s y := hy
    exact (hh.eq h (d := 0) (by intro n;rw [sub_self,abs_zero,mul_zero])).le
  exact le_antisymm (Scalar.Complete.least ⟨x,h⟩ x le)
    (Scalar.Complete.upper ⟨x,le⟩ x h)

def trunc (s : ℕ → R) : ℕ → R
  | 0 => 0
  | n+1 => trunc s n + s n

theorem tail_bound {s : ℕ → R} {d : R} (hd : 0 ≤ d) (h : ∀ n, |s n| ≤ rate R n*d)
    (m n : ℕ) : |trunc s n - trunc s (m+n)| ≤ rate R n*(d+d) := by
  induction m generalizing n with
  | zero =>
    rw [Nat.zero_add,sub_self,abs_zero]
    exact mul_nonneg (rate_nonneg _) (add_nonneg hd hd)
  | succ m ih =>
    rw [Nat.succ_add,← Nat.add_succ]
    have hh := small_sub (ih (n+1)) (h n)
    rw [show trunc s (n+1) = trunc s n + s n from rfl,
      show trunc s n+s n-trunc s (m+(n+1))-s n = trunc s n-trunc s (m+(n+1)) by ring] at hh
    have eq : rate R (n+1)*(d+d) = rate R n*d := by
      rw [rate,mul_add,← add_mul,half_add]
    rwa [eq,← mul_add] at hh

theorem exact_error {f : ℕ → R} {k : R} (hk : 0 ≤ k)
    (hf : ∀ m n : ℕ, |f n - f (m+n)| ≤ rate R n * k) :
    ∀ n, |f n - envelope f k| ≤ rate R n*k := by
  let U : Set R := {z | ∃ n, z = f n - rate R n*k}
  have hm (n : ℕ) : f n - rate R n*k ∈ U := ⟨n,rfl⟩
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

theorem trunc_error {s : ℕ → R} {d : R} (hd : 0 ≤ d) (h : ∀ n, |s n| ≤ rate R n*d) :
    ∀ n, |trunc s n - limit (trunc s)| ≤ rate R n*(d+d) := by
  have he := exact_error (add_nonneg hd hd) (tail_bound hd h)
  rw [tracked (show Tracks (trunc s) _ from ⟨_,he⟩)]
  exact he

def Rapid (c : ℕ → R) : Prop :=
  ∀ b : R, 0 ≤ b → ∃ d : R, 0 ≤ d ∧ ∀ n : ℕ, |c n| * b^n ≤ rate R n*d

def evaluate {X : Type} (c : ℕ → R) (a : ℕ → X → R) (x : X) :=
  limit (trunc (fun n => c n * a n x))

variable {E F : Type} [AddCommGroup E] [Module R E] [TopologicalSpace E]
  [AddCommGroup F] [Module R F] [TopologicalSpace F]
  {U : Set E} {V : Set F} {f g : E → R} {k : ℕ}

variable {a : ℕ → E → R} {x : E} {c : ℕ → R}

theorem uniform_error (hc : Rapid c) (ha : Growth a x) :
    ∃ d : R, ∃ W ∈ 𝓝 x, ∀ z ∈ W, ∀ n,
      |trunc (fun j => c j * a j z) n - evaluate c a z| ≤ rate R n*d := by
  obtain ⟨b,hb,W,hw,h⟩ := ha
  obtain ⟨d,hd,e⟩ := hc b hb
  refine ⟨d*b+d*b,W,hw,fun z hz => trunc_error (mul_nonneg hd hb) (fun n => ?_)⟩
  rw [absProduct]
  apply (mul_le_mul_of_nonneg_left (h z hz n) (abs_nonneg _)).trans
  rw [pow_succ,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (e n) hb

end CutLocus47.ProjectiveNoChoice.Series

/- Source CutLocus/ProjectiveSummation.lean -/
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

variable {a : ℕ → E → R} {x : E} {c : ℕ → R}

theorem center {V : Set E} (h : V ∈ 𝓝 x) : x ∈ V := by
  obtain ⟨W,hs,_,hw⟩ := open_basis.mp h
  exact hs hw

theorem tracks_eval (hc : Rapid c) (ha : Family k U a) (hx : x ∈ U) :
    Tracks (trunc (fun j => c j * a j x)) (evaluate c a x) := by
  obtain ⟨d,W,hw,h⟩ := uniform_error hc (growth ha hx)
  exact ⟨_,h _ (center hw)⟩

theorem finite_cont (c : ℕ → R) (ha : Family k U a) (hx : x ∈ U) (n : ℕ) :
    ContinuousAt (fun z => trunc (fun j => c j * a j z) n) x := by
  induction n with
  | zero => exact const_cont
  | succ n ih => exact at_add ih (at_mul const_cont (family_cont ha hx n))

theorem small_rate (em : ∀ p : Prop, p ∨ ¬p) {e : R} (he : 0 < e) (d : R) :
    ∃ n, rate R n * d < e := by
  rcases em (∃ n, rate R n * d < e) with h|h
  · exact h
  exact False.elim (he.not_ge (shrink (k := d) (fun n => noGt (fun h' => h ⟨n,h'⟩))))

theorem eval_cont (em : ∀ p : Prop, p ∨ ¬p) (hc : Rapid c) (ha : Family k U a)
    (hx : x ∈ U) : ContinuousAt (evaluate c a) x := by
  obtain ⟨d,W,hw,h⟩ := uniform_error hc (growth ha hx)
  intro V hv
  obtain ⟨e,he,hs⟩ := (IntervalBasis.mem _ _).mp hv
  obtain ⟨r,hr,hre⟩ := between he
  obtain ⟨n,hn⟩ := small_rate em (sub_pos.mpr hre) (d+d)
  rw [mul_add] at hn
  let F := fun z => trunc (fun j => c j * a j z) n
  apply mem_of_superset (inter_mem hw (near_input (finite_cont c ha hx n) hr))
  rintro z ⟨hz,hm⟩
  apply hs
  have hf := small_sub (h z hz n) (h x (center hw) n)
  have hg := abs_add_le ((F x - evaluate c a x) - (F z - evaluate c a z)) (F z - F x)
  rw [show F x - evaluate c a x - (F z - evaluate c a z) + (F z - F x) =
    evaluate c a z - evaluate c a x by ring,abs_sub_comm (F x - evaluate c a x)] at hg
  exact hg.trans_lt (lt_sub_iff_add_lt.mp ((hf.trans_lt hn).trans_le
    (sub_le_sub_left (show |F z-F x| ≤ r from le_of_lt hm) _)))

theorem combine {s t u : ℕ → R} {x y z b : R}
    (hs : Tracks (trunc (fun n => c n * s n)) x)
    (ht : Tracks (trunc (fun n => c n * t n)) y)
    (hu : Tracks (trunc (fun n => c n * u n)) z)
    (h : ∀ n, s n = t n + b * u n) : x = y + b * z := by
  apply hs.eq (ht.plus ((tracks_const b).times hu)) (d := 0)
  intro n
  have eq : trunc (fun i => c i * s i) n =
      trunc (fun i => c i * t i) n + b * trunc (fun i => c i * u i) n := by
    induction n with
    | zero => simp only [trunc,mul_zero,add_zero]
    | succ n ih => simp only [trunc,ih,h n];ring
  rw [eq,sub_self,abs_zero,mul_zero]

theorem zero_tracks (c : ℕ → R) :
    Tracks (trunc (fun n => c n * 0)) 0 := by
  have eq : trunc (fun n => c n * 0) = fun _ => 0 := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih => rw [trunc,ih,mul_zero,zero_add]
  rw [eq]
  exact tracks_const _

end CutLocus47.ProjectiveNoChoice.Series

/- Source CutLocus/ProjectiveEntire.lean -/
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

variable {a : ℕ → E → R} {x : E} {c : ℕ → R}

/-- Summation commutes with the finite quotient construction, at every order. -/
theorem eval_order (em : ∀ p : Prop, p ∨ ¬p) (hc : Rapid c) (ha : Family k U a) :
    C k U (evaluate c a) := by
  induction k generalizing E with
  | zero => exact fun _ hx => eval_cont em hc ha hx
  | succ k ih =>
    obtain ⟨d,hd,h⟩ := family_step ha
    refine ⟨fun _ hx => eval_cont em hc ha hx,evaluate c d,?_,?_,ih hd⟩
    · intro x v t ht
      exact combine (tracks_eval hc ha ht.2) (tracks_eval hc ha ht.1)
        (tracks_eval hc hd ht) (fun n => (h n).1 x v t ht)
    · intro x hx
      have H (v : E) := tracks_eval hc hd (x := (x,v,0))
        (show (x,v,0) ∈ steps R U from ⟨hx,by simpa only [zero_smul,add_zero] using hx⟩)
      constructor
      · intro v w
        have ht := combine (b := (1:R)) (H (v+w)) (H v) (H w)
          (fun n => by rw [one_mul];exact ((h n).2 x hx).1 _ _)
        rwa [one_mul] at ht
      · intro t v
        have ht := combine (b := t) (H (t • v)) (zero_tracks c) (H v)
          (fun n => by rw [zero_add];exact ((h n).2 x hx).2 _ _)
        rwa [zero_add] at ht

def value (c : ℕ → R) (u : R) := limit (trunc (fun n => c n * u^n))
def sec (c : ℕ → R) (u v : R) :=
  evaluate c (divided (fun _ : R => u) (fun _ => v)) 0

theorem equiv_powers (c : ℕ → R) (f : E → R) (x : E) :
    evaluate c (powers f) x = value c (f x) := by
  simp only [evaluate,powers_eval,value]

theorem equiv_sec (c : ℕ → R) (f g : E → R) (x : E) :
    evaluate c (divided f g) x = sec c (f x) (g x) := by
  have hh : ∀ n, divided f g n x =
      divided (fun _ : R => f x) (fun _ => g x) n 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold divided at *
      simp only [iterateH,ih,powers_eval]
  simp only [sec,evaluate,hh]

theorem value_order (em : ∀ p : Prop, p ∨ ¬p) (hc : Rapid c) (h : C k U f) :
    C k U (fun x => value c (f x)) := by
  simpa only [show evaluate c (powers f) = _ from funext (equiv_powers c f)]
    using eval_order em hc (family_powers h)

theorem sec_order (em : ∀ p : Prop, p ∨ ¬p) (hc : Rapid c) (h : C k U f) (j : C k U g) :
    C k U (fun x => sec c (f x) (g x)) := by
  rw [← show evaluate c (divided f g) = _ from funext (equiv_sec c f g)]
  exact eval_order em hc (family_divided h j)

theorem series_tracks (hc : Rapid c) (u : R) :
    Tracks (trunc (fun n => c n * u^n)) (value c u) := by
  simpa only [equiv_powers,powers_eval] using tracks_eval hc
    (family_powers (cst (U := (Set.univ : Set R)) (k := 0) u)) (x := 0) trivial

theorem sec_eq (hc : Rapid c) (u v : R) :
    value c v - value c u = sec c u v * (v-u) := by
  have hh := tracks_eval hc (family_divided (cst (U := (Set.univ : Set R)) (k := 0) u)
    (cst v)) (x := 0) trivial
  have he := combine (b := v-u) (series_tracks hc v) (series_tracks hc u) hh
    (fun n => by
      have h := divided_eval (fun _ : R => u) (fun _ => v) n 0
      rw [h,add_sub_cancel])
  exact sub_eq_iff_eq_add'.mpr (he.trans (by rw [mul_comm (v-u)]; rfl))

end CutLocus47.ProjectiveNoChoice.Series

/- Source CutLocus/ProjectiveFactorial.lean -/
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

def coeff (R : Type) [CommRing R] [Reciprocal R] : ℕ → R
  | 0 => 1
  | n+1 => coeff R n * recip ((n:R)+1)

def sign (R : Type) [CommRing R] : ℕ → R
  | 0 => 1
  | n+1 => - sign R n

def evenC (R : Type) [CommRing R] [Reciprocal R] (n : ℕ) := sign R n * coeff R (n+n)
def oddC (R : Type) [CommRing R] [Reciprocal R] (n : ℕ) := sign R n * coeff R (n+n+1)

theorem nat_nn (n : ℕ) : (0:R) ≤ (n:R) := by
  induction n with
  | zero => rw [Nat.cast_zero]
  | succ n ih => rw [Nat.cast_succ];exact add_nonneg ih Scalar.one_pos.le

theorem next_pos (n : ℕ) : (0:R) < (n:R)+1 :=
  add_pos_of_nonneg_of_pos (nat_nn _) Scalar.one_pos

theorem coeff_pos (n : ℕ) : (0:R) < coeff R n := by
  induction n with
  | zero => exact Scalar.one_pos
  | succ n ih => exact mul_pos ih (reciprocal_pos (next_pos _))

theorem coeff_mul (n : ℕ) : coeff R (n+1)*((n:R)+1) = coeff R n := by
  rw [coeff,mul_assoc,law _ (next_pos _).ne',mul_one]

theorem coeff_mono (n m : ℕ) : coeff R (n+m) ≤ coeff R n := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    change coeff R (n+m+1) ≤ _
    have hh := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (nat_nn (R := R) (n+m)) (a := (1:R)))
      (coeff_pos (R := R) (n+m+1)).le
    rw [mul_one,coeff_mul] at hh
    exact hh.trans ih

theorem sign_abs (n : ℕ) : |sign R n| = (1:R) := by
  induction n with
  | zero => exact abs_of_nonneg Scalar.one_pos.le
  | succ n ih => rw [sign,abs_neg,ih]

theorem unbounded_nat (em : ∀ p : Prop, p ∨ ¬p) (x : R) : ∃ n : ℕ, x < (n:R) := by
  rcases em (∃ n : ℕ, x < (n:R)) with h|h
  · exact h
  let T : Set R := {a | ∃ n : ℕ, a = (n:R)}
  have ht (n : ℕ) : (n:R) ∈ T := ⟨n,rfl⟩
  have hb : ∀ a ∈ T, a ≤ x := by
    rintro _ ⟨n,rfl⟩
    exact noGt (fun hn => h ⟨n,hn⟩)
  have hh : sSup T ≤ sSup T - 1 := by
    apply Scalar.Complete.least ⟨_,ht 0⟩
    rintro _ ⟨n,rfl⟩
    apply le_sub_iff_add_le.mpr
    rw [← Nat.cast_succ]
    exact Scalar.Complete.upper ⟨_,hb⟩ _ (ht _)
  exact False.elim ((sub_lt_self _ Scalar.one_pos).not_ge hh)

theorem rate_pos (n : ℕ) : (0:R) < rate R n := by
  induction n with
  | zero => exact Scalar.one_pos
  | succ n ih => exact mul_pos (reciprocal_pos double_pos) ih

theorem prefix_dom (f : ℕ → R) (N : ℕ) :
    ∃ d : R, 0 ≤ d ∧ ∀ n, n ≤ N → f n ≤ rate R n*d := by
  induction N with
  | zero =>
    refine ⟨|f 0|,abs_nonneg _,?_⟩
    intro n hn
    rw [Nat.eq_zero_of_le_zero hn,rate,one_mul]
    exact le_abs_self _
  | succ N ih =>
    obtain ⟨d,hd,h⟩ := ih
    let e := recip (rate R (N+1))*|f (N+1)|
    have he : 0 ≤ e := mul_nonneg (reciprocal_pos (rate_pos _)).le (abs_nonneg _)
    refine ⟨d+e,add_nonneg hd he,fun n hn => ?_⟩
    rcases Nat.eq_or_lt_of_le hn with h'|h'
    · subst n
      have hh := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hd (a := e))
        (rate_nonneg (R := R) (N+1))
      unfold e at hh
      rw [← mul_assoc,mul_comm (rate R (N+1)),law _ (rate_pos _).ne',one_mul] at hh
      exact (le_abs_self _).trans hh
    · exact (h n (Nat.le_of_lt_succ h')).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he) (rate_nonneg _))

end CutLocus47.ProjectiveNoChoice.Series

/- Source CutLocus/ProjectiveDecay.lean -/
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

theorem coeff_dom (em : ∀ p : Prop, p ∨ ¬p) {b : R} (hb : 0 ≤ b) :
    ∃ d : R, 0 ≤ d ∧ ∀ n, coeff R n*b^n ≤ rate R n*d := by
  obtain ⟨N,hN⟩ := unbounded_nat em (b+b)
  obtain ⟨d,hd,h⟩ := prefix_dom (fun n => coeff R n*b^n) N
  refine ⟨d,hd,?_⟩
  intro n
  induction n with
  | zero => exact h 0 (Nat.zero_le _)
  | succ n ih =>
    rcases Nat.le_total (n+1) N with h'|h'
    · exact h _ h'
    have hle : (N:R) ≤ (n:R)+1 := by
      obtain ⟨m,hm⟩ := Nat.le.dest h'
      rw [← Nat.cast_succ]
      change (N:R) ≤ ((n+1 : ℕ):R)
      rw [← hm,Nat.cast_add]
      exact le_add_of_nonneg_right (nat_nn _)
    have he := mul_le_mul_of_nonneg_left (hN.le.trans hle) (coeff_pos (R := R) (n+1)).le
    rw [coeff_mul] at he
    have hh := (mul_le_mul_of_nonneg_right he (powNN hb n)).trans ih
    rw [pow_succ]
    apply noGt
    intro hi
    have h2 := add_lt_add hi hi
    rw [← add_mul,rate,half_add] at h2
    exact h2.not_ge (by
      rw [show coeff R (n+1)*(b^n*b)+coeff R (n+1)*(b^n*b) =
        coeff R (n+1)*(b+b)*b^n by ring]
      exact hh)

theorem rapid_of_bound (em : ∀ p : Prop, p ∨ ¬p) {c : ℕ → R} (h : ∀ n, |c n| ≤ coeff R n) :
    Rapid c := by
  intro b hb
  obtain ⟨d,hd,hb'⟩ := coeff_dom em hb
  exact ⟨d,hd,fun n => (mul_le_mul_of_nonneg_right (h n) (powNN hb n)).trans (hb' n)⟩

theorem even_rapid (em : ∀ p : Prop, p ∨ ¬p) : Rapid (evenC R) := by
  apply rapid_of_bound em
  intro n
  rw [evenC,absProduct,sign_abs,one_mul,abs_of_nonneg (coeff_pos _).le]
  exact coeff_mono n n

theorem odd_rapid (em : ∀ p : Prop, p ∨ ¬p) : Rapid (oddC R) := by
  apply rapid_of_bound em
  intro n
  rw [oddC,absProduct,sign_abs,one_mul,abs_of_nonneg (coeff_pos _).le]
  exact coeff_mono n (n+1)

def term (n : ℕ) (x : R) := coeff R n * x^n

theorem power_derivative (n : ℕ) :
    Derives (fun t : R => t^(n+1)) (fun t => ((n:R)+1)*t^n) := by
  induction n with
  | zero =>
    simp only [pow_one,Nat.cast_zero,zero_add,pow_zero,mul_one]
    exact derivative_id
  | succ n ih =>
    have h := times ih (derivative_id (R := R))
    rw [show (fun t : R => t^(n+1+1)) = (fun t : R => t^(n+1)*t) from funext (fun _ => pow_succ _ _)]
    convert h using 1
    funext t
    rw [Nat.cast_succ,pow_succ];ring

theorem term_derivative (n : ℕ) : Derives (term (R := R) (n+1)) (term n) := by
  have h := times (derivative_const (coeff R (n+1))) (power_derivative n)
  have e : (fun t : R => 0*t^(n+1)+coeff R (n+1)*(((n:R)+1)*t^n)) = term n := by
    funext t
    rw [zero_mul,zero_add,← mul_assoc,coeff_mul,term]
  rw [e] at h
  exact h

end CutLocus47.ProjectiveNoChoice.Series

/- Source CutLocus/ProjectivePolynomials.lean -/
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

def co (n : ℕ) (x : R) := trunc (fun j => evenC R j * (x*x)^j) n
def si (n : ℕ) (x : R) := trunc (fun j => oddC R j * (x*x)^j) n * x

theorem co_succ (n : ℕ) (x : R) :
    co (n+1) x = co n x + sign R n * term (n+n) x := by
  rw [co,trunc,co,term,evenC,mul_pow,pow_add,mul_assoc]

theorem si_succ (n : ℕ) (x : R) :
    si (n+1) x = si n x + sign R n * term (n+n+1) x := by
  rw [si,trunc,add_mul,si,term,oddC,mul_pow,pow_succ,pow_add]
  ring

theorem co_one (x : R) : co 1 x = 1 := by
  rw [co_succ 0]
  change (0:R)+1*(1*x^0) = 1
  rw [pow_zero,one_mul,one_mul,zero_add]

theorem si_zero (x : R) : si 0 x = 0 := zero_mul _

theorem co_origin (n : ℕ) : co (n+1) (0:R) = 1 := by
  induction n with
  | zero => exact co_one _
  | succ n ih =>
    rw [co_succ (n+1),ih,term,← Nat.add_assoc (n+1) n 1,pow_succ,mul_zero,mul_zero,mul_zero,add_zero]

theorem si_origin (n : ℕ) : si n (0:R) = 0 := mul_zero _

theorem dterm (a : R) (n : ℕ) :
    Derives (fun x => a * term (n+1) x) (fun x => a * term n x) := by
  simpa only [zero_mul,zero_add] using times (derivative_const a) (term_derivative n)

theorem dsi (n : ℕ) : Derives (si (R := R) n) (co n) := by
  induction n with
  | zero =>
    rw [show (si (R := R) 0) = _ from funext si_zero]
    exact derivative_const 0
  | succ n ih =>
    rw [show si (R := R) (n+1) = _ from funext (si_succ n),
        show co (R := R) (n+1) = _ from funext (co_succ n)]
    exact plus ih (dterm _ _)

theorem dco (n : ℕ) : Derives (co (R := R) (n+1)) (fun x => -si n x) := by
  induction n with
  | zero =>
    simp only [show co (R := R) 1 = _ from funext co_one,si_zero,neg_zero]
    exact derivative_const 1
  | succ n ih =>
    rw [show co (R := R) (n+1+1) = _ from funext (co_succ (n+1))]
    have h : n+1+(n+1) = n+n+1+1 := by omega
    simp only [h,sign,si_succ n,neg_add,← neg_mul]
    exact plus ih (dterm _ _)

end CutLocus47.ProjectiveNoChoice.Series
