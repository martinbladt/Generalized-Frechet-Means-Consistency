module
public import CutLocus47.ProjectiveAmbient

@[expose] public noncomputable section
namespace CutLocus47.ProjectiveNoChoice.Calculus
open Filter Topology Scalar Reciprocal Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

/-! Continuity in an arbitrary parameter space. The scalar topology is still
the interval topology of the cut-real construction. -/
section
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R]
  [TopologicalSpace R] [IntervalBasis R]
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x : X}

theorem at_comp {f : X → Y} {g : Y → Z} (hg : ContinuousAt g (f x))
    (hf : ContinuousAt f x) : ContinuousAt (fun z => g (f z)) x := by
  intro U hU
  exact hf (hg hU)

theorem at_of_cont {f : X → Y} (hf : Continuous f) (x : X) : ContinuousAt f x := by
  intro U hU
  obtain ⟨V,hV,ho,hx⟩ := open_basis.mp hU
  exact open_basis.mpr ⟨f ⁻¹' V,fun _ h => hV h,hf.isOpen_preimage V ho,hx⟩

theorem open_of_mem {U : Set X} (h : ∀ x ∈ U, U ∈ 𝓝 x) : IsOpen U := by
  apply isOpen_of_open_neighborhoods
  intro x hx
  obtain ⟨V,hs,ho,hv⟩ := open_basis.mp (h x hx)
  exact ⟨V,ho,hv,hs⟩

theorem of_at {f : X → Y} (h : ∀ x, ContinuousAt f x) : Continuous f := by
  constructor
  intro U hU
  apply open_of_mem
  intro x hx
  exact h x (open_basis.mpr ⟨U,Set.Subset.rfl,hU,hx⟩)

variable {f g : X → R}

theorem near_input (h : ContinuousAt f x) {e : R} (he : 0 < e) :
    {z | |f z - f x| < e} ∈ 𝓝 x := h (ball_mem (f x) he)

theorem at_add (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun z => f z + g z) x := by
  intro U hU
  obtain ⟨e,he,hu⟩ := (IntervalBasis.mem (f x + g x) U).mp hU
  obtain ⟨d,hd,hde⟩ := factor_small he (add_nonneg (Scalar.one_pos (R := R)).le Scalar.one_pos.le)
  rw [mul_add,mul_one] at hde
  apply mem_of_superset (inter_mem (near_input hf hd) (near_input hg hd))
  rintro z ⟨hz,hw⟩
  apply hu
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans_lt ((add_lt_add hz hw).trans hde)

theorem at_mul (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun z => f z * g z) x := by
  intro U hU
  obtain ⟨e,he,hu⟩ := (IntervalBasis.mem (f x * g x) U).mp hU
  obtain ⟨d,hd,hde⟩ := factor_small he
    (add_nonneg (add_nonneg (abs_nonneg (g x)) Scalar.one_pos.le) (abs_nonneg (f x)))
  apply mem_of_superset (inter_mem (near_input hf hd) (near_input hg (ltMeet hd Scalar.one_pos)))
  rintro z ⟨hfz,hgz⟩
  have hf' : |f z - f x| ≤ d := le_of_lt hfz
  have hg' : |g z - g x| ≤ d := (le_of_lt hgz).trans (lowerLeft _ _)
  have hk : |g z| ≤ |g x| + 1 := by
    have hh := abs_add_le (g x) (g z - g x)
    rw [add_sub_cancel] at hh
    exact hh.trans (add_le_add le_rfl ((le_of_lt hgz).trans (lowerRight _ _)))
  apply hu
  rw [show f z * g z - f x * g x =
    (f z - f x) * g z + (g z - g x) * f x by ring]
  apply (abs_add_le _ _).trans_lt
  rw [absProduct,absProduct]
  rw [mul_add] at hde
  refine lt_of_le_of_lt (add_le_add ?_ ?_) hde
  · exact (mul_le_mul_of_nonneg_right hf' (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left hk hd.le)
  · exact mul_le_mul_of_nonneg_right hg' (abs_nonneg _)

theorem inv_diff {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    recip b - recip a = (a-b) * recip b * recip a := by
  calc
    _ = recip b * (recip a*a) - recip a * (recip b*b) := by rw [law a ha,law b hb,mul_one,mul_one]
    _ = _ := by ring

theorem at_recip (hf : ContinuousAt f x) (hp : 0 < f x) :
    ContinuousAt (fun z => recip (f z)) x := by
  intro U hU
  obtain ⟨e,he,hu⟩ := (IntervalBasis.mem (recip (f x)) U).mp hU
  obtain ⟨a,ha,hax⟩ := between hp
  obtain ⟨d,hd,hde⟩ := factor_small he (mul_pos (reciprocal_pos ha) (reciprocal_pos hp)).le
  apply mem_of_superset (inter_mem (near_input hf hd) (hf (lower_mem hax)))
  rintro z ⟨hz,hw⟩
  change a < f z at hw
  have hpz := ha.trans hw
  have hb : recip (f z) ≤ recip a := by
    apply sub_nonpos.mp
    rw [inv_diff ha.ne' hpz.ne']
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw.le) (reciprocal_pos hpz).le)
      (reciprocal_pos ha).le
  apply hu
  rw [inv_diff hp.ne' hpz.ne',absProduct,absProduct,abs_of_nonneg (reciprocal_pos hpz).le,
    abs_of_nonneg (reciprocal_pos hp).le]
  rw [← mul_assoc] at hde
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (reciprocal_pos hp).le) hde
  apply le_trans (mul_le_mul_of_nonneg_right _ (reciprocal_pos hpz).le)
    (mul_le_mul_of_nonneg_left hb hd.le)
  rw [abs_sub_comm]
  exact le_of_lt hz

end

section Differences
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R]
  [TopologicalSpace R] [IntervalBasis R]

local instance (priority := 2100) prodSpace {E F : Type} [u : TopologicalSpace E]
    [v : TopologicalSpace F] : TopologicalSpace (E × F) := productTopology u v

variable {E : Type} [AddCommGroup E] [Module R E] [TopologicalSpace E]
    {U : Set E} {f g : E → R}

/-- Scalar expressions in continuous linear forms, with inversion on positive domains. -/
inductive Regular (U : Set E) : (E → R) → Prop
  | const (c : R) : Regular U (fun _ => c)
  | lin (f : E → R) (hc : Continuous f)
      (ha : ∀ x y, f (x+y) = f x + f y)
      (hs : ∀ (r : R) x, f (r • x) = r * f x) : Regular U f
  | add {f g : E → R} : Regular U f → Regular U g → Regular U (fun x => f x + g x)
  | mul {f g : E → R} : Regular U f → Regular U g → Regular U (fun x => f x * g x)
  | inv {f : E → R} : Regular U f → (∀ x ∈ U, 0 < f x) → Regular U (fun x => recip (f x))

theorem Regular.neg (h : Regular U f) : Regular U (fun x => -f x) := by
  simpa only [neg_one_mul] using (Regular.const (-1:R)).mul h

theorem Regular.sub (h : Regular U f) (k : Regular U g) : Regular U (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem Regular.atPoint (h : Regular U f) {x : E} (hx : x ∈ U) : ContinuousAt f x := by
  induction h with
  | const => exact const_cont
  | lin _ hc _ _ => exact at_of_cont hc _
  | add _ _ a b => exact at_add a b
  | mul _ _ a b => exact at_mul a b
  | inv _ hp ih => exact at_recip ih (hp x hx)

theorem Regular.pull {F : Type} [AddCommGroup F] [Module R F] [TopologicalSpace F]
    {V : Set F} (h : Regular U f) (u : F → E) (hc : Continuous u)
    (ha : ∀ x y, u (x+y) = u x+u y) (hs : ∀ (r : R) x, u (r • x) = r • u x)
    (hm : ∀ x ∈ V, u x ∈ U) : Regular V (fun x => f (u x)) := by
  induction h with
  | const => exact .const _
  | lin f c a s =>
    exact .lin _ (c.comp hc) (fun x y => by rw [ha,a]) (fun r x => by rw [hs,s])
  | add _ _ a b => exact .add a b
  | mul _ _ a b => exact .mul a b
  | inv _ hp ih => exact .inv ih (fun x hx => hp _ (hm x hx))

/-- Triples along which the first difference quotient has both endpoints in U. -/
def steps (R : Type) [CommRing R] [Module R E] (U : Set E) : Set (E × E × R) :=
  {z | z.1 ∈ U ∧ z.1 + z.2.2 • z.2.1 ∈ U}

def Extends (U : Set E) (f : E → R) (q : E × E × R → R) : Prop :=
  ∀ x v t, (x,v,t) ∈ steps R U → f (x + t • v) = f x + t * q (x,v,t)

def LinearAtZero (U : Set E) (q : E × E × R → R) : Prop :=
  ∀ x ∈ U, (∀ v w, q (x,v+w,0) = q (x,v,0) + q (x,w,0)) ∧
    ∀ (r : R) v, q (x,r • v,0) = r * q (x,v,0)

/-- Iterated jointly continuous extended difference quotients. A witness for each
order is provided inside Prop. There is no choice of a tower of witnesses. -/
def C : ℕ → {X : Type} → [AddCommGroup X] → [Module R X] → [TopologicalSpace X] →
    Set X → (X → R) → Prop
  | 0, _, _, _, _, V, g => ∀ x ∈ V, ContinuousAt g x
  | n+1, _, _, _, _, V, g => (∀ x ∈ V, ContinuousAt g x) ∧
      ∃ q, Extends V g q ∧ LinearAtZero V q ∧ C n (steps R V) q

def Smooth (U : Set E) (f : E → R) := ∀ n, C n U f

theorem Regular.base (h : Regular U f) : Regular (steps R U) (fun z => f z.1) :=
  h.pull Prod.fst continuous_product_fst (fun _ _ => rfl) (fun _ _ => rfl) (fun _ hh => hh.1)

theorem time_reg : Regular (steps R U) (fun z => z.2.2) :=
  .lin _ (continuous_product_snd.comp continuous_product_snd) (fun _ _ => rfl) (fun _ _ => rfl)

theorem Regular.difference (h : Regular U f) :
    ∃ q, Regular (steps R U) q ∧ Extends U f q ∧ LinearAtZero U q := by
  induction h with
  | const c =>
    refine ⟨fun _ => 0,.const 0,fun _ _ _ _ => ?_, fun _ _ => ⟨fun _ _ => ?_,fun _ _ => ?_⟩⟩
    all_goals simp only [mul_zero,add_zero]
  | lin f hc ha hs =>
    refine ⟨fun z => f z.2.1, .lin _ (hc.comp (continuous_product_fst.comp continuous_product_snd))
      (fun x y => ha _ _) (fun r x => hs _ _),fun x v t _ => ?_,fun _ _ => ⟨ha,hs⟩⟩
    rw [ha,hs]
  | @add f g _ _ ih ik =>
    obtain ⟨q,hq,eq,lq⟩ := ih
    obtain ⟨p,hp,ep,lp⟩ := ik
    refine ⟨_,hq.add hp,fun x v t hu => ?_,?_⟩
    · dsimp only; rw [eq x v t hu,ep x v t hu]; ring
    · intro x hx
      constructor
      · intro v w
        dsimp only; rw [(lq x hx).1,(lp x hx).1];ring
      · intro r v
        dsimp only; rw [(lq x hx).2,(lp x hx).2];ring
  | @mul f g hf hg ih ik =>
    obtain ⟨q,hq,eq,lq⟩ := ih
    obtain ⟨p,hp,ep,lp⟩ := ik
    refine ⟨_,(hq.mul hg.base).add ((hf.base.add (time_reg.mul hq)).mul hp),
      fun x v t hu => ?_,?_⟩
    · dsimp only; rw [eq x v t hu,ep x v t hu]; ring
    · intro x hx
      constructor
      · intro v w
        dsimp only; rw [(lq x hx).1,(lp x hx).1];ring
      · intro r v
        dsimp only; rw [(lq x hx).2,(lp x hx).2];ring
  | @inv f hf pos ih =>
    obtain ⟨q,hq,eq,lq⟩ := ih
    have ht := hf.base.add (time_reg.mul hq)
    have hp : ∀ z ∈ steps R U, 0 < f z.1 + z.2.2 * q z := by
      rintro ⟨x,v,t⟩ h
      exact (pos _ h.2).trans_eq (eq x v t h)
    refine ⟨_,(hq.neg.mul (ht.inv hp)).mul (hf.inv pos).base,fun x v t hu => ?_,?_⟩
    · have hh := inv_diff (pos x hu.1).ne' (pos (x+t • v) hu.2).ne'
      dsimp only; rw [eq x v t hu] at hh ⊢
      exact sub_eq_iff_eq_add'.mp (hh.trans (by ring))
    · intro x hx
      constructor
      · intro v w
        dsimp only; rw [(lq x hx).1];simp only [zero_mul,add_zero]; ring
      · intro r v
        dsimp only; rw [(lq x hx).2];simp only [zero_mul,add_zero]; ring

theorem Regular.smooth (h : Regular U f) : Smooth U f := by
  intro n
  induction n generalizing E with
  | zero => exact fun _ hx => h.atPoint hx
  | succ n ih =>
    obtain ⟨q,hq,he,hl⟩ := h.difference
    exact ⟨fun _ hx => h.atPoint hx,q,he,hl,ih hq⟩

end Differences
end CutLocus47.ProjectiveNoChoice.Calculus
