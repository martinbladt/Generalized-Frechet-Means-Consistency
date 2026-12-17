module
public import PHI1Paper.LinkGeneric

@[expose] public section
namespace PHI1Paper.LinkParity
open PhiMeans.ChoiceFree PHI1ACFree CompactAnalysis
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open ProperTreeCoordinates GeneralTreeGram SharpGramFactor FiniteOrthogonalCongruence
open MaskAlgebra ClusterHeights BranchRestriction
set_option autoImplicit false
local instance : IsOrderedRing CutReal := CutScalars.orderedRing
local notation "C" => CutReal
variable (em : ∀ P : Prop, P ∨ ¬P)

theorem finite_choices {n : ℕ} {X : Type} (P : Fin n → X → Prop)
    (h : ∀ i, ∃ a, P i a) : ∃ f : Fin n → X, ∀ i, P i (f i) := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := h 0
    obtain ⟨f,hf⟩ := ih (fun i => P i.succ) (fun i => h _)
    exact ⟨Fin.cases x f,fun i => Fin.cases hx (fun j => hf j) i⟩

include em in
theorem bool_spec (P : Prop) : ∃ b : Bool, b=true ↔ P := by
  rcases em P with h|h
  · exact ⟨true,fun _ => h,fun _ => rfl⟩
  · exact ⟨false,fun e => Bool.noConfusion e,fun hp => (h hp).elim⟩

def signed (a : Bool) (x : C) : C := if a then x else -x
theorem Uflip (t s : C) (x y : R3) : U t s y x = - U t s x y := by unfold U; ring

variable {v : V → R3} {t s : C}
structure Tags (v : V → R3) (t s : C) (f : V → Bool) (T : V → V → Bool) : Prop where
  sign : ∀ a, 0 < signed (f a) (F t (v a))
  same : ∀ a b, f a=f b → (T a b=true ↔ 0 < U t s (v a) (v b))
  diff : ∀ a b, f a≠f b → T a b=f a

include em in
theorem tags_exist (h : Generic v t s) : ∃ f T, Tags v t s f T := by
  have pos (i : V) : ∃ b, 0 < signed b (F t (v i)) := by
    rcases dichotomy em (h.nz i) with hp|hp
    · exact ⟨true,hp⟩
    · exact ⟨false,hp⟩
  obtain ⟨f,hf⟩ := finite_choices _ pos
  let Q (a b : V) (z : Bool) := (f a=f b → (z=true ↔ 0<U t s (v a) (v b))) ∧
    (f a≠f b → z=f a)
  have aux (a b : V) : ∃ z, Q a b z := by
    by_cases e : f a=f b
    · obtain ⟨z,hz⟩ := bool_spec em (0<U t s (v a) (v b))
      exact ⟨z,fun _ => hz,fun he => (he e).elim⟩
    · exact ⟨f a,fun he => (e he).elim,fun _ => rfl⟩
  obtain ⟨T,hT⟩ := finite_choices (fun a (r : V → Bool) => ∀ b, Q a b (r b)) (fun a => finite_choices (Q a) (aux a))
  exact ⟨f,T,hf,fun a b => (hT a b).1,fun a b => (hT a b).2⟩

variable {f : V → Bool} {T : V → V → Bool}
theorem neg_act {q : ℕ} (a : C) (v : Coordinates q) : (-a) • v = -(a • v) := by
  funext i
  exact neg_mul a (v i)

theorem same_sep (D : Drawing v) (h : Generic v t s) (g : Tags v t s f T)
    {a b : V} (ne : a≠b) (e : f a=f b) : U t s (v a) (v b)≠0 := by
  intro eq
  have p := g.sign a
  have q := g.sign b
  rw [e] at p
  have he := h.sep a b eq
  apply D.rays b a ne.symm _ _ p q
  cases z : f b
  · simp only [signed,Bool.false_eq_true,↓reduceIte,neg_act,he]
  · exact he

include em in
theorem edge_sep (D : Drawing v) (h : Generic v t s) {a b : V} (e : Edge a b) :
    U t s (v a) (v b)≠0 := by
  intro eq
  have he := h.sep a b eq
  have ne := edge_ne a b e
  rcases dichotomy em (h.nz a) with p|p <;> rcases dichotomy em (h.nz b) with q|q
  · exact D.rays b a ne.symm _ _ p q he
  · apply D.proper _ _ e _ _ q p; rw [neg_act,he,neg_add_cancel]
  · apply D.proper _ _ e _ _ q p; rw [neg_act,he,add_neg_cancel]
  · apply D.rays b a ne.symm _ _ p q; rw [neg_act,neg_act,he]

include em in
theorem tournament (D : Drawing v) (h : Generic v t s) (g : Tags v t s f T)
    (a b : V) (ne : a≠b) : T a b = (!(T b a)) := by
  by_cases e : f a=f b
  · have ha := g.same a b e
    have hb := g.same b a e.symm
    rw [Uflip t s (v a) (v b)] at hb
    rcases dichotomy em (same_sep D h g ne e) with p|p
    · have z : T b a=false := Bool.eq_false_iff.mpr (fun ht =>
        (not_lt_of_ge (neg_nonpos.mpr p.le)) (hb.mp ht))
      rw [z,ha.mpr p];rfl
    · have z : T a b=false := Bool.eq_false_iff.mpr (fun ht =>
        (not_lt_of_ge (neg_pos.mp p).le) (ha.mp ht))
      rw [z,hb.mpr p];rfl
  · rw [g.diff _ _ e,g.diff _ _ (Ne.symm e)]
    exact (by decide : ∀ a b : Bool, a≠b → a=(!b)) _ _ e

/-- The incidence of a projected direction with the open sector of an edge. -/
def Hit (p a c d : R3) (z : C) : Prop :=
  ∃ α β γ : C, 0<α ∧ 0<β ∧ 0<γ ∧ α • a - (β • c + γ • d) = z • p

theorem hit_flip {p a c d : R3} {z : C} (h : Hit p a c d z) : Hit p a d c z := by
  obtain ⟨x,y,w,hx,hy,hw,he⟩ := h
  exact ⟨x,w,y,hx,hw,hy,by rw [add_comm (w • d),he]⟩

theorem project_hit (a c d : R3) (hw : 0<U t s c d)
    (hu : 0<U t s c a) (hv : 0<U t s a d) :
    ∃ z, Hit (pole t s) a c d z := by
  let x := U t s c d • a - (U t s a d • c + U t s c a • d)
  have fx : F t x=0 := by
    simp only [x,F,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    unfold U F G; ring
  have gx : G s x=0 := by
    simp only [x,G,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    unfold U F G; ring
  refine ⟨x 2,_,_,_,hw,hv,hu,?_⟩
  change x=x 2 • pole t s
  have q : x 1=-(s*x 2) := eq_neg_of_add_eq_zero_left gx
  have r : x 0 = -(t*(x 1+t*x 2)) := eq_neg_of_add_eq_zero_left fx
  funext i
  rw [Pi.smul_apply,smul_eq_mul,pole]
  have hi : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases hi with rfl|rfl|rfl
  · rw [if_pos rfl,r,q];ring
  · rw [if_neg (by decide),if_pos rfl,q];ring
  · rw [if_neg (by decide),if_neg (by decide),mul_one]

theorem bracket_identity (t s : C) (a c d : R3) :
    U t s c d * F t a = U t s a d * F t c + U t s c a * F t d := by
  unfold U; ring

end PHI1Paper.LinkParity
