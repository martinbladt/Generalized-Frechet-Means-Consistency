module
public import PHI1Paper.LocalReduction
public import PHI1Paper.AlgebraicSelection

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

abbrev V := Fin 9
abbrev R3 := Coordinates 3

def Edge (i j : V) : Prop :=
  (i=0 ∧ (j=5 ∨ j=6 ∨ j=7)) ∨ (i=1 ∧ (j=4 ∨ j=6 ∨ j=8)) ∨
  (i=2 ∧ (j=3 ∨ j=7 ∨ j=8)) ∨ (i=3 ∧ j=6) ∨ (i=4 ∧ j=7) ∨ (i=5 ∧ j=8)

instance (i j : V) : Decidable (Edge i j) := by unfold Edge; infer_instance

theorem edge_ne : ∀ i j : V, Edge i j → i≠j := by decide

structure Drawing (v : V → R3) : Prop where
  nz : ∀ i, v i ≠ 0
  rays : ∀ i j, i≠j → ∀ a b : C, 0<a → 0<b → a • v i ≠ b • v j
  proper : ∀ i j, Edge i j → ∀ a b : C, 0<a → 0<b → a • v i + b • v j ≠ 0
  separate : ∀ i j k l, Edge i j → Edge k l → i≠k → i≠l → j≠k → j≠l →
    ∀ a b c d : C, 0≤a → 0≤b → 0≤c → 0≤d → 0<a+b →
      a • v i + b • v j ≠ c • v k + d • v l

include em in
theorem dichotomy {x : C} (hx : x≠0) : 0<x ∨ 0 < -x := by
  rcases cut_le_total_of_em em 0 x with h|h
  · exact Or.inl (lt_of_le_of_ne h hx.symm)
  · exact Or.inr (neg_pos.mpr (lt_of_le_of_ne h hx))

include em in
theorem avoid_list (L : List C) : ∃ t : C, t ∉ L := by
  suffices h : ∃ t : C, ∀ x ∈ L, x<t by
    obtain ⟨t,ht⟩ := h
    exact ⟨t,fun g => (lt_irrefl t) (ht _ g)⟩
  induction L with
  | nil => exact ⟨0,fun _ h => (List.not_mem_nil h).elim⟩
  | cons x L ih =>
    obtain ⟨a,ha⟩ := ih
    have h : ∃ b : C, x ≤ b ∧ a ≤ b := by
      rcases cut_le_total_of_em em x a with u|u
      · exact ⟨a,u,le_rfl⟩
      · exact ⟨x,le_rfl,u⟩
    obtain ⟨b,hx,hb⟩ := h
    have g : b < b+1 := lt_add_of_pos_right _ CutAtomCompletion.one_positive
    refine ⟨b+1,fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl|hy
    · exact hx.trans_lt g
    · exact (ha _ hy).trans (hb.trans_lt g)

theorem collect_finite {n : ℕ} (P : Fin n → C → Prop)
    (h : ∀ i, ∃ L : List C, ∀ x, P i x → x ∈ L) :
    ∃ L : List C, ∀ i x, P i x → x ∈ L := by
  induction n with
  | zero => exact ⟨[],fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨l,hl⟩ := h 0
    obtain ⟨u,hu⟩ := ih (fun j => P j.succ) (fun j => h _)
    refine ⟨l++u,fun i => ?_⟩
    exact Fin.cases (fun x hx => List.mem_append.mpr (.inl (hl x hx)))
      (fun j x hx => List.mem_append.mpr (.inr (hu j x hx))) i

def F (t : C) (x : R3) := x 0 + t*(x 1 + t*x 2)
def G (s : C) (x : R3) := x 1+s*x 2
def U (t s : C) (x y : R3) := F t x * G s y - F t y * G s x
def pole (t s : C) : R3 := fun i => if i=0 then t*s-t*t else if i=1 then -s else 1

include em in
theorem F_finite (x : R3) (hx : x ≠ 0) :
    ∃ L : List C, ∀ t, F t x = 0 → t ∈ L := by
  rcases em (x 2=0) with h|h
  · rcases em (x 1=0) with k|k
    · refine ⟨[],fun t he => False.elim (hx ?_)⟩
      rw [F,h,k,mul_zero,zero_add,mul_zero,add_zero] at he
      funext i
      change x i = 0
      have hi : i=0 ∨ i=1 ∨ i=2 := by omega
      rcases hi with rfl|rfl|rfl <;> assumption
    · obtain ⟨l,hl⟩ := AlgebraicSelection.finite_roots em _ k [x 0]
      refine ⟨l,fun t he => hl t ?_⟩
      rw [F,h,mul_zero,add_zero] at he; exact he
  · exact AlgebraicSelection.finite_roots em _ h [x 0,x 1]

include em in
theorem U_finite (t : C) (x y : R3) (h : F t x • y ≠ F t y • x) :
    ∃ L : List C, ∀ s, U t s x y = 0 → s ∈ L := by
  let w : R3 := F t x • y - F t y • x
  have he (s : C) : U t s x y = w 1+s*w 2 := by
    simp only [U,G,w,Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring
  rcases em (w 2=0) with a|a
  · refine ⟨[],fun s hs => ?_⟩
    rw [he,a,mul_zero,add_zero] at hs
    have e : F t w=0 := by
      simp only [F,w,Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring
    rw [F,a,hs,mul_zero,zero_add,mul_zero,add_zero] at e
    exfalso; apply h; apply sub_eq_zero.mp
    change w=0
    funext i
    change w i = 0
    have hi : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases hi with rfl|rfl|rfl <;> assumption
  · obtain ⟨l,hl⟩ := AlgebraicSelection.finite_roots em _ a [w 1]
    exact ⟨l,fun s hs => hl s ((he s).symm.trans hs)⟩

structure Generic (v : V → R3) (t s : C) : Prop where
  nz : ∀ i, F t (v i)≠0
  sep : ∀ i j, U t s (v i) (v j)=0 → F t (v i) • v j = F t (v j) • v i

include em in
theorem generic_exists {v : V → R3} (D : Drawing v) : ∃ t s, Generic v t s := by
  obtain ⟨lf,hf⟩ := collect_finite (fun i t => F t (v i)=0) (fun i => F_finite em _ (D.nz i))
  obtain ⟨t,ht⟩ := avoid_list em lf
  let bad (i j : V) (s : C) := U t s (v i) (v j)=0 ∧ F t (v i) • v j ≠ F t (v j) • v i
  have h (i : V) : ∃ L : List C, ∀ s, (∃ j, bad i j s) → s∈L := by
    have pair (j : V) : ∃ L : List C, ∀ s, bad i j s → s∈L := by
      rcases em (F t (v i) • v j = F t (v j) • v i) with e|e
      · exact ⟨[],fun _ h => (h.2 e).elim⟩
      · obtain ⟨l,g⟩ := U_finite em t _ _ e
        exact ⟨l,fun s hs => g _ hs.1⟩
    obtain ⟨l,g⟩ := collect_finite (bad i) pair
    exact ⟨l,fun s ⟨j,hj⟩ => g j s hj⟩
  obtain ⟨l,g⟩ := collect_finite (fun i s => ∃ j, bad i j s) h
  obtain ⟨s,hs⟩ := avoid_list em l
  refine ⟨t,s,fun i e => ht (hf i _ e),fun i j e => ?_⟩
  rcases em (F t (v i) • v j = F t (v j) • v i) with hx|hx
  · exact hx
  · exact (hs (g i _ ⟨j,e,hx⟩)).elim

end PHI1Paper.LinkParity
