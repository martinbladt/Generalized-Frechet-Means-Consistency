module
public import PHI1Paper.AlgebraicSelection

@[expose] public section
namespace PHI1Paper.AlgebraicSelection
open PhiMeans.ChoiceFree PHI1ACFree CompactAnalysis
set_option autoImplicit false
local notation "C" => CutReal
variable (em : ∀ P : Prop, P ∨ ¬ P)

/-- A selector on an explicitly ordered collection. The proof of inhabitation
is used to construct a cut and is never converted into an arbitrary witness. -/
structure Selector {A : Type} (S : A → Prop) where
  pick : ∀ P : A → Prop, (∃ x, S x ∧ P x) → A
  ok : ∀ (P : A → Prop) (h : ∃ x, S x ∧ P x), S (pick P h) ∧ P (pick P h)

def scalar : Selector Algebraic where
  pick P h := CutUniqueValue.ofUnique (First P) (first_unique em P h)
  ok P h := by
    obtain ⟨x,hx⟩ := (first_unique em P h).exists
    rw [CutUniqueValue.ofUnique_eq _ _ x hx]
    obtain ⟨L,hr,hp,_⟩ := hx
    exact ⟨⟨L,hr⟩,hp⟩

variable {A : Type} {S : A → Prop} {m : ℕ}
def All (S : A → Prop) (x : Fin m → A) : Prop := ∀ i, S (x i)
def prepend (a : A) (v : Fin m → A) : Fin (m+1) → A := Fin.cases a v

def extendSelector (a : Selector S) (t : Selector (All (m:=m) S)) :
    Selector (All (m:=m+1) S) := by
  let Q (P : (Fin (m+1) → A) → Prop) (x : A) := ∃ y, All S y ∧ P (prepend x y)
  have hd (P : (Fin (m+1) → A) → Prop) (h : ∃ v, All S v ∧ P v) :
      ∃ x, S x ∧ Q P x := by
    obtain ⟨v,hv,hp⟩ := h
    have e : prepend (v 0) (fun i => v i.succ) = v := by
      funext i; exact Fin.cases rfl (fun _ => rfl) i
    exact ⟨v 0,hv 0,fun i => v i.succ,fun i => hv _,e.symm ▸ hp⟩
  let first (P : (Fin (m+1) → A) → Prop) (h : ∃ v, All S v ∧ P v) := a.pick (Q P) (hd P h)
  let tail (P : (Fin (m+1) → A) → Prop) (h : ∃ v, All S v ∧ P v) :=
    t.pick (fun y => P (prepend (first P h) y)) (a.ok (Q P) (hd P h)).2
  refine ⟨fun P h => prepend (first P h) (tail P h),fun P h => ?_⟩
  have ht := t.ok (fun y => P (prepend (first P h) y)) (a.ok (Q P) (hd P h)).2
  exact ⟨fun i => Fin.cases (a.ok _ (hd P h)).1 (fun j => ht.1 j) i,ht.2⟩

def vector (a : Selector S) : (n : ℕ) → Selector (All (m:=n) S)
  | 0 => ⟨fun _ _ => Fin.elim0,fun P h => by
      obtain ⟨v,hv,hp⟩ := h
      have e : (Fin.elim0 : Fin 0 → A) = v := funext (fun i => Fin.elim0 i)
      exact e.symm ▸ (show All S v ∧ P v from ⟨hv,hp⟩)⟩
  | n+1 => extendSelector a (vector a n)

def matrix (r d : ℕ) : Selector (All (m:=r) (All (m:=d) Algebraic)) :=
  vector (vector (scalar em) d) r

end PHI1Paper.AlgebraicSelection
