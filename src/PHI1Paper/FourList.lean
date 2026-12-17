module
public import PHI1Paper.KleinObstruction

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

open FinitePartialPermutation
attribute [local instance 3000] branchGroup
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

abbrev L := Fin 4
abbrev T4 := L × L × L × L
def code4 (s : P 4) : T4 := (s 0,s 1,s 2,s 3)

theorem equal_of_code {s t : P 4} (e : code4 s=code4 t) : s=t := by
  unfold code4 at e
  simp only [Prod.mk.injEq] at e
  apply Equiv.ext
  intro i
  rcases (by decide : ∀ x : L, x=0 ∨ x=1 ∨ x=2 ∨ x=3) i with rfl|rfl|rfl|rfl
  · exact e.1
  · exact e.2.1
  · exact e.2.2.1
  · exact e.2.2.2

def tri (a b c : L) := (swap a b).trans (swap a c)
def quad (b c d : L) := (tri 0 b c).trans (swap 0 d)

def third (i : L) : P 4 := match i.val with
  | 0 => tri 1 2 3
  | 1 => tri 0 2 3
  | 2 => tri 0 1 3
  | _ => tri 0 1 2

def quarter (i : Fin 3) : P 4 := match i.val with
  | 0 => quad 2 1 3
  | 1 => quad 1 2 3
  | _ => quad 1 3 2

def listed (t : T4) : Prop :=
  t=code4 (Equiv.refl _) ∨
  (∃ i, t=code4 (double i)) ∨
  (∃ i, t=code4 (third i) ∨ t=code4 (third i).symm) ∨
  (∃ i, t=code4 (quarter i) ∨ t=code4 (quarter i).symm) ∨
  ∃ a b : L, a≠b ∧ t=code4 (swap a b)

local instance (priority := 4000) smallForall {m : ℕ} (R : Fin m → Prop) [DecidablePred R] :
    Decidable (∀ i, R i) := ClusterHeights.finiteAll R (fun _ => inferInstance)
local instance (priority := 4000) smallExists {m : ℕ} (R : Fin m → Prop) [DecidablePred R] :
    Decidable (∃ i, R i) := ClusterHeights.finiteAny R (fun _ => inferInstance)
instance listDecision (t : T4) : Decidable (listed t) := by unfold listed; infer_instance

theorem table4 : ∀ a b c d : L, a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d ∨
    listed (a,b,c,d) := by decide

theorem list_exhaustive (a b c d : L) (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c)
    (bd : b≠d) (cd : c≠d) : listed (a,b,c,d) := by
  rcases table4 a b c d with h|h|h|h|h|h|h
  · exact (ab h).elim
  · exact (ac h).elim
  · exact (ad h).elim
  · exact (bc h).elim
  · exact (bd h).elim
  · exact (cd h).elim
  · exact h

theorem leaf_cases (s : P 4) :
    s=Equiv.refl _ ∨ (∃ i, s=double i) ∨ (∃ i, s=third i ∨ s=(third i).symm) ∨
    (∃ i, s=quarter i ∨ s=(quarter i).symm) ∨ ∃ a b, a≠b ∧ s=swap a b := by
  have h : listed (code4 s) := list_exhaustive _ _ _ _ (s.injective.ne (by decide))
    (s.injective.ne (by decide)) (s.injective.ne (by decide)) (s.injective.ne (by decide))
    (s.injective.ne (by decide)) (s.injective.ne (by decide))
  rcases h with h|⟨i,h⟩|⟨i,h|h⟩|⟨i,h|h⟩|⟨a,b,g,h⟩
  · exact .inl (equal_of_code h)
  · exact .inr (.inl ⟨i,equal_of_code h⟩)
  · exact .inr (.inr (.inl ⟨i,.inl (equal_of_code h)⟩))
  · exact .inr (.inr (.inl ⟨i,.inr (equal_of_code h)⟩))
  · exact .inr (.inr (.inr (.inl ⟨i,.inl (equal_of_code h)⟩)))
  · exact .inr (.inr (.inr (.inl ⟨i,.inr (equal_of_code h)⟩)))
  · exact .inr (.inr (.inr (.inr ⟨a,b,g,equal_of_code h⟩)))

theorem square_quarter (i : Fin 3) : (quarter i).trans (quarter i)=double i :=
  equal_of_code ((by decide : ∀ i, code4 ((quarter i).trans (quarter i))=code4 (double i)) i)

theorem two_doubles : ∀ i j : Fin 3, i≠j → ∀ k, k=i ∨ k=j ∨
    code4 (double k)=code4 ((double i).trans (double j)) := by decide

theorem third_moves : ∀ i j, ∃ k, k≠j ∧
    code4 (((third i).symm.trans (double j)).trans (third i))=code4 (double k) := by decide

theorem third_product : ∀ i j, i≠j → ∃ k,
    code4 ((third i).trans (third j))=code4 (double k) ∨
    code4 ((third i).trans (third j).symm)=code4 (double k) := by decide

end PHI1Paper.LinkParity
