module

public import PHI1ACFree.ClusterHeights

@[expose] public section

/-! # Finite hierarchy parents and actual relational LCAs

The parent existence proof is finite induction on the displayed family.
Existential witnesses are eliminated only in propositions.  No family of
chosen parents or arbitrary span coefficients is introduced.
-/

namespace PHI1ACFree.ClusterHeights

open MaskAlgebra

variable {n k : ℕ}

def nodeCluster (F : Fin k → Mask n) : Option (Fin k) → Mask n
  | none => full n
  | some a => F a

def nodeHeight {K : Type*} (H : K) (h : Fin k → K) : Option (Fin k) → K
  | none => H
  | some a => h a

def IsHierarchyParent (F : Fin k → Mask n) (A : Mask n)
    (p : Option (Fin k)) : Prop :=
  Below A (nodeCluster F p) ∧
    ∀ b, Below A (F b) → Below (nodeCluster F p) (F b)

theorem exists_hierarchyParent (F : Fin k → Mask n)
    (hF : ∀ a b, Compat (F a) (F b)) (A : Mask n)
    (hA : ∃ i, Member i A) : ∃ p, IsHierarchyParent F A p := by
  induction k with
  | zero => exact ⟨none, below_full A, fun b => Fin.elim0 b⟩
  | succ k ih =>
    let T : Fin k → Mask n := fun b => F b.succ
    obtain ⟨p, hp⟩ := ih T (fun a b => hF a.succ b.succ)
    let lift : Option (Fin k) → Option (Fin (k+1)) := Option.map Fin.succ
    have hlift (q : Option (Fin k)) : nodeCluster F (lift q) = nodeCluster T q := by
      cases q <;> rfl
    have use_tail (h0 : Below A (F 0) → Below (nodeCluster T p) (F 0)) :
        IsHierarchyParent F A (lift p) := by
      constructor
      · rw [hlift]
        exact hp.1
      · intro b
        refine Fin.cases ?_ (fun c => ?_) b
        · intro hb
          rw [hlift]
          exact h0 hb
        · intro hb
          rw [hlift]
          exact hp.2 c hb
    by_cases h0 : Below A (F 0)
    · have use_head (hsmall : Below (F 0) (nodeCluster T p)) :
          IsHierarchyParent F A (some 0) := by
        refine ⟨h0, ?_⟩
        intro b
        refine Fin.cases ?_ (fun c => ?_) b
        · intro _; exact below_refl _
        · intro hb
          exact below_trans hsmall (hp.2 c hb)
      cases p with
      | none => exact ⟨some 0, use_head (below_full (F 0))⟩
      | some b =>
        rcases hF 0 b.succ with hd | hs | hs
        · obtain ⟨i, hi⟩ := hA
          exact False.elim (hd i (member_of_below h0 hi) (member_of_below hp.1 hi))
        · exact ⟨some 0, use_head hs⟩
        · exact ⟨lift (some b), use_tail (fun _ => hs)⟩
    · exact ⟨lift p, use_tail (fun hh => False.elim (h0 hh))⟩

def pairMask (i j : Fin n) : Mask n := fromBits (fun a => decide (a = i ∨ a = j))

theorem member_pairMask_iff (i j a : Fin n) :
    Member a (pairMask i j) ↔ a = i ∨ a = j := by
  simp only [Member, pairMask, bit_fromBits, decide_eq_true_eq]

theorem pairMask_below {i j : Fin n} {A : Mask n}
    (hi : Member i A) (hj : Member j A) : Below (pairMask i j) A := by
  apply (below_iff_bits _ _).mpr
  intro a ha
  rcases (member_pairMask_iff i j a).mp ha with rfl | rfl
  · exact hi
  · exact hj

/-- Every pair has a relational LCA in any displayed finite laminar family. -/
theorem exists_pairLCA (F : Fin k → Mask n)
    (hF : ∀ a b, Compat (F a) (F b)) (i j : Fin n) :
    ∃ A : Mask n, IsPairLCA F A i j := by
  have hi : Member i (pairMask i j) := (member_pairMask_iff i j i).mpr (Or.inl rfl)
  have hj : Member j (pairMask i j) := (member_pairMask_iff i j j).mpr (Or.inr rfl)
  obtain ⟨p, hp⟩ := exists_hierarchyParent F hF (pairMask i j) ⟨i, hi⟩
  refine ⟨nodeCluster F p, ?_, member_of_below hp.1 hi, member_of_below hp.1 hj, ?_⟩
  · cases p with
    | none => exact Or.inl rfl
    | some a => exact Or.inr ⟨a, rfl⟩
  · intro a hai haj
    exact hp.2 a (pairMask_below hai haj)

section Ordered

variable {K : Type*} [Zero K] [PartialOrder K]

theorem nodeHeight_mono (F : Fin k → Mask n) (hproper : ∀ a, Proper (F a))
    (H : K) (h : Fin k → K) (hroot : ∀ a, h a ≤ H)
    (hmono : ∀ a b, Below (F a) (F b) → h a ≤ h b)
    {p q : Option (Fin k)} (hpq : Below (nodeCluster F p) (nodeCluster F q)) :
    nodeHeight H h p ≤ nodeHeight H h q := by
  cases p with
  | none =>
    cases q with
    | none => exact le_rfl
    | some b => exact False.elim (proper_not_full_below (hproper b) hpq)
  | some a =>
    cases q with
    | none => exact hroot a
    | some b => exact hmono a b hpq

end Ordered
end PHI1ACFree.ClusterHeights
