module

public import PHI1ACFree.Native.ChoiceFreePHI1TreeHeightCells
@[expose] public section

/-! # Explicit finite hierarchy parents

A nonempty leaf set has a least ancestor among a displayed finite laminar
family and the root. The proof is finite induction, not an infinite choice
or a selection of representatives from a quotient.
-/

namespace PhiMeans.ChoiceFree.TreeHeightCells

open TreeClusters TreeClusterGeometry

variable {n k : ℕ}

private instance memberDecision (i : Fin n) (A : Finset (Fin n)) :
    Decidable (Member i A) := inferInstanceAs (Decidable (i ∈ A.val))

private def finiteAll {m : ℕ} (P : Fin m → Prop) (h : ∀ i, Decidable (P i)) :
    Decidable (∀ i, P i) :=
  match m with
  | 0 => .isTrue (fun i => Fin.elim0 i)
  | m+1 =>
    match h 0, finiteAll (fun i : Fin m => P i.succ) (fun i => h i.succ) with
    | .isFalse hn, _ => .isFalse (fun H => hn (H 0))
    | _, .isFalse hn => .isFalse (fun H => hn (fun i => H i.succ))
    | .isTrue h0, .isTrue hs => .isTrue (fun i => Fin.cases h0 hs i)

private instance includedDecision (A B : Finset (Fin n)) : Decidable (Included A B) :=
  finiteAll (fun i => Member i A → Member i B) (fun _ => inferInstance)

private theorem member_universe (i : Fin n) : Member i (finUniverse n) := List.mem_finRange i

private theorem included_universe (A : Finset (Fin n)) : Included A (finUniverse n) :=
  fun i _ => member_universe i

private theorem included_trans {A B D : Finset (Fin n)}
    (hAB : Included A B) (hBD : Included B D) : Included A D :=
  fun i hi => hBD i (hAB i hi)

/-- `none` is the root; `some b` is the displayed cluster at index `b`. -/
def nodeCluster (G : Fin k → Finset (Fin n)) : Option (Fin k) → Finset (Fin n)
  | none => finUniverse n
  | some b => G b

/-- Node heights with the explicit root height. -/
def nodeHeight (H : C) (h : Fin k → C) : Option (Fin k) → C
  | none => H
  | some b => h b

/-- The least ancestor in the finite family together with its root. -/
def IsHierarchyParent (G : Fin k → Finset (Fin n)) (A : Finset (Fin n))
    (p : Option (Fin k)) : Prop :=
  Included A (nodeCluster G p) ∧
    ∀ b, Included A (G b) → Included (nodeCluster G p) (G b)

theorem exists_hierarchyParent (G : Fin k → Finset (Fin n))
    (hG : ∀ a b, Compat (G a) (G b)) (A : Finset (Fin n))
    (hA : ∃ i, Member i A) : ∃ p, IsHierarchyParent G A p := by
  induction k with
  | zero =>
    exact ⟨none,included_universe A,fun b => Fin.elim0 b⟩
  | succ k ih =>
    let T : Fin k → Finset (Fin n) := fun b => G b.succ
    obtain ⟨p,hp⟩ := ih T (fun a b => hG a.succ b.succ)
    let lift : Option (Fin k) → Option (Fin (k+1)) := Option.map Fin.succ
    have hlift (q : Option (Fin k)) : nodeCluster G (lift q)=nodeCluster T q := by
      cases q <;> rfl
    have use_tail (h0 : Included A (G 0) → Included (nodeCluster T p) (G 0)) :
        IsHierarchyParent G A (lift p) := by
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
    by_cases h0 : Included A (G 0)
    · have use_head (hsmall : Included (G 0) (nodeCluster T p)) :
          IsHierarchyParent G A (some 0) := by
        refine ⟨h0,?_⟩
        intro b
        refine Fin.cases ?_ (fun c => ?_) b
        · exact fun _ _ hm => hm
        · intro hb
          exact included_trans hsmall (hp.2 c hb)
      cases p with
      | none =>
        exact ⟨some 0,use_head (included_universe (G 0))⟩
      | some b =>
        rcases hG 0 b.succ with hd | hs | hs
        · obtain ⟨i,hi⟩ := hA
          exact (hd i (h0 i hi) (hp.1 i hi)).elim
        · exact ⟨some 0,use_head hs⟩
        · exact ⟨lift (some b),use_tail (fun _ => hs)⟩
    · exact ⟨lift p,use_tail (fun hh => (h0 hh).elim)⟩

/-- Inclusion-monotone cluster heights extend monotonically to the root. -/
theorem nodeHeight_mono (G : Fin k → Finset (Fin n))
    (hproper : ∀ b, (G b).card<n) (H : C) (h : Fin k → C)
    (hroot : ∀ b, h b≤H)
    (hmono : ∀ a b, Included (G a) (G b) → h a≤h b)
    {p q : Option (Fin k)} (hpq : Included (nodeCluster G p) (nodeCluster G q)) :
    nodeHeight H h p≤nodeHeight H h q := by
  cases p with
  | none =>
    cases q with
    | none => exact le_rfl
    | some b =>
      obtain ⟨i,hi⟩ := cluster_outside (hproper b)
      exact (hi (hpq i (member_universe i))).elim
  | some a =>
    cases q with
    | none => exact hroot a
    | some b => exact hmono a b hpq

end PhiMeans.ChoiceFree.TreeHeightCells
