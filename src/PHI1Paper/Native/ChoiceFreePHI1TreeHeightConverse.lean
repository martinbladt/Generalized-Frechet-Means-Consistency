module

public import PHI1Paper.Native.ChoiceFreePHI1TreeHierarchyParent
@[expose] public section

/-! # Exact equivalence with monotone LCA heights

Removing one cluster raises its descendant heights by its nonnegative drop to
the least remaining ancestor. Finite induction then reconstructs all drops.
Repeated clusters are allowed and contribute zero at the appropriate removal
step. This proof uses neither a chosen family of parents nor choice for trees.
-/

namespace PhiMeans.ChoiceFree.TreeHeightCells

open TreeClusters TreeAffine TreeClusterGeometry TreeHierarchyCells

variable {n k : ℕ}

private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

private instance memberDecision (i : Fin n) (A : Finset (Fin n)) :
    Decidable (Member i A) := inferInstanceAs (Decidable (i ∈ A.val))

private instance includedDecision (A B : Finset (Fin n)) :
    Decidable (Included A B) :=
  inferInstanceAs (Decidable (∀ i : Fin n, Member i A → Member i B))

/-- A fully explicit root and proper-cluster height assignment. -/
structure HeightWitness (F : Fin k → Finset (Fin n)) (x : Matrix C n)
    (H : C) (h : Fin k → C) : Prop where
  root_nonnegative : 0 ≤ H
  nonnegative : ∀ a, 0 ≤ h a
  le_root : ∀ a, h a ≤ H
  monotone : ∀ a b, Included (F a) (F b) → h a ≤ h b
  diagonal : ∀ i, x i i=0
  root_entry : ∀ i j, i≠j → IsPairLCA F (finUniverse n) i j → x i j=H
  cluster_entry : ∀ a i j, i≠j → IsPairLCA F (F a) i j → x i j=h a

private theorem included_trans {A B D : Finset (Fin n)}
    (hAB : Included A B) (hBD : Included B D) : Included A D :=
  fun i hi => hBD i (hAB i hi)

private theorem included_root (A : Finset (Fin n)) : Included A (finUniverse n) :=
  fun i _ => List.mem_finRange i

private theorem tail_lca_extend (F : Fin (k+1) → Finset (Fin n))
    {i j : Fin n} {B : Finset (Fin n)}
    (hB : IsPairLCA (fun a : Fin k => F a.succ) B i j)
    (hhead : Member i (F 0) → Member j (F 0) → Included B (F 0)) :
    IsPairLCA F B i j := by
  refine ⟨?_,hB.2.1,hB.2.2.1,?_⟩
  · rcases hB.1 with h | ⟨b,hb⟩
    · exact Or.inl h
    · exact Or.inr ⟨b.succ,hb⟩
  · intro a
    refine Fin.cases ?_ ?_ a
    · exact hhead
    · intro b hi hj
      exact hB.2.2.2 b hi hj

/-- Add back one cluster drop inside its off-diagonal block. -/
def raisedMatrix (x : Matrix C n) (A : Finset (Fin n)) (δ : C) : Matrix C n :=
  fun i j => if i=j then 0 else x i j+(if Member i A ∧ Member j A then δ else 0)

/-- Raise exactly the remaining descendants of the removed cluster. -/
def raisedHeights (G : Fin k → Finset (Fin n)) (A : Finset (Fin n))
    (h : Fin k → C) (δ : C) : Fin k → C :=
  fun b => h b+(if Included (G b) A then δ else 0)

/-- Removing one proper cluster leaves a legitimate monotone height assignment
after adding its parent drop to every descendant. -/
theorem heightWitness_remove_first (F : Fin (k+1) → Finset (Fin n))
    (hF : IsHierarchy F) (x : Matrix C n) (H : C) (h : Fin (k+1) → C)
    (W : HeightWitness F x H h) (p : Option (Fin k))
    (hp : IsHierarchyParent (fun b : Fin k => F b.succ) (F 0) p) :
    HeightWitness (fun b : Fin k => F b.succ)
      (raisedMatrix x (F 0) (nodeHeight H (fun b : Fin k => h b.succ) p-h 0)) H
      (raisedHeights (fun b : Fin k => F b.succ) (F 0)
        (fun b : Fin k => h b.succ) (nodeHeight H (fun b : Fin k => h b.succ) p-h 0)) := by
  let G : Fin k → Finset (Fin n) := fun b => F b.succ
  let P : C := nodeHeight H (fun b : Fin k => h b.succ) p
  let δ : C := P-h 0
  have hAP : h 0 ≤ P := by
    cases p with
    | none => exact W.le_root 0
    | some b => exact W.monotone 0 b.succ hp.1
  have hPH : P ≤ H := by
    cases p with
    | none => exact le_rfl
    | some b => exact W.le_root b.succ
  have hδ : 0 ≤ δ := sub_nonneg.mpr hAP
  have hParent (b : Fin k) (hab : Included (F 0) (G b)) : P ≤ h b.succ := by
    exact nodeHeight_mono G (fun b => (hF.1 b.succ).2) H
      (fun b => h b.succ) (fun b => W.le_root b.succ)
      (fun a b hab => W.monotone a.succ b.succ hab) (p := p) (q := some b) (hp.2 b hab)
  have hsum : h 0+δ=P := by dsimp only [δ]; ring
  have hdesc (b : Fin k) (hb : Included (G b) (F 0)) : h b.succ+δ ≤ P := by
    rw [← hsum]
    exact add_le_add (W.monotone b.succ 0 hb) (le_refl δ)
  have hA_lca {i j : Fin n} (hi : Member i (F 0)) (hj : Member j (F 0))
      {B : Finset (Fin n)} (hB : IsPairLCA G B i j) (hn : ¬ Included B (F 0)) :
      IsPairLCA F (F 0) i j := by
    refine ⟨Or.inr ⟨0,rfl⟩,hi,hj,?_⟩
    intro a
    refine Fin.cases ?_ ?_ a
    · intro _ _ u hu; exact hu
    · intro b hbi hbj
      rcases hF.2 0 b.succ with hd | hab | hba
      · exact (hd i hi hbi).elim
      · exact hab
      · exact (hn (included_trans (hB.2.2.2 b hbi hbj) hba)).elim
  change HeightWitness G (raisedMatrix x (F 0) δ) H
    (raisedHeights G (F 0) (fun b => h b.succ) δ)
  constructor
  · exact W.root_nonnegative
  · intro b
    unfold raisedHeights
    by_cases hb : Included (G b) (F 0)
    · rw [if_pos hb]; exact add_nonneg (W.nonnegative b.succ) hδ
    · rw [if_neg hb,add_zero]; exact W.nonnegative b.succ
  · intro b
    unfold raisedHeights
    by_cases hb : Included (G b) (F 0)
    · rw [if_pos hb]; exact le_trans (hdesc b hb) hPH
    · rw [if_neg hb,add_zero]; exact W.le_root b.succ
  · intro b c hbc
    unfold raisedHeights
    by_cases hc : Included (G c) (F 0)
    · have hb := included_trans hbc hc
      rw [if_pos hb,if_pos hc]
      exact add_le_add (W.monotone b.succ c.succ hbc) (le_refl δ)
    · rw [if_neg hc,add_zero]
      by_cases hb : Included (G b) (F 0)
      · rw [if_pos hb]
        have hac : Included (F 0) (G c) := by
          obtain ⟨i,_,_,hi,_⟩ := cluster_two_members (hF.1 b.succ).1
          rcases hF.2 0 c.succ with hd | hac | hca
          · exact (hd i (hb i hi) (hbc i hi)).elim
          · exact hac
          · exact (hc hca).elim
        exact le_trans (hdesc b hb) (hParent c hac)
      · rw [if_neg hb,add_zero]
        exact W.monotone b.succ c.succ hbc
  · intro i
    exact if_pos rfl
  · intro i j hij hLCA
    unfold raisedMatrix
    rw [if_neg hij]
    by_cases hpair : Member i (F 0) ∧ Member j (F 0)
    · rw [if_pos hpair]
      have hrootNot : ¬ Included (finUniverse n) (F 0) := by
        obtain ⟨u,hu⟩ := cluster_outside (hF.1 0).2
        exact fun hh => hu (hh u (List.mem_finRange u))
      have hx := W.cluster_entry 0 i j hij (hA_lca hpair.1 hpair.2 hLCA hrootNot)
      have he : P=H := by
        cases p with
        | none => rfl
        | some b =>
          have hbi := hp.1 i hpair.1
          have hbj := hp.1 j hpair.2
          have hr := hLCA.2.2.2 b hbi hbj
          obtain ⟨u,hu⟩ := cluster_outside (hF.1 b.succ).2
          exact (hu (hr u (List.mem_finRange u))).elim
      rw [hx,hsum,he]
    · rw [if_neg hpair,add_zero]
      apply W.root_entry i j hij
      exact tail_lca_extend F hLCA (fun hi hj => (hpair ⟨hi,hj⟩).elim)
  · intro b i j hij hLCA
    unfold raisedMatrix raisedHeights
    rw [if_neg hij]
    by_cases hb : Included (G b) (F 0)
    · have hpair : Member i (F 0) ∧ Member j (F 0) :=
        ⟨hb i hLCA.2.1,hb j hLCA.2.2.1⟩
      rw [if_pos hpair,if_pos hb]
      congr 1
      apply W.cluster_entry b.succ i j hij
      exact tail_lca_extend F hLCA (fun _ _ => hb)
    · rw [if_neg hb,add_zero]
      by_cases hpair : Member i (F 0) ∧ Member j (F 0)
      · rw [if_pos hpair]
        have hx := W.cluster_entry 0 i j hij (hA_lca hpair.1 hpair.2 hLCA hb)
        have hab : Included (F 0) (G b) := by
          rcases hF.2 0 b.succ with hd | hab | hba
          · exact (hd i hpair.1 hLCA.2.1).elim
          · exact hab
          · exact (hb hba).elim
        have hle : h b.succ ≤ P := by
          cases p with
          | none => exact W.le_root b.succ
          | some c =>
            apply W.monotone b.succ c.succ
            exact hLCA.2.2.2 c (hp.1 i hpair.1) (hp.1 j hpair.2)
        have he : P=h b.succ := le_antisymm (hParent b hab) hle
        rw [hx,hsum,he]
      · rw [if_neg hpair,add_zero]
        apply W.cluster_entry b.succ i j hij
        exact tail_lca_extend F hLCA (fun hi hj => (hpair ⟨hi,hj⟩).elim)

/-- Every monotone LCA-height assignment has actual nonnegative cluster drops.
The root level is preserved exactly. -/
theorem exists_dropPoint_of_heightWitness (F : Fin k → Finset (Fin n))
    (hF : IsHierarchy F) (x : Matrix C n) (H : C) (h : Fin k → C)
    (W : HeightWitness F x H h) :
    ∃ w : Fin k → C, (∀ a, 0 ≤ w a) ∧ x=dropPoint F H w := by
  induction k generalizing x H with
  | zero =>
    refine ⟨fun a => Fin.elim0 a,fun a => Fin.elim0 a,?_⟩
    funext i j
    unfold dropPoint
    by_cases hij : i=j
    · subst j
      rw [if_pos rfl,W.diagonal i]
    · rw [if_neg hij]
      change x i j=H-0
      rw [sub_zero]
      apply W.root_entry i j hij
      exact ⟨Or.inl rfl,List.mem_finRange i,List.mem_finRange j,
        fun a => Fin.elim0 a⟩
  | succ k ih =>
    let G : Fin k → Finset (Fin n) := fun b => F b.succ
    obtain ⟨u,_,_,hu,_⟩ := cluster_two_members (hF.1 0).1
    obtain ⟨p,hp⟩ := exists_hierarchyParent G
      (fun a b => hF.2 a.succ b.succ) (F 0) ⟨u,hu⟩
    let δ : C := nodeHeight H (fun b : Fin k => h b.succ) p-h 0
    have hδ : 0 ≤ δ := by
      apply sub_nonneg.mpr
      cases p with
      | none => exact W.le_root 0
      | some b => exact W.monotone 0 b.succ hp.1
    obtain ⟨w,hw,hy⟩ := ih G
      ⟨fun b => hF.1 b.succ,fun a b => hF.2 a.succ b.succ⟩
      (raisedMatrix x (F 0) δ) H
      (raisedHeights G (F 0) (fun b => h b.succ) δ)
      (heightWitness_remove_first F hF x H h W p hp)
    refine ⟨Fin.cases δ w,?_,?_⟩
    · intro a
      exact Fin.cases hδ hw a
    · funext i j
      unfold dropPoint
      by_cases hij : i=j
      · subst j
        rw [if_pos rfl,W.diagonal i]
      · rw [if_neg hij]
        have he := congrFun (congrFun hy i) j
        unfold raisedMatrix dropPoint at he
        rw [if_neg hij,if_neg hij] at he
        change x i j=H-((if Member i (F 0) ∧ Member j (F 0) then δ else 0)+
          sumFin (fun b => if Member i (G b) ∧ Member j (G b) then w b else 0))
        dsimp only [G] at he ⊢
        by_cases hpair : Member i (F 0) ∧ Member j (F 0)
        · rw [if_pos hpair] at he ⊢
          calc
            x i j=(x i j+δ)-δ := by ring
            _ = _ := by rw [he]; ring_nf
        · rw [if_neg hpair,zero_add]
          rw [if_neg hpair,add_zero] at he
          convert he using 1 <;> congr 1

/-- Monotone nonnegative LCA heights give nonnegative actual coordinates. -/
theorem heightWitness_nonnegative (F : Fin k → Finset (Fin n))
    (hF : IsHierarchy F) (x : Matrix C n) (H : C) (h : Fin k → C)
    (W : HeightWitness F x H h) : ∀ i j, 0 ≤ x i j := by
  intro i j
  by_cases hij : i=j
  · subst j
    rw [W.diagonal i]
  · obtain ⟨A,hA⟩ := exists_pairLCA F hF.2 i j
    rcases hA.1 with he | ⟨a,he⟩
    · subst A
      rw [W.root_entry i j hij hA]
      exact W.root_nonnegative
    · subst A
      rw [W.cluster_entry a i j hij hA]
      exact W.nonnegative a

/-- The manuscript's complete monotone LCA-height cell equals the actual full
cluster-direction cell, including balanced and unresolved topologies. -/
theorem hierarchyCell_eq_lcaHeightCell (F : Fin k → Finset (Fin n))
    (hn : 2 ≤ n) (hF : IsHierarchy F) : hierarchyCell F=lcaHeightCell F := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    exact hierarchyCell_subset_lcaHeightCell F hn hF hx
  · rintro ⟨hNorm,H,h,hH,hh,hroot,hmono,hdiag,hR,hC⟩
    let W : HeightWitness F x H h := ⟨hH,hh,hroot,hmono,hdiag,hR,hC⟩
    obtain ⟨w,hw,he⟩ := exists_dropPoint_of_heightWitness F hF x H h W
    rw [hierarchyCell_eq_normalizedDropCell F hn hF.1]
    refine ⟨H,w,hw,?_,he,heightWitness_nonnegative F hF x H h W⟩
    apply (dropPoint_projectiveSlice_iff F H w).mp
    rw [← he]
    exact hNorm

end PhiMeans.ChoiceFree.TreeHeightCells
