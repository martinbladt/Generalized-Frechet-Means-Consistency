module

public import PHI1ACFree.HierarchyParents

@[expose] public section

/-! # Nonnegative reconstruction of actual ultrametric cells

The finite height-removal argument adapts the existing native proof to the
shared Boolean-mask carrier and supplied ordered scalar structures. Combined
with explicit maximum heights, the final theorem starts from a literal
ultrametric matrix and threshold-defined cell membership.
-/

namespace PHI1ACFree.ClusterHeights

open MaskAlgebra

variable {n k : ℕ}
section PartialOrder

variable {K : Type*} [CommRing K] [PartialOrder K] [IsOrderedRing K]

private instance memberDecision (i : Fin n) (A : Mask n) :
    Decidable (Member i A) := inferInstanceAs (Decidable (bit A i = true))

/-- The root level minus all displayed nonnegative cluster drops. -/
def dropPoint (F : Fin k → Mask n) (H : K) (w : Fin k → K) : Fin n → Fin n → K :=
  fun i j => if i = j then 0 else H -
    finSum (fun a => if Member i (F a) ∧ Member j (F a) then w a else 0)

private theorem tail_lca_extend (F : Fin (k+1) → Mask n)
    {i j : Fin n} {B : Mask n}
    (hB : IsPairLCA (fun a : Fin k => F a.succ) B i j)
    (hhead : Member i (F 0) → Member j (F 0) → Below B (F 0)) :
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
def raisedMatrix (x : (Fin n → Fin n → K)) (A : Mask n) (δ : K) : (Fin n → Fin n → K) :=
  fun i j => if i=j then 0 else x i j+(if Member i A ∧ Member j A then δ else 0)

/-- Raise exactly the remaining descendants of the removed cluster. -/
def raisedHeights (G : Fin k → Mask n) (A : Mask n)
    (h : Fin k → K) (δ : K) : Fin k → K :=
  fun b => h b+(if Below (G b) A then δ else 0)

/-- Removing one proper cluster leaves a legitimate monotone height assignment
after adding its parent drop to every descendant. -/
theorem heightWitness_remove_first (F : Fin (k+1) → Mask n)
    (hF : IsHierarchy F) (x : (Fin n → Fin n → K)) (H : K) (h : Fin (k+1) → K)
    (W : HeightWitness F x H h) (p : Option (Fin k))
    (hp : IsHierarchyParent (fun b : Fin k => F b.succ) (F 0) p) :
    HeightWitness (fun b : Fin k => F b.succ)
      (raisedMatrix x (F 0) (nodeHeight H (fun b : Fin k => h b.succ) p-h 0)) H
      (raisedHeights (fun b : Fin k => F b.succ) (F 0)
        (fun b : Fin k => h b.succ) (nodeHeight H (fun b : Fin k => h b.succ) p-h 0)) := by
  let G : Fin k → Mask n := fun b => F b.succ
  let P : K := nodeHeight H (fun b : Fin k => h b.succ) p
  let δ : K := P-h 0
  have hAP : h 0 ≤ P := by
    cases p with
    | none => exact W.le_root 0
    | some b => exact W.monotone 0 b.succ hp.1
  have hPH : P ≤ H := by
    cases p with
    | none => exact le_rfl
    | some b => exact W.le_root b.succ
  have hδ : 0 ≤ δ := sub_nonneg.mpr hAP
  have hParent (b : Fin k) (hab : Below (F 0) (G b)) : P ≤ h b.succ := by
    exact nodeHeight_mono G (fun b => hF.1 b.succ) H
      (fun b => h b.succ) (fun b => W.le_root b.succ)
      (fun a b hab => W.monotone a.succ b.succ hab) (p := p) (q := some b) (hp.2 b hab)
  have hsum : h 0+δ=P := by dsimp only [δ]; ring
  have hdesc (b : Fin k) (hb : Below (G b) (F 0)) : h b.succ+δ ≤ P := by
    rw [← hsum]
    exact add_le_add (W.monotone b.succ 0 hb) (le_refl δ)
  have hA_lca {i j : Fin n} (hi : Member i (F 0)) (hj : Member j (F 0))
      {B : Mask n} (hB : IsPairLCA G B i j) (hn : ¬ Below B (F 0)) :
      IsPairLCA F (F 0) i j := by
    refine ⟨Or.inr ⟨0,rfl⟩,hi,hj,?_⟩
    intro a
    refine Fin.cases ?_ ?_ a
    · intro _ _; exact below_refl _
    · intro b hbi hbj
      rcases hF.2 0 b.succ with hd | hab | hba
      · exact (hd i hi hbi).elim
      · exact hab
      · exact (hn (below_trans (hB.2.2.2 b hbi hbj) hba)).elim
  change HeightWitness G (raisedMatrix x (F 0) δ) H
    (raisedHeights G (F 0) (fun b => h b.succ) δ)
  constructor
  · exact W.root_nonnegative
  · intro b
    unfold raisedHeights
    by_cases hb : Below (G b) (F 0)
    · rw [if_pos hb]; exact add_nonneg (W.nonnegative b.succ) hδ
    · rw [if_neg hb,add_zero]; exact W.nonnegative b.succ
  · intro b
    unfold raisedHeights
    by_cases hb : Below (G b) (F 0)
    · rw [if_pos hb]; exact le_trans (hdesc b hb) hPH
    · rw [if_neg hb,add_zero]; exact W.le_root b.succ
  · intro b c hbc
    unfold raisedHeights
    by_cases hc : Below (G c) (F 0)
    · have hb := below_trans hbc hc
      rw [if_pos hb,if_pos hc]
      exact add_le_add (W.monotone b.succ c.succ hbc) (le_refl δ)
    · rw [if_neg hc,add_zero]
      by_cases hb : Below (G b) (F 0)
      · rw [if_pos hb]
        have hac : Below (F 0) (G c) := by
          obtain ⟨i,_,_,hi,_⟩ := two_members_of_proper (hF.1 b.succ)
          rcases hF.2 0 c.succ with hd | hac | hca
          · exact (hd i (member_of_below hb hi) (member_of_below hbc hi)).elim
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
      have hrootNot : ¬ Below (full n) (F 0) := by
        obtain ⟨u,hu⟩ := outside_of_proper (hF.1 0)
        exact fun hh => hu (member_of_below hh (member_full u))
      have hx := W.cluster_entry 0 i j hij (hA_lca hpair.1 hpair.2 hLCA hrootNot)
      have he : P=H := by
        cases p with
        | none => rfl
        | some b =>
          have hbi := member_of_below hp.1 hpair.1
          have hbj := member_of_below hp.1 hpair.2
          have hr := hLCA.2.2.2 b hbi hbj
          obtain ⟨u,hu⟩ := outside_of_proper (hF.1 b.succ)
          exact (hu (member_of_below hr (member_full u))).elim
      rw [hx,hsum,he]
    · rw [if_neg hpair,add_zero]
      apply W.root_entry i j hij
      exact tail_lca_extend F hLCA (fun hi hj => (hpair ⟨hi,hj⟩).elim)
  · intro b i j hij hLCA
    unfold raisedMatrix raisedHeights
    rw [if_neg hij]
    by_cases hb : Below (G b) (F 0)
    · have hpair : Member i (F 0) ∧ Member j (F 0) :=
        ⟨member_of_below hb hLCA.2.1,member_of_below hb hLCA.2.2.1⟩
      rw [if_pos hpair,if_pos hb]
      congr 1
      apply W.cluster_entry b.succ i j hij
      exact tail_lca_extend F hLCA (fun _ _ => hb)
    · rw [if_neg hb,add_zero]
      by_cases hpair : Member i (F 0) ∧ Member j (F 0)
      · rw [if_pos hpair]
        have hx := W.cluster_entry 0 i j hij (hA_lca hpair.1 hpair.2 hLCA hb)
        have hab : Below (F 0) (G b) := by
          rcases hF.2 0 b.succ with hd | hab | hba
          · exact (hd i hpair.1 hLCA.2.1).elim
          · exact hab
          · exact (hb hba).elim
        have hle : h b.succ ≤ P := by
          cases p with
          | none => exact W.le_root b.succ
          | some c =>
            apply W.monotone b.succ c.succ
            exact hLCA.2.2.2 c (member_of_below hp.1 hpair.1) (member_of_below hp.1 hpair.2)
        have he : P=h b.succ := le_antisymm (hParent b hab) hle
        rw [hx,hsum,he]
      · rw [if_neg hpair,add_zero]
        apply W.cluster_entry b.succ i j hij
        exact tail_lca_extend F hLCA (fun hi hj => (hpair ⟨hi,hj⟩).elim)

/-- Every monotone LCA-height assignment has actual nonnegative cluster drops.
The root level is preserved exactly. -/
theorem exists_dropPoint_of_heightWitness (F : Fin k → Mask n)
    (hF : IsHierarchy F) (x : (Fin n → Fin n → K)) (H : K) (h : Fin k → K)
    (W : HeightWitness F x H h) :
    ∃ w : Fin k → K, (∀ a, 0 ≤ w a) ∧ x=dropPoint F H w := by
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
      exact ⟨Or.inl rfl,member_full i,member_full j,
        fun a => Fin.elim0 a⟩
  | succ k ih =>
    let G : Fin k → Mask n := fun b => F b.succ
    obtain ⟨u,_,_,hu,_⟩ := two_members_of_proper (hF.1 0)
    obtain ⟨p,hp⟩ := exists_hierarchyParent G
      (fun a b => hF.2 a.succ b.succ) (F 0) ⟨u,hu⟩
    let δ : K := nodeHeight H (fun b : Fin k => h b.succ) p-h 0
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
          finSum (fun b => if Member i (G b) ∧ Member j (G b) then w b else 0))
        dsimp only [G] at he ⊢
        by_cases hpair : Member i (F 0) ∧ Member j (F 0)
        · rw [if_pos hpair] at he ⊢
          calc
            x i j=(x i j+δ)-δ := by ring
            _ = _ := by rw [he]; ring_nf
        · rw [if_neg hpair,zero_add]
          rw [if_neg hpair,add_zero] at he
          convert he using 1 <;> congr 1


end PartialOrder

section OrderedBridge

variable {K : Type*} [CommRing K] [LinearOrder K] [IsOrderedRing K]

/-- Every actual finite ultrametric in a threshold-defined hierarchy cell has
nonnegative cluster-drop coefficients. The root level is the computed maximum
of its original entries, not an additional assumed height assignment. -/
theorem ultrametric_exists_nonnegative_drops (F : Fin k → Mask n)
    (hF : IsHierarchy F) (d : Fin n → Fin n → K)
    (hd : IsUltrametric d) (hcell : ThresholdSupported F d) :
    ∃ w : Fin k → K, (∀ a, 0 ≤ w a) ∧
      d = dropPoint F (height d (full n)) w :=
  exists_dropPoint_of_heightWitness F hF d (height d (full n))
    (fun a => height d (F a)) (heightWitness_of_ultrametric hd F hcell)

end OrderedBridge
end PHI1ACFree.ClusterHeights
