module

public import PHI1ACFree.CanonicalClusterCoefficients

@[expose] public section

/-! # Actual ultrametric reconstruction with no decidable scalar order

Finite suprema compute heights in a semilattice. Propositional excluded middle
is used only to prove existence of a finite table of threshold masks. No
global comparison function, linear-order structure, or choice operator is
constructed. The coefficient existence theorem applies to native cut reals.
-/

namespace PHI1ACFree.LatticeSource

open MaskAlgebra ClusterHeights

private instance maskEquality {n : ℕ} : DecidableEq (Mask n) := maskDecidableEq n

private instance memberDecision {n : ℕ} (i : Fin n) (A : Mask n) :
    Decidable (Member i A) := inferInstanceAs (Decidable (bit A i = true))

private instance anyDecision {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    Decidable (∃ i, P i) := finiteAny P (fun _ => inferInstance)

/-- Finite products of inhabited fibres are proved by recursion, inside Prop. -/
theorem finite_choice {α : Type*} {n : ℕ} (P : Fin n → α → Prop)
    (h : ∀ i, ∃ a, P i a) : ∃ f : Fin n → α, ∀ i, P i (f i) := by
  induction n with
  | zero => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := h 0
    obtain ⟨f, hf⟩ := ih (fun i : Fin n => P i.succ) (fun i => h i.succ)
    exact ⟨Fin.cases a f, fun i => Fin.cases ha hf i⟩

theorem exists_mask_of_predicate (em : ∀ P : Prop, P ∨ ¬ P)
    {n : ℕ} (P : Fin n → Prop) : ∃ A : Mask n, ∀ i, Member i A ↔ P i := by
  induction n with
  | zero => exact ⟨PUnit.unit, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨A, hA⟩ := ih (fun i : Fin n => P i.succ)
    rcases em (P 0) with h0 | h0
    · refine ⟨(true, A), fun i => Fin.cases ?_ hA i⟩
      exact ⟨fun _ => h0, fun _ => rfl⟩
    · refine ⟨(false, A), fun i => Fin.cases ?_ hA i⟩
      exact ⟨fun h => Bool.noConfusion h, fun h => False.elim (h0 h)⟩

section Lattice

variable {K : Type*} [Zero K] [SemilatticeSup K]

def supFin : {n : ℕ} → (Fin n → K) → K
  | 0, _ => 0
  | n+1, f => f 0 ⊔ supFin (fun i : Fin n => f i.succ)

theorem supFin_nonnegative {n : ℕ} (f : Fin n → K) : 0 ≤ supFin f := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (ih (fun i => f i.succ)).trans le_sup_right

theorem le_supFin {n : ℕ} (f : Fin n → K) (i : Fin n) : f i ≤ supFin f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases le_sup_left (fun j => ?_) i
    exact (ih (fun i => f i.succ) j).trans le_sup_right

theorem supFin_le {n : ℕ} (f : Fin n → K) {u : K} (hu : 0 ≤ u)
    (h : ∀ i, f i ≤ u) : supFin f ≤ u := by
  induction n with
  | zero => exact hu
  | succ n ih => exact sup_le (h 0) (ih (fun i => f i.succ) (fun i => h i.succ))

theorem supFin_eq_zero_or_attained (total : ∀ x y : K, x ≤ y ∨ y ≤ x)
    {n : ℕ} (f : Fin n → K) : supFin f = 0 ∨ ∃ i, supFin f = f i := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rcases total (f 0) (supFin (fun i : Fin n => f i.succ)) with h | h
    · rw [supFin, sup_eq_right.mpr h]
      rcases ih (fun i : Fin n => f i.succ) with hz | ⟨j, hj⟩
      · exact Or.inl hz
      · exact Or.inr ⟨j.succ, hj⟩
    · exact Or.inr ⟨0, sup_eq_left.mpr h⟩

structure IsUltrametric {n : ℕ} (d : Fin n → Fin n → K) : Prop where
  diagonal : ∀ i, d i i = 0
  symmetric : ∀ i j, d i j = d j i
  nonnegative : ∀ i j, 0 ≤ d i j
  triangle : ∀ i j k, d i j ≤ d i k ⊔ d j k

def height {n : ℕ} (d : Fin n → Fin n → K) (A : Mask n) : K :=
  supFin (fun i => supFin (fun j => if Member i A ∧ Member j A then d i j else 0))

theorem height_nonnegative {n : ℕ} (d : Fin n → Fin n → K) (A : Mask n) :
    0 ≤ height d A := supFin_nonnegative _

theorem pair_le_height {n : ℕ} (d : Fin n → Fin n → K) {A : Mask n}
    {i j : Fin n} (hi : Member i A) (hj : Member j A) : d i j ≤ height d A := by
  have h1 := le_supFin (fun j => if Member i A ∧ Member j A then d i j else 0) j
  rw [if_pos ⟨hi, hj⟩] at h1
  exact h1.trans (le_supFin
    (fun u => supFin (fun v => if Member u A ∧ Member v A then d u v else 0)) i)

theorem height_le {n : ℕ} (d : Fin n → Fin n → K) (A : Mask n) {u : K}
    (hu : 0 ≤ u) (h : ∀ i j, Member i A → Member j A → d i j ≤ u) : height d A ≤ u := by
  apply supFin_le _ hu
  intro i
  apply supFin_le _ hu
  intro j
  by_cases hp : Member i A ∧ Member j A
  · rw [if_pos hp]; exact h i j hp.1 hp.2
  · rw [if_neg hp]; exact hu

theorem height_mono {n : ℕ} (d : Fin n → Fin n → K) {A B : Mask n}
    (hAB : Below A B) : height d A ≤ height d B := by
  apply height_le d A (height_nonnegative d B)
  intro i j hi hj
  exact pair_le_height d (member_of_below hAB hi) (member_of_below hAB hj)

/-- A threshold block is related to the matrix, without deciding scalar order. -/
def ThresholdAt {n : ℕ} (d : Fin n → Fin n → K) (t : K) (i : Fin n)
    (A : Mask n) : Prop := ∀ j, Member j A ↔ d i j ≤ t

theorem thresholdAt_unique {n : ℕ} {d : Fin n → Fin n → K} {t : K} {i : Fin n}
    {A B : Mask n} (hA : ThresholdAt d t i A) (hB : ThresholdAt d t i B) : A = B :=
  mask_eq_of_members (fun j => (hA j).trans (hB j).symm)

theorem thresholdAt_inner {n : ℕ} {d : Fin n → Fin n → K} (hd : IsUltrametric d)
    {t : K} {i : Fin n} {A : Mask n} (hA : ThresholdAt d t i A)
    {u v : Fin n} (hu : Member u A) (hv : Member v A) : d u v ≤ t := by
  have hu' := (hA u).mp hu
  have hv' := (hA v).mp hv
  rw [hd.symmetric i u] at hu'
  rw [hd.symmetric i v] at hv'
  exact (hd.triangle u v i).trans (sup_le hu' hv')

structure InputBlocks {n : ℕ} (d : Fin n → Fin n → K) where
  block : Fin n → Fin n → Mask n
  spec : ∀ i j, ThresholdAt d (d i j) i (block i j)

theorem exists_inputBlocks (em : ∀ P : Prop, P ∨ ¬ P) {n : ℕ}
    (d : Fin n → Fin n → K) : Nonempty (InputBlocks d) := by
  have hex (i j : Fin n) : ∃ A : Mask n, ThresholdAt d (d i j) i A :=
    exists_mask_of_predicate em (fun v => d i v ≤ d i j)
  have hrows (i : Fin n) : ∃ f : Fin n → Mask n, ∀ j, ThresholdAt d (d i j) i (f j) :=
    finite_choice _ (hex i)
  obtain ⟨blocks, hblocks⟩ := finite_choice _ hrows
  exact ⟨⟨blocks, hblocks⟩⟩

theorem thresholdAt_eq_at_entry (total : ∀ x y : K, x ≤ y ∨ y ≤ x)
    {n : ℕ} {d : Fin n → Fin n → K} (hd : IsUltrametric d)
    {t : K} (ht : 0 ≤ t) {i : Fin n} {A : Mask n}
    (hA : ThresholdAt d t i A) : ∃ j, ThresholdAt d (d i j) i A := by
  let f : Fin n → K := fun j => if Member j A then d i j else 0
  have hi : Member i A := (hA i).mpr ((hd.diagonal i).le.trans ht)
  have hmax : supFin f ≤ t := by
    apply supFin_le _ ht
    intro j
    by_cases hj : Member j A
    · rw [show f j = d i j from if_pos hj]; exact (hA j).mp hj
    · rw [show f j = 0 from if_neg hj]; exact ht
  have hex : ∃ j, Member j A ∧ supFin f = d i j := by
    rcases supFin_eq_zero_or_attained total f with hz | ⟨j, hj⟩
    · exact ⟨i, hi, hz.trans (hd.diagonal i).symm⟩
    · by_cases hm : Member j A
      · exact ⟨j, hm, hj.trans (if_pos hm)⟩
      · exact ⟨i, hi, (hj.trans (if_neg hm)).trans (hd.diagonal i).symm⟩
  obtain ⟨j, _, he⟩ := hex
  refine ⟨j, fun v => ?_⟩
  constructor
  · intro hv
    have hh := le_supFin f v
    rw [show f v = d i v from if_pos hv, he] at hh
    exact hh
  · intro hv
    exact (hA v).mpr (hv.trans (he ▸ hmax))

theorem thresholdAt_compatible (total : ∀ x y : K, x ≤ y ∨ y ≤ x)
    {n : ℕ} {d : Fin n → Fin n → K} (hd : IsUltrametric d)
    {t s : K} {i j : Fin n} {A B : Mask n}
    (hA : ThresholdAt d t i A) (hB : ThresholdAt d s j B) : Compat A B := by
  have either : Disjoint A B ∨ ∃ u, Member u A ∧ Member u B := by
    by_cases h : ∃ u, Member u A ∧ Member u B
    · exact Or.inr h
    · exact Or.inl (fun u hu hv => h ⟨u, hu, hv⟩)
  rcases either with hdis | ⟨u, hu, hv⟩
  · exact Or.inl hdis
  · have incl {C D : Mask n} {a b : K} {r q : Fin n}
        (hC : ThresholdAt d a r C) (hD : ThresholdAt d b q D)
        (hab : a ≤ b) (hcu : Member u C) (hdu : Member u D) : Below C D := by
      apply (below_iff_bits _ _).mpr
      intro v hv
      apply (hD v).mpr
      exact (hd.triangle q v u).trans
        (sup_le ((hD u).mp hdu) ((thresholdAt_inner hd hC hv hcu).trans hab))
    rcases total t s with h | h
    · exact Or.inr (Or.inl (incl hA hB h hu hv))
    · exact Or.inr (Or.inr (incl hB hA h hv hu))

def IsInputCluster {n : ℕ} {d : Fin n → Fin n → K} (Q : InputBlocks d)
    (A : Mask n) : Prop := Proper A ∧ ∃ i j, A = Q.block i j

private instance inputClusterDecision {n : ℕ} {d : Fin n → Fin n → K}
    (Q : InputBlocks d) (A : Mask n) : Decidable (IsInputCluster Q A) :=
  inferInstanceAs (Decidable (Proper A ∧ ∃ i j, A = Q.block i j))

def inputClusters {n : ℕ} {d : Fin n → Fin n → K} (Q : InputBlocks d) : List (Mask n) :=
  (allMasks n).filter (fun A => decide (IsInputCluster Q A))

theorem mem_inputClusters_iff {n : ℕ} {d : Fin n → Fin n → K}
    (Q : InputBlocks d) (A : Mask n) : A ∈ inputClusters Q ↔ IsInputCluster Q A := by
  simp only [inputClusters, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨mem_allMasks A, h⟩⟩

def inputHierarchy {n : ℕ} {d : Fin n → Fin n → K} (Q : InputBlocks d) :
    Fin (inputClusters Q).length → Mask n := fun a => (inputClusters Q).get a

theorem inputHierarchy_isHierarchy (total : ∀ x y : K, x ≤ y ∨ y ≤ x)
    {n : ℕ} {d : Fin n → Fin n → K} (hd : IsUltrametric d) (Q : InputBlocks d) :
    IsHierarchy (inputHierarchy Q) := by
  have hs (a : Fin (inputClusters Q).length) : IsInputCluster Q (inputHierarchy Q a) :=
    (mem_inputClusters_iff Q _).mp (List.get_mem _ a)
  constructor
  · intro a; exact (hs a).1
  · intro a b
    obtain ⟨i, j, ha⟩ := (hs a).2
    obtain ⟨u, v, hb⟩ := (hs b).2
    rw [ha, hb]
    exact thresholdAt_compatible total hd (Q.spec i j) (Q.spec u v)

def ThresholdSupported {n k : ℕ} (F : Fin k → Mask n)
    (d : Fin n → Fin n → K) : Prop :=
  ∀ t i A, 0 ≤ t → Proper A → ThresholdAt d t i A → ∃ a, F a = A

theorem inputHierarchy_thresholdSupported (total : ∀ x y : K, x ≤ y ∨ y ≤ x)
    {n : ℕ} {d : Fin n → Fin n → K} (hd : IsUltrametric d) (Q : InputBlocks d) :
    ThresholdSupported (inputHierarchy Q) d := by
  intro t i A ht hA hthreshold
  obtain ⟨j, hj⟩ := thresholdAt_eq_at_entry total hd ht hthreshold
  have he : A = Q.block i j := thresholdAt_unique hj (Q.spec i j)
  have hm : A ∈ inputClusters Q := (mem_inputClusters_iff Q A).mpr ⟨hA, i, j, he⟩
  obtain ⟨a, ha⟩ := List.mem_iff_get.mp hm
  exact ⟨a, ha⟩

theorem lca_height_eq_distance {n k : ℕ} {d : Fin n → Fin n → K}
    (hd : IsUltrametric d) (Q : InputBlocks d) (F : Fin k → Mask n)
    (hcell : ThresholdSupported F d) {A : Mask n} {i j : Fin n}
    (hij : i ≠ j) (hA : IsPairLCA F A i j) : height d A = d i j := by
  apply le_antisymm
  · have ht := hd.nonnegative i j
    let B := Q.block i j
    have hiB : Member i B := (Q.spec i j i).mpr ((hd.diagonal i).le.trans ht)
    have hjB : Member j B := (Q.spec i j j).mpr le_rfl
    have hAB : Below A B := by
      by_cases hB : Proper B
      · obtain ⟨a, ha⟩ := hcell (d i j) i B ht hB (Q.spec i j)
        rw [← ha] at hiB hjB ⊢
        exact hA.2.2.2 a hiB hjB
      · have hcard : card B = n := by
          have htwo := two_le_card_of_members hij hiB hjB
          have hle := card_le B
          have hn : ¬ card B < n := fun hlt => hB ⟨htwo, hlt⟩
          omega
        exact below_trans (below_full A) (full_below_of_card_eq B hcard)
    apply height_le d A ht
    intro u v hu hv
    exact thresholdAt_inner hd (Q.spec i j) (member_of_below hAB hu) (member_of_below hAB hv)
  · exact pair_le_height d hA.2.1 hA.2.2.1

theorem heightWitness_of_ultrametric {n k : ℕ} {d : Fin n → Fin n → K}
    (hd : IsUltrametric d) (Q : InputBlocks d) (F : Fin k → Mask n)
    (hcell : ThresholdSupported F d) :
    HeightWitness F d (height d (full n)) (fun a => height d (F a)) := by
  constructor
  · exact height_nonnegative d _
  · intro a; exact height_nonnegative d _
  · intro a; exact height_mono d (below_full _)
  · intro a b h; exact height_mono d h
  · exact hd.diagonal
  · intro i j hij hLCA; exact (lca_height_eq_distance hd Q F hcell hij hLCA).symm
  · intro a i j hij hLCA; exact (lca_height_eq_distance hd Q F hcell hij hLCA).symm

end Lattice

section Reconstruction

variable {K : Type*} [CommRing K] [SemilatticeSup K] [IsOrderedRing K]

theorem every_ultrametric_has_valid_coefficients (em : ∀ P : Prop, P ∨ ¬ P)
    (total : ∀ x y : K, x ≤ y ∨ y ≤ x) {n : ℕ}
    (d : Fin n → Fin n → K) (hd : IsUltrametric d) :
    ∃ a : Mask n → K, ValidCoefficients a ∧ d = coefficientPoint (height d (full n)) a := by
  obtain ⟨Q⟩ := exists_inputBlocks em d
  let F := inputHierarchy Q
  have hF : IsHierarchy F := inputHierarchy_isHierarchy total hd Q
  have hcell : ThresholdSupported F d := inputHierarchy_thresholdSupported total hd Q
  have hW := heightWitness_of_ultrametric hd Q F hcell
  obtain ⟨w, hw, hform⟩ := exists_dropPoint_of_heightWitness F hF d (height d (full n))
    (fun a => height d (F a)) hW
  refine ⟨aggregate F w, aggregate_valid F hF w hw, ?_⟩
  rw [coefficientPoint_aggregate]
  exact hform

end Reconstruction
end PHI1ACFree.LatticeSource
