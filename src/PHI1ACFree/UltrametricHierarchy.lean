module

public import PHI1ACFree.ClusterDrops

@[expose] public section

/-! # A canonical finite hierarchy extracted from an ultrametric matrix

Every Boolean mask is enumerated by recursion. The list is filtered by the
decidable test that the mask is a proper threshold block at one of the input
matrix's entries. Every actual threshold block occurs in this finite list.
-/

namespace PHI1ACFree.ClusterHeights

open MaskAlgebra

private instance allDecision {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    Decidable (∀ i, P i) := finiteAll P (fun _ => inferInstance)

private instance anyDecision {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    Decidable (∃ i, P i) := finiteAny P (fun _ => inferInstance)

private instance maskEquality {n : ℕ} : DecidableEq (Mask n) := maskDecidableEq n

private instance memberDecision {n : ℕ} (i : Fin n) (A : Mask n) :
    Decidable (Member i A) := inferInstanceAs (Decidable (bit A i = true))

private instance disjointDecision {n : ℕ} (A B : Mask n) : Decidable (Disjoint A B) :=
  inferInstanceAs (Decidable (∀ i, Member i A → Member i B → False))

def allMasks : (n : ℕ) → List (Mask n)
  | 0 => [PUnit.unit]
  | n+1 => (allMasks n).map (fun A => (false, A)) ++
      (allMasks n).map (fun A => (true, A))

theorem mem_allMasks {n : ℕ} (A : Mask n) : A ∈ allMasks n := by
  induction n with
  | zero => cases A; exact List.mem_cons_self
  | succ n ih =>
    rcases A with ⟨b, A⟩
    cases b
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨A, ih A, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨A, ih A, rfl⟩)

theorem mask_ext {n : ℕ} {A B : Mask n} (h : ∀ i, bit A i = bit B i) : A = B := by
  rw [← fromBits_bit A, ← fromBits_bit B]
  exact congrArg fromBits (funext h)

theorem mask_eq_of_members {n : ℕ} {A B : Mask n}
    (h : ∀ i, Member i A ↔ Member i B) : A = B := by
  apply mask_ext
  intro i
  have hh := h i
  cases ha : bit A i <;> cases hb : bit B i <;>
    simp [Member, ha, hb] at hh ⊢

section Ordered

variable {K : Type*} [Zero K] [LinearOrder K]

theorem maxFin_eq_zero_or_attained {n : ℕ} (f : Fin n → K) :
    maxFin f = 0 ∨ ∃ i, maxFin f = f i := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    by_cases h : f 0 ≤ maxFin (fun i : Fin n => f i.succ)
    · rw [maxFin, max_eq_right h]
      rcases ih (fun i : Fin n => f i.succ) with hz | ⟨j, hj⟩
      · exact Or.inl hz
      · exact Or.inr ⟨j.succ, hj⟩
    · exact Or.inr ⟨0, max_eq_left (le_of_not_ge h)⟩

/-- Threshold blocks only change at one of the original finite distances. -/
theorem threshold_eq_at_entry {n : ℕ} {d : Fin n → Fin n → K}
    (hd : IsUltrametric d) {t : K} (ht : 0 ≤ t) (i : Fin n) :
    ∃ j : Fin n, threshold d t i = threshold d (d i j) i := by
  let B := threshold d t i
  let f : Fin n → K := fun j => if Member j B then d i j else 0
  have hi : Member i B := member_threshold_self hd ht i
  have hmax : maxFin f ≤ t := by
    apply maxFin_le _ ht
    intro j
    by_cases hj : Member j B
    · rw [show f j = d i j from if_pos hj]
      exact (member_threshold_iff d t i j).mp hj
    · rw [show f j = 0 from if_neg hj]
      exact ht
  have hex : ∃ j, Member j B ∧ maxFin f = d i j := by
    rcases maxFin_eq_zero_or_attained f with hz | ⟨j, hj⟩
    · exact ⟨i, hi, hz.trans (hd.diagonal i).symm⟩
    · by_cases hm : Member j B
      · exact ⟨j, hm, hj.trans (if_pos hm)⟩
      · have hz : maxFin f = 0 := hj.trans (if_neg hm)
        exact ⟨i, hi, hz.trans (hd.diagonal i).symm⟩
  obtain ⟨j, hj, he⟩ := hex
  refine ⟨j, mask_eq_of_members ?_⟩
  intro u
  constructor
  · intro hu
    apply (member_threshold_iff d (d i j) i u).mpr
    have hh := le_maxFin f u
    rw [show f u = d i u from if_pos hu, he] at hh
    exact hh
  · intro hu
    apply (member_threshold_iff d t i u).mpr
    exact ((member_threshold_iff d (d i j) i u).mp hu).trans (he ▸ hmax)

theorem threshold_compatible {n : ℕ} {d : Fin n → Fin n → K}
    (hd : IsUltrametric d) (t s : K) (i j : Fin n) :
    Compat (threshold d t i) (threshold d s j) := by
  by_cases hdis : Disjoint (threshold d t i) (threshold d s j)
  · exact Or.inl hdis
  · have hex : ∃ u, Member u (threshold d t i) ∧ Member u (threshold d s j) := by
      by_cases h : ∃ u, Member u (threshold d t i) ∧ Member u (threshold d s j)
      · exact h
      · exact False.elim (hdis (fun u hu hv => h ⟨u, hu, hv⟩))
    obtain ⟨u, hu, hv⟩ := hex
    have incl {a b : K} {r q : Fin n} (hab : a ≤ b)
        (hr : Member u (threshold d a r)) (hq : Member u (threshold d b q)) :
        Below (threshold d a r) (threshold d b q) := by
      apply (below_iff_bits _ _).mpr
      intro v hvm
      apply (member_threshold_iff d b q v).mpr
      have hqu := (member_threshold_iff d b q u).mp hq
      have hvu := (pair_le_threshold hd hvm hr).trans hab
      exact (hd.triangle q v u).trans (max_le hqu hvu)
    rcases le_total t s with h | h
    · exact Or.inr (Or.inl (incl h hu hv))
    · exact Or.inr (Or.inr (incl h hv hu))

/-- A fully decidable test using only the finitely many input distances. -/
def IsInputCluster {n : ℕ} (d : Fin n → Fin n → K) (A : Mask n) : Prop :=
  Proper A ∧ ∃ i j, A = threshold d (d i j) i

private instance inputClusterDecision {n : ℕ} (d : Fin n → Fin n → K) (A : Mask n) :
    Decidable (IsInputCluster d A) :=
  inferInstanceAs (Decidable (Proper A ∧ ∃ i j, A = threshold d (d i j) i))

def inputClusters {n : ℕ} (d : Fin n → Fin n → K) : List (Mask n) :=
  (allMasks n).filter (fun A => decide (IsInputCluster d A))

theorem mem_inputClusters_iff {n : ℕ} (d : Fin n → Fin n → K) (A : Mask n) :
    A ∈ inputClusters d ↔ IsInputCluster d A := by
  simp only [inputClusters, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨mem_allMasks A, h⟩⟩

/-- The canonical hierarchy is a literal indexed finite list, without choosing
a maximal hierarchy or a coefficient representation. -/
def inputHierarchy {n : ℕ} (d : Fin n → Fin n → K) :
    Fin (inputClusters d).length → Mask n := fun a => (inputClusters d).get a

theorem inputHierarchy_isHierarchy {n : ℕ} {d : Fin n → Fin n → K}
    (hd : IsUltrametric d) : IsHierarchy (inputHierarchy d) := by
  have hs (a : Fin (inputClusters d).length) : IsInputCluster d (inputHierarchy d a) :=
    (mem_inputClusters_iff d _).mp (List.get_mem _ a)
  constructor
  · intro a; exact (hs a).1
  · intro a b
    obtain ⟨i, j, ha⟩ := (hs a).2
    obtain ⟨u, v, hb⟩ := (hs b).2
    rw [ha, hb]
    exact threshold_compatible hd _ _ _ _

theorem inputHierarchy_thresholdSupported {n : ℕ} {d : Fin n → Fin n → K}
    (hd : IsUltrametric d) : ThresholdSupported (inputHierarchy d) d := by
  intro t i ht hB
  obtain ⟨j, hj⟩ := threshold_eq_at_entry hd ht i
  have hm : threshold d t i ∈ inputClusters d :=
    (mem_inputClusters_iff d _).mpr ⟨hB, i, j, hj⟩
  obtain ⟨a, ha⟩ := List.mem_iff_get.mp hm
  exact ⟨a, ha⟩

end Ordered

section Reconstruction

variable {K : Type*} [CommRing K] [LinearOrder K] [IsOrderedRing K]

/-- Every literal finite ultrametric has a positive cluster representation on
its explicitly enumerated input hierarchy. No hierarchy or coefficient
decomposition occurs among the assumptions. -/
theorem every_ultrametric_has_nonnegative_cluster_drops {n : ℕ}
    (d : Fin n → Fin n → K) (hd : IsUltrametric d) :
    ∃ w : Fin (inputClusters d).length → K,
      (∀ a, 0 ≤ w a) ∧ d = dropPoint (inputHierarchy d) (height d (full n)) w :=
  ultrametric_exists_nonnegative_drops (inputHierarchy d)
    (inputHierarchy_isHierarchy hd) d hd (inputHierarchy_thresholdSupported hd)

end Reconstruction
end PHI1ACFree.ClusterHeights
