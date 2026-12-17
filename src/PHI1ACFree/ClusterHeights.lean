module

public import PHI1ACFree.MaskStructure

@[expose] public section

/-! # Explicit heights of actual finite ultrametric matrices

All extrema are finite recursion.  A topology cell is described by its actual
threshold blocks, not by assumed existence of coefficients.  Its LCA heights
are computed from the original matrix and reproduce the original entries.
-/

namespace PHI1ACFree.ClusterHeights

open MaskAlgebra

def finiteAll : {n : ℕ} → (P : Fin n → Prop) → (∀ i, Decidable (P i)) →
    Decidable (∀ i, P i)
  | 0, _, _ => isTrue (fun i => Fin.elim0 i)
  | n+1, P, h =>
    match h 0, finiteAll (fun i : Fin n => P i.succ) (fun i => h i.succ) with
    | isFalse h0, _ => isFalse (fun H => h0 (H 0))
    | _, isFalse ht => isFalse (fun H => ht (fun i => H i.succ))
    | isTrue h0, isTrue ht => isTrue (fun i => Fin.cases h0 ht i)

def finiteAny : {n : ℕ} → (P : Fin n → Prop) → (∀ i, Decidable (P i)) →
    Decidable (∃ i, P i)
  | 0, _, _ => isFalse (fun ⟨i, _⟩ => Fin.elim0 i)
  | n+1, P, h =>
    match h 0, finiteAny (fun i : Fin n => P i.succ) (fun i => h i.succ) with
    | isTrue h0, _ => isTrue ⟨0, h0⟩
    | _, isTrue hh => isTrue (by
        obtain ⟨i, hi⟩ := hh
        exact ⟨i.succ, hi⟩)
    | isFalse h0, isFalse ht => isFalse (by
        rintro ⟨i, hi⟩
        have hn : ∀ j : Fin (n+1), ¬ P j :=
          fun j => Fin.cases h0 (fun q hq => ht ⟨q, hq⟩) j
        exact hn i hi)

private instance allDecision {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    Decidable (∀ i, P i) := finiteAll P (fun _ => inferInstance)

private instance anyDecision {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    Decidable (∃ i, P i) := finiteAny P (fun _ => inferInstance)

def maskDecidableEq : (n : ℕ) → DecidableEq (Mask n)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | n+1 =>
    letI := maskDecidableEq n
    inferInstanceAs (DecidableEq (Bool × Mask n))

private instance maskEquality {n : ℕ} : DecidableEq (Mask n) := maskDecidableEq n

def Member {n : ℕ} (i : Fin n) (A : Mask n) : Prop := bit A i = true

private instance memberDecision {n : ℕ} (i : Fin n) (A : Mask n) :
    Decidable (Member i A) := inferInstanceAs (Decidable (bit A i = true))

def Disjoint {n : ℕ} (A B : Mask n) : Prop :=
  ∀ i, Member i A → Member i B → False

def Compat {n : ℕ} (A B : Mask n) : Prop :=
  Disjoint A B ∨ Below A B ∨ Below B A

def IsHierarchy {n k : ℕ} (F : Fin k → Mask n) : Prop :=
  (∀ a, Proper (F a)) ∧ ∀ a b, Compat (F a) (F b)

theorem member_of_below {n : ℕ} {A B : Mask n} (h : Below A B)
    {i : Fin n} (hi : Member i A) : Member i B :=
  (below_iff_bits A B).mp h i hi

theorem member_full {n : ℕ} (i : Fin n) : Member i (full n) := bit_full i

theorem card_pos_of_member {n : ℕ} {A : Mask n} {i : Fin n}
    (hi : Member i A) : 0 < card A := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i hi
    · intro h
      change A.1 = true at h
      simp only [card, h, ↓reduceIte]
      omega
    · intro h
      have ht := ih h
      change 0 < (if A.1 then 1 else 0) + card A.2
      omega

theorem two_le_card_of_members {n : ℕ} {A : Mask n} {i j : Fin n}
    (hij : i ≠ j) (hi : Member i A) (hj : Member j A) : 2 ≤ card A := by
  have hje : Member j (erase A i) := by
    unfold Member
    rw [bit_erase_other A i j hij.symm]
    exact hj
  have he := card_pos_of_member hje
  have hc := card_erase_add_one A i hi
  omega

theorem two_members_of_proper {n : ℕ} {A : Mask n} (hA : Proper A) :
    ∃ i j : Fin n, i ≠ j ∧ Member i A ∧ Member j A := by
  obtain ⟨i, hi⟩ := exists_bit_of_card_pos A (by have := hA.1; omega)
  have hc := card_erase_add_one A i hi
  have he : 0 < card (erase A i) := by have := hA.1; omega
  obtain ⟨j, hj⟩ := exists_bit_of_card_pos (erase A i) he
  have hji : j ≠ i := by
    intro h
    subst j
    rw [bit_erase_same] at hj
    exact Bool.noConfusion hj
  refine ⟨i, j, hji.symm, hi, ?_⟩
  unfold Member
  rwa [bit_erase_other A i j hji] at hj

theorem full_below_of_card_eq {n : ℕ} (A : Mask n) (h : card A = n) :
    Below (full n) A := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rcases A with ⟨b, A⟩
    cases b
    · have hc := card_le A
      simp only [card, Bool.false_eq_true, ↓reduceIte, zero_add] at h
      omega
    · have ht : card A = n := by
        simp only [card, ↓reduceIte] at h
        omega
      exact ⟨fun _ => rfl, ih A ht⟩

theorem outside_of_proper {n : ℕ} {A : Mask n} (hA : Proper A) :
    ∃ i : Fin n, ¬ Member i A := by
  by_cases h : ∃ i : Fin n, ¬ Member i A
  · exact h
  · have hfull : Below (full n) A := by
      apply (below_iff_bits _ _).mpr
      intro i _
      by_cases hi : Member i A
      · exact hi
      · exact False.elim (h ⟨i, hi⟩)
    exact False.elim (proper_not_full_below hA hfull)

section Ordered

variable {K : Type*} [Zero K] [LinearOrder K]

/-- Maximum of the entries together with zero, by literal finite recursion. -/
def maxFin : {n : ℕ} → (Fin n → K) → K
  | 0, _ => 0
  | n+1, f => max (f 0) (maxFin (fun i : Fin n => f i.succ))

theorem maxFin_nonnegative {n : ℕ} (f : Fin n → K) : 0 ≤ maxFin f := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (ih (fun i => f i.succ)).trans (le_max_right _ _)

theorem le_maxFin {n : ℕ} (f : Fin n → K) (i : Fin n) : f i ≤ maxFin f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases (le_max_left _ _) (fun j => ?_) i
    exact (ih (fun i => f i.succ) j).trans (le_max_right _ _)

theorem maxFin_le {n : ℕ} (f : Fin n → K) {u : K} (hu : 0 ≤ u)
    (h : ∀ i, f i ≤ u) : maxFin f ≤ u := by
  induction n with
  | zero => exact hu
  | succ n ih => exact max_le (h 0) (ih (fun i => f i.succ) (fun i => h i.succ))

/-- Literal symmetric, nonnegative, zero-diagonal ultrametric matrices. -/
structure IsUltrametric {n : ℕ} (d : Fin n → Fin n → K) : Prop where
  diagonal : ∀ i, d i i = 0
  symmetric : ∀ i j, d i j = d j i
  nonnegative : ∀ i j, 0 ≤ d i j
  triangle : ∀ i j k, d i j ≤ max (d i k) (d j k)

/-- The largest internal distance, with zero included for the empty mask. -/
def height {n : ℕ} (d : Fin n → Fin n → K) (A : Mask n) : K :=
  maxFin (fun i => maxFin (fun j => if Member i A ∧ Member j A then d i j else 0))

theorem height_nonnegative {n : ℕ} (d : Fin n → Fin n → K) (A : Mask n) :
    0 ≤ height d A := maxFin_nonnegative _

theorem pair_le_height {n : ℕ} (d : Fin n → Fin n → K) {A : Mask n}
    {i j : Fin n} (hi : Member i A) (hj : Member j A) : d i j ≤ height d A := by
  have h1 := le_maxFin (fun j => if Member i A ∧ Member j A then d i j else 0) j
  rw [if_pos ⟨hi, hj⟩] at h1
  exact h1.trans (le_maxFin
    (fun u => maxFin (fun v => if Member u A ∧ Member v A then d u v else 0)) i)

theorem height_le {n : ℕ} (d : Fin n → Fin n → K) (A : Mask n) {u : K}
    (hu : 0 ≤ u) (h : ∀ i j, Member i A → Member j A → d i j ≤ u) :
    height d A ≤ u := by
  apply maxFin_le _ hu
  intro i
  apply maxFin_le _ hu
  intro j
  by_cases hp : Member i A ∧ Member j A
  · rw [if_pos hp]
    exact h i j hp.1 hp.2
  · rw [if_neg hp]
    exact hu

theorem height_mono {n : ℕ} (d : Fin n → Fin n → K) {A B : Mask n}
    (hAB : Below A B) : height d A ≤ height d B := by
  apply height_le d A (height_nonnegative d B)
  intro i j hi hj
  exact pair_le_height d (member_of_below hAB hi) (member_of_below hAB hj)

/-- The actual threshold block, computed pointwise from the distance matrix. -/
def threshold {n : ℕ} (d : Fin n → Fin n → K) (t : K) (i : Fin n) : Mask n :=
  fromBits (fun j => decide (d i j ≤ t))

theorem member_threshold_iff {n : ℕ} (d : Fin n → Fin n → K) (t : K)
    (i j : Fin n) : Member j (threshold d t i) ↔ d i j ≤ t := by
  simp only [Member, threshold, bit_fromBits, decide_eq_true_eq]

theorem member_threshold_self {n : ℕ} {d : Fin n → Fin n → K}
    (hd : IsUltrametric d) {t : K} (ht : 0 ≤ t) (i : Fin n) :
    Member i (threshold d t i) :=
  (member_threshold_iff d t i i).mpr ((hd.diagonal i).le.trans ht)

theorem pair_le_threshold {n : ℕ} {d : Fin n → Fin n → K}
    (hd : IsUltrametric d) {t : K} {i u v : Fin n}
    (hu : Member u (threshold d t i)) (hv : Member v (threshold d t i)) :
    d u v ≤ t := by
  have hu' := (member_threshold_iff d t i u).mp hu
  have hv' := (member_threshold_iff d t i v).mp hv
  rw [hd.symmetric i u] at hu'
  rw [hd.symmetric i v] at hv'
  exact (hd.triangle u v i).trans (max_le hu' hv')

/-- Membership in an actual topology cell: every proper nontrivial threshold
block is a listed cluster.  This does not assume a coefficient decomposition. -/
def ThresholdSupported {n k : ℕ} (F : Fin k → Mask n)
    (d : Fin n → Fin n → K) : Prop :=
  ∀ t i, 0 ≤ t → Proper (threshold d t i) → ∃ a, F a = threshold d t i

/-- A relational LCA in the finite family together with the full leaf set. -/
def IsPairLCA {n k : ℕ} (F : Fin k → Mask n) (A : Mask n)
    (i j : Fin n) : Prop :=
  (A = full n ∨ ∃ a, F a = A) ∧ Member i A ∧ Member j A ∧
    ∀ a, Member i (F a) → Member j (F a) → Below A (F a)

theorem lca_height_eq_distance {n k : ℕ} {d : Fin n → Fin n → K}
    (hd : IsUltrametric d) (F : Fin k → Mask n) (hcell : ThresholdSupported F d)
    {A : Mask n} {i j : Fin n} (hij : i ≠ j) (hA : IsPairLCA F A i j) :
    height d A = d i j := by
  apply le_antisymm
  · have ht := hd.nonnegative i j
    let B := threshold d (d i j) i
    have hiB : Member i B := member_threshold_self hd ht i
    have hjB : Member j B := (member_threshold_iff d (d i j) i j).mpr le_rfl
    have hAB : Below A B := by
      by_cases hB : Proper B
      · obtain ⟨a, ha⟩ := hcell (d i j) i ht hB
        have ha' : F a = B := ha
        rw [← ha'] at hiB hjB ⊢
        exact hA.2.2.2 a hiB hjB
      · have hcard : card B = n := by
          have htwo := two_le_card_of_members hij hiB hjB
          have hle := card_le B
          have hn : ¬ card B < n := fun hlt => hB ⟨htwo, hlt⟩
          omega
        exact below_trans (below_full A) (full_below_of_card_eq B hcard)
    apply height_le d A ht
    intro u v hu hv
    exact pair_le_threshold hd (member_of_below hAB hu) (member_of_below hAB hv)
  · exact pair_le_height d hA.2.1 hA.2.2.1

end Ordered

section HeightData

variable {K : Type*} [Zero K] [PartialOrder K]

/-- All height data are explicit finite maxima of the input matrix. -/
structure HeightWitness {n k : ℕ} (F : Fin k → Mask n)
    (d : Fin n → Fin n → K) (H : K) (h : Fin k → K) : Prop where
  root_nonnegative : 0 ≤ H
  nonnegative : ∀ a, 0 ≤ h a
  le_root : ∀ a, h a ≤ H
  monotone : ∀ a b, Below (F a) (F b) → h a ≤ h b
  diagonal : ∀ i, d i i = 0
  root_entry : ∀ i j, i ≠ j → IsPairLCA F (full n) i j → d i j = H
  cluster_entry : ∀ a i j, i ≠ j → IsPairLCA F (F a) i j → d i j = h a

end HeightData

section OrderedBridge

variable {K : Type*} [Zero K] [LinearOrder K]

/-- Substantive actual-source bridge: a literal ultrametric in its threshold
cell has the required monotone LCA heights, without selecting coefficients. -/
theorem heightWitness_of_ultrametric {n k : ℕ} {d : Fin n → Fin n → K}
    (hd : IsUltrametric d) (F : Fin k → Mask n) (hcell : ThresholdSupported F d) :
    HeightWitness F d (height d (full n)) (fun a => height d (F a)) := by
  constructor
  · exact height_nonnegative d _
  · intro a; exact height_nonnegative d _
  · intro a; exact height_mono d (below_full _)
  · intro a b h; exact height_mono d h
  · exact hd.diagonal
  · intro i j hij hLCA
    exact (lca_height_eq_distance hd F hcell hij hLCA).symm
  · intro a i j hij hLCA
    exact (lca_height_eq_distance hd F hcell hij hLCA).symm

end OrderedBridge
end PHI1ACFree.ClusterHeights
