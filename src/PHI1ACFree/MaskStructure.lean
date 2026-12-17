module

public import PHI1ACFree.MaskAlgebra

@[expose] public section

namespace PHI1ACFree.MaskAlgebra

def fromBits : {n : ℕ} → (Fin n → Bool) → Mask n
  | 0, _ => PUnit.unit
  | _ + 1, f => (f 0, fromBits (fun i => f i.succ))

theorem bit_fromBits {n : ℕ} (f : Fin n → Bool) (i : Fin n) :
    bit (fromBits f) i = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih => exact Fin.cases rfl (fun j => ih (fun k => f k.succ) j) i

theorem fromBits_bit {n : ℕ} (A : Mask n) : fromBits (bit A) = A := by
  induction n with
  | zero => cases A; rfl
  | succ n ih => exact Prod.ext rfl (ih A.2)

theorem bit_full {n : ℕ} (i : Fin n) : bit (full n) i = true := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih => exact Fin.cases rfl (fun j => ih j) i

theorem bit_erase_same {n : ℕ} (A : Mask n) (i : Fin n) : bit (erase A i) i = false := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih => exact Fin.cases rfl (fun j => ih A.2 j) i

theorem bit_erase_other {n : ℕ} (A : Mask n) (i j : Fin n) (hji : j ≠ i) :
    bit (erase A i) j = bit A j := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun i' => ?_) i hji
    · intro hj
      refine Fin.cases ?_ (fun _ _ => rfl) j hj
      exact fun hh => False.elim (hh rfl)
    · intro hj
      refine Fin.cases (fun _ => rfl) (fun j' hh => ?_) j hj
      exact ih A.2 i' j' (fun he => hh (congrArg Fin.succ he))

theorem erase_below {n : ℕ} (A : Mask n) (i : Fin n) : Below (erase A i) A := by
  apply (below_iff_bits _ _).mpr
  intro j hj
  by_cases h : j = i
  · subst j
    rw [bit_erase_same] at hj
    exact Bool.noConfusion hj
  · rwa [bit_erase_other A i j h] at hj

theorem root_and_erased_below_iff {n : ℕ} (B A : Mask n) (i : Fin n)
    (hi : bit B i = true) :
    (bit A i = true ∧ Below (erase B i) A) ↔ Below B A := by
  constructor
  · rintro ⟨hroot, herase⟩
    apply (below_iff_bits _ _).mpr
    intro j hj
    by_cases h : j = i
    · subst j; exact hroot
    · apply (below_iff_bits _ _).mp herase j
      rwa [bit_erase_other B i j h]
  · intro h
    exact ⟨(below_iff_bits _ _).mp h i hi, below_trans (erase_below B i) h⟩

theorem full_below_eq {n : ℕ} (A : Mask n) (h : Below (full n) A) : A = full n := by
  induction n with
  | zero => cases A; rfl
  | succ n ih =>
    rcases A with ⟨b, A⟩
    have hb : b = true := h.1 rfl
    have ht := ih A h.2
    exact Prod.ext hb ht

theorem card_erase_add_one {n : ℕ} (A : Mask n) (i : Fin n) (hi : bit A i = true) :
    card (erase A i) + 1 = card A := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i hi
    · intro h
      change A.1 = true at h
      simp only [erase, Fin.cases_zero, card, h, Bool.false_eq_true, ↓reduceIte, zero_add]
      omega
    · intro h
      have ht := ih A.2 j h
      change (if A.1 then 1 else 0) + card (erase A.2 j) + 1 =
        (if A.1 then 1 else 0) + card A.2
      omega

theorem exists_bit_of_card_pos {n : ℕ} (A : Mask n) (h : 0 < card A) :
    ∃ i : Fin n, bit A i = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero 0 h)
  | succ n ih =>
    rcases A with ⟨b, A⟩
    cases b
    · have ht : 0 < card A := by simpa only [card, Bool.false_eq_true, ↓reduceIte, zero_add] using h
      obtain ⟨i, hi⟩ := ih A ht
      exact ⟨i.succ, hi⟩
    · exact ⟨0, rfl⟩

theorem proper_not_full_below {n : ℕ} {A : Mask n} (hA : Proper A) :
    ¬ Below (full n) A := by
  intro h
  have he := full_below_eq A h
  have hc := hA.2
  rw [he, card_full] at hc
  exact Nat.lt_irrefl n hc

end PHI1ACFree.MaskAlgebra
