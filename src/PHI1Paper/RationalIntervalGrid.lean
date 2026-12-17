module

public import PHI1Paper.Native.ChoiceFreeRadialLossNets

@[expose] public section

/-! The finite rational interval grid needed for loss-profile nets.
This preserves the original one-dimensional grid proof and does not import
unrelated Euclidean matrix or minimizing-velocity constructions. -/
namespace PhiMeans.ChoiceFree.CutEuclidean
open Set BracketedReal
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private theorem rational_natCast_mono_grid {i j : ℕ} (h : i ≤ j) : (i : Q) ≤ (j : Q) := by
  induction h with
  | refl => exact le_rfl
  | step h ih =>
    rw [Nat.cast_succ]
    exact ih.trans (le_add_of_nonneg_right (by decide : (0 : Q) ≤ 1))

/-- Spacing of a rational interval grid with `m+1` subdivisions. -/
def rationalIntervalGridStep (a b : Q) (m : ℕ) : Q := (b - a) * natReciprocal m

/-- The arithmetic progression generating the interval grid. -/
def rationalIntervalGridNode (a b : Q) (m k : ℕ) : Q :=
  a + (k : Q) * rationalIntervalGridStep a b m

theorem rationalIntervalGridStep_nonnegative {a b : Q} (hab : a ≤ b) (m : ℕ) :
    0 ≤ rationalIntervalGridStep a b m :=
  mul_nonneg (sub_nonneg.mpr hab) (natReciprocal_pos m).le

theorem rationalIntervalGridStep_positive {a b : Q} (hab : a < b) (m : ℕ) :
    0 < rationalIntervalGridStep a b m :=
  mul_pos (sub_pos.mpr hab) (natReciprocal_pos m)

@[simp] theorem rationalIntervalGridNode_zero (a b : Q) (m : ℕ) :
    rationalIntervalGridNode a b m 0 = a := by
  rw [rationalIntervalGridNode, Nat.cast_zero, zero_mul, _root_.add_zero]

theorem rationalIntervalGridNode_succ (a b : Q) (m k : ℕ) :
    rationalIntervalGridNode a b m (k + 1) =
      rationalIntervalGridNode a b m k + rationalIntervalGridStep a b m := by
  unfold rationalIntervalGridNode
  rw [Nat.cast_succ, add_mul, one_mul, _root_.add_assoc]

@[simp] theorem rationalIntervalGridNode_last (a b : Q) (m : ℕ) :
    rationalIntervalGridNode a b m (m + 1) = b := by
  unfold rationalIntervalGridNode rationalIntervalGridStep
  calc
    _ = a + (b - a) * (natReciprocal m * ((m + 1 : ℕ) : Q)) := by ring
    _ = b := by rw [natReciprocal_mul_cast, mul_one]; abel

theorem rationalIntervalGridNode_mono {a b : Q} (hab : a ≤ b) {m i j : ℕ} (hij : i ≤ j) :
    rationalIntervalGridNode a b m i ≤ rationalIntervalGridNode a b m j := by
  unfold rationalIntervalGridNode
  exact IsOrderedAddMonoid.add_le_add_right _ _
    (mul_le_mul_of_nonneg_right (rational_natCast_mono_grid hij)
      (rationalIntervalGridStep_nonnegative hab m)) a

theorem rationalIntervalGridNode_mem {a b : Q} (hab : a ≤ b) {m : ℕ} (i : Fin (m + 2)) :
    a ≤ rationalIntervalGridNode a b m i ∧ rationalIntervalGridNode a b m i ≤ b := by
  constructor
  · have h := rationalIntervalGridNode_mono hab (m := m) (Nat.zero_le i.val)
    rwa [rationalIntervalGridNode_zero] at h
  · have hi : i.val ≤ m + 1 := Nat.le_of_lt_succ i.isLt
    have hl := rationalIntervalGridNode_mono hab (m := m) hi
    rwa [rationalIntervalGridNode_last] at hl

/-- A cut in a rational interval is within one mesh spacing of a rational
node of the grid. The scan uses locatedness at successive nodes, so no
comparison of a cut with a grid node is assumed decidable. -/
theorem exists_rationalIntervalGridNode_near {a b : Q} (hab : a ≤ b) (m : ℕ)
    (x : C) (ha : ofBase a ≤ x) (hb : x ≤ ofBase b) :
    ∃ i : Fin (m + 2), cutDistanceData.dist x (ofBase (rationalIntervalGridNode a b m i)) ≤
      ofBase (rationalIntervalGridStep a b m) := by
  let step := rationalIntervalGridStep a b m
  have hs : (0 : C) ≤ ofBase step := ofBase_le_iff.mpr (rationalIntervalGridStep_nonnegative hab m)
  by_cases he : a = b
  · rw [← he] at hb
    refine ⟨0, ?_⟩
    rw [show (0 : Fin (m + 2)).val = 0 by rfl, rationalIntervalGridNode_zero,
      (cutDistanceData.eq_zero_iff _ _).mpr (BracketedReal.le_antisymm hb ha)]
    exact hs
  have hstep : 0 < step := rationalIntervalGridStep_positive (lt_of_le_of_ne hab he) m
  let p := rationalIntervalGridNode a b m
  have hnode (k : ℕ) : p (k + 1) = p k + step := rationalIntervalGridNode_succ a b m k
  have hnext (k : ℕ) : p k < p (k + 1) := by
    rw [hnode]
    exact lt_add_of_pos_right _ hstep
  have hscan (k : ℕ) :
      (∃ i : ℕ, i ≤ k ∧ cutDistanceData.dist x (ofBase (p i)) ≤ ofBase step) ∨ ofBase (p k) ≤ x := by
    induction k with
    | zero =>
      exact Or.inr ((congrArg ofBase (rationalIntervalGridNode_zero a b m)).trans_le ha)
    | succ k ih =>
      rcases ih with ⟨i, hi, hdist⟩ | hlo
      · exact Or.inl ⟨i, hi.trans (Nat.le_succ k), hdist⟩
      rcases x.located (hnext (k + 1)) with hlow | hupp
      · exact Or.inr (ofBase_le_of_lower hlow)
      · refine Or.inl ⟨k + 1, le_rfl, (cutDistanceData_dist_le_iff hs).mpr ⟨?_, ?_⟩⟩
        · calc
            x ≤ ofBase (p (k + 2)) := le_ofBase_of_not_lower hupp
            _ = ofBase (p (k + 1)) + ofBase step := by
              change ofBase (p ((k + 1) + 1)) = _
              rw [hnode, ofBase_add]
        · rw [hnode, ofBase_add]
          exact BracketedReal.add_le_add hlo (BracketedReal.le_refl _)
  rcases hscan (m + 1) with ⟨i, hi, hdist⟩ | hlo
  · exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, hdist⟩
  · have hlast : p (m + 1) = b := rationalIntervalGridNode_last a b m
    have hh : x = ofBase (p (m + 1)) := BracketedReal.le_antisymm (hlast.symm ▸ hb) hlo
    exact ⟨Fin.last (m + 1), ((cutDistanceData.eq_zero_iff _ _).mpr hh).trans_le hs⟩


end PhiMeans.ChoiceFree.CutEuclidean
