module

public import PHI1Paper.PowerTangent
public import PHI1Paper.CutSupremum

@[expose] public section

/-! # Actual nonnegative powers of small positive exponent

The centred power-family example needs moments of order P-1, which can
lie below one. This construction is the supremum of the actual positive
Taylor powers below the given radius, together with zero. It has the
usual positive-base formula and value zero at zero.
-/
namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal CutEuclidean
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

theorem momentPower_one_positive : HasPositiveLowerBound (1 : C) :=
  ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one

def momentPowerValues (s r : C) : Set C :=
  {v | v = 0 ∨ ∃ a : PositiveCut, a.1 ≤ r ∧ v = (cutPower a s).1}

theorem momentPowerValues_bounded {s : C} (hs : 0 ≤ s) (r : C) :
    ∃ B, ∀ v ∈ momentPowerValues s r, v ≤ B := by
  let b : PositiveCut := ⟨posPart r+1,
    momentPower_one_positive.mono (le_add_of_nonneg_left (posPart_nonneg r))⟩
  refine ⟨(cutPower b s).1,?_⟩
  intro v hv
  rcases hv with rfl | ⟨a,ha,rfl⟩
  · exact (cutPower b s).2.nonneg
  · exact cutPower_monotone_base hs (ha.trans
      ((le_posPart r).trans (le_add_of_nonneg_right momentPower_one_positive.nonneg)))

/-- Actual r^s for s>0 on the nonnegative ray, extended by zero to r≤0. -/
def momentPower (em : ∀ P : Prop, P ∨ ¬ P) (s : C)
    (hs : HasPositiveLowerBound s) (r : C) : C :=
  cutSupOfBoundedEM em (momentPowerValues s r) ⟨0,Or.inl rfl⟩
    (momentPowerValues_bounded hs.nonneg r)

theorem momentPower_spec (em : ∀ P : Prop, P ∨ ¬ P) (s : C)
    (hs : HasPositiveLowerBound s) (r : C) :
    IsLUB (momentPowerValues s r) (momentPower em s hs r) :=
  cutSupOfBoundedEM_spec em (momentPowerValues s r) ⟨0,Or.inl rfl⟩
    (momentPowerValues_bounded hs.nonneg r)

theorem momentPower_nonnegative (em : ∀ P : Prop, P ∨ ¬ P) (s : C)
    (hs : HasPositiveLowerBound s) (r : C) : 0 ≤ momentPower em s hs r :=
  (momentPower_spec em s hs r).1 (Or.inl rfl)

theorem momentPower_of_positive (em : ∀ P : Prop, P ∨ ¬ P) (s : C)
    (hs : HasPositiveLowerBound s) (r : PositiveCut) :
    momentPower em s hs r.1 = (cutPower r s).1 := by
  apply BracketedReal.le_antisymm
  · apply (momentPower_spec em s hs r.1).2
    intro v hv
    rcases hv with rfl | ⟨a,ha,rfl⟩
    · exact (cutPower r s).2.nonneg
    · exact cutPower_monotone_base hs.nonneg ha
  · exact (momentPower_spec em s hs r.1).1 (Or.inr ⟨r,le_rfl,rfl⟩)

theorem momentPower_of_nonpositive (em : ∀ P : Prop, P ∨ ¬ P) (s : C)
    (hs : HasPositiveLowerBound s) {r : C} (hr : r ≤ 0) :
    momentPower em s hs r = 0 := by
  apply BracketedReal.le_antisymm
  · apply (momentPower_spec em s hs r).2
    intro v hv
    rcases hv with rfl | ⟨a,ha,rfl⟩
    · exact le_rfl
    · obtain ⟨ε,hε,hLower⟩ := a.2
      exact ((not_le_of_gt hε) (ofBase_le_iff.mp
        ((ofBase_le_of_lower hLower).trans (ha.trans hr)))).elim
  · exact momentPower_nonnegative em s hs r

theorem momentPower_monotone (em : ∀ P : Prop, P ∨ ¬ P) (s : C)
    (hs : HasPositiveLowerBound s) : Monotone (momentPower em s hs) := by
  intro r t hrt
  apply (momentPower_spec em s hs r).2
  intro v hv
  apply (momentPower_spec em s hs t).1
  rcases hv with h | ⟨a,ha,hv⟩
  · exact Or.inl h
  · exact Or.inr ⟨a,ha.trans hrt,hv⟩

theorem momentPower_two_positive : HasPositiveLowerBound ((1 : C)+1) :=
  momentPower_one_positive.mono (le_add_of_nonneg_right momentPower_one_positive.nonneg)

/-- A fixed positive translation preserves finite moments of every positive
real order, including orders below one. Both constants are actual powers. -/
theorem shiftedPower_le_affine_momentPower (em : ∀ P : Prop, P ∨ ¬ P)
    (s : C) (hs : HasPositiveLowerBound s) {r R : C}
    (hr : 0 ≤ r) (hR : HasPositiveLowerBound R) :
    (cutPower ⟨r+R,hR.mono (le_add_of_nonneg_left hr)⟩ s).1 ≤
      (cutPower ⟨1+1,momentPower_two_positive⟩ s).1 * momentPower em s hs r +
      (cutPower ⟨(1+1)*R,hasPositiveLowerBound_mul momentPower_two_positive hR⟩ s).1 := by
  let two : PositiveCut := ⟨1+1,momentPower_two_positive⟩
  let b : PositiveCut := ⟨r+R,hR.mono (le_add_of_nonneg_left hr)⟩
  let c : PositiveCut := ⟨(1+1)*R,hasPositiveLowerBound_mul momentPower_two_positive hR⟩
  apply BracketedReal.le_of_not_not_le
  intro hn
  apply cut_le_total_not_not r R
  intro h
  rcases h with hrR | hRr
  · have H : (cutPower b s).1 ≤ (cutPower c s).1 := cutPower_monotone_base hs.nonneg
      ((BracketedReal.add_le_add hrR le_rfl).trans_eq (by ring))
    exact hn (H.trans (le_add_of_nonneg_left
      (mul_nonneg (cutPower two s).2.nonneg (momentPower_nonnegative em s hs r))))
  · let a : PositiveCut := ⟨r,hR.mono hRr⟩
    have H := cutPower_monotone_base (x := b) (y := positiveCutMul two a) hs.nonneg
      ((BracketedReal.add_le_add le_rfl hRr).trans_eq (by change r+r = (1+1)*r; ring))
    have he : (cutPower (positiveCutMul two a) s).1 = (cutPower two s).1*(cutPower a s).1 :=
      congrArg Subtype.val (cutExponentialTaylor.power_mul_base two a s)
    rw [he,← momentPower_of_positive em s hs a] at H
    exact hn (H.trans (le_add_of_nonneg_right (cutPower c s).2.nonneg))

end PhiMeans.ChoiceFree.PHI1
