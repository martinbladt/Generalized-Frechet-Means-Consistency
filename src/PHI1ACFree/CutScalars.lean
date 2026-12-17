module

public import PHI1ACFree.Native.ChoiceFreeRational
public import PHI1ACFree.Native.ChoiceFreeCutReciprocal

@[expose] public section

/-! Concrete scalar facts for the native Dedekind-cut real numbers. Excluded
middle is a Prop-valued hypothesis, used only inside proofs. No decidable
comparison or global representative-selection function is constructed. -/

namespace PHI1ACFree.CutScalars

open PhiMeans.ChoiceFree

local instance : ZeroLEOneClass CutReal where
  zero_le_one :=
    BracketedReal.ofBase_le_iff.mpr (zero_le_one : (0 : ConstructiveRational) ≤ 1)

theorem orderedRing : IsOrderedRing CutReal :=
  IsOrderedRing.of_mul_nonneg fun x y hx hy =>
    (BracketedReal.signedMul_eq_mulNonneg hx hy).symm ▸
      BracketedReal.mulNonneg_nonneg x y hx hy

local instance : IsOrderedRing CutReal := orderedRing

theorem nonpos_of_no_positive_lower {x : CutReal}
    (hx : ¬ BracketedReal.HasPositiveLowerBound x) : x ≤ 0 := by
  intro q hq
  change q < 0
  by_cases hneg : q < 0
  · exact hneg
  · obtain ⟨r, hqr, hr⟩ := x.rounded hq
    exact (hx ⟨r, lt_of_le_of_lt (le_of_not_gt hneg) hqr, hr⟩).elim

theorem positive_lower_of_pos (em : ∀ P : Prop, P ∨ ¬P)
    {x : CutReal} (hx : 0 < x) : BracketedReal.HasPositiveLowerBound x := by
  rcases em (BracketedReal.HasPositiveLowerBound x) with h | h
  · exact h
  · exact ((not_le_of_gt hx) (nonpos_of_no_positive_lower h)).elim

theorem le_of_not_reverse_le {x y : CutReal} (h : ¬ y ≤ x) : x ≤ y := by
  intro q hq
  obtain ⟨r, hqr, hr⟩ := x.rounded hq
  exact (y.located hqr).elim id (fun hyr =>
    (h (fun t ht => x.downward (y.lt_of_lower_of_not_lower ht hyr).le hr)).elim)

theorem product_positive (em : ∀ P : Prop, P ∨ ¬P)
    (x y : CutReal) (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  obtain ⟨a, ha, hax⟩ := positive_lower_of_pos em hx
  obtain ⟨b, hb, hby⟩ := positive_lower_of_pos em hy
  have hl : (x*y).lower 0 := by
    rw [BracketedReal.signedMul_eq_mulNonneg hx.le hy.le]
    exact BracketedReal.mulNonneg_lower.mpr ⟨a, b, ha.le, hb.le,
      BracketedReal.ofBase_le_of_lower hax, BracketedReal.ofBase_le_of_lower hby,
      mul_pos ha hb⟩
  refine lt_of_le_of_ne (mul_nonneg hx.le hy.le) ?_
  intro he
  rw [← he] at hl
  exact (lt_irrefl (0 : ConstructiveRational)) hl

theorem square_positive (em : ∀ P : Prop, P ∨ ¬P)
    (x : CutReal) (hx : x ≠ 0) : 0 < x*x := by
  rcases em (0 ≤ x) with hn | hn
  · have hp : 0 < x := lt_of_le_of_ne hn (Ne.symm hx)
    exact product_positive em x x hp hp
  · have hx0 : x ≤ 0 := le_of_not_reverse_le hn
    have hn0 : 0 ≤ -x := by
      have h := IsOrderedAddMonoid.add_le_add_left x 0 hx0 (-x)
      simpa only [add_neg_cancel, zero_add] using h
    have hp : 0 < -x := lt_of_le_of_ne hn0 (Ne.symm (neg_ne_zero.mpr hx))
    have hprod := product_positive em (-x) (-x) hp hp
    have he : (-x)*(-x)=x*x := by ring
    rw [he] at hprod
    exact hprod

theorem zero_cases (em : ∀ P : Prop, P ∨ ¬P) (x : CutReal) : x=0 ∨ x≠0 :=
  em (x=0)

end PHI1ACFree.CutScalars
