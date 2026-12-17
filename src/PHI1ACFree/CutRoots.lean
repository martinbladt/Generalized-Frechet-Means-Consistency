module

public import PHI1ACFree.CutScalars
public import PHI1ACFree.Native.ChoiceFreeCutSqrt

@[expose] public section

namespace PHI1ACFree.CutRoots

open PhiMeans.ChoiceFree

theorem nonnegative_square_root (a : CutReal) (ha : 0 ≤ a) :
    ∃ s : CutReal, 0 ≤ s ∧ s*s=a :=
  ⟨BracketedReal.cutSqrt a ha, BracketedReal.cutSqrt_nonnegative ha,
    BracketedReal.cutSqrt_mul_self ha⟩

/-- Each positive cut has a square root with its positive reciprocal. -/
theorem positive_square_root_inverse (em : ∀ P : Prop, P ∨ ¬P)
    (a : CutReal) (ha : 0 < a) : ∃ s t : CutReal, s*s=a ∧ t*s=1 := by
  let s := BracketedReal.cutSqrt a ha.le
  have hs : s*s=a := BracketedReal.cutSqrt_mul_self ha.le
  have hn : s ≠ 0 := by
    intro hzero
    apply ha.ne'
    rw [← hs, hzero, zero_mul]
  have hp : 0 < s := lt_of_le_of_ne (BracketedReal.cutSqrt_nonnegative ha.le) (Ne.symm hn)
  have hpos := CutScalars.positive_lower_of_pos em hp
  exact ⟨s, BracketedReal.reciprocalPositive s hpos, hs,
    BracketedReal.reciprocalPositive_signedMul hpos⟩

end PHI1ACFree.CutRoots
