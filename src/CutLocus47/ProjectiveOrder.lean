module
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace CutLocus47.ProjectiveNoChoice

/-- All order comparisons are statements in Prop. Infimum and supremum of
two elements are operations. No decision procedure on the scalar is needed. -/
class ScalarOrder (R : Type*) extends Lattice R where
  cases : ∀ a b : R, a < b ∨ a = b ∨ b < a

/-- Compatibility with the linear orders used in v46. -/
instance (priority := 50) scalarOrderOfLinear (R : Type*) [LinearOrder R] : ScalarOrder R where
  __ := (inferInstance : Lattice R)
  cases := lt_trichotomy

class EqCases (R : Type*) : Prop where
  split : ∀ a b : R, a = b ∨ a ≠ b

instance comparisonCases (R : Type*) [ScalarOrder R] : EqCases R where
  split a b := by
    rcases ScalarOrder.cases a b with h|h|h
    · exact .inr h.ne
    · exact .inl h
    · exact .inr h.ne'

section
variable {R : Type*} [ScalarOrder R]

theorem trichotomy (a b : R) : a < b ∨ a = b ∨ b < a := ScalarOrder.cases a b

theorem ltGe (a b : R) : a < b ∨ b ≤ a := by
  rcases trichotomy a b with h|h|h
  · exact .inl h
  · exact .inr h.ge
  · exact .inr h.le

theorem leGt (a b : R) : a ≤ b ∨ b < a := (ltGe b a).symm

theorem totalLE (a b : R) : a ≤ b ∨ b ≤ a :=
  (ltGe a b).imp (fun h => h.le) id

theorem noGt {a b : R} (h : ¬ b < a) : a ≤ b :=
  (leGt a b).resolve_right h

theorem noGe {a b : R} (h : ¬ b ≤ a) : a < b :=
  (ltGe a b).resolve_right h

theorem ltMeet {a b c : R} (h : a < b) (k : a < c) : a < b ⊓ c := by
  rcases totalLE b c with he|he
  · rwa [inf_eq_left.mpr he]
  · rwa [inf_eq_right.mpr he]

theorem joinLt {a b c : R} (h : a < c) (k : b < c) : a ⊔ b < c := by
  rcases totalLE a b with he|he
  · rwa [sup_eq_right.mpr he]
  · rwa [sup_eq_left.mpr he]

theorem lowerLeft (a b : R) : a ⊓ b ≤ a := inf_le_left
theorem lowerRight (a b : R) : a ⊓ b ≤ b := inf_le_right
theorem upperLeft (a b : R) : a ≤ a ⊔ b := le_sup_left
theorem upperRight (a b : R) : b ≤ a ⊔ b := le_sup_right

variable [CommRing R] [IsOrderedRing R]

theorem absPair {a b : R} : |a| ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  change a ⊔ -a ≤ b ↔ _
  rw [sup_le_iff, and_comm,← neg_le_neg_iff (b := -b) (a := a),neg_neg]

omit [IsOrderedRing R] in
theorem absOpen [AddLeftStrictMono R] [AddRightStrictMono R] {a b : R} : |a| < b ↔ -b < a ∧ a < b := by
  change a ⊔ -a < b ↔ _
  rw [← neg_lt_neg_iff (b := -b) (a := a),neg_neg]
  exact ⟨fun h => ⟨le_sup_right.trans_lt h,le_sup_left.trans_lt h⟩,
    fun h => joinLt h.2 h.1⟩

theorem negAbs (a : R) : -|a| ≤ a := (absPair.mp (le_refl |a|)).1

theorem absUnit : |(1:R)| = 1 := abs_of_nonneg zero_le_one

theorem absProduct (a b : R) : |a*b| = |a| * |b| := by
  have pos (u v : R) (hu : 0 ≤ u) (hv : 0 ≤ v) : |u*v| = |u| * |v| := by
    rw [abs_of_nonneg (mul_nonneg hu hv),abs_of_nonneg hu,abs_of_nonneg hv]
  rcases totalLE 0 a with ha|ha <;> rcases totalLE 0 b with hb|hb
  · exact pos _ _ ha hb
  · simpa only [mul_neg,abs_neg] using pos _ _ ha (neg_nonneg.mpr hb)
  · simpa only [neg_mul,abs_neg] using pos _ _ (neg_nonneg.mpr ha) hb
  · simpa only [neg_mul_neg,abs_neg] using pos _ _ (neg_nonneg.mpr ha) (neg_nonneg.mpr hb)
end

end CutLocus47.ProjectiveNoChoice
