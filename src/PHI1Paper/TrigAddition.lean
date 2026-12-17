module

public import PHI1Paper.TrigCircle

@[expose] public section

/-! # The angle-addition formulas on constructive real cuts -/

namespace PhiMeans.ChoiceFree.CutEuclidean

open BracketedReal

local notation "Q" => ConstructiveRational
local notation "C" => CutReal
local notation "q" => (ofBase : ConstructiveRational → CutReal)

private local instance (priority := 2000) : IsOrderedAddMonoid Q :=
  ConstructiveRational.instIsOrderedAddMonoid

private theorem cutAbs_mul_bounded {a b A B : C} (ha : cutAbs a ≤ A) (hb : cutAbs b ≤ B) :
    cutAbs (a * b) ≤ A * B :=
  (cutAbs_mul_le a b).trans (mul_le_mul_of_nonnegative (cutAbs_nonneg a) (cutAbs_nonneg b) ha hb)

/-- The unit-circle identity bounds the cosine magnitude by one. -/
theorem cutAbs_cutCos_le_one (a : C) : cutAbs (cutCos a) ≤ 1 := by
  have h₁ : (0 : C) ≤ 1 := ofBase_le_iff.mpr ConstructiveRational.zero_lt_fraction_one.le
  have h := cutSin_sq_add_cutCos_sq a
  rw [pow_two, pow_two] at h
  apply le_of_cutMul_self_le_cutMul_self h₁
  rw [cutAbs_mul_self, one_mul]
  exact (le_add_of_nonneg_left (cutMul_self_nonneg (cutSin a))).trans_eq h

/-- The unit-circle identity bounds the sine magnitude by one. -/
theorem cutAbs_cutSin_le_one (a : C) : cutAbs (cutSin a) ≤ 1 := by
  have h₁ : (0 : C) ≤ 1 := ofBase_le_iff.mpr ConstructiveRational.zero_lt_fraction_one.le
  have h := cutSin_sq_add_cutCos_sq a
  rw [pow_two, pow_two] at h
  apply le_of_cutMul_self_le_cutMul_self h₁
  rw [cutAbs_mul_self, one_mul]
  exact (le_add_of_nonneg_right (cutMul_self_nonneg (cutCos a))).trans_eq h

private theorem abs_difference_of_linear_le {u v w a b M : C}
    (hu : cutAbs u ≤ M) (hv : cutAbs v ≤ M) (hw : cutAbs w ≤ M)
    (ha : cutAbs a ≤ 1) (hb : cutAbs b ≤ 1) :
    cutAbs (u - (a * v + b * w)) ≤ M + (M + M) := by
  rw [sub_eq_add_neg]
  refine (cutAbs_add_le _ _).trans (_root_.add_le_add hu ?_)
  rw [cutAbs_neg]
  exact (cutAbs_add_le _ _).trans (_root_.add_le_add
    ((cutAbs_mul_bounded ha hv).trans_eq (one_mul M)) ((cutAbs_mul_bounded hb hw).trans_eq (one_mul M)))

private def cosAdditionError (a x : C) : C :=
  cutCos (a + x) - (cutCos a * cutCos x - cutSin a * cutSin x)

private def sinAdditionError (a x : C) : C :=
  cutSin (a + x) - (cutSin a * cutCos x + cutCos a * cutSin x)

private theorem addition_error_rotation (a : C) :
    HasUniformCutRotationEstimates (cosAdditionError a) (sinAdditionError a) := by
  have hCos := cutAbs_cutCos_le_one a
  have hSin := cutAbs_cutSin_le_one a
  have hNegSin : cutAbs (-cutSin a) ≤ 1 := (cutAbs_neg _).trans_le hSin
  have hOne := ConstructiveRational.zero_lt_fraction_one
  obtain ⟨_, U, _, hU, _⟩ := (cutAbs a).bracket hOne
  let A := max (1 : Q) U
  have hA : 0 ≤ A := hOne.le.trans (le_max_left _ _)
  have ha : cutAbs a ≤ q A := (le_ofBase_of_not_lower hU).trans
    (ofBase_le_iff.mpr (le_max_right _ _))
  intro R hR
  let T := A + R
  have hT : 0 ≤ T := add_nonneg hA hR
  obtain ⟨B, hB, hVal, hRem⟩ := cutTrig_uniformTaylor_estimate T hT
  let B' := B + (B + B)
  have hB' : 0 < B' := add_pos hB (add_pos hB hB)
  have hOrig {x : C} (hx : cutAbs x ≤ q R) : cutAbs x ≤ q T :=
    hx.trans (ofBase_le_iff.mpr (le_add_of_nonneg_left hA))
  have hTrans {x : C} (hx : cutAbs x ≤ q R) : cutAbs (a+x) ≤ q T := calc
    _ ≤ cutAbs a + cutAbs x := cutAbs_add_le _ _
    _ ≤ q A + q R := _root_.add_le_add ha hx
    _ = _ := (ofBase_add _ _).symm
  refine ⟨B', hB', ?_, ?_⟩
  · intro x hx
    have h₁ := hVal x (hOrig hx)
    have h₂ := hVal (a+x) (hTrans hx)
    rw [show (q B' : C) = q B + (q B + q B) by simp only [B', ofBase_add]]
    constructor
    · have heq : cosAdditionError a x =
          cutCos (a+x) - (cutCos a * cutCos x + (-cutSin a) * cutSin x) := by
        unfold cosAdditionError
        ring
      rw [heq]
      exact abs_difference_of_linear_le h₂.1 h₁.1 h₁.2 hCos hNegSin
    · exact abs_difference_of_linear_le h₂.2 h₁.1 h₁.2 hSin hCos
  · intro x h hx hxh
    have h₁ := hRem x h (hOrig hx) (hOrig hxh)
    have h₂ := hRem (a+x) h (hTrans hx) (by rw [_root_.add_assoc]; exact hTrans hxh)
    rw [_root_.add_assoc a x h] at h₂
    let squareH := cutAbs h * cutAbs h
    have hBrew : squareH * q B' = squareH * q B + (squareH * q B + squareH * q B) := by
      simp only [B', ofBase_add, mul_add]
    constructor
    · have heq : cosAdditionError a (x+h) - cosAdditionError a x + h * sinAdditionError a x =
          (cutCos (a+(x+h)) - cutCos (a+x) + h * cutSin (a+x)) -
            (cutCos a * (cutCos (x+h) - cutCos x + h * cutSin x) +
              (-cutSin a) * (cutSin (x+h) - cutSin x - h * cutCos x)) := by
        unfold cosAdditionError sinAdditionError
        ring
      rw [heq, hBrew]
      exact abs_difference_of_linear_le h₂.1 h₁.1 h₁.2 hCos hNegSin
    · have heq : sinAdditionError a (x+h) - sinAdditionError a x - h * cosAdditionError a x =
          (cutSin (a+(x+h)) - cutSin (a+x) - h * cutCos (a+x)) -
            (cutSin a * (cutCos (x+h) - cutCos x + h * cutSin x) +
              cutCos a * (cutSin (x+h) - cutSin x - h * cutCos x)) := by
        unfold cosAdditionError sinAdditionError
        ring
      rw [heq, hBrew]
      exact abs_difference_of_linear_le h₂.2 h₁.1 h₁.2 hSin hCos

private theorem cutTrig_add_errors_zero (a x : C) :
    cosAdditionError a x = 0 ∧ sinAdditionError a x = 0 := by
  have h := cut_rotation_energy_constant (addition_error_rotation a) x
  have hcos₀ : cosAdditionError a 0 = 0 := by
    rw [cosAdditionError, _root_.add_zero, cutCos_zero, cutSin_zero, mul_one, mul_zero, sub_zero, sub_self]
  have hsin₀ : sinAdditionError a 0 = 0 := by
    rw [sinAdditionError, _root_.add_zero, cutCos_zero, cutSin_zero, mul_one, mul_zero, _root_.add_zero, sub_self]
  simp only [hcos₀, hsin₀, pow_two, zero_mul, _root_.add_zero] at h
  have hqCos : 0 ≤ cosAdditionError a x * cosAdditionError a x := cutMul_self_nonneg _
  have hqSin : 0 ≤ sinAdditionError a x * sinAdditionError a x := cutMul_self_nonneg _
  exact ⟨(cutMul_self_eq_zero_iff _).mp
    (BracketedReal.le_antisymm ((le_add_of_nonneg_right hqSin).trans_eq h) hqCos),
    (cutMul_self_eq_zero_iff _).mp
      (BracketedReal.le_antisymm ((le_add_of_nonneg_left hqCos).trans_eq h) hqSin)⟩

/-- The angle-addition formula for cut cosine. -/
theorem cutCos_add (a x : CutReal) :
    cutCos (a+x) = cutCos a * cutCos x - cutSin a * cutSin x :=
  sub_eq_zero.mp (cutTrig_add_errors_zero a x).1

/-- The angle-addition formula for cut sine. -/
theorem cutSin_add (a x : CutReal) :
    cutSin (a+x) = cutSin a * cutCos x + cutCos a * cutSin x :=
  sub_eq_zero.mp (cutTrig_add_errors_zero a x).2

end PhiMeans.ChoiceFree.CutEuclidean
