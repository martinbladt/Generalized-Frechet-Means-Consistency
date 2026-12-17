module

public import PHI1Paper.TreeThreeLeafClassification

@[expose] public section

/-! # The complete equal-angle three-leaf family -/

namespace PHI1Paper.TreeThreeLeafFamily

open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open ProperTreeCoordinates GeneralTreeGram TreeRayPoints ProjectiveGramClassification
open SourceCentering TreeThreeLeafSource TreeThreeLeafSymmetries TreeThreeLeafClassification
open FiniteThreeGram FiniteThreeGramRank SharpGramFactor NormalizedCompletion

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

def lowerEndpoint : CutReal := -natInverse 12

theorem two_positive : (0 : CutReal)<2 := by
  have h := add_pos CutAtomCompletion.one_positive CutAtomCompletion.one_positive
  simpa only [one_add_one_eq_two] using h

theorem three_positive : (0 : CutReal)<3 := by
  have h := add_pos two_positive CutAtomCompletion.one_positive
  change (0 : CutReal)<2+1 at h
  exact h

theorem diagonal_eq_neg_two_lower : diagonal= -2*lowerEndpoint := by
  have h6 : (6 : CutReal)*diagonal=1 := natInverse_cancel (by decide)
  have h12 : (12 : CutReal)*natInverse 12=1 := natInverse_cancel (by decide)
  apply nat_left_cancel (by decide : 0<6)
  rw [Nat.cast_ofNat,h6]
  change 1=(6 : CutReal)*(-2*(-natInverse 12))
  calc
    1=12*natInverse 12 := h12.symm
    _ = _ := by ring

theorem lowerEndpoint_lt_diagonal : lowerEndpoint<diagonal :=
  lt_of_le_of_lt (neg_nonpos.mpr (natInverse_positive (by decide : 0<12)).le)
    diagonal_positive

theorem row_nonnegative_iff (em : ∀ P : Prop, P ∨ ¬P) (b : CutReal) :
    0≤diagonal+2*b ↔ lowerEndpoint≤b := by
  have he : diagonal+2*b=2*(b-lowerEndpoint) := by rw [diagonal_eq_neg_two_lower]; ring
  rw [he]
  constructor
  · intro h
    exact sub_nonneg.mp (nonnegative_of_positive_factor em two_positive h)
  · intro h
    exact mul_nonneg two_positive.le (sub_nonneg.mpr h)

theorem equal_parameter_psd_iff (em : ∀ P : Prop, P ∨ ¬P)
    (a b : CutReal) (hab : b<a) :
    PositiveSemidefinite (matrix3 a b b b) ↔ 0≤a+2*b := by
  constructor
  · intro h
    have hh := h.2 (fun _ : Fin 3 => (1 : CutReal))
    rw [form_matrix3] at hh
    have he : quadratic3 a b b b 1 1 1=3*(a+2*b) := by unfold quadratic3; ring
    rw [he] at hh
    exact nonnegative_of_positive_factor em three_positive hh
  · intro h
    refine ⟨matrix3_symmetric a b b b,fun v => ?_⟩
    rw [form_matrix3]
    apply nonnegative_of_positive_factor em three_positive
    have he : 3*quadratic3 a b b b (v 0) (v 1) (v 2)=
        (a-b)*((v 0-v 1)*(v 0-v 1)+(v 0-v 2)*(v 0-v 2)+(v 1-v 2)*(v 1-v 2))+
        (a+2*b)*((v 0+v 1+v 2)*(v 0+v 1+v 2)) := by
      unfold quadratic3
      ring
    rw [he]
    exact add_nonneg (mul_nonneg (difference_positive hab).le
      (add_nonneg (add_nonneg (square_nonnegative _) (square_nonnegative _)) (square_nonnegative _)))
      (mul_nonneg h (square_nonnegative _))

/-- Every fully symmetric three-leaf Gram matrix occurs precisely in the
half-open interval [-1/12,1/6). -/
theorem equal_parameter_region_iff (em : ∀ P : Prop, P ∨ ¬P) (b : CutReal) :
    ParameterRegion b b b ↔ lowerEndpoint≤b ∧ b<diagonal := by
  constructor
  · intro h
    have hp := ((parameter_region_iff em b b b).mp h).1
    exact ⟨(row_nonnegative_iff em b).mp
      ((equal_parameter_psd_iff em diagonal b h.1.2).mp hp),h.1.2⟩
  · rintro ⟨hl,hu⟩
    have hp : PositiveSemidefinite (sourceMatrix b b b) :=
      (equal_parameter_psd_iff em diagonal b hu).mpr ((row_nonnegative_iff em b).mpr hl)
    apply (parameter_region_iff em b b b).mpr
    exact ⟨hp,(TreeThreeLeafCollision.no_collisions_iff_strict_offdiagonal em _ hp
      (sourceMatrix_diagonal b b b)).mpr ((sourceMatrix_offdiagonal_iff b b b).mpr ⟨hu,hu,hu⟩)⟩

theorem equal_parameter_determinant (a b : CutReal) :
    determinant3 a b b b=(a-b)*(a-b)*(a+2*b) := by
  unfold determinant3
  ring

theorem equal_parameter_det_zero_iff (em : ∀ P : Prop, P ∨ ¬P)
    (b : CutReal) (hb : b<diagonal) :
    determinant3 diagonal b b b=0 ↔ b=lowerEndpoint := by
  rw [equal_parameter_determinant]
  have hd := difference_positive hb
  have hs := CutScalars.product_positive em _ _ hd hd
  obtain ⟨u,_,hu⟩ := positive_inverse_witness em _ hs
  constructor
  · intro h
    have he := congrArg (fun t : CutReal => u*t) h
    rw [← mul_assoc,hu,one_mul,mul_zero] at he
    have ht : (2 : CutReal)*(b-lowerEndpoint)=0 := by
      rw [diagonal_eq_neg_two_lower] at he
      calc
        _ = -2*lowerEndpoint+2*b := by ring
        _ = 0 := he
    have ht' := congrArg (fun t : CutReal => natInverse 2*t) ht
    have hi : natInverse 2*(2 : CutReal)=1 := by rw [mul_comm]; exact natInverse_cancel (by decide)
    rw [← mul_assoc,hi,one_mul,mul_zero] at ht'
    exact sub_eq_zero.mp ht'
  · intro h
    rw [h,diagonal_eq_neg_two_lower]
    have he : -2*lowerEndpoint+2*lowerEndpoint=0 := by ring
    rw [he,mul_zero]

theorem equal_parameter_det_positive_iff (em : ∀ P : Prop, P ∨ ¬P)
    (b : CutReal) (hb : lowerEndpoint≤b ∧ b<diagonal) :
    0<determinant3 diagonal b b b ↔ lowerEndpoint<b := by
  constructor
  · intro hp
    apply lt_of_le_of_ne hb.1
    intro he
    exact hp.ne' ((equal_parameter_det_zero_iff em b hb.2).mpr he.symm)
  · intro hl
    rw [equal_parameter_determinant]
    have hd := difference_positive hb.2
    apply CutScalars.product_positive em _ _ (CutScalars.product_positive em _ _ hd hd)
    have he : diagonal+2*b=2*(b-lowerEndpoint) := by rw [diagonal_eq_neg_two_lower]; ring
    rw [he]
    exact CutScalars.product_positive em _ _ two_positive (difference_positive hl)

theorem equal_parameter_rank_two_iff (em : ∀ P : Prop, P ∨ ¬P)
    (b : CutReal) (hb : lowerEndpoint≤b ∧ b<diagonal) :
    HasRank (sourceMatrix b b b) 2 ↔ b=lowerEndpoint :=
  (parameter_rank_two_iff em b b b ((equal_parameter_region_iff em b).mpr hb)).trans
    (equal_parameter_det_zero_iff em b hb.2)

theorem equal_parameter_rank_three_iff (em : ∀ P : Prop, P ∨ ¬P)
    (b : CutReal) (hb : lowerEndpoint≤b ∧ b<diagonal) :
    HasRank (sourceMatrix b b b) 3 ↔ lowerEndpoint<b :=
  (parameter_rank_three_iff em b b b ((equal_parameter_region_iff em b).mpr hb)).trans
    (equal_parameter_det_positive_iff em b hb)

theorem equal_parameter_projective_dimensions (em : ∀ P : Prop, P ∨ ¬P)
    (q : ℕ) (b : CutReal) (hb : lowerEndpoint≤b ∧ b<diagonal) :
    ProjectiveRealized em q b b b ↔
      (b=lowerEndpoint ∧ 2≤q) ∨ (lowerEndpoint<b ∧ 3≤q) := by
  rw [projective_dimension_strata em q b b b ((equal_parameter_region_iff em b).mpr hb),
    equal_parameter_det_zero_iff em b hb.2,equal_parameter_det_positive_iff em b hb]

theorem equal_parameter_cone_dimensions (em : ∀ P : Prop, P ∨ ¬P)
    (q : ℕ) (b : CutReal) (hb : lowerEndpoint≤b ∧ b<diagonal) :
    ConeRealized em q b b b ↔
      (b=lowerEndpoint ∧ 3≤q) ∨ (lowerEndpoint<b ∧ 4≤q) := by
  rw [cone_dimension_strata em q b b b ((equal_parameter_region_iff em b).mpr hb),
    equal_parameter_det_zero_iff em b hb.2,equal_parameter_det_positive_iff em b hb]

end PHI1Paper.TreeThreeLeafFamily
