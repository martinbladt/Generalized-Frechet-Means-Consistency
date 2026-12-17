module

public import PHI1Paper.TreeThreeLeafFamily

@[expose] public section

/-! # All three exact leaf groups occur in the plane

Rational Gram parameters supply the three witnesses. The determinant-zero
construction provides their two-dimensional coordinate vectors, and the
actual-source Gram theorem gives injective full-cell tree maps.
-/

namespace PHI1Paper.TreeThreeLeafExamples

open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open ProperTreeCoordinates GeneralTreeGram TreeRayPoints ProjectiveGramClassification
open SourceCentering TreeThreeLeafSource TreeThreeLeafSymmetries TreeThreeLeafClassification
open TreeThreeLeafFamily FiniteThreeGram FiniteThreeGramRank SharpGramFactor NormalizedCompletion

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

abbrev Q := ConstructiveRational

def rationalCut (a : Q) : CutReal := BracketedReal.ofBase a

theorem rationalCut_lt {a b : Q} (h : a<b) : rationalCut a<rationalCut b :=
  lt_of_le_of_ne (BracketedReal.ofBase_le_iff.mpr h.le)
    (fun he => h.ne (BracketedReal.ofBase_injective he))

theorem determinant_rationalCut (a x y z : Q) :
    determinant3 (rationalCut a) (rationalCut x) (rationalCut y) (rationalCut z)=
      rationalCut (a*a*a+2*x*y*z-a*(x*x+y*y+z*z)) := by
  unfold determinant3 rationalCut
  have htwo : BracketedReal.ofBase (2 : Q)=(2 : CutReal) := by
    simpa only [Nat.cast_ofNat] using ofBase_natCast 2
  rw [← htwo]
  simp only [sub_eq_add_neg,← BracketedReal.ofBase_mul,← BracketedReal.ofBase_add,
    ← BracketedReal.ofBase_neg]

theorem rational_parameter_certificate (x y z : Q)
    (hx : -(6 : Q)⁻¹≤x ∧ x<(6 : Q)⁻¹)
    (hy : -(6 : Q)⁻¹≤y ∧ y<(6 : Q)⁻¹)
    (hz : -(6 : Q)⁻¹≤z ∧ z<(6 : Q)⁻¹)
    (hd : (6 : Q)⁻¹*(6 : Q)⁻¹*(6 : Q)⁻¹+2*x*y*z-
      (6 : Q)⁻¹*(x*x+y*y+z*z)=0) :
    ParameterRegion (rationalCut x) (rationalCut y) (rationalCut z) ∧
      determinant3 diagonal (rationalCut x) (rationalCut y) (rationalCut z)=0 := by
  have hdiag : diagonal=rationalCut ((6 : Q)⁻¹) := rfl
  have hneg : -diagonal=rationalCut (-((6 : Q)⁻¹)) :=
    (BracketedReal.ofBase_neg _).symm
  have hdet : determinant3 diagonal (rationalCut x) (rationalCut y) (rationalCut z)=0 := by
    rw [hdiag,determinant_rationalCut,hd]
    rfl
  refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩,hdet⟩
  · rw [hneg]
    exact BracketedReal.ofBase_le_iff.mpr hx.1
  · rw [hdiag]
    exact rationalCut_lt hx.2
  · rw [hneg]
    exact BracketedReal.ofBase_le_iff.mpr hy.1
  · rw [hdiag]
    exact rationalCut_lt hy.2
  · rw [hneg]
    exact BracketedReal.ofBase_le_iff.mpr hz.1
  · rw [hdiag]
    exact rationalCut_lt hz.2
  · rw [hdet]

def trivialY : CutReal := rationalCut ((1 : Q)/10)
def trivialZ : CutReal := rationalCut ((2 : Q)/15)

theorem trivial_parameters_certificate :
    ParameterRegion 0 trivialY trivialZ ∧ determinant3 diagonal 0 trivialY trivialZ=0 := by
  exact rational_parameter_certificate 0 ((1 : Q)/10) ((2 : Q)/15)
    (by decide) (by decide) (by decide) (by decide)

theorem trivial_parameters_distinct :
    (0 : CutReal)≠trivialY ∧ (0 : CutReal)≠trivialZ ∧ trivialY≠trivialZ := by
  have h0y : (0 : CutReal)<trivialY := rationalCut_lt (by decide : (0 : Q)<(1 : Q)/10)
  have h0z : (0 : CutReal)<trivialZ := rationalCut_lt (by decide : (0 : Q)<(2 : Q)/15)
  have hyz : trivialY<trivialZ := rationalCut_lt (by decide : (1 : Q)/10<(2 : Q)/15)
  exact ⟨h0y.ne,h0z.ne,hyz.ne⟩

theorem reflection_parameters_certificate :
    ParameterRegion 0 0 (-diagonal) ∧ determinant3 diagonal 0 0 (-diagonal)=0 := by
  have he : -diagonal=rationalCut (-((6 : Q)⁻¹)) := (BracketedReal.ofBase_neg _).symm
  rw [he]
  exact rational_parameter_certificate 0 0 (-((6 : Q)⁻¹))
    (by decide) (by decide) (by decide) (by decide)

theorem reflection_parameters_distinct : (0 : CutReal)≠ -diagonal := by
  intro h
  have he : diagonal=0 := by
    have hh := congrArg (fun t : CutReal => -t) h
    simpa only [neg_zero,neg_neg] using hh.symm
  exact diagonal_positive.ne' he

/-- The planar three-leaf model has exactly the identity leaf symmetry. -/
theorem planar_trivial_group (em : ∀ P : Prop, P ∨ ¬P) :
    ∃ f : ProjectiveTree 3 → Fin 2 → CutReal,
      Function.Injective f ∧ PreservesFullCells f ∧ f (star em (by decide : 2≤3))=0 ∧
      ∀ σ : Equiv.Perm (Fin 3),
        (∃ T : (Fin 2 → CutReal) ≃ₗ[CutReal] (Fin 2 → CutReal),
          FiniteOrthogonalCongruence.PreservesPairing T ∧ ∀ t,
            T (f t)=f (NormalizedTreeSymmetry.projectiveRelabel σ t)) ↔ σ=identity := by
  obtain ⟨f,hi,hf,hs,hGram⟩ := (projective_dimension_strata em 2 0 trivialY trivialZ
    trivial_parameters_certificate.1).mpr (Or.inl ⟨trivial_parameters_certificate.2,by decide⟩)
  refine ⟨f,hi,hf,hs,fun σ => ?_⟩
  rw [ProjectiveAmbientClassification.projective_ambient_leaf_equivariance_iff em
    (by decide : 2≤3) f hf hs]
  rw [show gram (rayImages em (by decide : 2≤3) f)=sourceMatrix 0 trivialY trivialZ
    from funext (fun i => funext (hGram i))]
  exact distinct_entries_trivial_stabilizer 0 trivialY trivialZ
    trivial_parameters_distinct.1 trivial_parameters_distinct.2.1 trivial_parameters_distinct.2.2 σ

/-- The planar three-leaf model has exactly a single transposition in
addition to the identity. -/
theorem planar_reflection_group (em : ∀ P : Prop, P ∨ ¬P) :
    ∃ f : ProjectiveTree 3 → Fin 2 → CutReal,
      Function.Injective f ∧ PreservesFullCells f ∧ f (star em (by decide : 2≤3))=0 ∧
      ∀ σ : Equiv.Perm (Fin 3),
        (∃ T : (Fin 2 → CutReal) ≃ₗ[CutReal] (Fin 2 → CutReal),
          FiniteOrthogonalCongruence.PreservesPairing T ∧ ∀ t,
            T (f t)=f (NormalizedTreeSymmetry.projectiveRelabel σ t)) ↔
          σ=identity ∨ σ=swap12 := by
  obtain ⟨f,hi,hf,hs,hGram⟩ := (projective_dimension_strata em 2 0 0 (-diagonal)
    reflection_parameters_certificate.1).mpr (Or.inl ⟨reflection_parameters_certificate.2,by decide⟩)
  refine ⟨f,hi,hf,hs,fun σ => ?_⟩
  rw [ProjectiveAmbientClassification.projective_ambient_leaf_equivariance_iff em
    (by decide : 2≤3) f hf hs]
  rw [show gram (rayImages em (by decide : 2≤3) f)=sourceMatrix 0 0 (-diagonal)
    from funext (fun i => funext (hGram i))]
  exact two_equal_entries_stabilizer12 0 (-diagonal) reflection_parameters_distinct σ

/-- At the lower endpoint every leaf permutation is an ambient isometry. -/
theorem planar_full_group (em : ∀ P : Prop, P ∨ ¬P) :
    ∃ f : ProjectiveTree 3 → Fin 2 → CutReal,
      Function.Injective f ∧ PreservesFullCells f ∧ f (star em (by decide : 2≤3))=0 ∧
      ∀ σ : Equiv.Perm (Fin 3),
        ∃ T : (Fin 2 → CutReal) ≃ₗ[CutReal] (Fin 2 → CutReal),
          FiniteOrthogonalCongruence.PreservesPairing T ∧ ∀ t,
            T (f t)=f (NormalizedTreeSymmetry.projectiveRelabel σ t) := by
  obtain ⟨f,hi,hf,hs,hGram⟩ := (equal_parameter_projective_dimensions em 2 lowerEndpoint
    ⟨le_refl _,lowerEndpoint_lt_diagonal⟩).mpr (Or.inl ⟨rfl,by decide⟩)
  refine ⟨f,hi,hf,hs,fun σ => ?_⟩
  apply (ProjectiveAmbientClassification.projective_ambient_leaf_equivariance_iff em
    (by decide : 2≤3) f hf hs σ).mpr
  rw [show gram (rayImages em (by decide : 2≤3) f)=sourceMatrix lowerEndpoint lowerEndpoint lowerEndpoint
    from funext (fun i => funext (hGram i))]
  exact equal_entries_full_stabilizer lowerEndpoint σ

end PHI1Paper.TreeThreeLeafExamples
