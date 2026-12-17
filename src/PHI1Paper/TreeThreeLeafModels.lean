module

public import PHI1Paper.TreeThreeLeafExamples

@[expose] public section

/-! # Three-leaf models and uniqueness of their parameters -/

namespace PHI1Paper.TreeThreeLeafModels

open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open ProperTreeCoordinates GeneralTreeGram TreeRayPoints ProjectiveGramClassification
open SourceCentering TreeThreeLeafSource TreeThreeLeafSymmetries TreeThreeLeafClassification
open SharpGramFactor

/-- Every actual normalized embedding appears in the displayed parameter
region, in its actual target dimension. -/
theorem actual_embedding_has_parameters (em : ∀ P : Prop, P ∨ ¬P)
    {q : ℕ} (f : ProjectiveTree 3 → Fin q → CutReal) (hi : Function.Injective f)
    (hf : PreservesFullCells f) (hs : f (star em (by decide : 2≤3))=0) :
    ∃ x y z : CutReal, ParameterRegion x y z ∧ RankAtMost (sourceMatrix x y z) q ∧
      ∀ i j, gram (rayImages em (by decide : 2≤3) f) i j=sourceMatrix x y z i j := by
  let M : ProperMatrix 3 := gram (rayImages em (by decide : 2≤3) f)
  have hM := (exists_actual_injective_full_cell_map_iff em (by decide : 2≤3) M).mp
    ⟨f,hi,hf,hs,fun _ _ => rfl⟩
  have hd := (compatible_entries_iff_diagonal M).mp hM.2.2.1
  let x := M (index 0) (index 1)
  let y := M (index 0) (index 2)
  let z := M (index 1) (index 2)
  have he : M=sourceMatrix x y z := matrix_parameterization M hM.1.1 hd
  have hp : ProjectiveRealized em q x y z :=
    ⟨f,hi,hf,hs,fun i j => congrFun (congrFun he i) j⟩
  have hc := (projective_realized_iff em q x y z).mp hp
  exact ⟨x,y,z,hc.1,hc.2,fun i j => congrFun (congrFun he i) j⟩

/-- Equal parameters are exactly ambient orthogonal congruence for models
in a common prescribed target. -/
theorem actual_congruence_iff_parameters (em : ∀ P : Prop, P ∨ ¬P)
    {q : ℕ} (f g : ProjectiveTree 3 → Fin q → CutReal)
    (hf : PreservesFullCells f) (hg : PreservesFullCells g)
    (hsf : f (star em (by decide : 2≤3))=0) (hsg : g (star em (by decide : 2≤3))=0)
    (x y z x' y' z' : CutReal)
    (hF : ∀ i j, gram (rayImages em (by decide : 2≤3) f) i j=sourceMatrix x y z i j)
    (hG : ∀ i j, gram (rayImages em (by decide : 2≤3) g) i j=sourceMatrix x' y' z' i j) :
    (∃ T : (Fin q → CutReal) ≃ₗ[CutReal] (Fin q → CutReal),
      FiniteOrthogonalCongruence.PreservesPairing T ∧ ∀ t, T (f t)=g t) ↔
      x=x' ∧ y=y' ∧ z=z' := by
  rw [ProjectiveAmbientClassification.projective_ambient_congruence_iff_gram em
    (by decide : 2≤3) f g hf hg hsf hsg]
  constructor
  · intro h
    have hx := h (index 0) (index 1)
    have hy := h (index 0) (index 2)
    have hz := h (index 1) (index 2)
    rw [hF,hG] at hx hy hz
    exact ⟨hx,hy,hz⟩
  · rintro ⟨rfl,rfl,rfl⟩ i j
    exact (hF i j).trans (hG i j).symm

end PHI1Paper.TreeThreeLeafModels
