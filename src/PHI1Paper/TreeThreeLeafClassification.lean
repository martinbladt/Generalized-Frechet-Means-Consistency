module

public import PHI1Paper.TreeThreeLeafCollision
public import PHI1Paper.TreeThreeLeafSymmetries
public import PHI1Paper.FiniteThreeGramRank
public import PHI1Paper.ConeRankShift

@[expose] public section

/-! # Complete parameter region and dimension strata for three leaves -/

namespace PHI1Paper.TreeThreeLeafClassification

open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open ProperTreeCoordinates GeneralTreeGram TreeRayPoints ProjectiveGramClassification
open SourceCentering TreeThreeLeafSource TreeThreeLeafCollision TreeThreeLeafSymmetries
open FiniteThreeGram FiniteThreeGramRank SharpGramFactor
open SourceConeMetric ConeAxis GeneralConeGram ConeGramClassification

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

def ParameterRegion (x y z : CutReal) : Prop :=
  (-diagonal≤x ∧ x<diagonal) ∧ (-diagonal≤y ∧ y<diagonal) ∧
  (-diagonal≤z ∧ z<diagonal) ∧ 0≤determinant3 diagonal x y z

theorem sourceMatrix_offdiagonal_iff (x y z : CutReal) :
    (∀ i j : Fin (ProperClusterIndex.size 3), i≠j → sourceMatrix x y z i j<diagonal) ↔
      x<diagonal ∧ y<diagonal ∧ z<diagonal := by
  constructor
  · intro h
    exact ⟨h (index 0) (index 1) (by decide),h (index 0) (index 2) (by decide),
      h (index 1) (index 2) (by decide)⟩
  · rintro ⟨hx,hy,hz⟩ i j hij
    change Fin 3 at i j
    have hi : i=0 ∨ i=1 ∨ i=2 := by omega
    have hj : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    all_goals first | exact False.elim (hij rfl) | exact hx | exact hy | exact hz

theorem parameter_region_iff (em : ∀ P : Prop, P ∨ ¬P) (x y z : CutReal) :
    ParameterRegion x y z ↔ PositiveSemidefinite (sourceMatrix x y z) ∧
      NoCompatibleCollisions (sourceMatrix x y z) := by
  constructor
  · rintro ⟨hx,hy,hz,hd⟩
    have hp : PositiveSemidefinite (sourceMatrix x y z) :=
      (positiveSemidefinite_matrix3_iff em diagonal x y z diagonal_positive).mpr
        ⟨⟨hx.1,hx.2.le⟩,⟨hy.1,hy.2.le⟩,⟨hz.1,hz.2.le⟩,hd⟩
    exact ⟨hp,(no_collisions_iff_strict_offdiagonal em _ hp
      (sourceMatrix_diagonal x y z)).mpr
        ((sourceMatrix_offdiagonal_iff x y z).mpr ⟨hx.2,hy.2,hz.2⟩)⟩
  · rintro ⟨hp,hn⟩
    have hb := (positiveSemidefinite_matrix3_iff em diagonal x y z diagonal_positive).mp hp
    have ho := (sourceMatrix_offdiagonal_iff x y z).mp
      ((no_collisions_iff_strict_offdiagonal em _ hp (sourceMatrix_diagonal x y z)).mp hn)
    exact ⟨⟨hb.1.1,ho.1⟩,⟨hb.2.1.1,ho.2.1⟩,⟨hb.2.2.1.1,ho.2.2⟩,hb.2.2.2⟩

/-- Every symmetric source matrix with the prescribed diagonal has exactly
these three parameters; no matrix entries are omitted. -/
theorem matrix_parameterization (M : ProperMatrix 3) (hs : Symmetric M)
    (hd : ∀ i, M i i=diagonal) :
    M=sourceMatrix (M (index 0) (index 1)) (M (index 0) (index 2))
      (M (index 1) (index 2)) := by
  funext i j
  change Fin 3 at i j
  have hi : i=0 ∨ i=1 ∨ i=2 := by omega
  have hj : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  all_goals first | rfl | exact hd _ | exact hs _ _

def ProjectiveRealized (em : ∀ P : Prop, P ∨ ¬P) (q : ℕ) (x y z : CutReal) : Prop :=
  ∃ f : ProjectiveTree 3 → Fin q → CutReal,
    Function.Injective f ∧ PreservesFullCells f ∧ f (star em (by decide : 2≤3))=0 ∧
      ∀ i j, gram (rayImages em (by decide : 2≤3) f) i j=sourceMatrix x y z i j

def ConeRealized (em : ∀ P : Prop, P ∨ ¬P) (q : ℕ) (x y z : CutReal) : Prop :=
  ∃ J : ConeTree 3 → Fin q → CutReal,
    Function.Injective J ∧ PreservesFullConeCells J ∧ J (origin 3)=0 ∧
      ∀ i j, gram (coneRayImages em (by decide : 2≤3) J) i j=sourceMatrix x y z i j

/-- The displayed semialgebraic region plus the independent row-rank bound
is equivalent to an actual injective, full-cell isometric tree map. -/
theorem projective_realized_iff (em : ∀ P : Prop, P ∨ ¬P)
    (q : ℕ) (x y z : CutReal) :
    ProjectiveRealized em q x y z ↔ ParameterRegion x y z ∧ RankAtMost (sourceMatrix x y z) q := by
  change (∃ f : ProjectiveTree 3 → Fin q → CutReal,
    Function.Injective f ∧ PreservesFullCells f ∧ f (star em (by decide : 2≤3))=0 ∧
      ∀ i j, gram (rayImages em (by decide : 2≤3) f) i j=sourceMatrix x y z i j) ↔ _
  rw [exists_actual_injective_full_cell_map_iff em (by decide : 2≤3)]
  constructor
  · rintro ⟨hp,hr,_,hn⟩
    exact ⟨(parameter_region_iff em x y z).mpr ⟨hp,hn⟩,hr⟩
  · rintro ⟨h,hr⟩
    have hh := (parameter_region_iff em x y z).mp h
    exact ⟨hh.1,hr,(compatible_entries_iff_diagonal _).mpr
      (sourceMatrix_diagonal x y z),hh.2⟩

theorem parameter_rank_two_iff (em : ∀ P : Prop, P ∨ ¬P)
    (x y z : CutReal) (h : ParameterRegion x y z) :
    HasRank (sourceMatrix x y z) 2 ↔ determinant3 diagonal x y z=0 := by
  have hp := ((parameter_region_iff em x y z).mp h).1
  constructor
  · intro hr
    rcases em (determinant3 diagonal x y z=0) with hd | hd
    · exact hd
    · have hdpos := lt_of_le_of_ne h.2.2.2 (Ne.symm hd)
      have hr3 := matrix3_hasRank_three_of_det_positive em diagonal x y z diagonal_positive hp hdpos
      have he : (2 : ℕ)=3 := hasRank_unique _ hr hr3
      exact False.elim (by omega)
  · exact matrix3_hasRank_two_of_det_zero em diagonal x y z diagonal_positive hp
      h.1.2 h.2.1.2 h.2.2.1.2

theorem parameter_rank_three_iff (em : ∀ P : Prop, P ∨ ¬P)
    (x y z : CutReal) (h : ParameterRegion x y z) :
    HasRank (sourceMatrix x y z) 3 ↔ 0<determinant3 diagonal x y z := by
  have hp := ((parameter_region_iff em x y z).mp h).1
  constructor
  · intro hr
    apply lt_of_le_of_ne h.2.2.2
    intro hd
    have hr2 := (parameter_rank_two_iff em x y z h).mpr hd.symm
    have he : (3 : ℕ)=2 := hasRank_unique _ hr hr2
    exact False.elim (by omega)
  · exact matrix3_hasRank_three_of_det_positive em diagonal x y z diagonal_positive hp

/-- All target dimensions are determined by the determinant stratum. -/
theorem projective_dimension_strata (em : ∀ P : Prop, P ∨ ¬P)
    (q : ℕ) (x y z : CutReal) (h : ParameterRegion x y z) :
    ProjectiveRealized em q x y z ↔
      (determinant3 diagonal x y z=0 ∧ 2≤q) ∨
      (0<determinant3 diagonal x y z ∧ 3≤q) := by
  rw [projective_realized_iff]
  rcases em (determinant3 diagonal x y z=0) with hd | hd
  · have hr := (parameter_rank_two_iff em x y z h).mpr hd
    rw [rankAtMost_iff_of_hasRank _ hr]
    constructor
    · intro hh
      exact Or.inl ⟨hd,hh.2⟩
    · rintro (⟨_,hq⟩ | ⟨hp,_⟩)
      · exact ⟨h,hq⟩
      · exact False.elim (hp.ne' hd)
  · have hp := lt_of_le_of_ne h.2.2.2 (Ne.symm hd)
    have hr := (parameter_rank_three_iff em x y z h).mpr hp
    rw [rankAtMost_iff_of_hasRank _ hr]
    constructor
    · intro hh
      exact Or.inr ⟨hp,hh.2⟩
    · rintro (⟨hz,_⟩ | ⟨_,hq⟩)
      · exact False.elim (hd hz)
      · exact ⟨h,hq⟩

theorem cone_dimension_strata (em : ∀ P : Prop, P ∨ ¬P)
    (q : ℕ) (x y z : CutReal) (h : ParameterRegion x y z) :
    ConeRealized em q x y z ↔
      (determinant3 diagonal x y z=0 ∧ 3≤q) ∨
      (0<determinant3 diagonal x y z ∧ 4≤q) := by
  have hv := (parameter_region_iff em x y z).mp h
  have hc := (compatible_entries_iff_diagonal _).mpr (sourceMatrix_diagonal x y z)
  rcases em (determinant3 diagonal x y z=0) with hd | hd
  · have hr := (parameter_rank_two_iff em x y z h).mpr hd
    change (∃ J : ConeTree 3 → Fin q → CutReal,
      Function.Injective J ∧ PreservesFullConeCells J ∧ J (origin 3)=0 ∧
        ∀ i j, gram (coneRayImages em (by decide : 2≤3) J) i j=sourceMatrix x y z i j) ↔ _
    rw [ConeRankShift.cone_realization_iff_rank_successor_bound em (by decide : 2≤3) _ hr]
    constructor
    · intro hh
      exact Or.inl ⟨hd,hh.2.1⟩
    · rintro (⟨_,hq⟩ | ⟨hp,_⟩)
      · exact ⟨hv.1,hq,hc,hv.2⟩
      · exact False.elim (hp.ne' hd)
  · have hp := lt_of_le_of_ne h.2.2.2 (Ne.symm hd)
    have hr := (parameter_rank_three_iff em x y z h).mpr hp
    change (∃ J : ConeTree 3 → Fin q → CutReal,
      Function.Injective J ∧ PreservesFullConeCells J ∧ J (origin 3)=0 ∧
        ∀ i j, gram (coneRayImages em (by decide : 2≤3) J) i j=sourceMatrix x y z i j) ↔ _
    rw [ConeRankShift.cone_realization_iff_rank_successor_bound em (by decide : 2≤3) _ hr]
    constructor
    · intro hh
      exact Or.inr ⟨hp,hh.2.1⟩
    · rintro (⟨hz,_⟩ | ⟨_,hq⟩)
      · exact False.elim (hd hz)
      · exact ⟨hv.1,hq,hc,hv.2⟩

/-- The literal matrix stabilizer is also exactly the set of leaf
permutations implemented by isometries of the entire ambient target. -/
theorem actual_leaf_symmetry_iff_parameters (em : ∀ P : Prop, P ∨ ¬P)
    {q : ℕ} (f : ProjectiveTree 3 → Fin q → CutReal)
    (hf : PreservesFullCells f) (hs : f (star em (by decide : 2≤3))=0)
    (x y z : CutReal)
    (hGram : ∀ i j, gram (rayImages em (by decide : 2≤3) f) i j=sourceMatrix x y z i j)
    (σ : Equiv.Perm (Fin 3)) :
    (∃ T : (Fin q → CutReal) ≃ₗ[CutReal] (Fin q → CutReal),
      FiniteOrthogonalCongruence.PreservesPairing T ∧ ∀ t,
        T (f t)=f (NormalizedTreeSymmetry.projectiveRelabel σ t)) ↔
      σ=identity ∨ (σ=swap01 ∧ y=z) ∨ (σ=swap02 ∧ x=z) ∨
      (σ=swap12 ∧ x=y) ∨ (σ=cycle120 ∧ x=y ∧ y=z) ∨
      (σ=cycle201 ∧ x=y ∧ y=z) := by
  rw [ProjectiveAmbientClassification.projective_ambient_leaf_equivariance_iff em
    (by decide : 2≤3) f hf hs]
  rw [show gram (rayImages em (by decide : 2≤3) f)=sourceMatrix x y z
    from funext (fun i => funext (hGram i))]
  exact invariant_iff_six x y z σ

end PHI1Paper.TreeThreeLeafClassification
