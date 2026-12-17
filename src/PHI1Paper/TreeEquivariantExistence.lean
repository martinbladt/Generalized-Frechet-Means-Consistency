module

public import PHI1Paper.ConeAmbientClassification
public import PHI1Paper.ConeRankShift

@[expose] public section

/-! # Prescribed leaf groups in every target dimension

The representation is an actual monoid homomorphism into ambient linear
equivalences, with a proved pairing-preservation condition. It is defined
simultaneously for all group elements by the canonical ambient extension.
Thus Gram invariance is necessary and sufficient for genuine coherent
equivariance of an actual injective full-cell realization.
-/

namespace PHI1Paper.TreeEquivariantExistence

open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Choice.FiniteGram PSDGram
open SourceCentering SourceConeMetric
open GeneralTreeGram TreeRayPoints ProjectiveGramClassification
open GeneralConeGram ConeAxis ConeGramClassification ConeFiniteGram
open ProperTreeSymmetry FiniteOrthogonalCongruence CanonicalAmbientAction
open ProjectiveAmbientClassification ConeAmbientClassification ConeRankShift

/-- The actual composition group of leaf permutations, with its finite
power laws proved by recursion. The default library permutation-group
instance has a choice-dependent power-law proof in its transitive closure. -/
@[reducible] def leafPermutationGroup (n : ℕ) : Group (Equiv.Perm (Fin n)) where
  mul σ τ := τ.trans σ
  one := Equiv.refl _
  inv σ := σ.symm
  div σ τ := τ.symm.trans σ
  div_eq_mul_inv _ _ := rfl
  mul_assoc σ τ υ := Equiv.ext (fun _ => rfl)
  one_mul σ := Equiv.ext (fun _ => rfl)
  mul_one σ := Equiv.ext (fun _ => rfl)
  inv_mul_cancel σ := Equiv.ext σ.symm_apply_apply
  npow := npowRec
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  zpow := zpowRec
  zpow_zero' _ := rfl
  zpow_succ' _ _ := rfl
  zpow_neg' _ _ := rfl

local instance (priority := 3000) leafGroup (n : ℕ) : Group (Equiv.Perm (Fin n)) :=
  leafPermutationGroup n

def projectiveRepresentation
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (f : ProjectiveTree n → Coordinates q) (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hΓ : ∀ σ : Γ, PSDPermutations.Invariant (gram (rayImages em hn f)) (indexPermutation σ.val)) :
    Γ →* (Coordinates q ≃ₗ[CutReal] Coordinates q) where
  toFun σ := projectiveLeafAction em hn f σ.val (hΓ σ)
  map_one' := projectiveLeafAction_identity em hn f (hΓ 1)
  map_mul' σ τ := projectiveLeafAction_composition em hn f σ.val τ.val (hΓ σ) (hΓ τ) (hΓ (σ*τ))

theorem projectiveRepresentation_pairing
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (f : ProjectiveTree n → Coordinates q) (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hΓ : ∀ σ : Γ, PSDPermutations.Invariant (gram (rayImages em hn f)) (indexPermutation σ.val))
    (σ : Γ) : PreservesPairing (projectiveRepresentation em hn f Γ hΓ σ) :=
  (ambientAction_spec em (rayImages em hn f) (indexPermutation σ.val) (hΓ σ)).1

theorem projectiveRepresentation_equivariant
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (f : ProjectiveTree n → Coordinates q) (hf : PreservesFullCells f)
    (hs : f (star em hn)=0) (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hΓ : ∀ σ : Γ, PSDPermutations.Invariant (gram (rayImages em hn f)) (indexPermutation σ.val))
    (σ : Γ) (x : ProjectiveTree n) :
    projectiveRepresentation em hn f Γ hΓ σ (f x)=f (NormalizedTreeSymmetry.projectiveRelabel σ.val x) :=
  projectiveLeafAction_equivariant em hn f hf hs σ.val (hΓ σ) x

def coneRepresentation
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (J : ConeTree n → Coordinates q) (hJ : PreservesFullConeCells J) (hJ0 : J (origin n)=0)
    (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hΓ : ∀ σ : Γ, PSDPermutations.Invariant (gram (coneRayImages em hn J)) (indexPermutation σ.val)) :
    Γ →* (Coordinates q ≃ₗ[CutReal] Coordinates q) where
  toFun σ := coneLeafAction em hn J hJ hJ0 σ.val (hΓ σ)
  map_one' := coneLeafAction_identity em hn J hJ hJ0 (hΓ 1)
  map_mul' σ τ := coneLeafAction_composition em hn J hJ hJ0 σ.val τ.val (hΓ σ) (hΓ τ) (hΓ (σ*τ))

theorem coneRepresentation_pairing
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (J : ConeTree n → Coordinates q) (hJ : PreservesFullConeCells J) (hJ0 : J (origin n)=0)
    (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hΓ : ∀ σ : Γ, PSDPermutations.Invariant (gram (coneRayImages em hn J)) (indexPermutation σ.val))
    (σ : Γ) : PreservesPairing (coneRepresentation em hn J hJ hJ0 Γ hΓ σ) :=
  (ambientAction_spec em (axisFamily em hn J) (adjoinPermutation (indexPermutation σ.val))
    (axisFamily_invariant em hn J hJ hJ0 σ.val (hΓ σ))).1

theorem coneRepresentation_equivariant
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (J : ConeTree n → Coordinates q) (hJ : PreservesFullConeCells J) (hJ0 : J (origin n)=0)
    (Γ : Subgroup (Equiv.Perm (Fin n)))
    (hΓ : ∀ σ : Γ, PSDPermutations.Invariant (gram (coneRayImages em hn J)) (indexPermutation σ.val))
    (σ : Γ) (x : ConeTree n) :
    coneRepresentation em hn J hJ hJ0 Γ hΓ σ (J x)=J (coneRelabel σ.val x) :=
  coneLeafAction_equivariant em hn J hJ hJ0 σ.val (hΓ σ) x

def ProjectiveEquivariantRealization
    (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2 ≤ n)
    (Γ : Subgroup (Equiv.Perm (Fin n))) (M : ProperMatrix n) (d : ℕ) : Prop :=
  ∃ f : ProjectiveTree n → Coordinates d,
    Function.Injective f ∧ PreservesFullCells f ∧ f (star em hn)=0 ∧
    (∀ i j, gram (rayImages em hn f) i j=M i j) ∧
    ∃ ρ : Γ →* (Coordinates d ≃ₗ[CutReal] Coordinates d),
      (∀ σ, PreservesPairing (ρ σ)) ∧
      ∀ σ x, ρ σ (f x)=f (NormalizedTreeSymmetry.projectiveRelabel σ.val x)

def ConeEquivariantRealization
    (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2 ≤ n)
    (Γ : Subgroup (Equiv.Perm (Fin n))) (M : ProperMatrix n) (d : ℕ) : Prop :=
  ∃ J : ConeTree n → Coordinates d,
    Function.Injective J ∧ PreservesFullConeCells J ∧ J (origin n)=0 ∧
    (∀ i j, gram (coneRayImages em hn J) i j=M i j) ∧
    ∃ ρ : Γ →* (Coordinates d ≃ₗ[CutReal] Coordinates d),
      (∀ σ, PreservesPairing (ρ σ)) ∧
      ∀ σ x, ρ σ (J x)=J (coneRelabel σ.val x)

theorem projective_equivariant_realization_iff
    (em : ∀ P : Prop, P ∨ ¬P) {n d : ℕ} (hn : 2 ≤ n)
    (Γ : Subgroup (Equiv.Perm (Fin n))) (M : ProperMatrix n) :
    ProjectiveEquivariantRealization em hn Γ M d ↔
      PositiveSemidefinite M ∧ SharpGramFactor.RankAtMost M d ∧ CompatibleEntries M ∧
      NoCompatibleCollisions M ∧ ∀ σ : Γ, PSDPermutations.Invariant M (indexPermutation σ.val) := by
  constructor
  · rintro ⟨f,hi,hf,hs,hM,ρ,hρpair,hρeq⟩
    obtain ⟨hPSD,hRank,hEntries,hCollision⟩ :=
      (exists_actual_injective_full_cell_map_iff em hn M).mp ⟨f,hi,hf,hs,hM⟩
    refine ⟨hPSD,hRank,hEntries,hCollision,?_⟩
    intro σ
    have h := (projective_ambient_leaf_equivariance_iff em hn f hf hs σ.val).mp
      ⟨ρ σ,hρpair σ,hρeq σ⟩
    have he : gram (rayImages em hn f)=M := funext (fun i => funext (hM i))
    rwa [he] at h
  · rintro ⟨hPSD,hRank,hEntries,hCollision,hΓ⟩
    obtain ⟨f,hi,hf,hs,hM⟩ := (exists_actual_injective_full_cell_map_iff em hn M).mpr
      ⟨hPSD,hRank,hEntries,hCollision⟩
    have hgf : ∀ σ : Γ, PSDPermutations.Invariant (gram (rayImages em hn f)) (indexPermutation σ.val) := by
      have he : gram (rayImages em hn f)=M := funext (fun i => funext (hM i))
      rwa [he]
    exact ⟨f,hi,hf,hs,hM,projectiveRepresentation em hn f Γ hgf,
      projectiveRepresentation_pairing em hn f Γ hgf,
      projectiveRepresentation_equivariant em hn f hf hs Γ hgf⟩

theorem cone_equivariant_realization_iff
    (em : ∀ P : Prop, P ∨ ¬P) {n d : ℕ} (hn : 2 ≤ n)
    (Γ : Subgroup (Equiv.Perm (Fin n))) (M : ProperMatrix n) :
    ConeEquivariantRealization em hn Γ M d ↔
      PositiveSemidefinite M ∧ SharpGramFactor.RankAtMost (augmented M) d ∧ CompatibleEntries M ∧
      NoCompatibleCollisions M ∧ ∀ σ : Γ, PSDPermutations.Invariant M (indexPermutation σ.val) := by
  constructor
  · rintro ⟨J,hi,hJ,hJ0,hM,ρ,hρpair,hρeq⟩
    obtain ⟨hPSD,hRank,hEntries,hCollision⟩ :=
      (exists_actual_injective_full_cone_map_iff em hn M).mp ⟨J,hi,hJ,hJ0,hM⟩
    refine ⟨hPSD,hRank,hEntries,hCollision,?_⟩
    intro σ
    have h := (cone_ambient_leaf_equivariance_iff em hn J hJ hJ0 σ.val).mp
      ⟨ρ σ,hρpair σ,hρeq σ⟩
    have he : gram (coneRayImages em hn J)=M := funext (fun i => funext (hM i))
    rwa [he] at h
  · rintro ⟨hPSD,hRank,hEntries,hCollision,hΓ⟩
    obtain ⟨J,hi,hJ,hJ0,hM⟩ := (exists_actual_injective_full_cone_map_iff em hn M).mpr
      ⟨hPSD,hRank,hEntries,hCollision⟩
    have hgJ : ∀ σ : Γ, PSDPermutations.Invariant (gram (coneRayImages em hn J)) (indexPermutation σ.val) := by
      have he : gram (coneRayImages em hn J)=M := funext (fun i => funext (hM i))
      rwa [he]
    exact ⟨J,hi,hJ,hJ0,hM,coneRepresentation em hn J hJ hJ0 Γ hgJ,
      coneRepresentation_pairing em hn J hJ hJ0 Γ hgJ,
      coneRepresentation_equivariant em hn J hJ hJ0 Γ hgJ⟩

theorem prescribed_group_dimension_shift
    (em : ∀ P : Prop, P ∨ ¬P) {n d : ℕ} (hn : 2 ≤ n)
    (Γ : Subgroup (Equiv.Perm (Fin n))) (M : ProperMatrix n) :
    ConeEquivariantRealization em hn Γ M (d+1) ↔ ProjectiveEquivariantRealization em hn Γ M d := by
  rw [cone_equivariant_realization_iff,projective_equivariant_realization_iff,
    augmented_rankAtMost_succ_iff em hn M]

def ProjectiveGroupFeasible
    (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2 ≤ n)
    (Γ : Subgroup (Equiv.Perm (Fin n))) (d : ℕ) : Prop :=
  ∃ M : ProperMatrix n, ProjectiveEquivariantRealization em hn Γ M d

def ConeGroupFeasible
    (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2 ≤ n)
    (Γ : Subgroup (Equiv.Perm (Fin n))) (d : ℕ) : Prop :=
  ∃ M : ProperMatrix n, ConeEquivariantRealization em hn Γ M d

theorem group_feasibility_shift
    (em : ∀ P : Prop, P ∨ ¬P) {n d : ℕ} (hn : 2 ≤ n)
    (Γ : Subgroup (Equiv.Perm (Fin n))) :
    ConeGroupFeasible em hn Γ (d+1) ↔ ProjectiveGroupFeasible em hn Γ d := by
  constructor
  · rintro ⟨M,hM⟩
    exact ⟨M,(prescribed_group_dimension_shift em hn Γ M).mp hM⟩
  · rintro ⟨M,hM⟩
    exact ⟨M,(prescribed_group_dimension_shift em hn Γ M).mpr hM⟩

theorem no_zero_dimensional_group_cone
    (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2 ≤ n)
    (Γ : Subgroup (Equiv.Perm (Fin n))) : ¬ConeGroupFeasible em hn Γ 0 := by
  rintro ⟨M,J,hi,hJ,hJ0,_⟩
  exact no_zero_dimensional_cone_realization em hn ⟨J,hi,hJ,hJ0⟩

theorem least_group_dimension_shift
    (em : ∀ P : Prop, P ∨ ¬P) {n d : ℕ} (hn : 2 ≤ n)
    (Γ : Subgroup (Equiv.Perm (Fin n))) :
    (ProjectiveGroupFeasible em hn Γ d ∧
      ∀ k : ℕ, k<d → ¬ProjectiveGroupFeasible em hn Γ k) ↔
    (ConeGroupFeasible em hn Γ (d+1) ∧
      ∀ k : ℕ, k<d+1 → ¬ConeGroupFeasible em hn Γ k) := by
  constructor
  · rintro ⟨hf,hmin⟩
    refine ⟨(group_feasibility_shift em hn Γ).mpr hf,?_⟩
    intro k hk hcone
    cases k with
    | zero => exact no_zero_dimensional_group_cone em hn Γ hcone
    | succ k =>
      exact hmin k (Nat.lt_of_succ_lt_succ hk) ((group_feasibility_shift em hn Γ).mp hcone)
  · rintro ⟨hcone,hmin⟩
    refine ⟨(group_feasibility_shift em hn Γ).mp hcone,?_⟩
    intro k hk hf
    exact hmin (k+1) (Nat.succ_lt_succ hk) ((group_feasibility_shift em hn Γ).mpr hf)

end PHI1Paper.TreeEquivariantExistence
