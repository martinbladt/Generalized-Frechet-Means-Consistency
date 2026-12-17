module

public import PHI1Paper.ProperCompletionRank

@[expose] public section

/-! # Actual image spans and attainment of the maximum dimension

The dimension predicate below uses finite spanning families of vectors,
independently of Gram matrices. We prove its equivalence with Gram rank,
then identify the generated submodule with the actual tree-map image.
-/

namespace PHI1Paper.TreeImageSpan
open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation
open PSDGram FiniteCoordinateSpan SharpGramFactor CanonicalAmbientAction
open SourceCentering ProperTreeCoordinates GeneralTreeGram TreeRayPoints
open ProjectiveGramClassification SourceConeMetric GeneralConeGram ConeAxis
open ConeGramClassification ConeFiniteGram ConeAmbientClassification
open TreeEquivariantExistence ProperCompletionRank
open FiniteOrthogonalCongruence

local instance : IsOrderedRing CutReal := CutScalars.orderedRing
local instance (priority := 3000) (n : ℕ) : Group (Equiv.Perm (Fin n)) := leafGroup n

def HasSpanDimension {m q : ℕ} (v : Fin m → Coordinates q) (r : ℕ) : Prop :=
  SpannedByAtMost v r ∧ ∀ k : ℕ, k<r → ¬SpannedByAtMost v k

theorem vector_spanning_iff_gram_spanning {m q r : ℕ} (v : Fin m → Coordinates q) :
    SpannedByAtMost v r ↔ RankAtMost (gram v) r := by
  constructor
  · rintro ⟨s,hs,p,c,hc⟩
    refine ⟨s,hs,p,c,?_⟩
    intro i
    funext j
    rw [combine_apply]
    change dot (c i) (fun t => dot (v (p t)) (v j))=dot (v i) (v j)
    rw [← dot_combine_left,hc]
  · rintro ⟨s,hs,p,c,hc⟩
    refine ⟨s,hs,p,c,?_⟩
    intro i
    let u := combine (fun t => v (p t)) (c i)
    have hcross : dot u (v i)=dot (v i) (v i) := by
      have h := congrFun (hc i) i
      rw [combine_apply] at h
      exact (dot_combine_left _ _ _).trans h
    have hnorm : dot u u=dot (v i) (v i) := by
      exact (CutCoordinates.form_eq_coordinate_pairing
        (fun a b => gram v (p a) (p b)) (fun t => v (p t)) (fun _ _ => rfl)
        (c i) (c i)).symm.trans
          (principal_reconstruction (gram v) (fun a b => dot_comm _ _) p c hc i i)
    have hz : dot (u-v i) (u-v i)=0 := by
      rw [dot_sub_self,dot_comm (v i) u,hnorm,hcross]
      ring
    exact sub_eq_zero.mp ((CutEuclideanGram.dot_self_zero_iff _).mp hz)

theorem span_dimension_iff_gram_rank {m q r : ℕ} (v : Fin m → Coordinates q) :
    HasSpanDimension v r ↔ HasRank (gram v) r := by
  simp only [HasSpanDimension,HasRank,vector_spanning_iff_gram_spanning]

theorem exists_span_dimension_le_card (em : ∀ P : Prop, P ∨ ¬P)
    {m q : ℕ} (v : Fin m → Coordinates q) :
    ∃ r : ℕ, r≤m ∧ HasSpanDimension v r := by
  have hb : RankAtMost (gram v) m := ⟨m,Nat.le_refl _,(fun i => i),
    (fun i => unitCoefficient i),fun i => combine_unit (gram v) i⟩
  obtain ⟨r,hr,hR⟩ := exists_rank_of_bound em (gram v) m hb
  exact ⟨r,hr,(span_dimension_iff_gram_rank v).mpr hR⟩

theorem projective_image_mem_span (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2≤n) (f : ProjectiveTree n → Coordinates q)
    (hf : PreservesFullCells f) (hs : f (star em hn)=0) (x : ProjectiveTree n) :
    f x∈finiteSpan (rayImages em hn f) := by
  refine ⟨coordinates x.val,?_⟩
  exact (congrFun (full_cell_map_reconstruction em hn f hf hs) x).symm

theorem projective_span_minimal (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2≤n) (f : ProjectiveTree n → Coordinates q)
    (S : Submodule CutReal (Coordinates q)) (hS : ∀ x, f x∈S)
    (i : Fin (ProperClusterIndex.size n)) : rayImages em hn f i∈S :=
  hS (clusterPoint em hn i)

theorem cone_image_mem_span (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2≤n) (J : ConeTree n → Coordinates q)
    (hJ : PreservesFullConeCells J) (hJ0 : J (origin n)=0) (x : ConeTree n) :
    J x∈finiteSpan (axisFamily em hn J) := by
  refine ⟨Fin.cases (mass x.val) (coordinates x.val),?_⟩
  have h := congrFun (full_cone_map_reconstruction em hn J hJ hJ0) x
  exact h.symm

theorem cone_span_minimal (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2≤n) (J : ConeTree n → Coordinates q)
    (S : Submodule CutReal (Coordinates q)) (hS : ∀ x, J x∈S)
    (i : Fin (ProperClusterIndex.size n+1)) : axisFamily em hn J i∈S := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hS (includeProjective (star em hn))
  · exact S.sub_mem (hS (includeProjective (clusterPoint em hn j)))
      (hS (includeProjective (star em hn)))

theorem projective_image_span_bound (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2≤n) (f : ProjectiveTree n → Coordinates q) :
    ∃ r : ℕ, r≤2^n-n-2 ∧ HasSpanDimension (rayImages em hn f) r := by
  rw [← ProperClusterIndex.size_eq hn]
  exact exists_span_dimension_le_card em _

theorem cone_image_span_bound (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2≤n) (J : ConeTree n → Coordinates q) :
    ∃ r : ℕ, r≤(2^n-n-2)+1 ∧ HasSpanDimension (axisFamily em hn J) r := by
  rw [← ProperClusterIndex.size_eq hn]
  exact exists_span_dimension_le_card em _

theorem completion_projective_span_dimension (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2≤n) (f : ProjectiveTree n → Coordinates q)
    (hM : ∀ i j, gram (rayImages em hn f) i j=matrix n i j) :
    HasSpanDimension (rayImages em hn f) (2^n-n-2) := by
  apply (span_dimension_iff_gram_rank _).mpr
  have he : gram (rayImages em hn f)=matrix n := funext (fun i => funext (hM i))
  rw [he]
  exact matrix_rank_formula em hn

theorem completion_cone_span_dimension (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2≤n) (J : ConeTree n → Coordinates q)
    (hJ : PreservesFullConeCells J) (hJ0 : J (origin n)=0)
    (hM : ∀ i j, gram (coneRayImages em hn J) i j=matrix n i j) :
    HasSpanDimension (axisFamily em hn J) ((2^n-n-2)+1) := by
  apply (span_dimension_iff_gram_rank _).mpr
  have he : gram (axisFamily em hn J)=augmented (matrix n) :=
    funext (fun i => funext (gram_axis_family hn (matrix n) _ _
      (cone_map_axis_conditions em hn J hJ hJ0) hM i))
  rw [he]
  exact augmented_rank_formula em hn

/-- Maximum image-span dimension is attained by an actual full-cell
injective realization and a coherent orthogonal action of every subgroup. -/
theorem projective_maximum_span_attained
    (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2≤n)
    (Γ : Subgroup (Equiv.Perm (Fin n))) :
    ∃ f : ProjectiveTree n → Coordinates (2^n-n-2),
      Function.Injective f ∧ PreservesFullCells f ∧ f (star em hn)=0 ∧
      HasSpanDimension (rayImages em hn f) (2^n-n-2) ∧
      ∃ ρ : Γ →* (Coordinates (2^n-n-2) ≃ₗ[CutReal] Coordinates (2^n-n-2)),
        (∀ σ, FiniteOrthogonalCongruence.PreservesPairing (ρ σ)) ∧
        ∀ σ x, ρ σ (f x)=f (NormalizedTreeSymmetry.projectiveRelabel σ.val x) := by
  obtain ⟨f,hi,hf,hs,hM,ρ,hρ,hEq⟩ :=
    (projective_completion_dimension_iff em hn Γ).mpr (Nat.le_refl (2^n-n-2))
  exact ⟨f,hi,hf,hs,completion_projective_span_dimension em hn f hM,ρ,hρ,hEq⟩

theorem cone_maximum_span_attained
    (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2≤n)
    (Γ : Subgroup (Equiv.Perm (Fin n))) :
    ∃ J : ConeTree n → Coordinates ((2^n-n-2)+1),
      Function.Injective J ∧ PreservesFullConeCells J ∧ J (origin n)=0 ∧
      HasSpanDimension (axisFamily em hn J) ((2^n-n-2)+1) ∧
      ∃ ρ : Γ →* (Coordinates ((2^n-n-2)+1) ≃ₗ[CutReal] Coordinates ((2^n-n-2)+1)),
        (∀ σ, FiniteOrthogonalCongruence.PreservesPairing (ρ σ)) ∧
        ∀ σ x, ρ σ (J x)=J (ConeAmbientClassification.coneRelabel σ.val x) := by
  obtain ⟨J,hi,hJ,hJ0,hM,ρ,hρ,hEq⟩ :=
    (cone_completion_dimension_iff em hn Γ).mpr (Nat.le_refl ((2^n-n-2)+1))
  exact ⟨J,hi,hJ,hJ0,completion_cone_span_dimension em hn J hJ hJ0 hM,ρ,hρ,hEq⟩

end PHI1Paper.TreeImageSpan
