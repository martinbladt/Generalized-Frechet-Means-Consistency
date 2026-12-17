module

public import PHI1ACFree.NormalizedTreeSymmetry
public import PHI1ACFree.SourceMetric

@[expose] public section

/-! # Actual projective trees in their canonical symmetric Gram target

The map sends the explicitly computed normalized cluster coefficients to
their class in the matrix-kernel quotient. Finite sums are transported by
the explicit mask index equivalence. No coordinate factor is selected in
the definition of the map or in the definition of the target action.
-/

namespace PHI1ACFree.QuotientTreeEquivariance
open PhiMeans.ChoiceFree MaskAlgebra MaskPermutations
open SourceCentering NativeClusterCoefficients
open PHI1Choice.FiniteGram

section FiniteTransport
variable {K : Type*} [CommRing K]

theorem finSum_single {r : ℕ} (i : Fin r) (c : K) :
    finSum (fun j => if j=i then c else 0)=c := by
  rw [finSum_eq_native]
  exact TreeAffine.sumFin_single i c

theorem finSum_decode {n : ℕ} (f : Mask n → K) :
    finSum (fun i : Fin (MaskIndex.size n) => f (MaskIndex.decode i))=sum f := by
  calc
    _ = finSum (fun i : Fin (MaskIndex.size n) => sum (fun A : Mask n =>
        if A=MaskIndex.decode i then f (MaskIndex.decode i) else 0)) := by
      apply congrArg finSum
      funext i
      exact (sum_single (MaskIndex.decode i) (f (MaskIndex.decode i))).symm
    _ = sum (fun A : Mask n => finSum (fun i : Fin (MaskIndex.size n) =>
        if A=MaskIndex.decode i then f (MaskIndex.decode i) else 0)) := finSum_sum_swap _
    _ = sum (fun A => finSum (fun i => if i=MaskIndex.encode A then f A else 0)) := by
      apply congrArg sum
      funext A
      apply congrArg finSum
      funext i
      by_cases hi : i=MaskIndex.encode A
      · subst i
        rw [MaskIndex.decode_encode, if_pos rfl, if_pos rfl]
      · have hA : A ≠ MaskIndex.decode i := by
          intro he
          apply hi
          rw [he, MaskIndex.encode_decode]
        rw [if_neg hi, if_neg hA]
    _ = sum f := by
      apply congrArg sum
      funext A
      exact finSum_single (MaskIndex.encode A) (f A)

theorem combine_decode {n q : ℕ} (v : Mask n → Fin q → K) (a : Mask n → K) :
    combine (fun i : Fin (MaskIndex.size n) => v (MaskIndex.decode i))
      (fun i => a (MaskIndex.decode i)) = ClusterFactor.combineMasks v a := by
  funext j
  rw [PSDGram.combine_apply, IndexedCompletion.dot_eq_finSum]
  exact finSum_decode (fun A => a A*v A j)

end FiniteTransport

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

abbrev Target (n : ℕ) := PSDQuotient.Space (IndexedCompletion.matrix n)

def indexedBeta {n : ℕ} (d : Matrix n) : Fin (MaskIndex.size n) → CutReal :=
  fun i => beta d (MaskIndex.decode i)

/-- The source is the actual native projective ultrametric matrix subtype. -/
def projectiveMap {n : ℕ} (x : ProjectiveTree n) : Target n :=
  PSDQuotient.point (IndexedCompletion.matrix n) (indexedBeta x.val)

theorem decode_inverse_indexPermutation {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i : Fin (MaskIndex.size n)) :
    MaskIndex.decode ((AtomSymmetry.indexPermutation σ).symm i) =
      MaskPermutations.relabel σ.symm (MaskIndex.decode i) := MaskIndex.decode_encode _

theorem indexedBeta_relabel (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) (d : Matrix n)
    (hd : TreeClusterGeometry.IsUltrametric d) :
    indexedBeta (TreeClusterGeometry.relabel σ d) =
      PHI1Equivariance.PermutationAction.permute (AtomSymmetry.indexPermutation σ) (indexedBeta d) := by
  funext i
  change beta (TreeClusterGeometry.relabel σ d) (MaskIndex.decode i) =
    beta d (MaskIndex.decode ((AtomSymmetry.indexPermutation σ).symm i))
  rw [NormalizedTreeSymmetry.beta_action em hn σ d hd, decode_inverse_indexPermutation]
  rfl

/-- Equivariance of the actual source-to-target map, not just its generators. -/
theorem projectiveMap_equivariant (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) (x : ProjectiveTree n) :
    AtomSymmetry.quotientPermutation σ (projectiveMap x) =
      projectiveMap (NormalizedTreeSymmetry.projectiveRelabel σ x) := by
  change PSDPermutations.action (IndexedCompletion.matrix n) (AtomSymmetry.indexPermutation σ)
    (AtomSymmetry.matrix_invariant σ) (PSDQuotient.point (IndexedCompletion.matrix n) (indexedBeta x.val)) =
    PSDQuotient.point (IndexedCompletion.matrix n) (indexedBeta (TreeClusterGeometry.relabel σ x.val))
  rw [PSDPermutations.action_point, indexedBeta_relabel em hn σ x.val x.property.1]

/-- The target's concrete native metric. Its definition has no chosen factor. -/
def targetDistance (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2 ≤ n) :
    DistanceData CutReal (Target n) :=
  CutQuotientMetric.distanceData em (IndexedCompletion.matrix n) (IndexedCompletion.matrix_psd em hn)

theorem target_action_isometry (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) (x y : Target n) :
    (targetDistance em hn).dist (AtomSymmetry.quotientPermutation σ x)
      (AtomSymmetry.quotientPermutation σ y) = (targetDistance em hn).dist x y :=
  AtomSymmetry.quotientPermutation_isometry em hn σ x y

def indexedVectors {n q : ℕ} (v : Mask n → Fin q → CutReal) :
    Fin (MaskIndex.size n) → Fin q → CutReal := fun i => v (MaskIndex.decode i)

theorem indexedVectors_gram {n q : ℕ} (v : Mask n → Fin q → CutReal)
    (hv : ∀ A B, dot (v A) (v B)=NormalizedCompletion.completion A B) :
    ∀ i j, gram (indexedVectors v) i j=IndexedCompletion.matrix n i j := by
  intro i j
  exact hv (MaskIndex.decode i) (MaskIndex.decode j)

/-- Coordinate factors of the target recover the previously constructed
actual tree coordinate map exactly. -/
theorem factorMap_projectiveMap {n q : ℕ} (v : Mask n → Fin q → CutReal)
    (hv : ∀ A B, dot (v A) (v B)=NormalizedCompletion.completion A B)
    (x : ProjectiveTree n) :
    CutQuotientMetric.factorMap (IndexedCompletion.matrix n) (indexedVectors v)
      (indexedVectors_gram v hv) (projectiveMap x) = SourceCentering.projectiveMap v x := by
  change combine (fun i : Fin (MaskIndex.size n) => v (MaskIndex.decode i))
    (fun i => beta x.val (MaskIndex.decode i)) = ClusterFactor.combineMasks v (beta x.val)
  exact combine_decode v (beta x.val)

theorem projectiveMap_injective (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2 ≤ n) : Function.Injective (@projectiveMap n) := by
  obtain ⟨v, hv, _⟩ := CompressedClusterFactor.exists_injective_proper_coefficient_map em hn
  intro x y h
  apply SourceCentering.projectiveMap_injective em hn v hv
  have he := congrArg (CutQuotientMetric.factorMap (IndexedCompletion.matrix n) (indexedVectors v)
    (indexedVectors_gram v hv)) h
  rwa [factorMap_projectiveMap v hv x, factorMap_projectiveMap v hv y] at he

theorem same_cell_distance (em : ∀ P : Prop, P ∨ ¬P)
    {n k : ℕ} (hn : 2 ≤ n) (F : Fin k → Mask n) (hF : ClusterHeights.IsHierarchy F)
    (x y : ProjectiveTree n) (hx : LatticeSource.ThresholdSupported F x.val)
    (hy : LatticeSource.ThresholdSupported F y.val) :
    (targetDistance em hn).dist (projectiveMap x) (projectiveMap y) = SourceMetric.distance x.val y.val := by
  obtain ⟨v, hv, _⟩ := CompressedClusterFactor.exists_injective_proper_coefficient_map em hn
  change CutQuotientMetric.distance (IndexedCompletion.matrix n) (IndexedCompletion.matrix_psd em hn)
    (projectiveMap x) (projectiveMap y) = _
  rw [CutQuotientMetric.distance_eq_coordinate_distance (IndexedCompletion.matrix n)
    (IndexedCompletion.matrix_psd em hn) (indexedVectors v) (indexedVectors_gram v hv),
    factorMap_projectiveMap v hv x, factorMap_projectiveMap v hv y]
  have hm : mass x.val=mass y.val :=
    ((mass_eq_one_iff_projectiveSlice x.val).mpr x.property.2).trans
      ((mass_eq_one_iff_projectiveSlice y.val).mpr y.property.2).symm
  exact SourceMetric.same_cell_distance em hn F hF v hv x.val y.val x.property.1 y.property.1 hx hy hm

/-- The canonical symmetric target itself has an isometric realization
in the proved proper-cluster dimension; existence does not select one. -/
theorem exists_coordinate_realization (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ f : Target n → Fin (2^n-n-2) → CutReal,
      Function.Injective f ∧
      (∀ x y, (targetDistance em hn).dist x y = CutEuclidean.distanceData.dist (f x) (f y)) ∧
      ∃ v : Mask n → Fin (2^n-n-2) → CutReal,
        (∀ A B, dot (v A) (v B)=NormalizedCompletion.completion A B) ∧
        ∀ x : ProjectiveTree n, f (projectiveMap x)=SourceCentering.projectiveMap v x := by
  obtain ⟨v, hv, _⟩ := CompressedClusterFactor.exists_injective_proper_coefficient_map em hn
  refine ⟨CutQuotientMetric.factorMap (IndexedCompletion.matrix n) (indexedVectors v)
    (indexedVectors_gram v hv), CutQuotientMetric.factorMap_injective _ _ _, ?_, v, hv, ?_⟩
  · intro x y
    exact CutQuotientMetric.distance_eq_coordinate_distance (IndexedCompletion.matrix n)
      (IndexedCompletion.matrix_psd em hn) (indexedVectors v) (indexedVectors_gram v hv) x y
  · exact factorMap_projectiveMap v hv

end PHI1ACFree.QuotientTreeEquivariance
