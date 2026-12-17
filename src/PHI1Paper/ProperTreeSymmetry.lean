module

public import PHI1Paper.ProjectiveGramClassification

@[expose] public section

/-! # Exact leaf actions on the actual finite Gram quotient

Every leaf permutation preserving a proper-cluster Gram matrix induces a
canonical metric action on its occupied quotient. Equivariance is proved
for every actual projective tree. Conversely, an inner-product-preserving
equivariance on the quotient forces the Gram identities.
-/

namespace PHI1Paper.ProperTreeSymmetry

open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra MaskPermutations SourceCentering
open PHI1Choice.FiniteGram PHI1ACFree.PSDGram PHI1ACFree.PSDQuotient
open PHI1Equivariance.PermutationAction PHI1Equivariance.PermutationRepresentation
open ProperTreeCoordinates GeneralTreeGram TreeRayPoints

theorem cluster_injective {n : ℕ} : Function.Injective (@cluster n) := by
  intro i j h
  apply (ProperClusterIndex.properEquivalence n).injective
  exact Subtype.ext h

def indexPermutation {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (ProperClusterIndex.size n)) where
  toFun i := clusterIndex (MaskPermutations.relabel σ (cluster i))
    ((proper_relabel_iff σ (cluster i)).mpr (cluster_proper i))
  invFun i := clusterIndex (MaskPermutations.relabel σ.symm (cluster i))
    ((proper_relabel_iff σ.symm (cluster i)).mpr (cluster_proper i))
  left_inv i := by
    apply cluster_injective
    rw [cluster_clusterIndex,cluster_clusterIndex,relabel_inverse]
  right_inv i := by
    apply cluster_injective
    rw [cluster_clusterIndex,cluster_clusterIndex]
    exact relabel_inverse σ.symm (cluster i)

theorem cluster_indexPermutation {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i : Fin (ProperClusterIndex.size n)) :
    cluster (indexPermutation σ i)=MaskPermutations.relabel σ (cluster i) :=
  cluster_clusterIndex _ _

theorem cluster_inverse_indexPermutation {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i : Fin (ProperClusterIndex.size n)) :
    cluster ((indexPermutation σ).symm i)=MaskPermutations.relabel σ.symm (cluster i) :=
  cluster_clusterIndex _ _

theorem indexPermutation_identity {n : ℕ} :
    indexPermutation (Equiv.refl (Fin n))=Equiv.refl _ := by
  apply Equiv.ext
  intro i
  apply cluster_injective
  rw [cluster_indexPermutation,relabel_identity]
  rfl

theorem indexPermutation_composition {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    indexPermutation (τ.trans σ)=(indexPermutation τ).trans (indexPermutation σ) := by
  apply Equiv.ext
  intro i
  apply cluster_injective
  change cluster (indexPermutation (τ.trans σ) i)=cluster (indexPermutation σ (indexPermutation τ i))
  rw [cluster_indexPermutation,cluster_indexPermutation,cluster_indexPermutation,relabel_composition]

theorem coordinates_relabel (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) (x : ProjectiveTree n) :
    coordinates (NormalizedTreeSymmetry.projectiveRelabel σ x).val=
      permute (indexPermutation σ) (coordinates x.val) := by
  funext i
  change beta (TreeClusterGeometry.relabel σ x.val) (cluster i)=
    beta x.val (cluster ((indexPermutation σ).symm i))
  rw [NormalizedTreeSymmetry.beta_action em hn σ x.val x.property.1,
    cluster_inverse_indexPermutation]
  rfl

theorem relabel_clusterPoint (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) (i : Fin (ProperClusterIndex.size n)) :
    NormalizedTreeSymmetry.projectiveRelabel σ (clusterPoint em hn i)=
      clusterPoint em hn (indexPermutation σ i) := by
  apply coordinates_injective em hn
  change coordinates (NormalizedTreeSymmetry.projectiveRelabel σ (clusterPoint em hn i)).val=
    coordinates (clusterPoint em hn (indexPermutation σ i)).val
  rw [coordinates_relabel em hn,coordinates_clusterPoint,coordinates_clusterPoint,permute_unit]

def quotientMap {n : ℕ} (M : ProperMatrix n) (x : ProjectiveTree n) : Space M :=
  point M (coordinates x.val)

theorem quotientMap_clusterPoint (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2 ≤ n) (M : ProperMatrix n) (i : Fin (ProperClusterIndex.size n)) :
    quotientMap M (clusterPoint em hn i)=basisPoint M i := by
  unfold quotientMap
  rw [coordinates_clusterPoint]
  rfl

theorem quotientMap_factor {n q : ℕ} (M : ProperMatrix n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hv : ∀ i j, gram v i j=M i j) (x : ProjectiveTree n) :
    CutQuotientMetric.factorMap M v hv (quotientMap M x)=ProperTreeCoordinates.map v x := rfl

def leafAction {n : ℕ} (M : ProperMatrix n) (σ : Equiv.Perm (Fin n))
    (hσ : PSDPermutations.Invariant M (indexPermutation σ)) : Space M → Space M :=
  PSDPermutations.action M (indexPermutation σ) hσ

theorem leafAction_equivariant (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2 ≤ n) (M : ProperMatrix n) (σ : Equiv.Perm (Fin n))
    (hσ : PSDPermutations.Invariant M (indexPermutation σ)) (x : ProjectiveTree n) :
    leafAction M σ hσ (quotientMap M x)=
      quotientMap M (NormalizedTreeSymmetry.projectiveRelabel σ x) := by
  unfold leafAction quotientMap
  rw [PSDPermutations.action_point,coordinates_relabel em hn]

theorem leafAction_isometry {n : ℕ} (M : ProperMatrix n) (hM : PositiveSemidefinite M)
    (σ : Equiv.Perm (Fin n)) (hσ : PSDPermutations.Invariant M (indexPermutation σ))
    (x y : Space M) :
    CutQuotientMetric.distance M hM (leafAction M σ hσ x) (leafAction M σ hσ y)=
      CutQuotientMetric.distance M hM x y :=
  CutQuotientMetric.canonical_action_preserves_distance M hM (indexPermutation σ) hσ x y

theorem leafAction_identity {n : ℕ} (M : ProperMatrix n)
    (h : PSDPermutations.Invariant M (indexPermutation (Equiv.refl (Fin n))))
    (x : Space M) : leafAction M (Equiv.refl _) h x=x := by
  refine Quotient.inductionOn x ?_
  intro a
  change point M (permute (indexPermutation (Equiv.refl _)) a)=point M a
  rw [indexPermutation_identity]
  rfl

theorem leafAction_composition {n : ℕ} (M : ProperMatrix n)
    (σ τ : Equiv.Perm (Fin n))
    (hσ : PSDPermutations.Invariant M (indexPermutation σ))
    (hτ : PSDPermutations.Invariant M (indexPermutation τ))
    (hστ : PSDPermutations.Invariant M (indexPermutation (τ.trans σ)))
    (x : Space M) :
    leafAction M (τ.trans σ) hστ x=leafAction M σ hσ (leafAction M τ hτ x) := by
  refine Quotient.inductionOn x ?_
  intro a
  change point M (permute (indexPermutation (τ.trans σ)) a)=
    point M (permute (indexPermutation σ) (permute (indexPermutation τ) a))
  rw [indexPermutation_composition]
  rfl

/-- Source-level necessity and sufficiency: quotient orthogonal equivariance
for every actual tree is equivalent to the finite leaf Gram identities. -/
theorem leaf_equivariance_iff_gram_invariant (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2 ≤ n) (M : ProperMatrix n) (hM : Symmetric M)
    (σ : Equiv.Perm (Fin n)) :
    (∃ T : Space M ≃ Space M,
      (∀ u v, pairing M hM (T u) (T v)=pairing M hM u v) ∧
      ∀ x : ProjectiveTree n, T (quotientMap M x)=
        quotientMap M (NormalizedTreeSymmetry.projectiveRelabel σ x)) ↔
      PSDPermutations.Invariant M (indexPermutation σ) := by
  constructor
  · rintro ⟨T,hpair,heq⟩
    apply PSDPermutations.invariant_of_generator_map M hM (indexPermutation σ) T hpair
    intro i
    have h := heq (clusterPoint em hn i)
    rw [relabel_clusterPoint,quotientMap_clusterPoint,quotientMap_clusterPoint] at h
    exact h
  · intro hσ
    exact ⟨PSDPermutations.permutationEquiv M (indexPermutation σ) hσ,
      PSDPermutations.action_pairing M hM (indexPermutation σ) hσ,
      leafAction_equivariant em hn M σ hσ⟩

theorem leafAction_unique (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2 ≤ n) (M : ProperMatrix n) (hM : Symmetric M)
    (σ : Equiv.Perm (Fin n)) (hσ : PSDPermutations.Invariant M (indexPermutation σ))
    (T : Space M → Space M)
    (hpair : ∀ u v, pairing M hM (T u) (T v)=pairing M hM u v)
    (heq : ∀ x : ProjectiveTree n, T (quotientMap M x)=
      quotientMap M (NormalizedTreeSymmetry.projectiveRelabel σ x)) : T=leafAction M σ hσ := by
  apply PSDPermutations.action_unique M hM (indexPermutation σ) hσ T hpair
  intro i
  have h := heq (clusterPoint em hn i)
  rw [relabel_clusterPoint,quotientMap_clusterPoint,quotientMap_clusterPoint] at h
  exact h

theorem quotientMap_injective_iff (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2 ≤ n) (M : ProperMatrix n) (hM : PositiveSemidefinite M) :
    Function.Injective (quotientMap M) ↔ NoCompatibleCollisions M := by
  obtain ⟨v,hv⟩ := CutCoordinates.exists_gram_factor em M hM
  have hc := TreeGramCollisionCriterion.constructed_map_injective_iff_no_compatible_collisions em hn M v hv
  constructor
  · intro hi
    apply hc.mp
    intro x y he
    apply hi
    apply CutQuotientMetric.factorMap_injective M v hv
    exact he
  · intro h x y he
    apply hc.mpr h
    exact congrArg (CutQuotientMetric.factorMap M v hv) he

theorem quotientMap_same_cell_distance (em : ∀ P : Prop, P ∨ ¬P)
    {n k : ℕ} (hn : 2 ≤ n) (M : ProperMatrix n)
    (hM : PositiveSemidefinite M) (hEntries : CompatibleEntries M)
    (F : Fin k → Mask n) (hF : ClusterHeights.IsHierarchy F)
    (x y : ProjectiveTree n) (hx : LatticeSource.ThresholdSupported F x.val)
    (hy : LatticeSource.ThresholdSupported F y.val) :
    CutQuotientMetric.distance M hM (quotientMap M x) (quotientMap M y)=
      SourceMetric.distance x.val y.val := by
  obtain ⟨v,hv⟩ := CutCoordinates.exists_gram_factor em M hM
  rw [CutQuotientMetric.distance_eq_coordinate_distance M hM v hv,
    quotientMap_factor,quotientMap_factor]
  exact constructed_map_preserves_full_cells em hn M hEntries v hv F hF x y hx hy

end PHI1Paper.ProperTreeSymmetry
