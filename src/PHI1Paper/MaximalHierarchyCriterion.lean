module

public import PHI1Paper.TreeTopologicalEmbeddings

@[expose] public section

/-! # Maximal hierarchy form of the finite collision criterion

Hierarchy coefficients are zero-extended to the full proper-cluster index.
For coefficients a on H and b on L, the signed column map D_(H,L) acts
as a-b. The Gram kernel test is thus exactly form M (a-b) (a-b)=0.
A finite maximal extension proof shows that testing only maximal
hierarchies is equivalent to the original compatible-support condition.
-/
namespace PHI1Paper.MaximalHierarchyCriterion

open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra ClusterHeights PHI1Choice.FiniteGram PSDGram
open PHI1Equivariance.PermutationRepresentation
open ProperTreeCoordinates GeneralTreeGram TreeTopologicalEmbeddings

/-- Finite maximal extension for an arbitrary reflexive symmetric relation.
Every witness is used inside Prop; no maximal-family selector is defined. -/
theorem exists_maximal_on_list (em : ∀ P : Prop, P ∨ ¬P)
    {I : Type*} (R : I → I → Prop) (hrefl : ∀ i, R i i)
    (hsymm : ∀ i j, R i j → R j i) (todo : List I)
    (S : I → Prop) (hS : ∀ i j, S i → S j → R i j) :
    ∃ H : I → Prop, (∀ i, S i → H i) ∧
      (∀ i j, H i → H j → R i j) ∧
      ∀ i∈todo, (∀ j, H j → R i j) → H i := by
  induction todo generalizing S with
  | nil => exact ⟨S,fun _ h => h,hS,fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons i todo ih =>
    obtain ⟨H,hSH,hH,hmax⟩ := ih S hS
    rcases em (∀ j, H j → R i j) with hadd | hnot
    · refine ⟨fun j => H j ∨ j=i,fun j hj => Or.inl (hSH j hj),?_,?_⟩
      · intro j k hj hk
        rcases hj with hj | hji
        · rcases hk with hk | hki
          · exact hH j k hj hk
          · subst k
            exact hsymm i j (hadd j hj)
        · subst j
          rcases hk with hk | hki
          · exact hadd k hk
          · subst k
            exact hrefl i
      · intro j hj hcompatible
        rcases List.mem_cons.mp hj with hji | hj
        · exact Or.inr hji
        · exact Or.inl (hmax j hj (fun k hk => hcompatible k (Or.inl hk)))
    · refine ⟨H,hSH,hH,?_⟩
      intro j hj hcompatible
      rcases List.mem_cons.mp hj with hji | hj
      · subst j
        exact False.elim (hnot hcompatible)
      · exact hmax j hj hcompatible

/-- A hierarchy is a compatible subset of the actual finite proper-cluster index. -/
def HierarchySet {n : ℕ} (H : Fin (ProperClusterIndex.size n) → Prop) : Prop :=
  ∀ i j, H i → H j → Compat (cluster i) (cluster j)

def MaximalHierarchy {n : ℕ} (H : Fin (ProperClusterIndex.size n) → Prop) : Prop :=
  HierarchySet H ∧ ∀ i, (∀ j, H j → Compat (cluster i) (cluster j)) → H i

theorem compatible_reflexive {n : ℕ} (A : Mask n) : Compat A A :=
  Or.inr (Or.inl (below_refl A))

theorem compatible_symmetric {n : ℕ} {A B : Mask n} (h : Compat A B) : Compat B A := by
  rcases h with h | h | h
  · exact Or.inl (fun i hi hj => h i hj hi)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem exists_maximal_hierarchy_extension (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (S : Fin (ProperClusterIndex.size n) → Prop) (hS : HierarchySet S) :
    ∃ H : Fin (ProperClusterIndex.size n) → Prop,
      MaximalHierarchy H ∧ ∀ i, S i → H i := by
  obtain ⟨H,hSH,hH,hmax⟩ := exists_maximal_on_list em
    (fun i j : Fin (ProperClusterIndex.size n) => Compat (cluster i) (cluster j))
    (fun i => compatible_reflexive (cluster i)) (fun _ _ h => compatible_symmetric h)
    (List.finRange (ProperClusterIndex.size n)) S hS
  exact ⟨H,⟨hH,fun i => hmax i (List.mem_finRange i)⟩,hSH⟩

/-- Nonnegative hierarchy coefficients, represented in the common ambient
proper-cluster coordinates by extending them by zero outside H. -/
def SupportedNonnegative {n : ℕ} (H : Fin (ProperClusterIndex.size n) → Prop)
    (a : Fin (ProperClusterIndex.size n) → CutReal) : Prop :=
  (∀ i, 0≤a i) ∧ ∀ i, a i≠0 → H i

theorem supported_admissible {n : ℕ} {H : Fin (ProperClusterIndex.size n) → Prop}
    (hH : HierarchySet H) {a : Fin (ProperClusterIndex.size n) → CutReal}
    (ha : SupportedNonnegative H a) : Admissible a :=
  ⟨ha.1,fun i j hi hj => hH i j (ha.2 i hi) (ha.2 j hj)⟩

theorem admissible_supported_maximal (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (a : Fin (ProperClusterIndex.size n) → CutReal) (ha : Admissible a) :
    ∃ H, MaximalHierarchy H ∧ SupportedNonnegative H a := by
  obtain ⟨H,hH,hcover⟩ := exists_maximal_hierarchy_extension em (fun i => a i≠0) ha.2
  exact ⟨H,hH,ha.1,hcover⟩

/-- Exact D_(H,L) Gram-kernel implication in zero-extended coefficient coordinates. -/
def MaximalHierarchyKernelCondition {n : ℕ} (M : ProperMatrix n) : Prop :=
  ∀ H L, MaximalHierarchy H → MaximalHierarchy L →
    ∀ a b, SupportedNonnegative H a → SupportedNonnegative L b →
      form M (a-b) (a-b)=0 → a-b=0

/-- The signed coordinate-column map, with coefficients on each hierarchy
zero-extended to the common proper-cluster index. -/
def signedColumnMap {r : ℕ} (t : (Fin r → CutReal) × (Fin r → CutReal)) :
    Fin r → CutReal := t.1-t.2

def pulledBackGram {n : ℕ} (M : ProperMatrix n)
    (t s : (Fin (ProperClusterIndex.size n) → CutReal) ×
      (Fin (ProperClusterIndex.size n) → CutReal)) : CutReal :=
  form M (signedColumnMap t) (signedColumnMap s)

theorem signedColumnMap_left_column {r : ℕ} (i : Fin r) :
    signedColumnMap (unitCoefficient (K := CutReal) i,0)=unitCoefficient i := sub_zero _

theorem signedColumnMap_right_column {r : ℕ} (i : Fin r) :
    signedColumnMap (0,unitCoefficient (K := CutReal) i)= -unitCoefficient i := zero_sub _

/-- This is t^T D_(H,L)^T M D_(H,L) t = 0 implying D_(H,L)t=0,
with the two blocks represented by their canonical zero extensions. -/
theorem maximalHierarchyKernelCondition_iff_signed_column_test
    {n : ℕ} (M : ProperMatrix n) :
    MaximalHierarchyKernelCondition M ↔
      ∀ H L, MaximalHierarchy H → MaximalHierarchy L →
        ∀ t : (Fin (ProperClusterIndex.size n) → CutReal) ×
          (Fin (ProperClusterIndex.size n) → CutReal),
        SupportedNonnegative H t.1 → SupportedNonnegative L t.2 →
        pulledBackGram M t t=0 → signedColumnMap t=0 := by
  constructor
  · intro h H L hH hL t ht1 ht2 hzero
    exact h H L hH hL t.1 t.2 ht1 ht2 hzero
  · intro h H L hH hL a b ha hb hzero
    exact h H L hH hL (a,b) ha hb hzero

theorem noCompatibleCollisions_iff_maximalHierarchyKernelCondition
    (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (M : ProperMatrix n) :
    NoCompatibleCollisions M ↔ MaximalHierarchyKernelCondition M := by
  constructor
  · intro h H L hH hL a b ha hb hzero
    rw [h a b (supported_admissible hH.1 ha) (supported_admissible hL.1 hb) hzero,sub_self]
  · intro h a b ha hb hzero
    obtain ⟨H,hH,haH⟩ := admissible_supported_maximal em a ha
    obtain ⟨L,hL,hbL⟩ := admissible_supported_maximal em b hb
    exact sub_eq_zero.mp (h H L hH hL a b haH hbL hzero)

/-- Actual normalized topological embeddings, with the maximal hierarchy kernel test. -/
theorem exists_actual_projective_embedding_iff_maximal_hierarchies
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2≤n) (M : ProperMatrix n) :
    (∃ f : SourceCentering.ProjectiveTree n → Fin q → CutReal,
      CutCompactEmbedding.IsCutEmbedding (TreeSourceCompactness.projectiveDistanceData n)
        CutEuclidean.distanceData f ∧
      PreservesFullCells f ∧ f (TreeRayPoints.star em hn)=0 ∧
      ∀ i j, gram (ProjectiveGramClassification.rayImages em hn f) i j=M i j) ↔
    PositiveSemidefinite M ∧ SharpGramFactor.RankAtMost M q ∧ CompatibleEntries M ∧
      MaximalHierarchyKernelCondition M := by
  rw [exists_actual_projective_embedding_iff em hn M,
    noCompatibleCollisions_iff_maximalHierarchyKernelCondition em M]

theorem exists_actual_cone_embedding_iff_maximal_hierarchies
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2≤n) (M : ProperMatrix n) :
    (∃ J : SourceConeMetric.ConeTree n → Fin q → CutReal,
      CutCompactEmbedding.IsCutEmbedding (SourceEuclidean.treeDistanceData n)
        CutEuclidean.distanceData J ∧
      GeneralConeGram.PreservesFullConeCells J ∧ J (ConeAxis.origin n)=0 ∧
      ∀ i j, gram (ConeGramClassification.coneRayImages em hn J) i j=M i j) ↔
    PositiveSemidefinite M ∧ SharpGramFactor.RankAtMost (ConeFiniteGram.augmented M) q ∧
      CompatibleEntries M ∧ MaximalHierarchyKernelCondition M := by
  rw [exists_actual_cone_embedding_iff em hn M,
    noCompatibleCollisions_iff_maximalHierarchyKernelCondition em M]

end PHI1Paper.MaximalHierarchyCriterion
