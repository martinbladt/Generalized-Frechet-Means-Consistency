module

public import PHI1ACFree.MaskPermutations
public import PHI1ACFree.NormalizedCompletion
public import PHI1ACFree.IndexedCompletion
public import PHI1ACFree.CutQuotientMetric

@[expose] public section

/-! # The concrete atom completion has every leaf permutation symmetry

Both atom sorts are relabeled explicitly. Principal subset indices and their
roots move together, while the integer threshold index is unchanged. Thus
invariance is a bijection of the actual weighted atoms, not a hypothesis on
the completed matrix. -/

namespace PHI1ACFree.AtomSymmetry
open MaskAlgebra MaskPermutations TreeAtoms

/-- Relabel the root and the principal subset, retaining threshold levels. -/
def atomRelabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (ω : Atom n) : Atom n :=
  match ω.2 with
  | Sum.inl U => principal (σ ω.1) (relabel σ U)
  | Sum.inr k => threshold (σ ω.1) k

theorem weight_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (ω : Atom n) :
    weight (atomRelabel σ ω) = weight ω := by
  rcases ω with ⟨i, U | k⟩
  · change (if bit (relabel σ U) (σ i) = false ∧ 0 < card (relabel σ U) then 1 else 0) = _
    rw [bit_relabel_apply, card_relabel]
    rfl
  · rfl

theorem accepts_relabel_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Mask n) (ω : Atom n) :
    Accepts (relabel σ A) (atomRelabel σ ω) ↔ Accepts A ω := by
  rcases ω with ⟨i, U | k⟩
  · change (bit (relabel σ A) (σ i) = true ∧ Below (relabel σ U) (relabel σ A)) ↔ _
    rw [bit_relabel_apply, below_relabel_iff]
    rfl
  · change (bit (relabel σ A) (σ i) = true ∧ k.val < card (relabel σ A)) ↔ _
    rw [bit_relabel_apply, card_relabel]
    rfl

section Algebra
variable {K : Type*} [CommRing K]

theorem atomSum_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Atom n → K) :
    atomSum (fun ω => f (atomRelabel σ ω)) = atomSum f := by
  change finSum (fun i => sum (fun U => f (principal (σ i) (relabel σ U))) +
      finSum (fun k => f (threshold (σ i) k))) = _
  have hs (i : Fin n) : sum (fun U => f (principal (σ i) (relabel σ U))) =
      sum (fun U => f (principal (σ i) U)) := sum_relabel σ (fun U => f (principal (σ i) U))
  simp only [hs]
  exact finSum_reindex σ (fun i => sum (fun U => f (principal i U)) +
    finSum (fun k => f (threshold i k)))

theorem feature_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Mask n) (ω : Atom n) :
    (feature (relabel σ A) (atomRelabel σ ω) : K) = feature A ω := by
  unfold feature
  rw [card_relabel]
  have h := accepts_relabel_iff σ A ω
  rw [if_congr h rfl rfl]

theorem gram_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (A B : Mask n) :
    (gram (relabel σ A) (relabel σ B) : K) = gram A B := by
  unfold gram
  rw [← atomSum_relabel σ (fun ω => (weight ω : K) *
    (feature (relabel σ A) ω * feature (relabel σ B) ω))]
  apply congrArg atomSum
  funext ω
  rw [weight_relabel, feature_relabel, feature_relabel]

end Algebra

open PhiMeans.ChoiceFree

theorem denominator_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Mask n) :
    NormalizedCompletion.denominator (relabel σ A) = NormalizedCompletion.denominator A := by
  unfold NormalizedCompletion.denominator
  rw [card_relabel]

theorem completion_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (A B : Mask n) :
    NormalizedCompletion.completion (relabel σ A) (relabel σ B) =
      NormalizedCompletion.completion A B := by
  unfold NormalizedCompletion.completion scaledGram NormalizedCompletion.diagonalScale
  rw [denominator_relabel, denominator_relabel, gram_relabel]

/-- The leaf permutation on the concrete `2^n`-element index carrier. -/
def indexPermutation {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (MaskIndex.size n)) :=
  (MaskIndex.equivalence n).trans ((equivalence σ).trans (MaskIndex.equivalence n).symm)

theorem decode_indexPermutation {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i : Fin (MaskIndex.size n)) :
    MaskIndex.decode (indexPermutation σ i) = relabel σ (MaskIndex.decode i) :=
  MaskIndex.decode_encode _

theorem matrix_invariant {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    PSDPermutations.Invariant (IndexedCompletion.matrix n) (indexPermutation σ) := by
  intro i j
  change NormalizedCompletion.completion (MaskIndex.decode (indexPermutation σ i))
      (MaskIndex.decode (indexPermutation σ j)) =
    NormalizedCompletion.completion (MaskIndex.decode i) (MaskIndex.decode j)
  rw [decode_indexPermutation, decode_indexPermutation, completion_relabel]

/-- A canonical isometric symmetry of the constructed Gram quotient. -/
def quotientPermutation {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    PSDQuotient.Space (IndexedCompletion.matrix n) ≃ PSDQuotient.Space (IndexedCompletion.matrix n) :=
  PSDPermutations.permutationEquiv _ (indexPermutation σ) (matrix_invariant σ)

theorem quotientPermutation_on_generators {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Mask n) :
    quotientPermutation σ (PSDQuotient.basisPoint (IndexedCompletion.matrix n) (MaskIndex.encode A)) =
      PSDQuotient.basisPoint (IndexedCompletion.matrix n) (MaskIndex.encode (relabel σ A)) := by
  change PSDPermutations.action (IndexedCompletion.matrix n) (indexPermutation σ)
    (matrix_invariant σ) (PSDQuotient.basisPoint (IndexedCompletion.matrix n) (MaskIndex.encode A)) = _
  rw [PSDPermutations.action_basisPoint]
  apply congrArg (PSDQuotient.basisPoint (IndexedCompletion.matrix n))
  change MaskIndex.encode (relabel σ (MaskIndex.decode (MaskIndex.encode A))) = _
  rw [MaskIndex.decode_encode]

theorem quotientPermutation_isometry (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) (x y : PSDQuotient.Space (IndexedCompletion.matrix n)) :
    CutQuotientMetric.distance (IndexedCompletion.matrix n) (IndexedCompletion.matrix_psd em hn)
      (quotientPermutation σ x) (quotientPermutation σ y) =
    CutQuotientMetric.distance (IndexedCompletion.matrix n) (IndexedCompletion.matrix_psd em hn) x y := by
  exact CutQuotientMetric.canonical_action_preserves_distance _ _ _ (matrix_invariant σ) x y

end PHI1ACFree.AtomSymmetry
