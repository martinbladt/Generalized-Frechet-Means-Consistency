module

public import PHI1ACFree.CutEuclideanGram
public import PHI1ACFree.CutGramRealization

@[expose] public section

/-! # A canonical actual Euclidean metric on the PSD radical quotient

The metric is defined directly by the square root of the quotient form.
Finite coordinate factors are used only inside proofs. In particular, the
metric itself is not defined by selecting one factor for each matrix.
-/

namespace PHI1ACFree.CutQuotientMetric

open PhiMeans.ChoiceFree
open PHI1Choice.FiniteGram
open PHI1ACFree.PSDGram
open PHI1ACFree.PSDQuotient

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

variable {r d : ℕ}

theorem sub_points (M : Fin r → Fin r → CutReal) (a b : Fin r → CutReal) :
    (point M a : Space M)-point M b = point M (a-b) := by
  change point M (a+scale (-1) b) = point M (a-b)
  apply congrArg (point M)
  funext i
  change a i+(-1)*b i=a i-b i
  ring

def distance (M : Fin r → Fin r → CutReal) (hM : PositiveSemidefinite M)
    (x y : Space M) : CutReal :=
  BracketedReal.cutSqrt (pairing M hM.1 (x-y) (x-y))
    (pairing_self_nonnegative M hM (x-y))

theorem distance_nonnegative (M : Fin r → Fin r → CutReal)
    (hM : PositiveSemidefinite M) (x y : Space M) : 0 ≤ distance M hM x y :=
  BracketedReal.cutSqrt_nonnegative _

theorem distance_mul_self (M : Fin r → Fin r → CutReal)
    (hM : PositiveSemidefinite M) (x y : Space M) :
    distance M hM x y * distance M hM x y = pairing M hM.1 (x-y) (x-y) :=
  BracketedReal.cutSqrt_mul_self _

def factorMap (M : Fin r → Fin r → CutReal)
    (v : Fin r → Fin d → CutReal) (hv : ∀ i j, gram v i j=M i j) :
    Space M → Fin d → CutReal :=
  Quotient.lift (combine v) (by
    intro a b hab
    apply (CutEuclideanGram.coordinate_collision_iff M v hv a b).mpr
    unfold form
    rw [combine_sub, hab, sub_self, dot_zero_left])

theorem factorMap_point (M : Fin r → Fin r → CutReal)
    (v : Fin r → Fin d → CutReal) (hv : ∀ i j, gram v i j=M i j)
    (a : Fin r → CutReal) : factorMap M v hv (point M a) = combine v a := rfl

theorem matrix_combination_eq_pairing (M : Fin r → Fin r → CutReal)
    (v : Fin r → Fin d → CutReal) (hv : ∀ i j, gram v i j=M i j)
    (a : Fin r → CutReal) (j : Fin r) :
    combine M a j = dot (combine v a) (v j) := by
  rw [combine_apply, dot_combine_left]
  apply congrArg (dot a)
  funext i
  exact (hv i j).symm

theorem factorMap_injective (M : Fin r → Fin r → CutReal)
    (v : Fin r → Fin d → CutReal) (hv : ∀ i j, gram v i j=M i j) :
    Function.Injective (factorMap M v hv) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro a b hab
  apply Quotient.sound
  funext j
  rw [matrix_combination_eq_pairing M v hv, matrix_combination_eq_pairing M v hv]
  exact congrArg (fun z => dot z (v j)) hab

theorem distance_eq_coordinate_distance (M : Fin r → Fin r → CutReal)
    (hM : PositiveSemidefinite M) (v : Fin r → Fin d → CutReal)
    (hv : ∀ i j, gram v i j=M i j) (x y : Space M) :
    distance M hM x y =
      CutEuclidean.distanceData.dist (factorMap M v hv x) (factorMap M v hv y) := by
  refine Quotient.inductionOn₂ x y ?_
  intro a b
  change distance M hM (point M a) (point M b) =
    CutEuclidean.distanceData.dist (combine v a) (combine v b)
  unfold distance
  apply BracketedReal.cutSqrt_eq_of_mul_self _ (CutEuclidean.distanceData.nonnegative _ _)
  rw [sub_points]
  exact CutEuclideanGram.distance_squared_eq_form M v hv a b

/-- All metric laws, with no factor-selection function in the definition. -/
def distanceData (em : ∀ P : Prop, P ∨ ¬P)
    (M : Fin r → Fin r → CutReal) (hM : PositiveSemidefinite M) :
    DistanceData CutReal (Space M) where
  dist := distance M hM
  nonnegative := distance_nonnegative M hM
  eq_zero_iff x y := by
    obtain ⟨v, hv⟩ := CutCoordinates.exists_gram_factor em M hM
    rw [distance_eq_coordinate_distance M hM v hv,
      CutEuclidean.distanceData.eq_zero_iff]
    exact (factorMap_injective M v hv).eq_iff
  symmetric x y := by
    obtain ⟨v, hv⟩ := CutCoordinates.exists_gram_factor em M hM
    rw [distance_eq_coordinate_distance M hM v hv,
      distance_eq_coordinate_distance M hM v hv]
    exact CutEuclidean.distanceData.symmetric _ _
  triangle x y z := by
    obtain ⟨v, hv⟩ := CutCoordinates.exists_gram_factor em M hM
    rw [distance_eq_coordinate_distance M hM v hv,
      distance_eq_coordinate_distance M hM v hv,
      distance_eq_coordinate_distance M hM v hv]
    exact CutEuclidean.distanceData.triangle _ _ _

theorem exists_isometric_coordinate_realization (em : ∀ P : Prop, P ∨ ¬P)
    (M : Fin r → Fin r → CutReal) (hM : PositiveSemidefinite M) :
    ∃ v : Fin r → Fin r → CutReal, ∃ hv : ∀ i j, gram v i j=M i j,
      Function.Injective (factorMap M v hv) ∧
      ∀ x y, (distanceData em M hM).dist x y =
        CutEuclidean.distanceData.dist (factorMap M v hv x) (factorMap M v hv y) := by
  obtain ⟨v, hv⟩ := CutCoordinates.exists_gram_factor em M hM
  exact ⟨v, hv, factorMap_injective M v hv, distance_eq_coordinate_distance M hM v hv⟩

theorem canonical_action_preserves_distance (M : Fin r → Fin r → CutReal)
    (hM : PositiveSemidefinite M) (σ : Equiv.Perm (Fin r))
    (hσ : PSDPermutations.Invariant M σ) (x y : Space M) :
    distance M hM (PSDPermutations.action M σ hσ x) (PSDPermutations.action M σ hσ y) =
      distance M hM x y := by
  have hs : distance M hM (PSDPermutations.action M σ hσ x)
      (PSDPermutations.action M σ hσ y) *
      distance M hM (PSDPermutations.action M σ hσ x)
      (PSDPermutations.action M σ hσ y) =
      distance M hM x y * distance M hM x y := by
    rw [distance_mul_self, distance_mul_self]
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    change pairing M hM.1
      (point M (PHI1Equivariance.PermutationAction.permute σ a) -
        point M (PHI1Equivariance.PermutationAction.permute σ b))
      (point M (PHI1Equivariance.PermutationAction.permute σ a) -
        point M (PHI1Equivariance.PermutationAction.permute σ b)) =
      pairing M hM.1 (point M a-point M b) (point M a-point M b)
    rw [sub_points, sub_points]
    change form M
      (PHI1Equivariance.PermutationAction.permute σ a - PHI1Equivariance.PermutationAction.permute σ b)
      (PHI1Equivariance.PermutationAction.permute σ a - PHI1Equivariance.PermutationAction.permute σ b) =
      form M (a-b) (a-b)
    exact PSDPermutations.form_permute M σ hσ (a-b) (a-b)
  exact le_antisymm
    (BracketedReal.le_of_cutMul_self_le_cutMul_self (distance_nonnegative M hM x y) hs.le)
    (BracketedReal.le_of_cutMul_self_le_cutMul_self
      (distance_nonnegative M hM _ _) hs.ge)

end PHI1ACFree.CutQuotientMetric
