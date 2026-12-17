module

public import PHI1Paper.CanonicalAmbientAction
public import PHI1Paper.TreeRayCoordinateBridge

@[expose] public section

/-! # Actual projective maps: ambient congruence and coherent leaf actions

The source is the native normalized ultrametric space. Equal ray Gram
data classify full-cell maps up to an actual orthogonal linear change
of coordinates after translating the star to zero. Every Gram-stabilizing
leaf permutation acts coherently on the whole target, with the canonical
action fixing the unused orthogonal complement.
-/

namespace PHI1Paper.ProjectiveAmbientClassification

open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Choice.FiniteGram PSDGram
open PHI1Equivariance.PermutationAction
open SourceCentering SourceMetric
open ProperTreeCoordinates GeneralTreeGram TreeRayPoints ProjectiveGramClassification
open ProperTreeSymmetry FiniteOrthogonalCongruence CanonicalAmbientAction

theorem linearEquiv_combine {r q : ℕ}
    (T : Coordinates q ≃ₗ[CutReal] Coordinates q)
    (v : Fin r → Coordinates q) (a : Fin r → CutReal) :
    T (combine v a)=combine (fun i => T (v i)) a := by
  induction r with
  | zero => exact T.map_zero
  | succ r ih =>
    change T (a 0 • v 0+combine (fun i => v i.succ) (fun i => a i.succ))=
      a 0 • T (v 0)+combine (fun i => T (v i.succ)) (fun i => a i.succ)
    rw [T.map_add,T.map_smul,ih]

/-- Subtraction preservation proved directly from the supplied additive map;
this avoids the general library theorem whose proof closure uses choice. -/
theorem linearEquiv_subtract_native {q : ℕ}
    (T : Coordinates q ≃ₗ[CutReal] Coordinates q) (x y : Coordinates q) :
    T (x-y)=T x-T y := by
  have hz : T y+T (-y)=0 := by
    rw [← T.map_add,add_neg_cancel,T.map_zero]
  have hn : T (-y)= -(T y) := calc
    _ = -(T y)+(T y+T (-y)) := by abel
    _ = -(T y) := by rw [hz,add_zero]
  change T (x+(-y))=T x+(-(T y))
  rw [T.map_add,hn]

theorem preservesPairing_distance {q : ℕ}
    (T : Coordinates q ≃ₗ[CutReal] Coordinates q) (hT : PreservesPairing T)
    (x y : Coordinates q) :
    CutEuclidean.distanceData.dist (T x) (T y)=CutEuclidean.distanceData.dist x y := by
  have hxy : T (x-y)=T x-T y := linearEquiv_subtract_native T x y
  have hd : CutEuclidean.normSq (T x-T y)=CutEuclidean.normSq (x-y) := by
    change CutEuclidean.dot (T x-T y) (T x-T y)=CutEuclidean.dot (x-y) (x-y)
    rw [CutEuclideanGram.native_dot_eq_recursive,CutEuclideanGram.native_dot_eq_recursive,
      ← hxy,hT]
  change BracketedReal.cutSqrt (CutEuclidean.normSq (T x-T y)) (CutEuclidean.normSq_nonnegative _) =
    BracketedReal.cutSqrt (CutEuclidean.normSq (x-y)) (CutEuclidean.normSq_nonnegative _)
  have hh : (⟨CutEuclidean.normSq (T x-T y),CutEuclidean.normSq_nonnegative _⟩ :
      {c : CutReal // 0 ≤ c}) = ⟨CutEuclidean.normSq (x-y),CutEuclidean.normSq_nonnegative _⟩ :=
    Subtype.ext hd
  exact congrArg (fun z : {c : CutReal // 0 ≤ c} => BracketedReal.cutSqrt z.val z.property) hh

theorem projective_ambient_congruence_iff_gram
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (f g : ProjectiveTree n → Coordinates q)
    (hf : PreservesFullCells f) (hg : PreservesFullCells g)
    (hsf : f (star em hn)=0) (hsg : g (star em hn)=0) :
    (∃ T : Coordinates q ≃ₗ[CutReal] Coordinates q,
      PreservesPairing T ∧ ∀ x, T (f x)=g x) ↔
    (∀ i j, gram (rayImages em hn f) i j=gram (rayImages em hn g) i j) := by
  constructor
  · rintro ⟨T,hT,hfg⟩ i j
    change dot (f (clusterPoint em hn i)) (f (clusterPoint em hn j))=
      dot (g (clusterPoint em hn i)) (g (clusterPoint em hn j))
    rw [← hfg (clusterPoint em hn i),← hfg (clusterPoint em hn j)]
    exact (hT _ _).symm
  · intro hGram
    obtain ⟨T,hT,hTv,_⟩ := exists_orthogonal_congruence em
      (rayImages em hn f) (rayImages em hn g) hGram
    refine ⟨T,hT,?_⟩
    intro x
    have hfe := full_cell_map_reconstruction em hn f hf hsf
    have hge := full_cell_map_reconstruction em hn g hg hsg
    calc
      T (f x)=T (ProperTreeCoordinates.map (rayImages em hn f) x) := by rw [← hfe]
      _ = ProperTreeCoordinates.map (rayImages em hn g) x := by
        unfold ProperTreeCoordinates.map
        rw [linearEquiv_combine]
        exact congrArg (fun v => combine v (coordinates x.val)) (funext hTv)
      _ = g x := by rw [← hge]

theorem map_equivariant_of_ray_action
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (v : Fin (ProperClusterIndex.size n) → Coordinates q) (σ : Equiv.Perm (Fin n))
    (T : Coordinates q ≃ₗ[CutReal] Coordinates q)
    (hT : ∀ i, T (v i)=v (indexPermutation σ i)) (x : ProjectiveTree n) :
    T (ProperTreeCoordinates.map v x)=
      ProperTreeCoordinates.map v (NormalizedTreeSymmetry.projectiveRelabel σ x) := by
  unfold ProperTreeCoordinates.map
  rw [linearEquiv_combine,coordinates_relabel em hn σ x,combine_permute]
  exact congrArg (fun w => combine w (coordinates x.val)) (funext hT)

def projectiveLeafAction (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (f : ProjectiveTree n → Coordinates q) (σ : Equiv.Perm (Fin n))
    (hσ : PSDPermutations.Invariant (gram (rayImages em hn f)) (indexPermutation σ)) :
    Coordinates q ≃ₗ[CutReal] Coordinates q :=
  ambientAction em (rayImages em hn f) (indexPermutation σ) hσ

theorem projectiveLeafAction_equivariant
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (f : ProjectiveTree n → Coordinates q) (hf : PreservesFullCells f)
    (hs : f (star em hn)=0) (σ : Equiv.Perm (Fin n))
    (hσ : PSDPermutations.Invariant (gram (rayImages em hn f)) (indexPermutation σ))
    (x : ProjectiveTree n) :
    projectiveLeafAction em hn f σ hσ (f x)=f (NormalizedTreeSymmetry.projectiveRelabel σ x) := by
  have hfe := full_cell_map_reconstruction em hn f hf hs
  have hT := (ambientAction_spec em (rayImages em hn f) (indexPermutation σ) hσ).2.1
  change ambientAction em (rayImages em hn f) (indexPermutation σ) hσ (f x)=_
  calc
    _ = ambientAction em (rayImages em hn f) (indexPermutation σ) hσ
        (ProperTreeCoordinates.map (rayImages em hn f) x) := by rw [← hfe]
    _ = ProperTreeCoordinates.map (rayImages em hn f)
        (NormalizedTreeSymmetry.projectiveRelabel σ x) := map_equivariant_of_ray_action em hn _ σ _ hT x
    _ = _ := by rw [← hfe]

/-- Every available leaf symmetry is exactly a Gram-stabilizing permutation;
the isometry acts on the entire prescribed coordinate target. -/
theorem projective_ambient_leaf_equivariance_iff
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (f : ProjectiveTree n → Coordinates q) (hf : PreservesFullCells f)
    (hs : f (star em hn)=0) (σ : Equiv.Perm (Fin n)) :
    (∃ T : Coordinates q ≃ₗ[CutReal] Coordinates q,
      PreservesPairing T ∧ ∀ x, T (f x)=f (NormalizedTreeSymmetry.projectiveRelabel σ x)) ↔
    PSDPermutations.Invariant (gram (rayImages em hn f)) (indexPermutation σ) := by
  constructor
  · rintro ⟨T,hT,hsource⟩
    have hRay (i : Fin (ProperClusterIndex.size n)) :
        T (rayImages em hn f i)=rayImages em hn f (indexPermutation σ i) := by
      change T (f (clusterPoint em hn i))=f (clusterPoint em hn (indexPermutation σ i))
      rw [hsource,ProperTreeSymmetry.relabel_clusterPoint em hn σ i]
    intro i j
    change dot (rayImages em hn f (indexPermutation σ i)) (rayImages em hn f (indexPermutation σ j))=
      dot (rayImages em hn f i) (rayImages em hn f j)
    rw [← hRay i,← hRay j]
    exact hT _ _
  · intro hσ
    exact ⟨projectiveLeafAction em hn f σ hσ,
      (ambientAction_spec em _ _ hσ).1,projectiveLeafAction_equivariant em hn f hf hs σ hσ⟩

theorem projectiveLeafAction_identity
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (f : ProjectiveTree n → Coordinates q)
    (h : PSDPermutations.Invariant (gram (rayImages em hn f)) (indexPermutation (Equiv.refl _))) :
    projectiveLeafAction em hn f (Equiv.refl _) h=LinearEquiv.refl CutReal (Coordinates q) := by
  unfold projectiveLeafAction
  simp only [indexPermutation_identity]
  exact ambientAction_identity em _

theorem projectiveLeafAction_composition
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (f : ProjectiveTree n → Coordinates q) (σ τ : Equiv.Perm (Fin n))
    (hσ : PSDPermutations.Invariant (gram (rayImages em hn f)) (indexPermutation σ))
    (hτ : PSDPermutations.Invariant (gram (rayImages em hn f)) (indexPermutation τ))
    (hστ : PSDPermutations.Invariant (gram (rayImages em hn f)) (indexPermutation (τ.trans σ))) :
    projectiveLeafAction em hn f (τ.trans σ) hστ=
      (projectiveLeafAction em hn f τ hτ).trans (projectiveLeafAction em hn f σ hσ) := by
  unfold projectiveLeafAction
  simp only [indexPermutation_composition]
  exact ambientAction_composition em _ _ _ hσ hτ

theorem projectiveLeafAction_fixes_orthogonal_complement
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (f : ProjectiveTree n → Coordinates q) (σ : Equiv.Perm (Fin n))
    (hσ : PSDPermutations.Invariant (gram (rayImages em hn f)) (indexPermutation σ))
    (x : Coordinates q) (hx : ∀ i, dot (rayImages em hn f i) x=0) :
    projectiveLeafAction em hn f σ hσ x=x :=
  ambientAction_fixes_orthogonal_complement em _ _ hσ x hx

end PHI1Paper.ProjectiveAmbientClassification
