module

public import PHI1Paper.GlobalPairFormulas

@[expose] public section

/-! # Complete finite pair-landmark test for global tree isometries

The pointwise formula and the finite pair distances (projective case),
or translated pair Gram matrix (cone case), suffice. No global metric
property, affinity, injectivity or symmetry is included as a premise
in the sufficient direction.
-/

namespace PHI1Paper.GlobalPairCriterion

open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Choice.FiniteGram PSDGram
open MaskAlgebra SourceCentering SourceMetric SourceEuclidean SourceConeMetric
open ProperTreeCoordinates TreeRayPoints ProjectiveGramClassification
open GeneralConeGram ConeAxis ConeGramClassification TreeAmbientNormalization
open PairLandmarkFrames GlobalSourceIsometries GlobalPairFormulas
open FiniteOrthogonalCongruence TreePairIncidence

theorem affine_combinations_distance_of_pair_distances {m q r : ℕ}
    (v : Fin m → Coordinates q) (w : Fin m → Coordinates r) (i0 : Fin m)
    (h : ∀ i j, CutEuclidean.distanceData.dist (v i) (v j)=
      CutEuclidean.distanceData.dist (w i) (w j))
    (a b : Fin m → CutReal) (ha : finSum a=1) (hb : finSum b=1) :
    CutEuclidean.distanceData.dist (combine v a) (combine v b)=
      CutEuclidean.distanceData.dist (combine w a) (combine w b) := by
  let vc := fun i => v i-v i0
  let wc := fun i => w i-w i0
  have h0 (i : Fin m) : CutEuclidean.distanceData.dist (vc i) 0=
      CutEuclidean.distanceData.dist (wc i) 0 := by
    have hv := distance_sub_same (v i) (v i0) (v i0)
    have hw := distance_sub_same (w i) (w i0) (w i0)
    rw [sub_self] at hv hw
    exact hv.trans ((h i i0).trans hw.symm)
  have hpair (i j : Fin m) : CutEuclidean.distanceData.dist (vc i) (vc j)=
      CutEuclidean.distanceData.dist (wc i) (wc j) :=
    (distance_sub_same _ _ _).trans ((h i j).trans (distance_sub_same _ _ _).symm)
  have hGram : ∀ i j, gram vc i j=gram wc i j :=
    fun i j => dot_eq_of_three_distances _ _ _ _ (h0 i) (h0 j) (hpair i j)
  have he := CutEuclideanGram.equal_gram_preserves_distances vc wc hGram a b
  change CutEuclidean.distanceData.dist
    (combine (fun i => v i-v i0) a) (combine (fun i => v i-v i0) b)=
      CutEuclidean.distanceData.dist
        (combine (fun i => w i-w i0) a) (combine (fun i => w i-w i0) b) at he
  rw [combine_subtract_constant,combine_subtract_constant,combine_subtract_constant,
    combine_subtract_constant,ha,hb,one_smul,one_smul,distance_sub_same,distance_sub_same] at he
  exact he

theorem projective_global_iff_pair_formula (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 3≤n) (f : ProjectiveTree n → Coordinates q) :
    ProjectiveGlobal f ↔
      (∀ x, f x=combine (fun i => f (pairPoint em hn i)) (pairCoefficients x.val)) ∧
      ∀ i j, CutEuclidean.distanceData.dist (f (pairPoint em hn i)) (f (pairPoint em hn j))=
        SourceMetric.distance (pairPoint em hn i).val (pairPoint em hn j).val := by
  constructor
  · intro hf
    exact ⟨projective_pair_formula em hn f hf,fun i j => hf _ _⟩
  · rintro ⟨hformula,hpair⟩ x y
    have hn2 : 2≤n := Nat.le_trans (by decide) hn
    have hp : 0<(upperPairs n).length := by rw [upperPairs_length]; exact Nat.choose_pos hn2
    let i0 : PairIndex n := ⟨0,hp⟩
    have hdist (i j : PairIndex n) :
        CutEuclidean.distanceData.dist (f (pairPoint em hn i)) (f (pairPoint em hn j))=
          CutEuclidean.distanceData.dist (upperCoordinates (pairPoint em hn i).val)
            (upperCoordinates (pairPoint em hn j).val) :=
      (hpair i j).trans (CanonicalSourceEmbedding.cone_global_distance n
        (includeProjective (pairPoint em hn i)) (includeProjective (pairPoint em hn j))).symm
    have h := affine_combinations_distance_of_pair_distances
      (fun i => f (pairPoint em hn i)) (fun i => upperCoordinates (pairPoint em hn i).val)
      i0 hdist (pairCoefficients x.val) (pairCoefficients y.val)
      (projective_pairCoefficients_sum hn2 x) (projective_pairCoefficients_sum hn2 y)
    rw [← hformula x,← hformula y,pair_frame_reconstruction,pair_frame_reconstruction] at h
    exact h.trans (CanonicalSourceEmbedding.cone_global_distance n (includeProjective x) (includeProjective y))

theorem cone_global_iff_pair_formula (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 3≤n) (J : ConeTree n → Coordinates q) :
    ConeGlobal J ↔
      (∀ x, J x=J (origin n)+combine
        (fun i => J (includeProjective (pairPoint em hn i))-J (origin n)) (pairCoefficients x.val)) ∧
      ∀ i j,
        dot (J (includeProjective (pairPoint em hn i))-J (origin n))
          (J (includeProjective (pairPoint em hn j))-J (origin n))=
        dot (upperCoordinates (pairPoint em hn i).val) (upperCoordinates (pairPoint em hn j).val) := by
  constructor
  · intro hJ
    have hK : ConeGlobal (coneCentered J) := by
      intro x y
      exact (distance_sub_same _ _ _).trans (hJ x y)
    exact ⟨cone_pair_formula em hn J hJ,
      fun i j => cone_global_pairings em (coneCentered J) hK (coneCentered_origin J) _ _⟩
  · rintro ⟨hformula,hGram⟩ x y
    let v := fun i => J (includeProjective (pairPoint em hn i))-J (origin n)
    let w := fun i => upperCoordinates (pairPoint em hn i).val
    have hcenter (z : ConeTree n) : J z-J (origin n)=combine v (pairCoefficients z.val) := by
      rw [hformula z]
      funext k
      change (J (origin n) k+combine v (pairCoefficients z.val) k)-J (origin n) k=
        combine v (pairCoefficients z.val) k
      ring
    have h := CutEuclideanGram.equal_gram_preserves_distances v w hGram
      (pairCoefficients x.val) (pairCoefficients y.val)
    change CutEuclidean.distanceData.dist (combine v (pairCoefficients x.val))
      (combine v (pairCoefficients y.val))=
      CutEuclidean.distanceData.dist
        (combine (fun i => upperCoordinates (pairPoint em hn i).val) (pairCoefficients x.val))
        (combine (fun i => upperCoordinates (pairPoint em hn i).val) (pairCoefficients y.val)) at h
    rw [← hcenter x,← hcenter y,distance_sub_same,
      pair_frame_reconstruction,pair_frame_reconstruction] at h
    exact h.trans (CanonicalSourceEmbedding.cone_global_distance n x y)

end PHI1Paper.GlobalPairCriterion
