module

public import PHI1Paper.PairLandmarkFrames

@[expose] public section

/-! # Literal pair-coordinate formulas for every global source isometry -/

namespace PHI1Paper.GlobalPairFormulas

open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Choice.FiniteGram PSDGram
open MaskAlgebra SourceCentering SourceMetric SourceEuclidean SourceConeMetric
open ProperTreeCoordinates TreeRayPoints ProjectiveGramClassification
open GeneralConeGram ConeAxis ConeGramClassification TreeAmbientNormalization PairLandmarkFrames
open GlobalSourceIsometries FiniteOrthogonalCongruence TreePairIncidence

theorem cone_global_pairings (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ}
    (J : ConeTree n → Coordinates q) (hJ : ConeGlobal J) (h0 : J (origin n)=0)
    (x y : ConeTree n) : dot (J x) (J y)=
      dot (CanonicalSourceEmbedding.cone n x) (CanonicalSourceEmbedding.cone n y) := by
  have hd (a b : ConeTree n) := (hJ a b).trans
    (CanonicalSourceEmbedding.cone_global_distance n a b).symm
  have hx := hd x (origin n)
  have hy := hd y (origin n)
  rw [h0,CanonicalSourceEmbedding.cone_origin] at hx hy
  exact dot_eq_of_three_distances _ _ _ _ hx hy (hd x y)

theorem normalized_cone_pair_formula (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ}
    (hn : 3≤n) (J : ConeTree n → Coordinates q)
    (hJ : ConeGlobal J) (h0 : J (origin n)=0) (x : ConeTree n) :
    J x=combine (fun i => J (includeProjective (pairPoint em hn i))) (pairCoefficients x.val) := by
  apply transfer_combination em _ (fun i => upperCoordinates (pairPoint em hn i).val)
    (J x) (upperCoordinates x.val) (pairCoefficients x.val)
  · intro i j
    exact cone_global_pairings em J hJ h0 _ _
  · exact cone_global_pairings em J hJ h0 x x
  · intro i
    exact cone_global_pairings em J hJ h0 x _
  · exact pair_frame_reconstruction em hn x.val

theorem cone_pair_formula (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ}
    (hn : 3≤n) (J : ConeTree n → Coordinates q) (hJ : ConeGlobal J) (x : ConeTree n) :
    J x=J (origin n)+combine
      (fun i => J (includeProjective (pairPoint em hn i))-J (origin n)) (pairCoefficients x.val) := by
  have hK : ConeGlobal (coneCentered J) := by
    intro a b
    exact (distance_sub_same _ _ _).trans (hJ a b)
  have h := normalized_cone_pair_formula em hn (coneCentered J) hK (coneCentered_origin J) x
  change J x-J (origin n)=combine
    (fun i => J (includeProjective (pairPoint em hn i))-J (origin n)) (pairCoefficients x.val) at h
  calc
    _ = J (origin n)+(J x-J (origin n)) := by
      funext k
      change J x k=J (origin n) k+(J x k-J (origin n) k)
      ring
    _ = _ := by rw [h]

theorem projective_global_pairings (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ}
    (hn : 2≤n) (f : ProjectiveTree n → Coordinates q)
    (hf : ProjectiveGlobal f) (h0 : f (star em hn)=0) (x y : ProjectiveTree n) :
    dot (f x) (f y)=dot (projective em hn x) (projective em hn y) := by
  have hd (a b : ProjectiveTree n) := (hf a b).trans (projective_global em hn a b).symm
  have hx := hd x (star em hn)
  have hy := hd y (star em hn)
  rw [h0,projective_star] at hx hy
  exact dot_eq_of_three_distances _ _ _ _ hx hy (hd x y)

theorem centered_pair_frame (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ}
    (hn : 3≤n) (x : ProjectiveTree n) :
    combine (fun i => projective em (Nat.le_trans (by decide) hn) (pairPoint em hn i))
      (pairCoefficients x.val)=projective em (Nat.le_trans (by decide) hn) x := by
  change combine (fun i => upperCoordinates (pairPoint em hn i).val-
    upperCoordinates (star em (Nat.le_trans (by decide) hn)).val) (pairCoefficients x.val)=
      upperCoordinates x.val-upperCoordinates (star em (Nat.le_trans (by decide) hn)).val
  rw [combine_subtract_constant,projective_pairCoefficients_sum (Nat.le_trans (by decide) hn),
    one_smul,pair_frame_reconstruction]

theorem normalized_projective_pair_formula (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ}
    (hn : 3≤n) (f : ProjectiveTree n → Coordinates q) (hf : ProjectiveGlobal f)
    (h0 : f (star em (Nat.le_trans (by decide) hn))=0) (x : ProjectiveTree n) :
    f x=combine (fun i => f (pairPoint em hn i)) (pairCoefficients x.val) := by
  apply transfer_combination em _
    (fun i => projective em (Nat.le_trans (by decide) hn) (pairPoint em hn i))
    (f x) (projective em (Nat.le_trans (by decide) hn) x) (pairCoefficients x.val)
  · intro i j
    exact projective_global_pairings em _ f hf h0 _ _
  · exact projective_global_pairings em _ f hf h0 x x
  · intro i
    exact projective_global_pairings em _ f hf h0 x _
  · exact centered_pair_frame em hn x

theorem projective_pair_formula (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ}
    (hn : 3≤n) (f : ProjectiveTree n → Coordinates q) (hf : ProjectiveGlobal f)
    (x : ProjectiveTree n) :
    f x=combine (fun i => f (pairPoint em hn i)) (pairCoefficients x.val) := by
  let hn2 : 2≤n := Nat.le_trans (by decide) hn
  have hg := (projectiveCentered_global_iff em hn2 f).mpr hf
  have h := normalized_projective_pair_formula em hn (projectiveCentered em hn2 f) hg
    (projectiveCentered_star em hn2 f) x
  change f x-f (star em hn2)=
    combine (fun i => f (pairPoint em hn i)-f (star em hn2)) (pairCoefficients x.val) at h
  rw [combine_subtract_constant,projective_pairCoefficients_sum hn2,one_smul] at h
  have he := congrArg (fun v => v+f (star em hn2)) h
  simpa only [sub_add_cancel] using he

theorem projective_pair_coefficient (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ}
    (x : ProjectiveTree n) (i : PairIndex n) :
    pairCoefficients x.val i=1-((n.choose 2-1 : ℕ) : CutReal)*upperCoordinates x.val i := by
  unfold pairCoefficients
  rw [upper_sum_eq_mass x.val x.property.1.1 x.property.1.2.1,
    (mass_eq_one_iff_projectiveSlice x.val).mpr x.property.2]

end PHI1Paper.GlobalPairFormulas
