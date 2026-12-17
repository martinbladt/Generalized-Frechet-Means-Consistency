module

public import PHI1Paper.ProperTreeCoordinates

@[expose] public section

/-! # Realization of finite compatible coefficient vectors

Every nonnegative compatible proper-cluster vector whose coefficient sum
is at most one occurs as the canonical coordinates of an actual normalized
ultrametric. This local realization is sufficient to detect all homogeneous
collisions of coefficient cones using actual projective trees.
-/

namespace PHI1Paper.ProjectiveCoefficientRealization

open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra ClusterHeights SourceCentering NormalizedCompletion
open ProperTreeCoordinates

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

private instance memberDecision {n : ℕ} (i : Fin n) (A : Mask n) :
    Decidable (Member i A) := inferInstanceAs (Decidable (bit A i=true))

theorem pairSum_symmetric {n : ℕ} (a : Mask n → CutReal) (i j : Fin n) :
    pairSum a i j=pairSum a j i := by
  apply congrArg sum
  funext A
  simp only [and_comm]
  rfl

theorem pairSum_le_sum {n : ℕ} (a : Mask n → CutReal)
    (ha : ∀ A, 0 ≤ a A) (i j : Fin n) : pairSum a i j ≤ sum a := by
  apply mask_sum_mono
  intro A
  by_cases h : Member i A ∧ Member j A
  · rw [if_pos h]
  · rw [if_neg h]
    exact ha A

theorem pairSum_le_of_supported_members (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (a : Mask n → CutReal) (ha : ∀ A, 0 ≤ a A)
    (r s i j : Fin n)
    (h : ∀ A, a A≠0 → Member r A → Member s A → Member i A ∧ Member j A) :
    pairSum a r s ≤ pairSum a i j := by
  apply mask_sum_mono
  intro A
  rcases em (a A=0) with hz | hz
  · simp only [hz,ite_self]
    exact le_rfl
  · by_cases hrs : Member r A ∧ Member s A
    · rw [if_pos hrs,if_pos (h A hz hrs.1 hrs.2)]
    · rw [if_neg hrs]
      by_cases hij : Member i A ∧ Member j A
      · rw [if_pos hij]
        exact ha A
      · rw [if_neg hij]

/-- Laminar nonnegative drops produce an ultrametric whenever all their
displayed entries are nonnegative. The proof uses only finite sums and
propositional case distinctions. -/
theorem coefficientPoint_isUltrametric (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (a : Mask n → CutReal) (ha : ValidCoefficients a) (H : CutReal)
    (hpos : ∀ i j, 0 ≤ coefficientPoint H a i j) :
    TreeClusterGeometry.IsUltrametric (coefficientPoint H a) := by
  have hsym (i j : Fin n) : coefficientPoint H a i j=coefficientPoint H a j i := by
    unfold coefficientPoint
    by_cases hij : i=j
    · subst j
      rfl
    · rw [if_neg hij,if_neg (Ne.symm hij),pairSum_symmetric a i j]
  refine ⟨fun i => if_pos rfl,hsym,hpos,?_⟩
  intro i j k
  by_cases hij : i=j
  · subst j
    exact Or.inl (by rw [coefficientPoint,if_pos rfl]; exact hpos i k)
  by_cases hik : i=k
  · subst k
    exact Or.inr (hsym i j).le
  by_cases hjk : j=k
  · subst k
    exact Or.inl le_rfl
  rcases em (∃ A, a A≠0 ∧ Member i A ∧ Member k A ∧ ¬ Member j A) with hex | hex
  · obtain ⟨A,hA,hiA,hkA,hjA⟩ := hex
    have hsum : pairSum a j k ≤ pairSum a i j := by
      apply pairSum_le_of_supported_members em a ha.nonnegative j k i j
      intro B hB hjB hkB
      rcases ha.laminar A B hA hB with hdis | hAB | hBA
      · exact False.elim (hdis k hkA hkB)
      · exact ⟨member_of_below hAB hiA,hjB⟩
      · exact False.elim (hjA (member_of_below hBA hjB))
    apply Or.inr
    rw [coefficientPoint,if_neg hij,coefficientPoint,if_neg hjk]
    exact sub_le_sub_left hsum H
  · have hsum : pairSum a i k ≤ pairSum a i j := by
      apply pairSum_le_of_supported_members em a ha.nonnegative i k i j
      intro A hA hiA hkA
      refine ⟨hiA,?_⟩
      by_cases hjA : Member j A
      · exact hjA
      · exact False.elim (hex ⟨A,hA,hiA,hkA,hjA⟩)
    apply Or.inl
    rw [coefficientPoint,if_neg hij,coefficientPoint,if_neg hik]
    exact sub_le_sub_left hsum H

def heightDrops {n : ℕ} (a : Fin (ProperClusterIndex.size n) → CutReal) :
    Mask n → CutReal := fun A =>
  if hA : Proper A then a (clusterIndex A hA)*natInverse (denominator A) else 0

theorem heightDrops_improper {n : ℕ} (a : Fin (ProperClusterIndex.size n) → CutReal)
    {A : Mask n} (hA : ¬ Proper A) : heightDrops a A=0 := dif_neg hA

theorem heightDrops_cluster {n : ℕ} (a : Fin (ProperClusterIndex.size n) → CutReal)
    (i : Fin (ProperClusterIndex.size n)) :
    heightDrops a (cluster i)=a i*natInverse (denominator (cluster i)) := by
  rw [heightDrops,dif_pos (cluster_proper i),clusterIndex_cluster]

theorem heightDrops_valid {n : ℕ} (a : Fin (ProperClusterIndex.size n) → CutReal)
    (ha : Admissible a) : ValidCoefficients (heightDrops a) := by
  have hproper (A : Mask n) (h : heightDrops a A≠0) : Proper A := by
    by_cases hA : Proper A
    · exact hA
    · exact False.elim (h (heightDrops_improper a hA))
  refine ⟨?_,hproper,?_⟩
  · intro A
    by_cases hA : Proper A
    · rw [heightDrops,dif_pos hA]
      exact mul_nonneg (ha.1 _) (natInverse_positive (denominator_positive hA)).le
    · rw [heightDrops_improper a hA]
  · intro A B hA hB
    have hAp := hproper A hA
    have hBp := hproper B hB
    have hai : a (clusterIndex A hAp)≠0 := by
      intro h
      apply hA
      rw [heightDrops,dif_pos hAp,h,zero_mul]
    have hbi : a (clusterIndex B hBp)≠0 := by
      intro h
      apply hB
      rw [heightDrops,dif_pos hBp,h,zero_mul]
    have h := ha.2 _ _ hai hbi
    rwa [cluster_clusterIndex,cluster_clusterIndex] at h

theorem denominator_mul_heightDrops {n : ℕ}
    (a : Fin (ProperClusterIndex.size n) → CutReal) (i : Fin (ProperClusterIndex.size n)) :
    (denominator (cluster i) : CutReal)*heightDrops a (cluster i)=a i := by
  rw [heightDrops_cluster]
  calc
    _ = a i*((denominator (cluster i) : CutReal)*natInverse (denominator (cluster i))) := by ring
    _ = a i := by rw [natInverse_cancel (denominator_positive (cluster_proper i)),mul_one]

theorem sum_denominator_heightDrops {n : ℕ}
    (a : Fin (ProperClusterIndex.size n) → CutReal) :
    sum (fun A => (denominator A : CutReal)*heightDrops a A)=finSum a := by
  rw [← sum_proper (fun A => (denominator A : CutReal)*heightDrops a A) (by
    intro A hA
    rw [heightDrops_improper a hA,mul_zero])]
  apply congrArg finSum
  funext i
  exact denominator_mul_heightDrops a i

theorem heightDrops_mass_identity {n : ℕ}
    (a : Fin (ProperClusterIndex.size n) → CutReal) :
    (n.choose 2 : CutReal)*sum (heightDrops a) =
      finSum a+sum (fun A => ((card A).choose 2 : CutReal)*heightDrops a A) := by
  have hpoint (A : Mask n) :
      (n.choose 2 : CutReal)*heightDrops a A =
        (denominator A : CutReal)*heightDrops a A+
          ((card A).choose 2 : CutReal)*heightDrops a A := by
    by_cases hA : Proper A
    · have hnat : denominator A+(card A).choose 2=n.choose 2 :=
        Nat.sub_add_cancel (choose_two_strict hA.1 hA.2).le
      have hcast : (denominator A : CutReal)+((card A).choose 2 : CutReal)=(n.choose 2 : CutReal) := by
        rw [← Nat.cast_add,hnat]
      rw [← add_mul,hcast]
    · rw [heightDrops_improper a hA,mul_zero,mul_zero,mul_zero,add_zero]
  rw [← sum_mul_left]
  calc
    _ = sum (fun A => (denominator A : CutReal)*heightDrops a A+
          ((card A).choose 2 : CutReal)*heightDrops a A) := congrArg sum (funext hpoint)
    _ = _ := by rw [sum_add,sum_denominator_heightDrops]

def smallCoefficientMatrix {n : ℕ} (a : Fin (ProperClusterIndex.size n) → CutReal) :
    SourceCentering.Matrix CutReal n :=
  coefficientPoint
    (natInverse (n.choose 2)*(1+sum (fun A => ((card A).choose 2 : CutReal)*heightDrops a A)))
    (heightDrops a)

theorem small_coefficient_matrix_spec (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2 ≤ n) (a : Fin (ProperClusterIndex.size n) → CutReal)
    (ha : Admissible a) (hsmall : finSum a ≤ 1) :
    TreeClusterGeometry.IsUltrametric (smallCoefficientMatrix a) ∧
      smallCoefficientMatrix a ∈ TreeClusterGeometry.projectiveSlice n ∧
        coordinates (smallCoefficientMatrix a)=a := by
  let g := heightDrops a
  let S := sum (fun A => ((card A).choose 2 : CutReal)*g A)
  let H := natInverse (n.choose 2)*(1+S)
  have hN : 0 < n.choose 2 := Nat.choose_pos hn
  have hcancel : natInverse (n.choose 2)*(n.choose 2 : CutReal)=1 := by
    rw [mul_comm,natInverse_cancel hN]
  have hg := heightDrops_valid a ha
  have hsum : sum g ≤ H := by
    have hle : (n.choose 2 : CutReal)*sum g ≤ 1+S := by
      rw [heightDrops_mass_identity]
      exact add_le_add hsmall (le_rfl : S ≤ S)
    have hmul := mul_le_mul_of_nonneg_left hle (natInverse_positive hN).le
    rw [← mul_assoc,hcancel,one_mul] at hmul
    exact hmul
  have hnonneg (i j : Fin n) : 0 ≤ coefficientPoint H g i j := by
    by_cases hij : i=j
    · rw [coefficientPoint,if_pos hij]
    · rw [coefficientPoint,if_neg hij]
      exact sub_nonneg.mpr ((pairSum_le_sum g hg.nonnegative i j).trans hsum)
  have htree := coefficientPoint_isUltrametric em g hg H hnonneg
  have hmass : mass (coefficientPoint H g)=1 := by
    rw [mass_coefficientPoint]
    change (n.choose 2 : CutReal)*(natInverse (n.choose 2)*(1+S))-S=1
    rw [← mul_assoc,natInverse_cancel hN,one_mul]
    ring
  refine ⟨htree,(mass_eq_one_iff_projectiveSlice _).mp hmass,?_⟩
  have hcoeff := (NativeClusterCoefficients.unique_representation em hn
    (coefficientPoint H g) htree hg H rfl).2
  funext i
  change (denominator (cluster i) : CutReal)*
    NativeClusterCoefficients.coefficients (coefficientPoint H g) (cluster i)=a i
  rw [hcoeff]
  exact denominator_mul_heightDrops a i

def smallCoefficientTree (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2 ≤ n) (a : Fin (ProperClusterIndex.size n) → CutReal)
    (ha : Admissible a) (hsmall : finSum a ≤ 1) : ProjectiveTree n :=
  ⟨smallCoefficientMatrix a,(small_coefficient_matrix_spec em hn a ha hsmall).1,
    (small_coefficient_matrix_spec em hn a ha hsmall).2.1⟩

theorem coordinates_smallCoefficientTree (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2 ≤ n) (a : Fin (ProperClusterIndex.size n) → CutReal)
    (ha : Admissible a) (hsmall : finSum a ≤ 1) :
    coordinates (smallCoefficientTree em hn a ha hsmall).val=a :=
  (small_coefficient_matrix_spec em hn a ha hsmall).2.2

/-- The unit simplex in every compatible coefficient cone is represented
by actual projective tree matrices with exactly those canonical coordinates. -/
theorem exists_projectiveTree_of_small_coefficients (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2 ≤ n) (a : Fin (ProperClusterIndex.size n) → CutReal)
    (ha : Admissible a) (hsmall : finSum a ≤ 1) :
    ∃ x : ProjectiveTree n, coordinates x.val=a :=
  ⟨smallCoefficientTree em hn a ha hsmall,coordinates_smallCoefficientTree em hn a ha hsmall⟩

end PHI1Paper.ProjectiveCoefficientRealization
