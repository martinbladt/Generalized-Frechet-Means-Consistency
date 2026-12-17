module

public import PHI1ACFree.SourceMetric
public import PHI1ACFree.QuotientTreeEquivariance

@[expose] public section

/-! # Proper-cluster coordinates of actual projective trees

The explicit proper-mask equivalence identifies the finite coefficient
space in the Gram classification with the canonical coefficients of an
actual ultrametric. All transport sums are proved from finite delta sums.
-/

namespace PHI1Paper.ProperTreeCoordinates

open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra MaskPermutations ClusterHeights SourceCentering
open PHI1Choice.FiniteGram

def cluster {n : ℕ} (i : Fin (ProperClusterIndex.size n)) : Mask n :=
  (ProperClusterIndex.properEquivalence n i).val

theorem cluster_proper {n : ℕ} (i : Fin (ProperClusterIndex.size n)) : Proper (cluster i) :=
  (ProperClusterIndex.properEquivalence n i).property

def clusterIndex {n : ℕ} (A : Mask n) (hA : Proper A) : Fin (ProperClusterIndex.size n) :=
  (ProperClusterIndex.properEquivalence n).symm ⟨A,hA⟩

theorem cluster_clusterIndex {n : ℕ} (A : Mask n) (hA : Proper A) :
    cluster (clusterIndex A hA)=A :=
  congrArg Subtype.val ((ProperClusterIndex.properEquivalence n).apply_symm_apply ⟨A,hA⟩)

theorem clusterIndex_cluster {n : ℕ} (i : Fin (ProperClusterIndex.size n)) :
    clusterIndex (cluster i) (cluster_proper i)=i :=
  (ProperClusterIndex.properEquivalence n).symm_apply_apply i

section Algebra
variable {K : Type*} [CommRing K]

def extendVectors {n q : ℕ} (v : Fin (ProperClusterIndex.size n) → Fin q → K) :
    Mask n → Fin q → K := fun A => if hA : Proper A then v (clusterIndex A hA) else 0

theorem extendVectors_cluster {n q : ℕ} (v : Fin (ProperClusterIndex.size n) → Fin q → K)
    (i : Fin (ProperClusterIndex.size n)) : extendVectors v (cluster i)=v i := by
  rw [extendVectors,dif_pos (cluster_proper i),clusterIndex_cluster]

theorem sum_proper {n : ℕ} (g : Mask n → K)
    (hg : ∀ A, ¬ Proper A → g A=0) :
    finSum (fun i : Fin (ProperClusterIndex.size n) => g (cluster i))=sum g := by
  calc
    _ = finSum (fun i : Fin (ProperClusterIndex.size n) =>
        sum (fun A : Mask n => if A=cluster i then g (cluster i) else 0)) := by
      apply congrArg finSum
      funext i
      exact (sum_single (cluster i) (g (cluster i))).symm
    _ = sum (fun A => finSum (fun i : Fin (ProperClusterIndex.size n) =>
        if A=cluster i then g (cluster i) else 0)) := finSum_sum_swap _
    _ = sum g := by
      apply congrArg sum
      funext A
      by_cases hA : Proper A
      · have he : (fun i : Fin (ProperClusterIndex.size n) =>
            if A=cluster i then g (cluster i) else 0) =
            (fun i => if i=clusterIndex A hA then g A else 0) := by
          funext i
          by_cases hi : i=clusterIndex A hA
          · subst i
            rw [cluster_clusterIndex,if_pos rfl,if_pos rfl]
          · have hn : A ≠ cluster i := by
              intro ha
              apply hi
              have hsub : ProperClusterIndex.properEquivalence n i=⟨A,hA⟩ :=
                Subtype.ext ha.symm
              have h := congrArg (ProperClusterIndex.properEquivalence n).symm hsub
              exact ((ProperClusterIndex.properEquivalence n).symm_apply_apply i).symm.trans h
            rw [if_neg hi,if_neg hn]
        rw [he,QuotientTreeEquivariance.finSum_single]
      · have he : (fun i : Fin (ProperClusterIndex.size n) =>
            if A=cluster i then g (cluster i) else 0) = (fun _ => 0) := by
          funext i
          exact if_neg (fun (h : A=cluster i) => hA (h.symm ▸ cluster_proper i))
        rw [he,finSum_zero,hg A hA]

theorem combine_proper {n q : ℕ} (v : Fin (ProperClusterIndex.size n) → Fin q → K)
    (a : Mask n → K) (ha : ∀ A, ¬ Proper A → a A=0) :
    combine v (fun i => a (cluster i))=ClusterFactor.combineMasks (extendVectors v) a := by
  funext j
  rw [PSDGram.combine_apply,IndexedCompletion.dot_eq_finSum]
  calc
    _ = finSum (fun i : Fin (ProperClusterIndex.size n) =>
        a (cluster i)*extendVectors v (cluster i) j) := by
      apply congrArg finSum
      funext i
      rw [extendVectors_cluster]
    _ = sum (fun A => a A*extendVectors v A j) :=
      sum_proper (fun A => a A*extendVectors v A j) (by
      intro A hA
      rw [ha A hA,zero_mul])
    _ = _ := rfl

end Algebra

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

def coordinates {n : ℕ} (d : NativeClusterCoefficients.Matrix n) :
    Fin (ProperClusterIndex.size n) → CutReal := fun i => beta d (cluster i)

def map {n q : ℕ} (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal) :
    ProjectiveTree n → Fin q → CutReal := fun x => combine v (coordinates x.val)

theorem map_eq_maskMap (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal) (x : ProjectiveTree n) :
    map v x=projectiveMap (extendVectors v) x :=
  combine_proper v (beta x.val) (beta_proper_support em hn x.val x.property.1)

/-- Nonnegative coefficients with pairwise compatible nonzero support.
This is the finite union of the hierarchy coefficient cones. -/
def Admissible {n : ℕ} (a : Fin (ProperClusterIndex.size n) → CutReal) : Prop :=
  (∀ i, 0 ≤ a i) ∧
    ∀ i j, a i ≠ 0 → a j ≠ 0 → Compat (cluster i) (cluster j)

theorem coordinates_admissible (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2 ≤ n) (d : NativeClusterCoefficients.Matrix n)
    (hd : TreeClusterGeometry.IsUltrametric d) : Admissible (coordinates d) := by
  refine ⟨fun i => beta_nonnegative em hn d hd (cluster i),?_⟩
  intro i j hi hj
  have hi' : NativeClusterCoefficients.coefficients d (cluster i) ≠ 0 := by
    intro h
    apply hi
    change (NormalizedCompletion.denominator (cluster i) : CutReal)*
      NativeClusterCoefficients.coefficients d (cluster i)=0
    rw [h,mul_zero]
  have hj' : NativeClusterCoefficients.coefficients d (cluster j) ≠ 0 := by
    intro h
    apply hj
    change (NormalizedCompletion.denominator (cluster j) : CutReal)*
      NativeClusterCoefficients.coefficients d (cluster j)=0
    rw [h,mul_zero]
  exact NativeClusterCoefficients.laminar_support em hn d hd hi' hj'

theorem coordinates_injective (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (fun x : ProjectiveTree n => coordinates x.val) := by
  intro x y he
  apply Subtype.ext
  apply equal_from_mass_and_beta em hn x.property.1 y.property.1
  · exact ((mass_eq_one_iff_projectiveSlice x.val).mpr x.property.2).trans
      ((mass_eq_one_iff_projectiveSlice y.val).mpr y.property.2).symm
  · funext A
    by_cases hA : Proper A
    · have h := congrFun he (clusterIndex A hA)
      change beta x.val (cluster (clusterIndex A hA))=beta y.val (cluster (clusterIndex A hA)) at h
      rwa [cluster_clusterIndex] at h
    · rw [beta_proper_support em hn x.val x.property.1 A hA,
        beta_proper_support em hn y.val y.property.1 A hA]

end PHI1Paper.ProperTreeCoordinates
