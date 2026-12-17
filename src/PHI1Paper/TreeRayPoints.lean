module

public import PHI1Paper.ProjectiveCoefficientRealization
public import PHI1ACFree.SourceCellBridge

@[expose] public section

/-! # Actual star and cluster landmarks, and a finite tree-cell cover

The source landmarks are explicit normalized ultrametric matrices. Their
canonical coefficients are respectively zero and the coordinate unit vectors.
The finite hierarchy supporting any given source tree is proved to exist by
finite propositional recursion; no subset or basis choice function is used.
-/

namespace PHI1Paper.TreeRayPoints

open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra ClusterHeights SourceCentering SourceMetric NormalizedCompletion
open ProperTreeCoordinates ProjectiveCoefficientRealization
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

theorem zero_admissible (n : ℕ) : Admissible (0 : Fin (ProperClusterIndex.size n) → CutReal) :=
  ⟨fun _ => le_rfl,fun _ _ h _ => False.elim (h rfl)⟩

theorem unit_nonzero_iff {m : ℕ} (i j : Fin m) :
    unitCoefficient (K := CutReal) i j≠0 ↔ j=i := by
  by_cases h : j=i
  · rw [unitCoefficient,if_pos h]
    exact ⟨fun _ => h,fun _ => CutAtomCompletion.one_positive.ne'⟩
  · rw [unitCoefficient,if_neg h]
    exact ⟨fun hn => False.elim (hn rfl),fun he => False.elim (h he)⟩

theorem unit_admissible {n : ℕ} (i : Fin (ProperClusterIndex.size n)) :
    Admissible (unitCoefficient (K := CutReal) i) := by
  refine ⟨?_,?_⟩
  · intro j
    by_cases h : j=i
    · rw [unitCoefficient,if_pos h]
      exact CutAtomCompletion.one_positive.le
    · rw [unitCoefficient,if_neg h]
  · intro j k hj hk
    have hji := (unit_nonzero_iff i j).mp hj
    have hki := (unit_nonzero_iff i k).mp hk
    subst j
    subst k
    exact Or.inr (Or.inl (below_refl _))

theorem finSum_unit {m : ℕ} (i : Fin m) :
    finSum (unitCoefficient (K := CutReal) i)=1 :=
  QuotientTreeEquivariance.finSum_single i 1

def star (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2 ≤ n) : ProjectiveTree n :=
  smallCoefficientTree em hn 0 (zero_admissible n)
    (by rw [show (0 : Fin (ProperClusterIndex.size n) → CutReal)=(fun _ => 0) from rfl,finSum_zero]
        exact CutAtomCompletion.one_positive.le)

def clusterPoint (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2 ≤ n)
    (i : Fin (ProperClusterIndex.size n)) : ProjectiveTree n :=
  smallCoefficientTree em hn (unitCoefficient i) (unit_admissible i) (finSum_unit i).le

theorem coordinates_star (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2 ≤ n) :
    coordinates (star em hn).val=0 := coordinates_smallCoefficientTree em hn _ _ _

theorem coordinates_clusterPoint (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2 ≤ n)
    (i : Fin (ProperClusterIndex.size n)) :
    coordinates (clusterPoint em hn i).val=unitCoefficient i :=
  coordinates_smallCoefficientTree em hn _ _ _

theorem map_star (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal) :
    ProperTreeCoordinates.map v (star em hn)=0 := by
  unfold ProperTreeCoordinates.map
  rw [coordinates_star,combine_zero]

theorem map_clusterPoint (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (i : Fin (ProperClusterIndex.size n)) :
    ProperTreeCoordinates.map v (clusterPoint em hn i)=v i := by
  unfold ProperTreeCoordinates.map
  rw [coordinates_clusterPoint,combine_unit]

theorem exists_nonzero_enumeration (em : ∀ P : Prop, P ∨ ¬P)
    {m : ℕ} (a : Fin m → CutReal) :
    ∃ k : ℕ, ∃ p : Fin k → Fin m,
      (∀ j, a (p j)≠0) ∧ ∀ i, a i≠0 → ∃ j, p j=i := by
  induction m with
  | zero =>
    exact ⟨0,fun j => Fin.elim0 j,fun j => Fin.elim0 j,fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨k,p,hp,hcover⟩ := ih (fun i => a i.succ)
    rcases em (a 0=0) with hzero | hzero
    · refine ⟨k,fun j => (p j).succ,hp,?_⟩
      intro i
      refine Fin.cases ?_ (fun t ht => ?_) i
      · intro h
        exact False.elim (h hzero)
      · obtain ⟨j,hj⟩ := hcover t ht
        exact ⟨j,congrArg Fin.succ hj⟩
    · refine ⟨k+1,Fin.cases 0 (fun j => (p j).succ),?_,?_⟩
      · intro j
        exact Fin.cases hzero hp j
      · intro i
        refine Fin.cases (fun _ => ⟨0,rfl⟩) (fun t ht => ?_) i
        obtain ⟨j,hj⟩ := hcover t ht
        exact ⟨j.succ,congrArg Fin.succ hj⟩

theorem coefficients_nonzero_of_coordinates_zero {n : ℕ}
    (d : NativeClusterCoefficients.Matrix n) (i : Fin (ProperClusterIndex.size n)) :
    coordinates d i=0 → NativeClusterCoefficients.coefficients d (cluster i)=0 := by
  intro h
  apply nat_left_cancel (denominator_positive (cluster_proper i))
  rw [mul_zero]
  exact h

theorem thresholdSupported_of_coordinate_support (em : ∀ P : Prop, P ∨ ¬P)
    {n k : ℕ} (hn : 2 ≤ n) (F : Fin k → Mask n) (hF : IsHierarchy F)
    (x : ProjectiveTree n)
    (hs : ∀ i, coordinates x.val i≠0 → ∃ j, F j=cluster i) :
    LatticeSource.ThresholdSupported F x.val := by
  apply SourceCellBridge.thresholdSupported_of_canonical_support em hn F hF x.val x.property.1
  intro A hA
  have hAp := NativeClusterCoefficients.proper_support em hn x.val x.property.1 hA
  let i := clusterIndex A hAp
  have hi : cluster i=A := cluster_clusterIndex A hAp
  have hcoord : coordinates x.val i≠0 := by
    intro hz
    have hh := coefficients_nonzero_of_coordinates_zero x.val i hz
    rw [hi] at hh
    exact hA hh
  obtain ⟨j,hj⟩ := hs i hcoord
  exact ⟨j,hj.trans hi⟩

theorem star_supported (em : ∀ P : Prop, P ∨ ¬P)
    {n k : ℕ} (hn : 2 ≤ n) (F : Fin k → Mask n) (hF : IsHierarchy F) :
    LatticeSource.ThresholdSupported F (star em hn).val := by
  apply thresholdSupported_of_coordinate_support em hn F hF
  intro i hi
  rw [coordinates_star] at hi
  exact False.elim (hi rfl)

theorem clusterPoint_supported (em : ∀ P : Prop, P ∨ ¬P)
    {n k : ℕ} (hn : 2 ≤ n) (F : Fin k → Mask n) (hF : IsHierarchy F)
    (i : Fin (ProperClusterIndex.size n)) (hi : ∃ j, F j=cluster i) :
    LatticeSource.ThresholdSupported F (clusterPoint em hn i).val := by
  apply thresholdSupported_of_coordinate_support em hn F hF
  intro t ht
  rw [coordinates_clusterPoint] at ht
  have he := (unit_nonzero_iff i t).mp ht
  subst t
  exact hi

/-- Every actual tree lies in a finite hierarchy cell containing the star
and each of the cluster landmarks with nonzero canonical coefficient. -/
theorem exists_hierarchy_for_tree (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2 ≤ n) (x : ProjectiveTree n) :
    ∃ k : ℕ, ∃ F : Fin k → Mask n, IsHierarchy F ∧
      LatticeSource.ThresholdSupported F x.val ∧
        ∀ i, coordinates x.val i≠0 → ∃ j, F j=cluster i := by
  obtain ⟨k,p,hp,hcover⟩ := exists_nonzero_enumeration em (coordinates x.val)
  let F : Fin k → Mask n := fun j => cluster (p j)
  have ha := coordinates_admissible em hn x.val x.property.1
  have hF : IsHierarchy F :=
    ⟨fun j => cluster_proper (p j),fun i j => ha.2 _ _ (hp i) (hp j)⟩
  have hs : ∀ i, coordinates x.val i≠0 → ∃ j, F j=cluster i := by
    intro i hi
    obtain ⟨j,hj⟩ := hcover i hi
    exact ⟨j,congrArg cluster hj⟩
  exact ⟨k,F,hF,thresholdSupported_of_coordinate_support em hn F hF x hs,hs⟩

end PHI1Paper.TreeRayPoints
