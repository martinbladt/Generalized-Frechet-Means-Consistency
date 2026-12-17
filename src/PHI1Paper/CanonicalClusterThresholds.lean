module

public import PHI1Paper.TreeRayPoints
public import PHI1ACFree.SourceCellBridge

@[expose] public section

/-! # Exact positive support of the canonical cluster reconstruction

Every proper nonsingleton threshold block has a strictly positive canonical
coefficient, and every positive coefficient is such a block. The reverse
direction uses an exact finite enumeration of the nonzero coefficients;
this enumeration remains inside an existential proof and selects no family
of hierarchies across trees.
-/
namespace PHI1Paper.CanonicalClusterThresholds
open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra ClusterHeights NativeClusterCoefficients SourceMetric
open ProperTreeCoordinates TreeRayPoints
set_option autoImplicit false
local instance : IsOrderedRing CutReal := CutScalars.orderedRing

/-- One hierarchy lists exactly the nonzero canonical coefficients of an
actual ultrametric; zero-coefficient refinements are absent from this list. -/
theorem exists_exact_support_hierarchy (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2≤n) (d : NativeClusterCoefficients.Matrix n)
    (hd : TreeClusterGeometry.IsUltrametric d) :
    ∃ k : ℕ, ∃ F : Fin k → Mask n, IsHierarchy F ∧
      (∀ j,coefficients d (F j)≠0) ∧ SupportedIn F (coefficients d) := by
  let a : Fin (ProperClusterIndex.size n) → CutReal := fun i => coefficients d (cluster i)
  obtain ⟨k,p,hp,hCover⟩ := exists_nonzero_enumeration em a
  let F : Fin k → Mask n := fun j => cluster (p j)
  have hNZ (j : Fin k) : coefficients d (F j)≠0 := hp j
  have hF : IsHierarchy F := ⟨fun j => cluster_proper (p j),fun i j =>
    laminar_support em hn d hd (hNZ i) (hNZ j)⟩
  refine ⟨k,F,hF,hNZ,?_⟩
  intro A hA
  have hProper : Proper A := proper_support em hn d hd hA
  have ha : a (clusterIndex A hProper)≠0 := by
    change coefficients d (cluster (clusterIndex A hProper))≠0
    rwa [cluster_clusterIndex]
  obtain ⟨j,hj⟩ := hCover _ ha
  exact ⟨j,by change cluster (p j)=A; rw [hj,cluster_clusterIndex]⟩

/-- The nonzero support is exactly the proper nonsingleton threshold blocks
of the actual source ultrametric. -/
theorem coefficient_nonzero_iff_threshold (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2≤n) (d : NativeClusterCoefficients.Matrix n)
    (hd : TreeClusterGeometry.IsUltrametric d) (A : Mask n) :
    coefficients d A≠0 ↔ Proper A ∧
      ∃ t : CutReal, ∃ i : Fin n, 0≤t ∧ LatticeSource.ThresholdAt d t i A := by
  constructor
  · intro hA
    have hRep := reconstruct em hn d hd
    exact ⟨proper_support em hn d hd hA,
      LatticeSource.supported_cluster_is_threshold em hRep.1 (rootHeight d) d
        hRep.2 hd.2.2.1 hA⟩
  · rintro ⟨hA,t,i,ht,hThreshold⟩
    obtain ⟨k,F,hF,hNZ,hSupp⟩ := exists_exact_support_hierarchy em hn d hd
    have hCells := SourceCellBridge.thresholdSupported_of_canonical_support em hn F hF d hd hSupp
    obtain ⟨j,hj⟩ := hCells t i A ht hA hThreshold
    exact hj ▸ hNZ j

/-- Strict positivity, rather than only nonvanishing, has precisely the
intrinsic proper threshold-block meaning asserted by the article. -/
theorem coefficient_positive_iff_threshold (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2≤n) (d : NativeClusterCoefficients.Matrix n)
    (hd : TreeClusterGeometry.IsUltrametric d) (A : Mask n) :
    0<coefficients d A ↔ Proper A ∧
      ∃ t : CutReal, ∃ i : Fin n, 0≤t ∧ LatticeSource.ThresholdAt d t i A := by
  constructor
  · intro h
    exact (coefficient_nonzero_iff_threshold em hn d hd A).mp h.ne'
  · intro h
    exact lt_of_le_of_ne (nonnegative em hn d hd A)
      (Ne.symm ((coefficient_nonzero_iff_threshold em hn d hd A).mpr h))

/-- Full article reconstruction endpoint: the actual incidence-inversion
coefficients are nonnegative, proper and laminar; reconstruct the tree;
have exactly its threshold-block support; and give its unique valid form. -/
theorem canonical_cluster_reconstruction (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2≤n) (d : NativeClusterCoefficients.Matrix n)
    (hd : TreeClusterGeometry.IsUltrametric d) :
    ValidCoefficients (coefficients d) ∧
      d=coefficientPoint (rootHeight d) (coefficients d) ∧
      (∀ A : Mask n, 0<coefficients d A ↔ Proper A ∧
        ∃ t : CutReal, ∃ i : Fin n, 0≤t ∧ LatticeSource.ThresholdAt d t i A) ∧
      (∀ a : Mask n → CutReal, ValidCoefficients a → ∀ H : CutReal,
        d=coefficientPoint H a → H=rootHeight d ∧ coefficients d=a) := by
  have hRep := reconstruct em hn d hd
  exact ⟨hRep.1,hRep.2,coefficient_positive_iff_threshold em hn d hd,
    fun a ha H hform => unique_representation em hn d hd ha H hform⟩

end PHI1Paper.CanonicalClusterThresholds
