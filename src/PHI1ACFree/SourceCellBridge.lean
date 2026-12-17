module

public import PHI1ACFree.SourceEuclidean
public import PHI1ACFree.Native.ChoiceFreePHI1TreeHeightCells

@[expose] public section

/-! # Exact identification of threshold cells and native hierarchy cells

The coefficient-support converse is proved from the actual matrix and its
canonical reconstruction. A literal finite-set-to-mask bridge then identifies
the recovered native normalized direction cells with these threshold cells.
No change is made to the previously frozen source modules.
-/

namespace PHI1ACFree.SourceCellBridge

open PhiMeans.ChoiceFree MaskAlgebra ClusterHeights SourceCentering SourceMetric
open NativeClusterCoefficients

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

private instance memberDecision {n : ℕ} (i : Fin n) (A : Mask n) :
    Decidable (Member i A) := inferInstanceAs (Decidable (bit A i = true))

theorem thresholdSupported_of_canonical_support (em : ∀ P : Prop, P ∨ ¬ P)
    {n k : ℕ} (hn : 2 ≤ n) (F : Fin k → Mask n) (hF : IsHierarchy F)
    (d : SourceCentering.Matrix CutReal n) (hd : TreeClusterGeometry.IsUltrametric d)
    (hs : SupportedIn F (coefficients d)) : LatticeSource.ThresholdSupported F d := by
  intro t r A ht hA hthreshold
  have hdl := lattice_ultrametric hd
  obtain ⟨i, j, hij, hi, hj, hdiam⟩ :=
    LatticeSource.height_attained_distinct (total em) hdl hA.1
  obtain ⟨p, hp⟩ := exists_hierarchyParent F hF.2 A ⟨i, hi⟩
  have hvalid := (reconstruct em hn d hd).1
  have hform := (reconstruct em hn d hd).2
  have hentry {u v : Fin n} (huv : u ≠ v) :
      d u v=rootHeight d-pairSum (coefficients d) u v := by
    have he := congrArg (fun z : SourceCentering.Matrix CutReal n => z u v) hform
    change d u v=coefficientPoint (rootHeight d) (coefficients d) u v at he
    rw [coefficientPoint, if_neg huv] at he
    exact he
  have hpa : Below (nodeCluster F p) A := by
    apply (below_iff_bits _ _).mpr
    intro q hq
    by_cases hqi : q=i
    · subst q; exact hi
    · have hsum : pairSum (coefficients d) i j ≤ pairSum (coefficients d) i q := by
        apply mask_sum_mono
        intro B
        by_cases hpB : Member i B ∧ Member j B
        · rw [if_pos hpB]
          rcases em (coefficients d B=0) with hB | hB
          · rw [hB]
            split <;> exact le_rfl
          · obtain ⟨s, u, _, hthresholdB⟩ :=
              LatticeSource.supported_cluster_is_threshold em hvalid (rootHeight d) d
                hform hd.2.2.1 hB
            have hAB : Below A B :=
              (LatticeSource.attaining_pair_thresholdAt_iff hdl hi hj hdiam hthresholdB).mp hpB
            obtain ⟨b, hb⟩ := hs B hB
            have hAF : Below A (F b) := by rw [hb]; exact hAB
            have hparentB : Below (nodeCluster F p) B := by
              have hh := hp.2 b hAF
              rw [hb] at hh
              exact hh
            rw [if_pos ⟨hpB.1, member_of_below hparentB hq⟩]
        · rw [if_neg hpB]
          by_cases hiq : Member i B ∧ Member q B
          · rw [if_pos hiq]; exact hvalid.nonnegative B
          · rw [if_neg hiq]
      have hiqt : d i q ≤ t := calc
        d i q = rootHeight d-pairSum (coefficients d) i q := hentry (Ne.symm hqi)
        _ ≤ rootHeight d-pairSum (coefficients d) i j := sub_le_sub_left hsum _
        _ = d i j := (hentry hij).symm
        _ ≤ t := LatticeSource.thresholdAt_inner hdl hthreshold hi hj
      apply (hthreshold q).mpr
      apply (hdl.triangle r q i).trans
      apply sup_le ((hthreshold i).mp hi)
      rw [hd.2.1 q i]
      exact hiqt
  cases p with
  | none => exact False.elim (proper_not_full_below hA hpa)
  | some b =>
    refine ⟨b, mask_eq_of_members (fun q => ?_)⟩
    exact ⟨member_of_below hpa, member_of_below hp.1⟩

theorem thresholdSupported_iff_canonical_support (em : ∀ P : Prop, P ∨ ¬ P)
    {n k : ℕ} (hn : 2 ≤ n) (F : Fin k → Mask n) (hF : IsHierarchy F)
    (d : SourceCentering.Matrix CutReal n) (hd : TreeClusterGeometry.IsUltrametric d) :
    LatticeSource.ThresholdSupported F d ↔ SupportedIn F (coefficients d) :=
  ⟨fun hc A hA => cell_support em hn F hF d hd hc hA,
    thresholdSupported_of_canonical_support em hn F hF d hd⟩

private instance nativeMemberDecision {n : ℕ} (i : Fin n) (A : Finset (Fin n)) :
    Decidable (TreeClusters.Member i A) := inferInstanceAs (Decidable (i ∈ A.val))

def clusterMask {n : ℕ} (A : Finset (Fin n)) : Mask n :=
  fromBits (fun i => decide (TreeClusters.Member i A))

theorem member_clusterMask {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    Member i (clusterMask A) ↔ TreeClusters.Member i A := by
  simp only [Member, clusterMask, bit_fromBits, decide_eq_true_eq]

theorem card_clusterMask {n : ℕ} (A : Finset (Fin n)) : card (clusterMask A)=A.card := by
  have he : ((card (clusterMask A) : ℕ) : ℤ)=(A.card : ℤ) := by
    rw [← finSum_bit (K := ℤ) (clusterMask A), finSum_eq_native]
    have hh : (fun i => if bit (clusterMask A) i=true then (1 : ℤ) else 0) =
        (fun i => if TreeClusters.Member i A then 1 else 0) := by
      funext i
      change (if Member i (clusterMask A) then (1 : ℤ) else 0) = _
      by_cases hi : TreeClusters.Member i A
      · rw [if_pos ((member_clusterMask A i).mpr hi), if_pos hi]
      · rw [if_neg (fun h => hi ((member_clusterMask A i).mp h)), if_neg hi]
    rw [hh]
    exact TreeClusterGeometry.member_sum (K := ℤ) A
  exact Int.ofNat_inj.mp he

theorem proper_clusterMask {n : ℕ} {A : Finset (Fin n)} (hA : TreeClusters.IsCl A) :
    Proper (clusterMask A) := by
  change 2 ≤ card (clusterMask A) ∧ card (clusterMask A)<n
  rw [card_clusterMask]
  exact hA

theorem below_clusterMask {n : ℕ} {A B : Finset (Fin n)} (h : TreeClusters.Included A B) :
    Below (clusterMask A) (clusterMask B) := by
  apply (below_iff_bits _ _).mpr
  intro i hi
  exact (member_clusterMask B i).mpr (h i ((member_clusterMask A i).mp hi))

theorem compatible_clusterMask {n : ℕ} {A B : Finset (Fin n)} (h : TreeClusters.Compat A B) :
    Compat (clusterMask A) (clusterMask B) := by
  rcases h with h | h | h
  · exact Or.inl (fun i hi hj => h i ((member_clusterMask A i).mp hi) ((member_clusterMask B i).mp hj))
  · exact Or.inr (Or.inl (below_clusterMask h))
  · exact Or.inr (Or.inr (below_clusterMask h))

def maskHierarchy {n k : ℕ} (F : Fin k → Finset (Fin n)) : Fin k → Mask n :=
  fun a => clusterMask (F a)

theorem isHierarchy_maskHierarchy {n k : ℕ} (F : Fin k → Finset (Fin n))
    (hF : TreeHierarchyCells.IsHierarchy F) : IsHierarchy (maskHierarchy F) :=
  ⟨fun a => proper_clusterMask (hF.1 a), fun a b => compatible_clusterMask (hF.2 a b)⟩

theorem dropPoint_maskHierarchy {n k : ℕ} (F : Fin k → Finset (Fin n))
    (H : CutReal) (w : Fin k → CutReal) :
    ClusterHeights.dropPoint (maskHierarchy F) H w=TreeHeightCells.dropPoint F H w := by
  funext i j
  unfold ClusterHeights.dropPoint TreeHeightCells.dropPoint
  by_cases hij : i=j
  · rw [if_pos hij, if_pos hij]
  · rw [if_neg hij, if_neg hij, finSum_eq_native]
    congr 1
    apply congrArg sumFin
    funext a
    have hm : (Member i (maskHierarchy F a) ∧ Member j (maskHierarchy F a)) ↔
        (TreeClusters.Member i (F a) ∧ TreeClusters.Member j (F a)) :=
      and_congr (member_clusterMask (F a) i) (member_clusterMask (F a) j)
    by_cases hh : TreeClusters.Member i (F a) ∧ TreeClusters.Member j (F a)
    · rw [if_pos (hm.mpr hh), if_pos hh]
    · rw [if_neg (fun h => hh (hm.mp h)), if_neg hh]

/-- An actual point of the independently defined native full direction cell
has exactly the threshold-cell property used by the new metric theorem. -/
theorem native_cell_thresholdSupported (em : ∀ P : Prop, P ∨ ¬ P)
    {n k : ℕ} (hn : 2 ≤ n) (F : Fin k → Finset (Fin n))
    (hF : TreeHierarchyCells.IsHierarchy F) {d : SourceCentering.Matrix CutReal n}
    (hdcell : d ∈ TreeHierarchyCells.hierarchyCell F) :
    LatticeSource.ThresholdSupported (maskHierarchy F) d := by
  have hd := TreeHierarchyCells.hierarchyCell_isUltrametric F hF hdcell
  have hG := isHierarchy_maskHierarchy F hF
  apply thresholdSupported_of_canonical_support em hn (maskHierarchy F) hG d hd
  rw [TreeHeightCells.hierarchyCell_eq_normalizedDropCell F hn hF.1] at hdcell
  obtain ⟨H, w, hw, _, hform, _⟩ := hdcell
  have hrepr : d=coefficientPoint H (aggregate (maskHierarchy F) w) := by
    rw [coefficientPoint_aggregate, dropPoint_maskHierarchy]
    exact hform
  have hcoeff := (unique_representation em hn d hd
    (aggregate_valid (maskHierarchy F) hG w hw) H hrepr).2
  intro A hA
  rw [hcoeff] at hA
  exact aggregate_nonzero_has_index (maskHierarchy F) w hA

theorem native_cell_projectiveSlice {n k : ℕ} (hn : 2 ≤ n)
    (F : Fin k → Finset (Fin n)) (hF : TreeHierarchyCells.IsHierarchy F)
    {d : SourceCentering.Matrix CutReal n} (hdcell : d ∈ TreeHierarchyCells.hierarchyCell F) :
    d ∈ TreeClusterGeometry.projectiveSlice n := by
  rw [TreeHeightCells.hierarchyCell_eq_normalizedDropCell F hn hF.1] at hdcell
  obtain ⟨H, w, _, hnorm, hform, _⟩ := hdcell
  rw [hform]
  exact (TreeHeightCells.dropPoint_projectiveSlice_iff F H w).mpr hnorm

/-- Exact equality with the old native hierarchy-cell predicate: the
coordinatewise-positive normalized direction cone is the threshold cell. -/
theorem native_hierarchyCell_iff (em : ∀ P : Prop, P ∨ ¬ P)
    {n k : ℕ} (hn : 2 ≤ n) (F : Fin k → Finset (Fin n))
    (hF : TreeHierarchyCells.IsHierarchy F) (d : SourceCentering.Matrix CutReal n) :
    d ∈ TreeHierarchyCells.hierarchyCell F ↔
      TreeClusterGeometry.IsUltrametric d ∧ d ∈ TreeClusterGeometry.projectiveSlice n ∧
        LatticeSource.ThresholdSupported (maskHierarchy F) d := by
  constructor
  · intro hc
    exact ⟨TreeHierarchyCells.hierarchyCell_isUltrametric F hF hc,
      native_cell_projectiveSlice hn F hF hc, native_cell_thresholdSupported em hn F hF hc⟩
  · rintro ⟨hd, hslice, hthreshold⟩
    obtain ⟨w, hw, hform⟩ := LatticeSource.ultrametric_exists_nonnegative_drops em
      (maskHierarchy F) (isHierarchy_maskHierarchy F hF) d (lattice_ultrametric hd) hthreshold
    rw [dropPoint_maskHierarchy] at hform
    have hnorm := (TreeHeightCells.dropPoint_projectiveSlice_iff F
      (LatticeSource.height d (full n)) w).mp (hform ▸ hslice)
    rw [TreeHeightCells.hierarchyCell_eq_normalizedDropCell F hn hF.1]
    exact ⟨LatticeSource.height d (full n), w, hw, hnorm, hform, hd.2.2.1⟩

theorem native_cell_distance (em : ∀ P : Prop, P ∨ ¬ P)
    {n k q : ℕ} (hn : 2 ≤ n) (F : Fin k → Finset (Fin n))
    (hF : TreeHierarchyCells.IsHierarchy F) (v : Mask n → Fin q → CutReal)
    (hv : ∀ A B, PHI1Choice.FiniteGram.dot (v A) (v B)=NormalizedCompletion.completion A B)
    (d e : SourceCentering.Matrix CutReal n)
    (hd : d ∈ TreeHierarchyCells.hierarchyCell F) (he : e ∈ TreeHierarchyCells.hierarchyCell F) :
    CutEuclidean.distanceData.dist (ClusterFactor.combineMasks v (beta d))
      (ClusterFactor.combineMasks v (beta e))=SourceMetric.distance d e := by
  have hD := (native_hierarchyCell_iff em hn F hF d).mp hd
  have hE := (native_hierarchyCell_iff em hn F hF e).mp he
  have hm : mass d=mass e := ((mass_eq_one_iff_projectiveSlice d).mpr hD.2.1).trans
    ((mass_eq_one_iff_projectiveSlice e).mpr hE.2.1).symm
  exact same_cell_distance em hn (maskHierarchy F) (isHierarchy_maskHierarchy F hF) v hv d e
    hD.1 hE.1 hD.2.2 hE.2.2 hm

end PHI1ACFree.SourceCellBridge
