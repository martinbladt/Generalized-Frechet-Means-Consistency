module

public import PHI1ACFree.Native.ChoiceFreePHI1TreeHierarchyCells
public import PHI1ACFree.Native.ChoiceFreePHI1TreeMatrixBridge
@[expose] public section

/-! # Extracting actual cluster images from affine cellularity

Cells are the concrete nonnegative ultrametric cells, not supplied vertices
with an assumed cluster action. An affine injection carrying each complete
hierarchy cell onto another fixes the equidistant point and maps each actual
cluster endpoint to an actual cluster endpoint.
-/

namespace PhiMeans.ChoiceFree.TreeCellAction

open TreeClusters TreeAffine TreeLeafAction TreeClusterGeometry
  TreeHierarchyCells TreeMatrixBridge

variable {n N : ℕ} [NeZero N]

private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance : VAdd (zeroSum C N) (Slice C N) :=
  (inferInstance : AddTorsor (zeroSum C N) (Slice C N)).toVAdd

/-- Matrix coordinates of an actual point of the sum-one slice. -/
def matrixPoint (pairs : Fin N ≃ LeafPair n) (x : Slice C N) : Matrix C n :=
  matrixOfCoordinates pairs x.1

theorem matrixPoint_injective (pairs : Fin N ≃ LeafPair n) :
    Function.Injective (matrixPoint pairs) := by
  intro x y h
  exact Subtype.ext (matrixOfCoordinates_injective pairs h)

theorem matrixPoint_center (pairs : Fin N ≃ LeafPair n) (hn : 2 ≤ n) :
    matrixPoint pairs (normalizedEquidistantPoint pairs hn)=normalizedEquidistant n :=
  matrixOfCoordinates_constant pairs _

theorem matrixPoint_cluster (pairs : Fin N ≃ LeafPair n)
    {A : Finset (Fin n)} (hA : IsCl A) :
    matrixPoint pairs (normalizedClusterPoint pairs hA)=normalizedCluster A :=
  matrixOfCoordinates_normalizedCluster pairs A

/-- The literal topology cell on the original unordered-coordinate slice. -/
def sliceCell (pairs : Fin N ≃ LeafPair n) {k : ℕ}
    (F : Fin k → Finset (Fin n)) : Set (Slice C N) :=
  {x | matrixPoint pairs x ∈ hierarchyCell F}

/-- Affine maps preserve every complete finite hierarchy cell as a set. -/
def PreservesCells (pairs : Fin N ≃ LeafPair n)
    (T : Slice C N →ᵃ[C] Slice C N) : Prop :=
  ∀ (k : ℕ) (F : Fin k → Finset (Fin n)), IsHierarchy F →
    ∃ (l : ℕ) (G : Fin l → Finset (Fin n)), IsHierarchy G ∧
      ∀ y, (∃ x, x ∈ sliceCell pairs F ∧ T x=y) ↔ y ∈ sliceCell pairs G

private theorem center_mem (pairs : Fin N ≃ LeafPair n) (hn : 2 ≤ n)
    {k : ℕ} (F : Fin k → Finset (Fin n)) :
    normalizedEquidistantPoint pairs hn ∈ sliceCell pairs F := by
  change matrixPoint pairs _ ∈ hierarchyCell F
  rw [matrixPoint_center]
  exact equidistant_mem F

private theorem cluster_mem (pairs : Fin N ≃ LeafPair n)
    {k : ℕ} (F : Fin k → Finset (Fin n)) (hF : ∀ a, IsCl (F a)) (a : Fin k) :
    normalizedClusterPoint pairs (hF a) ∈ sliceCell pairs F := by
  change matrixPoint pairs _ ∈ hierarchyCell F
  rw [matrixPoint_cluster]
  exact TreeHierarchyCells.cluster_mem F hF a

private theorem empty_sliceCell (pairs : Fin N ≃ LeafPair n) (hn : 2 ≤ n)
    (F : Fin 0 → Finset (Fin n)) :
    sliceCell pairs F={normalizedEquidistantPoint pairs hn} := by
  apply Set.ext
  intro x
  change matrixPoint pairs x ∈ hierarchyCell F ↔ x=normalizedEquidistantPoint pairs hn
  rw [empty_cell]
  change matrixPoint pairs x=normalizedEquidistant n ↔ _
  constructor
  · intro h
    apply matrixPoint_injective pairs
    exact h.trans (matrixPoint_center pairs hn).symm
  · intro h
    rw [h,matrixPoint_center]

/-- The zero-dimensional cell forces the center to be fixed. -/
theorem cellular_fixes_center (pairs : Fin N ≃ LeafPair n) (hn : 2 ≤ n)
    (T : Slice C N →ᵃ[C] Slice C N) (hcell : PreservesCells pairs T) :
    T (normalizedEquidistantPoint pairs hn)=normalizedEquidistantPoint pairs hn := by
  let F : Fin 0 → Finset (Fin n) := fun i => Fin.elim0 i
  have hF : IsHierarchy F := ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  obtain ⟨l,G,hG,himage⟩ := hcell 0 F hF
  obtain ⟨x,hx,hT⟩ := (himage _).mpr (center_mem pairs hn G)
  rw [empty_sliceCell pairs hn F] at hx
  change x=normalizedEquidistantPoint pairs hn at hx
  exact hx ▸ hT

/-- Affine scalar interpolation inside the actual slice torsor. -/
def blend (f v : Slice C N) (t : C) : Slice C N := (t • (v -ᵥ f : zeroSum C N) : zeroSum C N) +ᵥ f

private theorem map_blend (T : Slice C N →ᵃ[C] Slice C N)
    (f v : Slice C N) (t : C) : T (blend f v t)=blend (T f) (T v) t := by
  unfold blend
  rw [T.map_vadd,T.linear.map_smul,T.linearMap_vsub]

private theorem matrixPoint_blend (pairs : Fin N ≃ LeafPair n)
    (f v : Slice C N) (t : C) (i j : Fin n) :
    matrixPoint pairs (blend f v t) i j=
      matrixPoint pairs f i j+t*(matrixPoint pairs v i j-matrixPoint pairs f i j) := by
  unfold matrixPoint matrixOfCoordinates
  by_cases h : i=j
  · rw [dif_pos h,dif_pos h,dif_pos h,sub_self,mul_zero,add_zero]
  · rw [dif_neg h,dif_neg h,dif_neg h]
    change (t*(v.1 _-f.1 _)+f.1 _) = _
    ring

private theorem singleton_isHierarchy {A : Finset (Fin n)} (hA : IsCl A) :
    IsHierarchy (fun _ : Fin 1 => A) :=
  ⟨fun _ => hA,fun _ _ => Or.inr (Or.inl (fun _ h => h))⟩

private theorem singleton_sliceCell (pairs : Fin N ≃ LeafPair n) (hn : 2 ≤ n)
    {A : Finset (Fin n)} (hA : IsCl A) (x : Slice C N) :
    x ∈ sliceCell pairs (fun _ : Fin 1 => A) ↔
      ∃ t : C, 0 ≤ t ∧ t ≤ 1 ∧
        x=blend (normalizedEquidistantPoint pairs hn) (normalizedClusterPoint pairs hA) t := by
  change matrixPoint pairs x ∈ hierarchyCell (fun _ : Fin 1 => A) ↔ _
  rw [singleton_cell_segment A hA]
  constructor
  · rintro ⟨t,ht0,ht1,hx⟩
    refine ⟨t,ht0,ht1,?_⟩
    apply matrixPoint_injective pairs
    funext i j
    rw [matrixPoint_blend,matrixPoint_center,matrixPoint_cluster]
    exact hx i j
  · rintro ⟨t,ht0,ht1,rfl⟩
    refine ⟨t,ht0,ht1,?_⟩
    intro i j
    rw [matrixPoint_blend,matrixPoint_center,matrixPoint_cluster]
    rfl

private theorem clusterPoint_ne_center (pairs : Fin N ≃ LeafPair n) (hn : 2 ≤ n)
    {A : Finset (Fin n)} (hA : IsCl A) :
    normalizedClusterPoint pairs hA ≠ normalizedEquidistantPoint pairs hn := by
  intro he
  apply clusterDirection_nonzero hA
  funext i j
  have h := congrArg (fun x => matrixPoint pairs x i j) he
  rw [matrixPoint_cluster,matrixPoint_center] at h
  change normalizedCluster A i j-normalizedEquidistant n i j=0
  exact sub_eq_zero.mpr h

private theorem center_ne_clusterPoint (pairs : Fin N ≃ LeafPair n) (hn : 2 ≤ n)
    {A : Finset (Fin n)} (hA : IsCl A) :
    normalizedEquidistantPoint pairs hn ≠ normalizedClusterPoint pairs hA :=
  Ne.symm (clusterPoint_ne_center pairs hn hA)

/-- The image of each genuine cluster vertex is another genuine cluster vertex.
No permutation of clusters, cardinality preservation, or ray data is assumed. -/
theorem cellular_maps_cluster (pairs : Fin N ≃ LeafPair n) (hn : 2 ≤ n)
    (T : Slice C N →ᵃ[C] Slice C N) (hinj : Function.Injective T)
    (hcell : PreservesCells pairs T) {A : Finset (Fin n)} (hA : IsCl A) :
    ∃ B : Finset (Fin n), ∃ hB : IsCl B,
      T (normalizedClusterPoint pairs hA)=normalizedClusterPoint pairs hB := by
  have hf := cellular_fixes_center pairs hn T hcell
  obtain ⟨l,G,hG,himage⟩ := hcell 1 (fun _ => A) (singleton_isHierarchy hA)
  have hline (a : Fin l) : ∃ t : C, ∀ i j,
      normalizedCluster (G a) i j=normalizedEquidistant n i j+
        t*(matrixPoint pairs (T (normalizedClusterPoint pairs hA)) i j-normalizedEquidistant n i j) := by
    obtain ⟨x,hx,hT⟩ := (himage _).mpr (cluster_mem pairs G hG.1 a)
    obtain ⟨t,_,_,he⟩ := (singleton_sliceCell pairs hn hA x).mp hx
    refine ⟨t,?_⟩
    intro i j
    have hh := congrArg (fun z => matrixPoint pairs z i j) hT
    rw [he,map_blend,hf,matrixPoint_blend,matrixPoint_center,matrixPoint_cluster] at hh
    exact hh.symm
  have hV : T (normalizedClusterPoint pairs hA) ∈ sliceCell pairs G :=
    (himage _).mp ⟨_,cluster_mem pairs (fun _ : Fin 1 => A) (fun _ => hA) 0,rfl⟩
  cases l with
  | zero =>
    rw [empty_sliceCell pairs hn G] at hV
    change T (normalizedClusterPoint pairs hA)=normalizedEquidistantPoint pairs hn at hV
    exact (clusterPoint_ne_center pairs hn hA (hinj (hV.trans hf.symm))).elim
  | succ l =>
    have heq (a : Fin (l+1)) : G a=G 0 :=
      generators_on_line_equal G hG.1
        (fun i j => matrixPoint pairs (T (normalizedClusterPoint pairs hA)) i j-normalizedEquidistant n i j)
        hline a 0
    have hsingle : sliceCell pairs G=sliceCell pairs (fun _ : Fin 1 => G 0) := by
      apply Set.ext
      intro x
      change matrixPoint pairs x ∈ hierarchyCell G ↔ _
      rw [constant_hierarchy_cell G 0 heq]
      rfl
    rw [hsingle] at hV
    obtain ⟨t,ht0,ht1,ht⟩ := (singleton_sliceCell pairs hn (hG.1 0) _).mp hV
    obtain ⟨x,hx,hT⟩ := (himage _).mpr (cluster_mem pairs G hG.1 0)
    obtain ⟨s,hs0,hs1,hs⟩ := (singleton_sliceCell pairs hn hA x).mp hx
    have hprod : s*t=1 := by
      have hzero : ∀ i j, (s*t-1)*clusterDirection (G 0) i j=0 := by
        intro i j
        have hh := congrArg (fun z => matrixPoint pairs z i j) hT
        rw [hs,map_blend,hf,ht,matrixPoint_blend,matrixPoint_blend,
          matrixPoint_center,matrixPoint_cluster] at hh
        unfold clusterDirection
        calc
          _ = (normalizedEquidistant n i j+s*(normalizedEquidistant n i j+
              t*(normalizedCluster (G 0) i j-normalizedEquidistant n i j)-normalizedEquidistant n i j))-
              normalizedCluster (G 0) i j := by ring
          _ = 0 := sub_eq_zero.mpr hh
      exact sub_eq_zero.mp (clusterDirection_scalar_cancel (hG.1 0) (s*t-1) hzero)
    have hlow : 1 ≤ t := by
      calc
        1 = s*t := hprod.symm
        _ ≤ 1*t := mul_le_mul_of_nonneg_right hs1 ht0
        _ = t := one_mul _
    have htone := le_antisymm ht1 hlow
    refine ⟨G 0,hG.1 0,?_⟩
    rw [ht,htone]
    unfold blend
    rw [one_smul,vsub_vadd]

/-- The Euclidean quadratic form suffices for cardinality recovery. -/
def PreservesSquaredDistance (T : Slice C N →ᵃ[C] Slice C N) : Prop :=
  ∀ x y, squaredDistance (T x).1 (T y).1=squaredDistance x.1 y.1

theorem cellular_cluster_cardinality (pairs : Fin N ≃ LeafPair n) (hn : 2 ≤ n)
    (T : Slice C N →ᵃ[C] Slice C N) (hcell : PreservesCells pairs T)
    (hmetric : PreservesSquaredDistance T) {A B : Finset (Fin n)}
    (hA : IsCl A) (hB : IsCl B)
    (hT : T (normalizedClusterPoint pairs hA)=normalizedClusterPoint pairs hB) :
    A.card=B.card := by
  apply normalizedCluster_radius_cardinality hn hA hB
  unfold squaredRadius
  congr 1
  have h := congrArg (fun a : C => 2*a)
    (hmetric (normalizedClusterPoint pairs hA) (normalizedEquidistantPoint pairs hn))
  rw [hT,cellular_fixes_center pairs hn T hcell] at h
  rw [← matrixOfCoordinates_squaredDistance,← matrixOfCoordinates_squaredDistance] at h
  change matrixSquaredDistance (matrixPoint pairs (normalizedClusterPoint pairs hB))
      (matrixPoint pairs (normalizedEquidistantPoint pairs hn))=
    matrixSquaredDistance (matrixPoint pairs (normalizedClusterPoint pairs hA))
      (matrixPoint pairs (normalizedEquidistantPoint pairs hn)) at h
  rw [matrixPoint_cluster,matrixPoint_cluster,matrixPoint_center] at h
  exact h.symm

end PhiMeans.ChoiceFree.TreeCellAction
