module

public import PHI1ACFree.Native.ChoiceFreePHI1TreeConeAction
@[expose] public section

/-! # Leaf permutations preserve the actual cells and cones

This verifies the existence direction of the symmetry classification using
literal finite clusters, pair coordinates, and their full nonnegative cells.
-/

namespace PhiMeans.ChoiceFree.TreeCellRelabeling

open TreeClusters TreeAffine TreeLeafAction TreeClusterGeometry
  TreeHierarchyCells TreeMatrixBridge TreeCellAction TreeConeAction

variable {n N k : ℕ} [NeZero N]

private instance memberDecision (i : Fin n) (A : Finset (Fin n)) :
    Decidable (Member i A) := inferInstanceAs (Decidable (i ∈ A.val))

theorem member_map_equiv (A : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    Member i (A.map σ.toEmbedding) ↔ Member (σ.symm i) A := by
  have hm : Member i (A.map σ.toEmbedding) ↔ ∃ j, Member j A ∧ σ j=i := Multiset.mem_map
  constructor
  · intro h
    obtain ⟨j,hj,hji⟩ := hm.mp h
    have he : σ.symm i=j := by rw [← hji,σ.symm_apply_apply]
    exact he ▸ hj
  · intro h
    exact hm.mpr ⟨σ.symm i,h,σ.apply_symm_apply i⟩

theorem map_isCl (σ : Equiv.Perm (Fin n)) {A : Finset (Fin n)} (hA : IsCl A) :
    IsCl (A.map σ.toEmbedding) := by
  change 2 ≤ (A.map σ.toEmbedding).card ∧ (A.map σ.toEmbedding).card<n
  rw [native_map_card]
  exact hA

theorem map_compat (σ : Equiv.Perm (Fin n)) {A B : Finset (Fin n)} (h : Compat A B) :
    Compat (A.map σ.toEmbedding) (B.map σ.toEmbedding) := by
  rcases h with h | h | h
  · left
    intro i hi hj
    exact h (σ.symm i) ((member_map_equiv A σ i).mp hi) ((member_map_equiv B σ i).mp hj)
  · right; left
    intro i hi
    exact (member_map_equiv B σ i).mpr (h _ ((member_map_equiv A σ i).mp hi))
  · right; right
    intro i hi
    exact (member_map_equiv A σ i).mpr (h _ ((member_map_equiv B σ i).mp hi))

def mapHierarchy (σ : Equiv.Perm (Fin n)) (F : Fin k → Finset (Fin n)) :
    Fin k → Finset (Fin n) := fun a => (F a).map σ.toEmbedding

theorem mapHierarchy_isHierarchy (σ : Equiv.Perm (Fin n))
    {F : Fin k → Finset (Fin n)} (hF : IsHierarchy F) : IsHierarchy (mapHierarchy σ F) :=
  ⟨fun a => map_isCl σ (hF.1 a),fun a b => map_compat σ (hF.2 a b)⟩

theorem mapHierarchy_inverse (σ : Equiv.Perm (Fin n)) (F : Fin k → Finset (Fin n)) :
    mapHierarchy σ.symm (mapHierarchy σ F)=F := by
  funext a
  exact native_map_roundTrip (F a) σ

theorem relabel_center (σ : Equiv.Perm (Fin n)) :
    relabel σ (normalizedEquidistant n)=normalizedEquidistant n := by
  funext i j
  unfold relabel normalizedEquidistant equidistant
  by_cases h : i=j
  · subst j
    rw [if_pos rfl,if_pos rfl]
  · rw [if_neg h,if_neg (fun he => h (σ.symm.injective he))]

theorem relabel_cluster (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    relabel σ (normalizedCluster A)=normalizedCluster (A.map σ.toEmbedding) := by
  funext i j
  unfold relabel normalizedCluster clusterVector
  rw [native_map_card]
  by_cases h : i=j
  · subst j
    rw [if_pos rfl,if_pos rfl]
  · rw [if_neg h,if_neg (fun he => h (σ.symm.injective he))]
    by_cases hm : Member (σ.symm i) A ∧ Member (σ.symm j) A
    · have hmap : Member i (A.map σ.toEmbedding) ∧ Member j (A.map σ.toEmbedding) :=
        ⟨(member_map_equiv A σ i).mpr hm.1,(member_map_equiv A σ j).mpr hm.2⟩
      rw [if_pos hm,if_pos hmap]
    · have hmap : ¬ (Member i (A.map σ.toEmbedding) ∧ Member j (A.map σ.toEmbedding)) :=
        fun hmap => hm ⟨(member_map_equiv A σ i).mp hmap.1,(member_map_equiv A σ j).mp hmap.2⟩
      rw [if_neg hm,if_neg hmap]

theorem relabel_direction (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) (i j : Fin n) :
    clusterDirection A (σ.symm i) (σ.symm j)=clusterDirection (A.map σ.toEmbedding) i j := by
  unfold clusterDirection
  exact congrArg₂ (·-·) (congrFun (congrFun (relabel_cluster σ A) i) j)
    (congrFun (congrFun (relabel_center σ) i) j)

theorem relabel_cellPoint (σ : Equiv.Perm (Fin n))
    (F : Fin k → Finset (Fin n)) (t : Fin k → C) :
    relabel σ (cellPoint F t)=cellPoint (mapHierarchy σ F) t := by
  funext i j
  change normalizedEquidistant n (σ.symm i) (σ.symm j)+
    sumFin (fun a => t a*clusterDirection (F a) (σ.symm i) (σ.symm j)) = _
  rw [show normalizedEquidistant n (σ.symm i) (σ.symm j)=normalizedEquidistant n i j from
    congrFun (congrFun (relabel_center σ) i) j]
  exact congrArg (fun z => normalizedEquidistant n i j+z)
    (sumFin_congr (fun a => congrArg (fun z => t a*z) (relabel_direction σ (F a) i j)))

/-- No coefficient restriction is introduced by relabeling: the complete
nonnegative-coordinate cell is carried to the relabeled cell. -/
theorem relabel_mem_cell (σ : Equiv.Perm (Fin n))
    (F : Fin k → Finset (Fin n)) {x : Matrix C n} (hx : x ∈ hierarchyCell F) :
    relabel σ x ∈ hierarchyCell (mapHierarchy σ F) := by
  obtain ⟨t,ht,hx,hpos⟩ := hx
  refine ⟨t,ht,?_,fun i j => hpos (σ.symm i) (σ.symm j)⟩
  rw [hx,relabel_cellPoint]

private theorem pair_inverse (σ : Equiv.Perm (Fin n)) (i j : Fin n) (h : i≠j) :
    (pairPermutation σ).symm (pairOfNe i j h)=
      pairOfNe (σ.symm i) (σ.symm j) (fun he => h (σ.symm.injective he)) := by
  symm
  apply pairOfNe_eq
  · change Member (σ.symm i) ((pairOfNe i j h).1.map σ.symm.toEmbedding)
    apply (member_map_equiv _ σ.symm _).mpr
    rw [Equiv.symm_symm,σ.apply_symm_apply]
    exact (member_pairOfNe i j h i).mpr (.inl rfl)
  · change Member (σ.symm j) ((pairOfNe i j h).1.map σ.symm.toEmbedding)
    apply (member_map_equiv _ σ.symm _).mpr
    rw [Equiv.symm_symm,σ.apply_symm_apply]
    exact (member_pairOfNe i j h j).mpr (.inr rfl)

/-- The coordinate action is exactly leaf relabeling of distance matrices. -/
theorem matrixOfCoordinates_leaf (pairs : Fin N ≃ LeafPair n)
    (σ : Equiv.Perm (Fin n)) (x : Fin N → C) :
    matrixOfCoordinates pairs (coordinateLinear (leafCoordinatePermutation pairs σ) x)=
      relabel σ (matrixOfCoordinates pairs x) := by
  funext i j
  unfold matrixOfCoordinates relabel
  dsimp only
  by_cases h : i=j
  · subst j
    rw [dif_pos rfl,dif_pos rfl]
  · rw [dif_neg h,dif_neg (fun he => h (σ.symm.injective he))]
    change x (pairs.symm ((pairPermutation σ).symm (pairs (pairs.symm (pairOfNe i j h)))))=_
    rw [Equiv.apply_symm_apply,pair_inverse]

theorem matrixPoint_leaf (pairs : Fin N ≃ LeafPair n)
    (σ : Equiv.Perm (Fin n)) (x : Slice C N) :
    matrixPoint pairs (leafAffine (K := C) pairs σ x)=relabel σ (matrixPoint pairs x) :=
  matrixOfCoordinates_leaf pairs σ x.1

theorem leafAffine_mem_cell (pairs : Fin N ≃ LeafPair n)
    (σ : Equiv.Perm (Fin n)) (F : Fin k → Finset (Fin n))
    {x : Slice C N} (hx : x ∈ sliceCell pairs F) :
    leafAffine (K := C) pairs σ x ∈ sliceCell pairs (mapHierarchy σ F) := by
  change matrixPoint pairs (leafAffine (K := C) pairs σ x) ∈ hierarchyCell (mapHierarchy σ F)
  rw [matrixPoint_leaf]
  exact relabel_mem_cell σ F hx

private theorem leafAffine_inverse (pairs : Fin N ≃ LeafPair n)
    (σ : Equiv.Perm (Fin n)) (x : Slice C N) :
    leafAffine (K := C) pairs σ.symm (leafAffine (K := C) pairs σ x)=x :=
  coordinateAffine_left_inverse (leafCoordinatePermutation pairs σ) x

/-- Every leaf permutation is a cellular affine isometry for the full cells. -/
theorem leafAffine_preserves_cells (pairs : Fin N ≃ LeafPair n)
    (σ : Equiv.Perm (Fin n)) : PreservesCells pairs (leafAffine (K := C) pairs σ) := by
  intro k F hF
  refine ⟨k,mapHierarchy σ F,mapHierarchy_isHierarchy σ hF,?_⟩
  intro y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact leafAffine_mem_cell pairs σ F hx
  · intro hy
    refine ⟨leafAffine (K := C) pairs σ.symm y,?_,?_⟩
    · have h := leafAffine_mem_cell pairs σ.symm (mapHierarchy σ F) hy
      rw [mapHierarchy_inverse] at h
      exact h
    · exact leafAffine_inverse pairs σ.symm y

theorem leafAffine_preserves_squaredDistance (pairs : Fin N ≃ LeafPair n)
    (σ : Equiv.Perm (Fin n)) : PreservesSquaredDistance (leafAffine (K := C) pairs σ) :=
  leafAffine_squaredDistance pairs σ

/-- The ambient linear action used for conical symmetries. -/
def leafLinear (pairs : Fin N ≃ LeafPair n) (σ : Equiv.Perm (Fin n)) :
    (Fin N → C) →ₗ[C] (Fin N → C) :=
  coordinateLinear (leafCoordinatePermutation pairs σ)

theorem leafLinear_orthogonal (pairs : Fin N ≃ LeafPair n) (σ : Equiv.Perm (Fin n)) :
    Orthogonal (leafLinear pairs σ) := coordinateLinear_dot _

/-- The complete closed cone is preserved, including every zero face. -/
theorem leafLinear_preserves_cones (pairs : Fin N ≃ LeafPair n)
    (σ : Equiv.Perm (Fin n)) : PreservesCones pairs (leafLinear pairs σ) := by
  intro k F hF
  refine ⟨k,mapHierarchy σ F,mapHierarchy_isHierarchy σ hF,?_⟩
  intro v
  constructor
  · rintro ⟨u,⟨s,hs,x,hx,hu⟩,rfl⟩
    refine ⟨s,hs,leafAffine (K := C) pairs σ x,leafAffine_mem_cell pairs σ F hx,?_⟩
    rw [hu,(leafLinear pairs σ).map_smul]
    rfl
  · rintro ⟨s,hs,y,hy,hv⟩
    have hpre := (leafAffine_preserves_cells pairs σ) k F hF
    have hx : leafAffine (K := C) pairs σ.symm y ∈ sliceCell pairs F := by
      have h := leafAffine_mem_cell pairs σ.symm (mapHierarchy σ F) hy
      rw [mapHierarchy_inverse] at h
      exact h
    refine ⟨s • (leafAffine (K := C) pairs σ.symm y).1,⟨s,hs,_,hx,rfl⟩,?_⟩
    rw [(leafLinear pairs σ).map_smul,hv]
    apply congrArg (fun z : Fin N → C => s • z)
    exact congrArg Subtype.val (leafAffine_inverse pairs σ.symm y)

end PhiMeans.ChoiceFree.TreeCellRelabeling
