module

public import PHI1Paper.Native.ChoiceFreePHI1TreeHeightConverse
public import PHI1ACFree.Native.ChoiceFreePHI1TreeConeNormalization
public import PHI1Paper.Native.ChoiceFreePHI1TreeCellClassification
@[expose] public section

/-! # PHI1: cellular ambient symmetry of the literal ultrametric cells

The cells and cones in this module are defined directly by nonnegative,
inclusion-monotone cophenetic levels read at relational least common
ancestors. Their exact equivalence with the full cluster-direction model is
proved, so the classification assumes neither a cluster permutation nor a
ray action. The cone normalization uses an explicit excluded-middle parameter.
-/

namespace PhiMeans.ChoiceFree.TreeSymmetry

open TreeClusters TreeAffine TreeLeafAction TreeClusterGeometry
  TreeHierarchyCells TreeMatrixBridge TreeCellAction TreeConeAction
  TreeCellRelabeling TreeHeightCells TreeConeNormalization TreeCellClassification

variable {n N k : ℕ} [NeZero N]

/-- The manuscript's literal topology cell on the unordered-pair affine slice. -/
def lcaSliceCell (pairs : Fin N ≃ LeafPair n) (F : Fin k → Finset (Fin n)) :
    Set (Slice C N) := {x | matrixPoint pairs x ∈ lcaHeightCell F}

/-- The manuscript's literal unnormalized topology cone. -/
def lcaCone (pairs : Fin N ≃ LeafPair n) (F : Fin k → Finset (Fin n)) :
    Set (Fin N → C) := {v | HasMonotoneLCAHeights F (matrixOfCoordinates pairs v)}

theorem sliceCell_eq_lcaSliceCell (pairs : Fin N ≃ LeafPair n) (hn : 2 ≤ n)
    (F : Fin k → Finset (Fin n)) (hF : IsHierarchy F) :
    sliceCell pairs F=lcaSliceCell pairs F := by
  apply Set.ext
  intro x
  change matrixPoint pairs x ∈ hierarchyCell F ↔ matrixPoint pairs x ∈ lcaHeightCell F
  rw [hierarchyCell_eq_lcaHeightCell F hn hF]

/-- The full height/drop cone has exactly the monotone LCA-height description. -/
theorem dropCone_eq_lcaCone (pairs : Fin N ≃ LeafPair n)
    (F : Fin k → Finset (Fin n)) (hF : IsHierarchy F) :
    dropCone pairs F=lcaCone pairs F := by
  apply Set.ext
  intro v
  constructor
  · rintro ⟨H,hH,w,hw,hv,hpos⟩
    have hpos' : ∀ i j, 0 ≤ dropPoint F H w i j := by
      intro i j
      rw [← hv]
      exact hpos i j
    change HasMonotoneLCAHeights F (matrixOfCoordinates pairs v)
    rw [hv]
    refine ⟨H,fun a => ancestorHeight F H w (F a),hH,?_,?_,?_,?_,?_,?_⟩
    · intro a
      exact ancestorHeight_nonnegative F H w hw hpos' (F a) (hF.1 a).1
    · intro a
      have h := ancestorHeight_mono F H w hw
        (show Included (F a) (finUniverse n) from fun i _ => List.mem_finRange i)
      rw [ancestorHeight_root F hF.1 H w] at h
      exact h
    · intro a b hab
      exact ancestorHeight_mono F H w hw hab
    · intro i
      exact if_pos rfl
    · intro i j hij hLCA
      exact (dropPoint_eq_lcaHeight F H w hij hLCA).trans (ancestorHeight_root F hF.1 H w)
    · intro a i j hij hLCA
      exact dropPoint_eq_lcaHeight F H w hij hLCA
  · rintro ⟨H,h,hH,hh,hroot,hmono,hdiag,hR,hC⟩
    let W : HeightWitness F (matrixOfCoordinates pairs v) H h :=
      ⟨hH,hh,hroot,hmono,hdiag,hR,hC⟩
    obtain ⟨w,hw,he⟩ := exists_dropPoint_of_heightWitness F hF _ H h W
    exact ⟨H,hH,w,hw,he,heightWitness_nonnegative F hF _ H h W⟩

/-- Exact cone identification includes all zero faces and balanced cells. -/
theorem topologyCone_eq_lcaCone (em : ∀ P : Prop, P ∨ ¬P)
    (pairs : Fin N ≃ LeafPair n) (hn : 2 ≤ n)
    (F : Fin k → Finset (Fin n)) (hF : IsHierarchy F) :
    topologyCone pairs F=lcaCone pairs F :=
  (topologyCone_eq_dropCone em pairs hn F hF.1).trans (dropCone_eq_lcaCone pairs F hF)

/-- Cellularity is expressed using the actual cophenetic-height cells. -/
def PreservesLCACells (pairs : Fin N ≃ LeafPair n)
    (T : Slice C N →ᵃ[C] Slice C N) : Prop :=
  ∀ (k : ℕ) (F : Fin k → Finset (Fin n)), IsHierarchy F →
    ∃ (l : ℕ) (G : Fin l → Finset (Fin n)), IsHierarchy G ∧
      ∀ y, (∃ x, x ∈ lcaSliceCell pairs F ∧ T x=y) ↔ y ∈ lcaSliceCell pairs G

/-- Cone cellularity uses actual, unnormalized monotone LCA heights. -/
def PreservesLCACones (pairs : Fin N ≃ LeafPair n)
    (L : (Fin N → C) →ₗ[C] (Fin N → C)) : Prop :=
  ∀ (k : ℕ) (F : Fin k → Finset (Fin n)), IsHierarchy F →
    ∃ (l : ℕ) (G : Fin l → Finset (Fin n)), IsHierarchy G ∧
      ∀ v, (∃ u, u ∈ lcaCone pairs F ∧ L u=v) ↔ v ∈ lcaCone pairs G

theorem preservesCells_iff_lca (pairs : Fin N ≃ LeafPair n) (hn : 2 ≤ n)
    (T : Slice C N →ᵃ[C] Slice C N) :
    PreservesCells pairs T ↔ PreservesLCACells pairs T := by
  constructor
  · intro h k F hF
    obtain ⟨l,G,hG,himage⟩ := h k F hF
    refine ⟨l,G,hG,?_⟩
    simpa only [sliceCell_eq_lcaSliceCell pairs hn F hF,
      sliceCell_eq_lcaSliceCell pairs hn G hG] using himage
  · intro h k F hF
    obtain ⟨l,G,hG,himage⟩ := h k F hF
    refine ⟨l,G,hG,?_⟩
    simpa only [sliceCell_eq_lcaSliceCell pairs hn F hF,
      sliceCell_eq_lcaSliceCell pairs hn G hG] using himage

theorem preservesCones_iff_lca (em : ∀ P : Prop, P ∨ ¬P)
    (pairs : Fin N ≃ LeafPair n) (hn : 2 ≤ n)
    (L : (Fin N → C) →ₗ[C] (Fin N → C)) :
    PreservesCones pairs L ↔ PreservesLCACones pairs L := by
  constructor
  · intro h k F hF
    obtain ⟨l,G,hG,himage⟩ := h k F hF
    refine ⟨l,G,hG,?_⟩
    simpa only [topologyCone_eq_lcaCone em pairs hn F hF,
      topologyCone_eq_lcaCone em pairs hn G hG] using himage
  · intro h k F hF
    obtain ⟨l,G,hG,himage⟩ := h k F hF
    refine ⟨l,G,hG,?_⟩
    simpa only [topologyCone_eq_lcaCone em pairs hn F hF,
      topologyCone_eq_lcaCone em pairs hn G hG] using himage

/-- PHI1 `prop:Un-symmetry`, projective clause: the actual cellular Euclidean
affine maps are precisely the uniquely determined natural leaf relabelings. -/
theorem projective_symmetry_iff_unique_leaf_relabeling
    (pairs : Fin N ≃ LeafPair n) (hn : 3 ≤ n)
    (T : Slice C N →ᵃ[C] Slice C N) :
    (Function.Injective T ∧ PreservesLCACells pairs T ∧ PreservesSquaredDistance T) ↔
      ∃! σ : Equiv.Perm (Fin n), T=leafAffine pairs σ := by
  rw [← preservesCells_iff_lca pairs (Nat.le_trans (by decide : 2 ≤ 3) hn) T]
  exact cellular_iff_unique_leafAffine pairs hn T

/-- PHI1 `prop:Un-symmetry`, conical clause: the actual orthogonal linear maps
preserving the full LCA-height cones are exactly the same faithful leaf action. -/
theorem conical_symmetry_iff_unique_leaf_relabeling
    (em : ∀ P : Prop, P ∨ ¬P) (pairs : Fin N ≃ LeafPair n) (hn : 3 ≤ n)
    (L : (Fin N → C) →ₗ[C] (Fin N → C)) :
    (Orthogonal L ∧ PreservesLCACones pairs L) ↔
      ∃! σ : Equiv.Perm (Fin n), L=leafLinear pairs σ := by
  rw [← preservesCones_iff_lca em pairs (Nat.le_trans (by decide : 2 ≤ 3) hn) L]
  exact conical_iff_unique_leafLinear pairs hn L

/-- The projective classification has the displayed cophenetic-coordinate
formula, with the inverse leaf permutation on both indices. -/
theorem projective_symmetry_coordinate_formula
    (pairs : Fin N ≃ LeafPair n) (hn : 3 ≤ n)
    (T : Slice C N →ᵃ[C] Slice C N)
    (hT : Function.Injective T ∧ PreservesLCACells pairs T ∧ PreservesSquaredDistance T) :
    ∃! σ : Equiv.Perm (Fin n), ∀ (x : Slice C N) (i j : Fin n),
      matrixPoint pairs (T x) i j=matrixPoint pairs x (σ.symm i) (σ.symm j) := by
  obtain ⟨σ,hσ,huniq⟩ := (projective_symmetry_iff_unique_leaf_relabeling pairs hn T).mp hT
  refine ⟨σ,?_,?_⟩
  · intro x i j
    rw [hσ,matrixPoint_leaf]
    rfl
  · intro τ hτ
    apply huniq τ
    apply AffineMap.ext
    intro x
    apply matrixPoint_injective pairs
    funext i j
    rw [matrixPoint_leaf]
    exact hτ x i j

/-- Composition of conical leaf actions agrees with composition of the leaf
permutations, completing the natural-action identification. -/
theorem leafLinear_trans (pairs : Fin N ≃ LeafPair n) (σ τ : Equiv.Perm (Fin n)) :
    leafLinear pairs (σ.trans τ)=(leafLinear pairs τ).comp (leafLinear pairs σ) := by
  unfold leafLinear
  rw [leafCoordinatePermutation_trans]
  rfl

theorem leafLinear_refl (pairs : Fin N ≃ LeafPair n) :
    leafLinear pairs (Equiv.refl (Fin n))=LinearMap.id := by
  unfold leafLinear
  rw [leafCoordinatePermutation_refl]
  rfl

end PhiMeans.ChoiceFree.TreeSymmetry
