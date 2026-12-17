module

public import PHI1ACFree.Native.ChoiceFreePHI1TreeHeightCells
public import PHI1ACFree.Native.ChoiceFreePHI1TreeCellRelabeling
public import PHI1ACFree.Native.ChoiceFreeCutReciprocal
@[expose] public section

/-! # Exact normalization of full root-minus-drop cones

The cone over a sum-one cell equals the native, unnormalized root-height and
nonnegative-drop model in the original pair-coordinate vector space. The
only excluded-middle argument is an explicit parameter, used to distinguish
the zero vector from a vector with positive total coordinate sum.
-/

namespace PhiMeans.ChoiceFree.TreeConeNormalization

open TreeClusters TreeAffine TreeLeafAction TreeClusterGeometry
  TreeHierarchyCells TreeMatrixBridge TreeCellAction TreeConeAction TreeHeightCells

variable {n N k : ℕ} [NeZero N]

private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2500) : Nontrivial ConstructiveRational :=
  IsStrictOrderedRing.toNontrivial

private instance memberDecision (i : Fin n) (A : Finset (Fin n)) :
    Decidable (Member i A) := inferInstanceAs (Decidable (i ∈ A.val))

private theorem sum_nonnegative {m : ℕ} (a : Fin m → C) (ha : ∀ i, 0 ≤ a i) :
    0 ≤ sumFin a := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    change 0 ≤ a 0+sumFin (fun i : Fin m => a i.succ)
    exact add_nonneg (ha 0) (ih _ (fun i => ha i.succ))

private theorem term_le_sum {m : ℕ} (a : Fin m → C) (ha : ∀ i, 0 ≤ a i) (i : Fin m) :
    a i ≤ sumFin a := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change a 0 ≤ a 0+sumFin (fun i : Fin m => a i.succ)
      exact le_add_of_nonneg_right (sum_nonnegative _ (fun i => ha i.succ))
    · change a j.succ ≤ a 0+sumFin (fun i : Fin m => a i.succ)
      exact (ih _ (fun i => ha i.succ) j).trans (le_add_of_nonneg_left (ha 0))

private theorem nonpos_of_not_positive {x : C}
    (hx : ¬ BracketedReal.HasPositiveLowerBound x) : x ≤ 0 := by
  intro q hq
  change q < 0
  by_cases hneg : q < 0
  · exact hneg
  · obtain ⟨r,hqr,hr⟩ := x.rounded hq
    exact (hx ⟨r,lt_of_le_of_lt (le_of_not_gt hneg) hqr,hr⟩).elim

/-- Positivity of the literal matrix entries is positivity of every unordered
coordinate; endpoints are eliminated inside this proposition only. -/
theorem coordinates_nonnegative (pairs : Fin N ≃ LeafPair n) (v : Fin N → C)
    (h : ∀ i j, 0 ≤ matrixOfCoordinates pairs v i j) : ∀ a, 0 ≤ v a := by
  intro a
  obtain ⟨i,j,hij,he⟩ := exists_pairOfNe (pairs a)
  have hi := h i j
  unfold matrixOfCoordinates at hi
  rw [dif_neg hij,he,Equiv.symm_apply_apply] at hi
  exact hi

private theorem matrix_scale (pairs : Fin N ≃ LeafPair n) (s : C) (v : Fin N → C) :
    matrixOfCoordinates pairs (s • v)=s • matrixOfCoordinates pairs v :=
  (matrixOfCoordinatesLinear pairs).map_smul s v

theorem scale_dropPoint (F : Fin k → Finset (Fin n)) (s H : C) (w : Fin k → C) :
    s • dropPoint F H w=dropPoint F (s*H) (fun a => s*w a) := by
  funext i j
  change s*dropPoint F H w i j=dropPoint F (s*H) (fun a => s*w a) i j
  unfold dropPoint
  by_cases hij : i=j
  · rw [if_pos hij,if_pos hij,mul_zero]
  · rw [if_neg hij,if_neg hij,mul_sub,← sumFin_mul_left]
    congr 1
    apply sumFin_congr
    intro a
    by_cases h : Member i (F a) ∧ Member j (F a)
    · rw [if_pos h,if_pos h]
    · rw [if_neg h,if_neg h,mul_zero]

private theorem drop_root_nonnegative (pairs : Fin N ≃ LeafPair n)
    (F : Fin k → Finset (Fin n)) (H : C) (w : Fin k → C)
    (hw : ∀ a, 0 ≤ w a) (hpos : ∀ i j, 0 ≤ dropPoint F H w i j) : 0 ≤ H := by
  obtain ⟨i,j,hij,_⟩ := exists_pairOfNe (pairs 0)
  have hform : dropPoint F H w i j=H-sumFin (fun a =>
      if Member i (F a) ∧ Member j (F a) then w a else 0) := by
    unfold dropPoint
    rw [if_neg hij]
    congr 1
  have hh := hpos i j
  rw [hform] at hh
  have hs : 0 ≤ sumFin (fun a => if Member i (F a) ∧ Member j (F a) then w a else 0) := by
    apply sum_nonnegative
    intro a
    by_cases h : Member i (F a) ∧ Member j (F a)
    · rw [if_pos h]; exact hw a
    · rw [if_neg h]
  have he := add_nonneg hh hs
  rw [sub_add_cancel] at he
  exact he

/-- The literal unnormalized root-level/drop cone. -/
def dropCone (pairs : Fin N ≃ LeafPair n) (F : Fin k → Finset (Fin n)) :
    Set (Fin N → C) :=
  {v | ∃ H : C, 0 ≤ H ∧ ∃ w : Fin k → C, (∀ a, 0 ≤ w a) ∧
    matrixOfCoordinates pairs v=dropPoint F H w ∧
    ∀ i j, 0 ≤ matrixOfCoordinates pairs v i j}

theorem topologyCone_subset_dropCone (pairs : Fin N ≃ LeafPair n) (hn : 2 ≤ n)
    (F : Fin k → Finset (Fin n)) (hF : ∀ a, IsCl (F a)) :
    topologyCone pairs F ⊆ dropCone pairs F := by
  rintro v ⟨s,hs,x,hx,rfl⟩
  change matrixPoint pairs x ∈ hierarchyCell F at hx
  rw [hierarchyCell_eq_normalizedDropCell F hn hF] at hx
  obtain ⟨H,w,hw,hNorm,hx,hpos⟩ := hx
  have hroot : 0 ≤ H := drop_root_nonnegative pairs F H w hw (fun i j => hx ▸ hpos i j)
  refine ⟨s*H,mul_nonneg hs hroot,fun a => s*w a,fun a => mul_nonneg hs (hw a),?_,?_⟩
  · rw [matrix_scale]
    change s • matrixPoint pairs x=dropPoint F (s*H) (fun a => s*w a)
    rw [hx,scale_dropPoint]
  · intro i j
    rw [matrix_scale]
    exact mul_nonneg hs (hpos i j)

/-- Explicit excluded middle is used only for the zero/positive normalization
split; the positive reciprocal is constructed from a rational lower witness. -/
theorem dropCone_subset_topologyCone (em : ∀ P : Prop, P ∨ ¬P)
    (pairs : Fin N ≃ LeafPair n) (hn : 2 ≤ n)
    (F : Fin k → Finset (Fin n)) (hF : ∀ a, IsCl (F a)) :
    dropCone pairs F ⊆ topologyCone pairs F := by
  rintro v ⟨H,hH,w,hw,hv,hpos⟩
  have hcoord := coordinates_nonnegative pairs v hpos
  rcases em (BracketedReal.HasPositiveLowerBound (sumFin v)) with hS | hS
  · let r : C := BracketedReal.reciprocalPositive (sumFin v) hS
    have hr : 0 ≤ r := (BracketedReal.reciprocalPositive_hasPositiveLowerBound hS).nonneg
    have hrs : r*sumFin v=1 := BracketedReal.reciprocalPositive_signedMul hS
    have hsr : sumFin v*r=1 := BracketedReal.signedMul_reciprocalPositive hS
    let x : Slice C N := ⟨r • v,(sumFin_mul_left r v).trans hrs⟩
    have hx : matrixPoint pairs x=dropPoint F (r*H) (fun a => r*w a) := by
      change matrixOfCoordinates pairs (r • v)=_
      rw [matrix_scale,hv,scale_dropPoint]
    have hsum : matrixPoint pairs x ∈ projectiveSlice n := by
      change matrixSum (matrixOfCoordinates pairs x.1)=2
      rw [matrixOfCoordinates_sum,x.2,mul_one]
    have hNorm := (dropPoint_projectiveSlice_iff F (r*H) (fun a => r*w a)).mp (hx ▸ hsum)
    have hxcell : x ∈ sliceCell pairs F := by
      change matrixPoint pairs x ∈ hierarchyCell F
      rw [hierarchyCell_eq_normalizedDropCell F hn hF]
      refine ⟨r*H,fun a => r*w a,fun a => mul_nonneg hr (hw a),hNorm,hx,?_⟩
      intro i j
      change 0 ≤ matrixOfCoordinates pairs (r • v) i j
      rw [matrix_scale]
      exact mul_nonneg hr (hpos i j)
    refine ⟨sumFin v,sum_nonnegative v hcoord,x,hxcell,?_⟩
    funext a
    change v a=sumFin v*(r*v a)
    rw [← mul_assoc,hsr,one_mul]
  · have hsum : sumFin v=0 := le_antisymm (nonpos_of_not_positive hS) (sum_nonnegative v hcoord)
    have hvzero : v=0 := by
      funext a
      apply le_antisymm
      · exact (term_le_sum v hcoord a).trans hsum.le
      · exact hcoord a
    refine ⟨0,le_rfl,normalizedEquidistantPoint pairs hn,?_,?_⟩
    · change matrixPoint pairs _ ∈ hierarchyCell F
      rw [matrixPoint_center]
      exact equidistant_mem F
    · rw [hvzero]
      funext a
      change (0 : C)=0*(normalizedEquidistantPoint pairs hn).1 a
      rw [zero_mul]

/-- Exact equality of the complete conical models, including the zero vector. -/
theorem topologyCone_eq_dropCone (em : ∀ P : Prop, P ∨ ¬P)
    (pairs : Fin N ≃ LeafPair n) (hn : 2 ≤ n)
    (F : Fin k → Finset (Fin n)) (hF : ∀ a, IsCl (F a)) :
    topologyCone pairs F=dropCone pairs F :=
  Set.Subset.antisymm (topologyCone_subset_dropCone pairs hn F hF)
    (dropCone_subset_topologyCone em pairs hn F hF)

end PhiMeans.ChoiceFree.TreeConeNormalization
