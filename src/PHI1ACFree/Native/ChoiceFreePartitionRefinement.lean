module

public import PHI1ACFree.Native.ChoiceFreeSimpleIntegral
@[expose] public section

/-! # Common refinements for finite families of partitions -/

open Set

namespace PhiMeans.ChoiceFree.FiniteMeasurablePartition

variable {X R : Type*} [MeasurableSpace X]

/-- Every point belongs to the single cell consisting of the whole space. -/
def whole : FiniteMeasurablePartition X 1 where
  cell _ := univ
  measurable_cell _ := measurableSet_univ
  disjoint_cells := by
    intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  covers _ := ⟨0, trivial⟩

/-- A common refinement includes the old cell index of each new cell, for each partition. -/
structure FamilyRefinement {m : ℕ} (sizes : Fin m → ℕ)
    (parts : ∀ i, FiniteMeasurablePartition X (sizes i)) where
  count : ℕ
  partition : FiniteMeasurablePartition X count
  cellIndex : ∀ i : Fin m, Fin count → Fin (sizes i)
  subset_cell : ∀ i j, partition.cell j ⊆ (parts i).cell (cellIndex i j)
  stable_cell : ∀ j x, ¬¬ (x ∈ partition.cell j) → x ∈ partition.cell j

/-- Iteratively intersect the cells in a finite family of measurable partitions with stable
cell membership. All cell indices and the refinement maps are constructed explicitly. -/
def commonRefinement {m : ℕ} (sizes : Fin m → ℕ)
    (parts : ∀ i, FiniteMeasurablePartition X (sizes i))
    (stable : ∀ i j x, ¬¬ (x ∈ (parts i).cell j) → x ∈ (parts i).cell j) :
    FamilyRefinement sizes parts := by
  induction m with
  | zero =>
    exact ⟨1, whole, (fun i => Fin.elim0 i), (fun i => Fin.elim0 i), fun _ _ _ => trivial⟩
  | succ m ih =>
    let tail := ih (fun i => sizes i.succ) (fun i => parts i.succ) (fun i => stable i.succ)
    let head := parts 0
    let hcross (i : Fin (sizes 0)) (j : Fin tail.count) :
        MeasurableSet (head.cell i ∩ tail.partition.cell j) :=
      measurableSet_inter_of_stable (head.measurable_cell i) (tail.partition.measurable_cell j)
        (stable 0 i) (tail.stable_cell j)
    let joined := head.joint tail.partition hcross
    let pair := (finProductEquiv (sizes 0) tail.count).symm
    let old (i : Fin (m + 1)) (j : Fin (sizes 0 * tail.count)) : Fin (sizes i) :=
      Fin.cases (motive := fun i => Fin (sizes i)) (pair j).1
        (fun i => tail.cellIndex i (pair j).2) i
    refine ⟨sizes 0 * tail.count, joined, old, ?_, ?_⟩
    · intro i j
      refine Fin.cases (motive := fun i => joined.cell j ⊆ (parts i).cell (old i j))
        (fun x hx => ?_) (fun i x hx => ?_) i
      · exact hx.1
      · exact tail.subset_cell i (pair j).2 hx.2
    · intro j x h
      exact ⟨stable 0 (pair j).1 x (fun hn => h (fun hx => hn hx.1)),
        tail.stable_cell (pair j).2 x (fun hn => h (fun hx => hn hx.2))⟩

namespace FamilyRefinement

variable {m : ℕ} {sizes : Fin m → ℕ} {parts : ∀ i, FiniteMeasurablePartition X (sizes i)}

/-- Assign each new cell the coefficient in its corresponding old cell. -/
def coefficients (F : FamilyRefinement sizes parts) (a : ∀ i, Fin (sizes i) → R)
    (i : Fin m) (j : Fin F.count) : R :=
  a i (F.cellIndex i j)

/-- Every function presented on an original partition is presented on the common refinement. -/
theorem represents (F : FamilyRefinement sizes parts) {a : ∀ i, Fin (sizes i) → R}
    {f : Fin m → X → R} (h : ∀ i, (parts i).Represents (a i) (f i)) (i : Fin m) :
    F.partition.Represents (F.coefficients a i) (f i) :=
  fun j x hx => h i (F.cellIndex i j) x (F.subset_cell i j hx)

/-- Refining the entire family preserves each of its integrals. -/
theorem integral_coefficients [Semiring R] [PartialOrder R] [IsOrderedAddMonoid R]
    (F : FamilyRefinement sizes parts) (μ : FiniteOrderedMeasure X R)
    (a : ∀ i, Fin (sizes i) → R) (i : Fin m)
    (stableEq : ∀ x y : R, ¬¬ (x = y) → x = y) :
    F.partition.integral μ (F.coefficients a i) = (parts i).integral μ (a i) := by
  apply Eq.symm
  apply integral_eq_of_agree_on_cross μ ?_ ?_ stableEq
  · intro j k x hx hk
    exact congrArg (a i) ((parts i).eq_index_of_mem_both hx (F.subset_cell i k hk))
  · intro j k
    exact (parts i).measurableSet_inter_subcell (F.partition.measurable_cell k)
      (F.subset_cell i k) j

end FamilyRefinement

end PhiMeans.ChoiceFree.FiniteMeasurablePartition
