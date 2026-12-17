module

public import PHI1ACFree.Native.Geometry.ChoiceFreeCutEuclidean
public import PHI1ACFree.Native.ChoiceFreeCutReciprocal
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-! # Inverting positive definite coordinate matrices over cuts

Schur elimination computes the inverse. At each step positivity gives a
witnessed positive cut pivot, so the reciprocal is constructed by cut
brackets. The Schur complement inherits positivity by evaluating the
original quadratic form on an explicit lifted vector.
-/

namespace PhiMeans.ChoiceFree.CutEuclidean

open BracketedReal

variable {Q : Type*} [Field Q] [LinearOrder Q] [IsStrictOrderedRing Q] [DenselyOrdered Q]

private local instance (priority := 2000) orderedAddMonoidOfStrictOrder : IsOrderedAddMonoid Q :=
  (IsStrictOrderedRing.toIsOrderedCancelAddMonoid (R := Q)).toIsOrderedAddMonoid

private local instance (priority := 2000) nontrivialOfStrictOrder : Nontrivial Q :=
  IsStrictOrderedRing.toNontrivial

private local instance (priority := 2000) addLeftReflectLE_of_orderedGroup
    {A : Type*} [AddCommGroup A] [Preorder A] [IsOrderedAddMonoid A] : AddLeftReflectLE A where
  le_of_add_le_add_left {a _ _} h := by
    have h' := IsOrderedAddMonoid.add_le_add_right _ _ h (-a)
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using h'

private local instance (priority := 2000) addRightReflectLE_of_orderedGroup
    {A : Type*} [AddCommGroup A] [Preorder A] [IsOrderedAddMonoid A] : AddRightReflectLE A where
  le_of_add_le_add_right {b _ _} h := by
    have h' := IsOrderedAddMonoid.add_le_add_left _ _ h (-b)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using h'

local notation "C" => BracketedReal Q

/-- Square matrices with cut entries, indexed by a finite ordinal. -/
abbrev MetricMatrix (Q : Type*) [Field Q] [LinearOrder Q] [IsStrictOrderedRing Q]
    [DenselyOrdered Q] (n : ℕ) := Fin n → Point Q n

variable {n : ℕ}
local notation "V" => Point Q n
local notation "M" => MetricMatrix Q n

/-- Matrix action as a linear map, using the existing coordinate pairing. -/
def matrixMap (A : M) : V →ₗ[C] V where
  toFun x i := dot (A i) x
  map_add' x y := by
    funext i
    change dot (A i) (x + y) = dot (A i) x + dot (A i) y
    rw [dot_comm (A i) (x + y), dot_add, dot_comm x (A i), dot_comm y (A i)]
  map_smul' t x := by
    funext i
    change dot (A i) (t • x) = t * dot (A i) x
    rw [dot_comm (A i) (t • x), dot_smul, dot_comm x (A i)]

@[simp] theorem matrixMap_apply (A : M) (x : V) (i : Fin n) : matrixMap A x i = dot (A i) x := rfl

/-- Symmetry of the coefficient matrix. -/
def IsSymmetricMatrix (A : M) : Prop := ∀ i j, A i j = A j i

/-- A vector is apart from zero when a coordinate has a witnessed positive absolute value. -/
def IsApartFromZero (x : V) : Prop := ∃ i : Fin n, HasPositiveLowerBound (cutAbs (x i))

/-- Positive definiteness in the located order. An apart vector has a quadratic
value with a positive base lower witness. -/
def IsPositiveDefiniteMatrix (A : M) : Prop :=
  ∀ x : V, IsApartFromZero x → HasPositiveLowerBound (dot x (matrixMap A x))

private theorem cutAbs_one : cutAbs (1 : C) = 1 := by
  have hp : (0 : C) ≤ 1 := ofBase_le_iff.mpr zero_le_one
  have h := BracketedReal.add_le_add hp (le_rfl : -(1 : C) ≤ -(1 : C))
  have hn : -(1 : C) ≤ 0 := by simpa only [_root_.zero_add, add_neg_cancel] using h
  rw [cutAbs, posPart_of_nonneg hp, posPart_of_nonpos hn, _root_.add_zero]

private theorem dot_zero_right (x : V) : dot x (0 : V) = 0 := by
  simp only [dot, Pi.zero_apply, mul_zero]
  generalize List.finRange n = s
  induction s with
  | nil => rfl
  | cons i s ih => rw [List.map_cons, List.sum_cons, _root_.zero_add, ih]

private theorem dot_head_tail (x y : Point Q (n + 1)) :
    dot x y = x 0 * y 0 + dot (Fin.tail x) (Fin.tail y) := by
  simp only [dot, List.finRange_succ, List.map_cons, List.map_map, List.sum_cons,
    Function.comp_def, Fin.tail]

private theorem matrixMap_cons (A : MetricMatrix Q (n + 1)) (b : C) (x : V) (i : Fin (n + 1)) :
    matrixMap A (Fin.cons b x) i = A i 0 * b + dot (Fin.tail (A i)) x := by
  rw [matrixMap_apply, dot_head_tail]
  simp only [Fin.cons_zero, Fin.tail_cons]

private theorem positive_first_pivot (A : MetricMatrix Q (n + 1))
    (hA : IsPositiveDefiniteMatrix A) : HasPositiveLowerBound (A 0 0) := by
  let e : Point Q (n + 1) := Fin.cons 1 (0 : V)
  have he : IsApartFromZero e := by
    refine ⟨0, ?_⟩
    dsimp only [e]
    rw [Fin.cons_zero, cutAbs_one]
    exact ofBase_hasPositiveLowerBound (zero_lt_one : (0 : Q) < 1)
  have h := hA e he
  have hdiag : dot e (matrixMap A e) = A 0 0 := by
    rw [dot_head_tail, matrixMap_cons]
    simp only [e, Fin.cons_zero, Fin.tail_cons, dot_comm (0 : V), dot_zero_right,
      mul_one, one_mul, _root_.add_zero]
  rwa [hdiag] at h

/-- The Schur complement after eliminating the first coordinate with inverse pivot `r`. -/
def schurComplement (A : MetricMatrix Q (n + 1)) (r : C) : M :=
  fun i j => A i.succ j.succ - A i.succ 0 * r * A 0 j.succ

private theorem matrixMap_schurComplement (A : MetricMatrix Q (n + 1)) (r : C)
    (x : V) (i : Fin n) :
    matrixMap (schurComplement A r) x i =
      dot (Fin.tail (A i.succ)) x - (A i.succ 0 * r) * dot (Fin.tail (A 0)) x := by
  change dot (Fin.tail (A i.succ) - (A i.succ 0 * r) • Fin.tail (A 0)) x = _
  rw [dot_sub, dot_smul]

theorem IsSymmetricMatrix.schurComplement {A : MetricMatrix Q (n + 1)}
    (hA : IsSymmetricMatrix A) (r : C) : IsSymmetricMatrix (schurComplement A r) := by
  intro i j
  change A i.succ j.succ - A i.succ 0 * r * A 0 j.succ =
    A j.succ i.succ - A j.succ 0 * r * A 0 i.succ
  rw [hA i.succ j.succ, hA i.succ 0, hA j.succ 0]
  ring

/-- The Schur complement is positive definite because the original quadratic
form agrees with it on a lift whose first output coordinate vanishes. -/
theorem IsPositiveDefiniteMatrix.schurComplement {A : MetricMatrix Q (n + 1)}
    (hA : IsPositiveDefiniteMatrix A) {r : C} (hr : A 0 0 * r = 1) :
    IsPositiveDefiniteMatrix (schurComplement A r) := by
  intro x hx
  let u : Point Q (n + 1) := Fin.cons (-(r * dot (Fin.tail (A 0)) x)) x
  have hu : IsApartFromZero u := by
    obtain ⟨i, hi⟩ := hx
    exact ⟨i.succ, by simpa only [u, Fin.cons_succ] using hi⟩
  have hhead : matrixMap A u 0 = 0 := by
    dsimp only [u]
    rw [matrixMap_cons, mul_neg, ← _root_.mul_assoc, hr, one_mul, neg_add_cancel]
  have htail : Fin.tail (matrixMap A u) = matrixMap (CutEuclidean.schurComplement A r) x := by
    funext i
    change matrixMap A (Fin.cons (-(r * dot (Fin.tail (A 0)) x)) x) i.succ = _
    rw [matrixMap_cons, matrixMap_schurComplement]
    ring
  have h := hA u hu
  have hux : Fin.tail u = x := by simp only [u, Fin.tail_cons]
  rwa [dot_head_tail, hhead, mul_zero, _root_.zero_add, htail, hux] at h

/-- Solving a Schur-complement system lifts to a solution of the full system. -/
private theorem matrixMap_solveStep (A : MetricMatrix Q (n + 1)) (r : C) (hr : A 0 0 * r = 1)
    (b : Point Q (n + 1)) (x : V)
    (hx : matrixMap (schurComplement A r) x = Fin.tail b - (r * b 0) • fun i : Fin n => A i.succ 0) :
    matrixMap A (Fin.cons (r * (b 0 - dot (Fin.tail (A 0)) x)) x) = b := by
  funext i
  induction i using Fin.cases with
  | zero => rw [matrixMap_cons, ← _root_.mul_assoc, hr, one_mul, sub_add_cancel]
  | succ i =>
    have h := congrFun hx i
    change matrixMap (schurComplement A r) x i = b i.succ - (r * b 0) * A i.succ 0 at h
    rw [matrixMap_schurComplement] at h
    rw [matrixMap_cons]
    have h' := congrArg (fun z : C => z + (A i.succ 0 * r) * dot (Fin.tail (A 0)) x) h
    rw [sub_add_cancel] at h'
    rw [h']
    ring

private def solvePositiveDefinite : {k : ℕ} → (A : MetricMatrix Q k) →
    IsSymmetricMatrix A → IsPositiveDefiniteMatrix A → (b : Point Q k) →
    { x : Point Q k // matrixMap A x = b }
  | 0, A, _, _, b => ⟨0, funext fun i => Fin.elim0 i⟩
  | k + 1, A, hSym, hPos, b => by
    let r := reciprocalPositive (A 0 0) (positive_first_pivot A hPos)
    have hr : A 0 0 * r = 1 := signedMul_reciprocalPositive (positive_first_pivot A hPos)
    let x := solvePositiveDefinite (schurComplement A r)
      (hSym.schurComplement r) (hPos.schurComplement hr)
      (Fin.tail b - (r * b 0) • fun i : Fin k => A i.succ 0)
    exact ⟨Fin.cons (r * (b 0 - dot (Fin.tail (A 0)) x.val)) x.val,
      matrixMap_solveStep A r hr b x.val x.property⟩

theorem IsPositiveDefiniteMatrix.matrixMap_injective {A : M} (hA : IsPositiveDefiniteMatrix A) :
    Function.Injective (matrixMap A) := by
  intro x y he
  have hz : matrixMap A (x - y) = 0 := by
    apply add_right_cancel (b := matrixMap A y)
    rw [← map_add, sub_add_cancel, he, _root_.zero_add]
  have hn : ¬ IsApartFromZero (x - y) := by
    intro hne
    have hp := hA (x - y) hne
    rw [hz, dot_zero_right] at hp
    obtain ⟨q, hq, hq'⟩ := hp
    exact (not_lt_of_ge hq.le) (show q < 0 from hq')
  apply sub_eq_zero.mp
  funext i
  apply (cutAbs_eq_zero_iff _).mp
  apply BracketedReal.le_antisymm ?_ (cutAbs_nonneg _)
  intro q hq
  change q < 0
  by_cases h : q < 0
  · exact h
  obtain ⟨r, hr, hxr⟩ := (cutAbs ((x - y) i)).rounded hq
  exact False.elim (hn ⟨i, r, (le_of_not_gt h).trans_lt hr, hxr⟩)

/-- A symmetric positive definite cut matrix is a linear equivalence, with
inverse computed by Schur elimination rather than chosen from surjectivity. -/
def positiveDefiniteMatrixEquiv (A : M) (hSym : IsSymmetricMatrix A)
    (hPos : IsPositiveDefiniteMatrix A) : V ≃ₗ[C] V where
  __ := matrixMap A
  invFun b := (solvePositiveDefinite A hSym hPos b).val
  right_inv b := (solvePositiveDefinite A hSym hPos b).property
  left_inv x := hPos.matrixMap_injective (solvePositiveDefinite A hSym hPos (matrixMap A x)).property

@[simp] theorem positiveDefiniteMatrixEquiv_apply (A : M) (hSym : IsSymmetricMatrix A)
    (hPos : IsPositiveDefiniteMatrix A) (x : V) :
    positiveDefiniteMatrixEquiv A hSym hPos x = matrixMap A x := rfl

end PhiMeans.ChoiceFree.CutEuclidean
