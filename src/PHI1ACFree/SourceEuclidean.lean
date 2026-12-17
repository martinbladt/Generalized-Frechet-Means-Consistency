module

public import PHI1ACFree.SourceConeMetric

@[expose] public section

/-! # Explicit upper-triangle coordinates for the actual source metric

The pair list is constructed by recursion: the first row, followed by the
upper triangle on the remaining leaves. It has exactly `n.choose 2` entries.
No finite-set enumeration, inverse indexing choice, or representative of an
unordered pair is supplied.
-/

namespace PHI1ACFree.SourceEuclidean

open PhiMeans.ChoiceFree MaskAlgebra SourceCentering SourceMetric SourceConeMetric

def upperPairs : (n : ℕ) → List (Fin n × Fin n)
  | 0 => []
  | n+1 => (List.finRange n).map (fun j => (0, j.succ)) ++
      (upperPairs n).map (fun p => (p.1.succ, p.2.succ))

theorem upperPairs_length (n : ℕ) : (upperPairs n).length=n.choose 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hc : (n+1).choose 2=n+n.choose 2 := by
      rw [show (2 : ℕ)=1+1 from rfl, Nat.choose_succ_succ', Nat.choose_one_right]
    rw [upperPairs, List.length_append, List.length_map, List.length_map,
      List.length_finRange, ih, hc]

section Algebra
variable {K : Type*} [CommRing K]

def upperCoordinates {n : ℕ} (d : Matrix K n) : Fin (upperPairs n).length → K :=
  fun k => d ((upperPairs n).get k).1 ((upperPairs n).get k).2

theorem dot_list {ι : Type*} (l : List ι) (x y : ι → K) :
    PHI1Choice.FiniteGram.dot (fun i : Fin l.length => x (l.get i))
      (fun i : Fin l.length => y (l.get i)) = (l.map (fun i => x i*y i)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change x a*y a + PHI1Choice.FiniteGram.dot
      (fun i : Fin l.length => x (l.get i)) (fun i : Fin l.length => y (l.get i)) =
      x a*y a + (l.map (fun i => x i*y i)).sum
    rw [ih]

theorem list_finRange_sum {n : ℕ} (f : Fin n → K) :
    ((List.finRange n).map f).sum=finSum f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
    change f 0+((List.finRange n).map (fun i => f i.succ)).sum = _
    rw [ih]
    rfl

theorem matDot_first_row {n : ℕ} (x y : Matrix K (n+1))
    (hx0 : x 0 0=0) (hxs : ∀ i j, x i j=x j i) (hys : ∀ i j, y i j=y j i) :
    matDot x y = 2*finSum (fun j : Fin n => x 0 j.succ*y 0 j.succ) +
      matDot (fun i j : Fin n => x i.succ j.succ) (fun i j => y i.succ j.succ) := by
  change (x 0 0*y 0 0+finSum (fun j : Fin n => x 0 j.succ*y 0 j.succ)) +
      finSum (fun i : Fin n => x i.succ 0*y i.succ 0+
        finSum (fun j : Fin n => x i.succ j.succ*y i.succ j.succ)) = _
  rw [hx0, zero_mul, zero_add, finSum_add]
  have hc : (fun i : Fin n => x i.succ 0*y i.succ 0) =
      (fun i => x 0 i.succ*y 0 i.succ) := by
    funext i
    rw [hxs i.succ 0, hys i.succ 0]
  rw [hc]
  change _ = 2*finSum (fun j : Fin n => x 0 j.succ*y 0 j.succ) +
    finSum (fun i : Fin n => finSum (fun j : Fin n => x i.succ j.succ*y i.succ j.succ))
  ring

theorem matDot_upper_list {n : ℕ} (x y : Matrix K n)
    (hx0 : ∀ i, x i i=0) (hxs : ∀ i j, x i j=x j i) (hys : ∀ i j, y i j=y j i) :
    matDot x y = 2*((upperPairs n).map (fun p => x p.1 p.2*y p.1 p.2)).sum := by
  induction n with
  | zero => exact (mul_zero 2).symm
  | succ n ih =>
    rw [matDot_first_row x y (hx0 0) hxs hys]
    rw [ih (fun i j : Fin n => x i.succ j.succ) (fun i j => y i.succ j.succ)
      (fun i => hx0 i.succ) (fun i j => hxs i.succ j.succ) (fun i j => hys i.succ j.succ)]
    simp only [upperPairs, List.map_append, List.map_map, List.sum_append]
    change 2*finSum (fun j : Fin n => x 0 j.succ*y 0 j.succ) +
        2*((upperPairs n).map (fun p => x p.1.succ p.2.succ*y p.1.succ p.2.succ)).sum =
      2*(((List.finRange n).map (fun j => x 0 j.succ*y 0 j.succ)).sum +
        ((upperPairs n).map (fun p => x p.1.succ p.2.succ*y p.1.succ p.2.succ)).sum)
    rw [list_finRange_sum]
    ring

theorem matDot_upperCoordinates {n : ℕ} (x y : Matrix K n)
    (hx0 : ∀ i, x i i=0) (hxs : ∀ i j, x i j=x j i) (hys : ∀ i j, y i j=y j i) :
    matDot x y = 2*PHI1Choice.FiniteGram.dot (upperCoordinates x) (upperCoordinates y) := by
  rw [matDot_upper_list x y hx0 hxs hys]
  congr 1
  exact (dot_list (upperPairs n) (fun p => x p.1 p.2) (fun p => y p.1 p.2)).symm

theorem upperCoordinates_sub {n : ℕ} (x y : Matrix K n) :
    upperCoordinates (fun i j => x i j-y i j)=upperCoordinates x-upperCoordinates y := rfl

end Algebra

theorem upperPairs_contains {n : ℕ} (i j : Fin n) (hij : i<j) : (i,j) ∈ upperPairs n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases (fun j hij => ?_) (fun i j hij => ?_) i j hij
    · refine Fin.cases (fun h => False.elim ((Nat.lt_irrefl 0) h)) (fun j _ => ?_) j hij
      apply List.mem_append.mpr
      exact Or.inl (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
    · refine Fin.cases (fun h => False.elim (Nat.not_lt_zero _ h)) (fun j hij => ?_) j hij
      have h : i<j := by
        change i.val+1<j.val+1 at hij
        change i.val<j.val
        exact Nat.lt_of_succ_lt_succ hij
      apply List.mem_append.mpr
      exact Or.inr (List.mem_map.mpr ⟨(i,j), ih i j h, rfl⟩)

theorem upperCoordinates_injective {K : Type*} [CommRing K] {n : ℕ}
    (x y : Matrix K n) (hx0 : ∀ i, x i i=0) (hy0 : ∀ i, y i i=0)
    (hxs : ∀ i j, x i j=x j i) (hys : ∀ i j, y i j=y j i)
    (he : upperCoordinates x=upperCoordinates y) : x=y := by
  have hup (i j : Fin n) (hij : i<j) : x i j=y i j := by
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp (upperPairs_contains i j hij)
    have hh := congrFun he k
    change x ((upperPairs n).get k).1 ((upperPairs n).get k).2 =
      y ((upperPairs n).get k).1 ((upperPairs n).get k).2 at hh
    rw [hk] at hh
    exact hh
  funext i j
  rcases lt_trichotomy i j with h | h | h
  · exact hup i j h
  · subst j; rw [hx0 i, hy0 i]
  · rw [hxs i j, hys i j]
    exact hup j i h

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

theorem distance_eq_upperCoordinates {n : ℕ} (x y : Matrix CutReal n)
    (hx0 : ∀ i, x i i=0) (hy0 : ∀ i, y i i=0)
    (hxs : ∀ i j, x i j=x j i) (hys : ∀ i j, y i j=y j i) :
    distance x y=CutEuclidean.distanceData.dist (upperCoordinates x) (upperCoordinates y) := by
  have hdiag (i : Fin n) : (fun i j => x i j-y i j) i i=0 := by
    change x i i-y i i=0
    rw [hx0 i, hy0 i, sub_self]
  have hsym (i j : Fin n) : (fun i j => x i j-y i j) i j=
      (fun i j => x i j-y i j) j i := by
    change x i j-y i j=x j i-y j i
    rw [hxs i j, hys i j]
  have hs : distance x y*distance x y=
      CutEuclidean.distanceData.dist (upperCoordinates x) (upperCoordinates y)*
      CutEuclidean.distanceData.dist (upperCoordinates x) (upperCoordinates y) := by
    rw [distance_squared, CutEuclidean.distance_mul_self]
    change squaredDistance x y=CutEuclidean.dot (upperCoordinates x-upperCoordinates y)
      (upperCoordinates x-upperCoordinates y)
    rw [CutEuclideanGram.native_dot_eq_recursive]
    unfold squaredDistance
    rw [matDot_upperCoordinates _ _ hdiag hsym hsym,
      upperCoordinates_sub, ← mul_assoc, inverse_two, one_mul]
  exact le_antisymm
    (BracketedReal.le_of_cutMul_self_le_cutMul_self (CutEuclidean.distanceData.nonnegative _ _) hs.le)
    (BracketedReal.le_of_cutMul_self_le_cutMul_self (distance_nonnegative x y) hs.ge)

/-- The matrix distance is the actual Euclidean metric, with all metric
axioms, on the unprojectivized ultrametric source. -/
def treeDistanceData (n : ℕ) : DistanceData CutReal (ConeTree n) where
  dist x y := distance x.val y.val
  nonnegative x y := distance_nonnegative x.val y.val
  eq_zero_iff x y := by
    rw [distance_eq_upperCoordinates x.val y.val x.property.1 y.property.1
      x.property.2.1 y.property.2.1, CutEuclidean.distanceData.eq_zero_iff]
    constructor
    · intro h
      exact Subtype.ext (upperCoordinates_injective x.val y.val x.property.1 y.property.1
        x.property.2.1 y.property.2.1 h)
    · intro h
      exact congrArg (fun z : ConeTree n => upperCoordinates z.val) h
  symmetric x y := by
    rw [distance_eq_upperCoordinates x.val y.val x.property.1 y.property.1
      x.property.2.1 y.property.2.1,
      distance_eq_upperCoordinates y.val x.val y.property.1 x.property.1
      y.property.2.1 x.property.2.1]
    exact CutEuclidean.distanceData.symmetric _ _
  triangle x y z := by
    rw [distance_eq_upperCoordinates x.val z.val x.property.1 z.property.1
      x.property.2.1 z.property.2.1,
      distance_eq_upperCoordinates x.val y.val x.property.1 y.property.1
      x.property.2.1 y.property.2.1,
      distance_eq_upperCoordinates y.val z.val y.property.1 z.property.1
      y.property.2.1 z.property.2.1]
    exact CutEuclidean.distanceData.triangle _ _ _

end PHI1ACFree.SourceEuclidean
