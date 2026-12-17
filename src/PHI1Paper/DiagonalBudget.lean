module
public import PHI1Paper.CatalogGrid
@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1.Hausdorff
open Set BracketedReal ExtendedCutIntegral
open PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational

private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2500) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2500) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2500) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2500) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H

open PHI1ACFree PHI1Paper.Specialize
set_option maxHeartbeats 1300000
variable (em : ∀ P : Prop, P ∨ ¬P)
variable {X : Type} {d : DistanceData C X} {a b x y z w : X}

open CutEuclidean PHI1Paper.FiniteCoordinateCompactness
variable {n : ℕ} {p : X} {f : Tangent n → X}


open SquareIndexing Lee.Constructive.CountableCoding
open PHI1Paper.CutUniqueValue
variable {q : X} {c s t L : C}

theorem prefix_le {f g : ℕ → C} (h : ∀ i, f i≤g i) (k : ℕ) :
    partialSum f k ≤ partialSum g k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact BracketedReal.add_le_add ih (h k)

theorem prefix_add (f g : ℕ → C) (k : ℕ) :
    partialSum (fun i => f i+g i) k=partialSum f k+partialSum g k := by
  induction k with
  | zero => exact (_root_.zero_add _).symm
  | succ k ih =>  
    change partialSum (fun i => f i+g i) k + (f k + g k) =
      (partialSum f k+f k)+(partialSum g k+g k)
    rw [ih,add_add_add_comm]

theorem prefix_zero (k : ℕ) : partialSum (fun _ => (0:C)) k=0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [partialSum,ih,_root_.add_zero]

theorem prefix_mark (i k : ℕ) (u : C) :
    partialSum (fun j => if j=i then u else 0) k=if i<k then u else 0 := by
  induction k with
  | zero => rw [if_neg (Nat.not_lt_zero i)];rfl
  | succ k ih =>
    rw [partialSum,ih]
    by_cases h : k=i
    · subst k
      rw [if_neg (Nat.lt_irrefl _),if_pos rfl,if_pos (Nat.lt_succ_self _),_root_.zero_add]
    · have e : i<k+1 ↔ i<k :=
        ⟨fun g => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ g) (Ne.symm h),Nat.lt_succ_of_lt⟩
      simp only [if_neg h,_root_.add_zero,e]

def rectangle (M : ℕ → ℕ → C) (k : ℕ) : C :=
  partialSum (fun i => partialSum (M i) k) k

theorem rectangle_add (M N : ℕ → ℕ → C) (k : ℕ) :
    rectangle (fun i j => M i j+N i j) k=rectangle M k+rectangle N k := by
  unfold rectangle
  simp only [prefix_add]

theorem rectangle_point (M : ℕ → ℕ → C) {l k : ℕ} (h : l<k) :
    rectangle (fun i j => if pair i j=l then M i j else 0) k =
      M (unpair l).1 (unpair l).2 := by
  obtain ⟨a,b,t⟩ : ∃ a b, l=pair a b := ⟨_,_,(pair_unpair l).symm⟩
  subst l
  have ab : a+b≤triangular (a+b) := by
    generalize a+b=u
    cases u with
    | zero => exact Nat.zero_le _
    | succ u => rw [triangular_succ];exact Nat.succ_le_succ (Nat.le_add_left _ _)
  have ak : a<k := lt_of_le_of_lt ((Nat.le_add_right a b).trans (ab.trans (Nat.le_add_right _ _))) h
  have bk : b<k := lt_of_le_of_lt (right_le_pair a b) h
  have e : (fun i j => if pair i j=pair a b then M i j else 0) =
      fun i j => if i=a then (if j=b then M a b else 0) else 0 := by
    funext i j
    by_cases hi : i=a
    · subst i
      by_cases hj : j=b
      · subst j;rw [if_pos rfl,if_pos rfl,if_pos rfl]
      rw [if_neg (fun p => hj (pair_eq_pair.mp p).2),if_pos rfl,if_neg hj]
    rw [if_neg (fun p => hi (pair_eq_pair.mp p).1),if_neg hi]
  rw [e,unpair_pair]
  unfold rectangle
  have row (i : ℕ) : partialSum (fun j => if i=a then (if j=b then M a b else 0) else 0) k =
      if i=a then M a b else 0 := by
    by_cases hi : i=a
    · simp only [if_pos hi,prefix_mark,if_pos bk]
    simp only [if_neg hi,prefix_zero]
  simp only [row,prefix_mark,if_pos ak]

theorem prefix_diagonal (M : ℕ → ℕ → C) (p : ∀ i j, 0≤M i j) (k : ℕ) :
    partialSum (fun l => M (unpair l).1 (unpair l).2) k ≤ rectangle M k := by
  let T (l i j : ℕ) := if pair i j<l then M i j else 0
  have eq (l : ℕ) (h : l≤k) :
      partialSum (fun l => M (unpair l).1 (unpair l).2) l=rectangle (T l) k := by
    induction l with
    | zero => simp only [T,Nat.not_lt_zero,if_false,rectangle,prefix_zero];rfl
    | succ l ih =>
      have e : T (l+1) = fun i j => T l i j+(if pair i j=l then M i j else 0) := by
        funext i j
        unfold T
        by_cases v : pair i j=l
        · rw [if_pos v,if_neg (by rw [v];exact Nat.lt_irrefl _ : ¬pair i j<l),if_pos (by rw [v];exact Nat.lt_succ_self _ : pair i j<l+1),_root_.zero_add]
        have w : pair i j<l+1 ↔ pair i j<l :=
          ⟨fun g => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ g) v,Nat.lt_succ_of_lt⟩
        simp only [if_neg v,w,_root_.add_zero]
      rw [partialSum,ih (Nat.le_of_succ_le h),e,rectangle_add,rectangle_point M h]
  rw [eq k le_rfl]
  refine prefix_le (fun i => prefix_le (fun j => ?_) k) k
  unfold T
  by_cases h : pair i j < k
  · rw [if_pos h]
  rw [if_neg h];exact p i j

include em in
theorem disjoint_allocations {b : C} (hb : 0<b) :
    ∃ B : ℕ → C, (∀ i, 0<B i) ∧ ∀ k, partialSum B k ≤ b := by
  obtain ⟨h,ph,hh⟩ := UniformSimpleApproximation.exists_rational_half
    ConstructiveRational.zero_lt_fraction_one
  let t : C := ofBase h
  have pt : 0<t := positive_gap ph
  have et : t+t=1 := by rw [show t=ofBase h from rfl,←ofBase_add,hh];exact map_one (ofBaseRingHom : Q →+* C)
  let B (i : ℕ) := b*t^(i+1)
  have pos (i : ℕ) : 0<B i := CutScalars.product_positive em _ _ hb (cost_pos em _ pt)
  have eq (k : ℕ) : partialSum B k + b*t^k = b := by
    induction k with
    | zero => rw [partialSum,pow_zero,mul_one,_root_.zero_add]
    | succ k ih =>
      rw [partialSum,_root_.add_assoc]
      change partialSum B k + (b*t^(k+1)+b*t^(k+1))=b
      rw [pow_succ,←mul_add,←mul_add,et,mul_one]
      exact ih
  exact ⟨B,pos,fun k => (le_add_of_nonneg_right
    (CutScalars.product_positive em _ _ hb (cost_pos em k pt)).le).trans_eq (eq k)⟩


end PhiMeans.ChoiceFree.PHI1.Hausdorff
