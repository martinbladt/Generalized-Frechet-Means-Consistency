module
public import PHI1Paper.MetricDifferential
public import PHI1Paper.Native.Geometry.ChoiceFreeCutRationalGrid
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


def Cells (d : DistanceData C X) (r : C) (U : List (Set X)) :=
  ∀ u ∈ U, ∀ x∈u, ∀ y∈u, d.dist x y≤r

def Covers (E : Set X) (U : List (Set X)) :=
  ∀ x∈E, ∃ u∈U, x∈u

theorem scalar_mono {i j : ℕ} (h : i≤j) : (i:C)≤(j:C) := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [Nat.cast_succ];exact ih.trans (le_add_of_nonneg_right CutAtomCompletion.one_positive.le)

theorem power_bound {x y : C} (a : 0≤x) (b : x≤y) (n : ℕ) :
    0≤x^n ∧ x^n≤y^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact ⟨CutAtomCompletion.one_positive.le,le_rfl⟩
  | succ k h =>
    rw [pow_succ,pow_succ]
    exact ⟨mul_nonneg h.1 a,mul_le_mul h.2 b a (h.1.trans h.2)⟩

theorem finite_partial (m : ℕ) (u : C) (k : ℕ) :
    partialSum (fun i => if decide (i<m) then u else 0) k = ((min k m : ℕ) : C)*u := by
  induction k with
  | zero => rw [partialSum,Nat.zero_min,Nat.cast_zero,zero_mul]
  | succ k ih =>
    rw [partialSum,ih]
    by_cases h : k<m
    · rw [if_pos (decide_eq_true h),min_eq_left h.le,min_eq_left h,Nat.cast_succ,add_mul,one_mul]
    · have l := Nat.le_of_not_lt h
      rw [if_neg (fun e => h (of_decide_eq_true e)),min_eq_right l,
        min_eq_right (Nat.le.step l),_root_.add_zero]

theorem finite_budget {U : List (Set X)} {r δ c : C} {E : Set X}
    (a : Covers E U) (b : Cells d r U) (p : 0≤r) (g : r≤δ) (hc : 0≤c) :
    Budget d n c E δ ((U.length:C)*(c*r^n)) := by
  let V := fun i : ℕ => if e : i<U.length then U[i] else (∅ : Set X)
  refine ⟨V,fun _ => r,fun i => decide (i<U.length),?_,fun _ => ⟨p,g⟩,?_,?_⟩
  · intro x hx
    obtain ⟨u,l,y⟩ := a x hx
    obtain ⟨i,hi,e⟩ := List.getElem_of_mem l
    exact ⟨i,decide_eq_true hi,by simp only [V,dif_pos hi,e];exact y⟩
  · intro i x hx
    by_cases h : i<U.length
    · rw [show V i=U[i] by simp only [V,dif_pos h]] at hx ⊢
      exact b _ (List.getElem_mem h) x hx
    · simp only [V,dif_neg h] at hx
      exact False.elim hx
  · intro k
    rw [finite_partial]
    exact mul_le_mul_of_nonneg_right (scalar_mono (min_le_right _ _))
      (mul_nonneg hc (power_bound p le_rfl n).1)

end PhiMeans.ChoiceFree.PHI1.Hausdorff
