module

public import PHI1Paper.PositiveDefiniteFullRank
public import PHI1Paper.FiniteOrthogonalCongruence

@[expose] public section

/-! # Choice-free rank bounds for structured Gram matrices

The finite identity/Gram/constant decomposition underlying the symmetric
pair-ray bound is handled in literal coordinate spaces. Passing to the
differences from index zero removes the constant term. Their quadratic
form is strictly positive and the exact algebraic rank theorem supplies
the target-dimension lower bound, without an eigenbasis or finrank API.
-/

namespace PHI1Paper.StructuredGramBounds

open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Choice.FiniteGram PSDGram MaskAlgebra
open PHI1Equivariance.PermutationRepresentation
open FiniteCoordinateSpan FiniteOrthogonalCongruence PositiveDefiniteFullRank
open ConeAxis

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

theorem dot_constant_left {m : ℕ} (a : Fin m → CutReal) (c : CutReal) :
    dot (fun _ => c) a=c*finSum a := by
  induction m with
  | zero => exact (mul_zero c).symm
  | succ m ih =>
    change c*a 0+dot (fun _ : Fin m => c) (fun i => a i.succ)=
      c*(a 0+finSum (fun i => a i.succ))
    rw [ih,mul_add]

theorem dot_constant_right {m : ℕ} (a : Fin m → CutReal) (c : CutReal) :
    dot a (fun _ => c)=c*finSum a := by
  rw [dot_comm,dot_constant_left]

theorem dot_scale_right_explicit {m : ℕ} (a b : Fin m → CutReal) (c : CutReal) :
    dot a (fun i => c*b i)=c*dot a b := by
  rw [dot_comm,dot_scale_left,dot_comm b a]

def structured {m k : ℕ} (z : Fin m → Fin k → CutReal)
    (lam delta constant : CutReal) : Fin m → Fin m → CutReal := fun i j =>
  lam*(if i=j then 1 else 0)+delta*dot (z i) (z j)+constant

theorem structured_symmetric {m k : ℕ} (z : Fin m → Fin k → CutReal)
    (lam delta constant : CutReal) : Symmetric (structured z lam delta constant) := by
  intro i j
  unfold structured
  rw [dot_comm (z i) (z j)]
  by_cases h : i=j
  · subst j; rfl
  · rw [if_neg h,if_neg (Ne.symm h)]

theorem structured_row_dot {m k : ℕ} (z : Fin m → Fin k → CutReal)
    (lam delta constant : CutReal) (b : Fin m → CutReal) (i : Fin m) :
    dot (structured z lam delta constant i) b=
      lam*b i+delta*dot (z i) (combine z b)+constant*finSum b := by
  have he : structured z lam delta constant i=
      (fun j => lam*(unitCoefficient i : Fin m → CutReal) j)+
        (fun j => delta*dot (z i) (z j))+(fun _ => constant) := by
    funext j
    unfold structured unitCoefficient
    simp only [Pi.add_apply]
    by_cases h : i=j
    · subst j; rfl
    · rw [if_neg h,if_neg (Ne.symm h)]
  rw [he,dot_add_left,dot_add_left,dot_scale_left,dot_scale_left,
    dot_unit_left,dot_constant_left,dot_combine_right,dot_comm b]

theorem structured_form {m k : ℕ} (z : Fin m → Fin k → CutReal)
    (lam delta constant : CutReal) (a b : Fin m → CutReal) :
    form (structured z lam delta constant) a b=
      lam*dot a b+delta*dot (combine z a) (combine z b)+
        constant*(finSum a)*(finSum b) := by
  rw [form_nested]
  have he : (fun i => dot (structured z lam delta constant i) b)=
      (fun i => lam*b i)+(fun i => delta*dot (z i) (combine z b))+
        (fun _ => constant*finSum b) := funext (structured_row_dot z lam delta constant b)
  rw [he,dot_add_right,dot_add_right,dot_scale_right_explicit,dot_scale_right_explicit,
    dot_constant_right,dot_combine_left]
  ring

def differences {m q : ℕ} (w : Fin (m+1) → Fin q → CutReal) : Fin m → Fin q → CutReal :=
  fun i => w i.succ-w 0

theorem gram_differences {m q k : ℕ}
    (w : Fin (m+1) → Fin q → CutReal) (z : Fin (m+1) → Fin k → CutReal)
    (lam delta constant : CutReal)
    (h : ∀ i j, gram w i j=structured z lam delta constant i j) :
    gram (differences w)=structured (differences z) lam delta lam := by
  funext i j
  change dot (w i.succ-w 0) (w j.succ-w 0)=_
  rw [dot_sub_left_pi,dot_sub_right_pi,dot_sub_right_pi]
  change gram w i.succ j.succ-gram w i.succ 0-
    (gram w 0 j.succ-gram w 0 0)=_
  rw [h,h,h,h]
  unfold structured differences
  rw [dot_sub_left_pi,dot_sub_right_pi,dot_sub_right_pi]
  simp only [Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero j),↓reduceIte,Fin.succ_inj]
  ring

theorem dot_positive_of_ne_zero {m : ℕ} (a : Fin m → CutReal) (ha : a≠0) :
    0<dot a a :=
  lt_of_le_of_ne (CutEuclideanGram.dot_self_nonnegative a)
    (fun h => ha ((CutEuclideanGram.dot_self_zero_iff a).mp h.symm))

theorem differences_strict_positive {m q k : ℕ}
    (em : ∀ P : Prop, P ∨ ¬P)
    (w : Fin (m+1) → Fin q → CutReal) (z : Fin (m+1) → Fin k → CutReal)
    (lam delta constant : CutReal)
    (h : ∀ i j, gram w i j=structured z lam delta constant i j)
    (hlam : 0<lam) (hdelta : 0≤delta)
    (a : Fin m → CutReal) (ha : a≠0) :
    0<form (gram (differences w)) a a := by
  rw [gram_differences w z lam delta constant h,structured_form]
  have h1 : 0<lam*dot a a := CutScalars.product_positive em _ _ hlam (dot_positive_of_ne_zero a ha)
  have h2 : 0≤delta*dot (combine (differences z) a) (combine (differences z) a) :=
    mul_nonneg hdelta (CutEuclideanGram.dot_self_nonnegative _)
  have h3 : 0≤lam*finSum a*finSum a := by
    rw [mul_assoc]
    have hsq : 0≤finSum a*finSum a := by
      simpa only [dot,add_zero] using
        (CutEuclideanGram.dot_self_nonnegative (fun _ : Fin 1 => finSum a))
    exact mul_nonneg hlam.le hsq
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h1 h2) h3

theorem structured_dimension_lower_bound (em : ∀ P : Prop, P ∨ ¬P)
    {m q k : ℕ} (w : Fin (m+1) → Fin q → CutReal)
    (z : Fin (m+1) → Fin k → CutReal) (lam delta constant : CutReal)
    (h : ∀ i j, gram w i j=structured z lam delta constant i j)
    (hlam : 0<lam) (hdelta : 0≤delta) : m≤q := by
  apply (positiveDefinite_factor_dimension_iff em (gram (differences w))
    (fun _ _ => dot_comm _ _)
    (differences_strict_positive em w z lam delta constant h hlam hdelta)).mp
  exact ⟨differences w,fun _ _ => rfl⟩

end PHI1Paper.StructuredGramBounds
