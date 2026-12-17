module

public import PHI1Paper.StructuredGramBounds

@[expose] public section

/-! # Constant-row rigidity for structured native Gram families -/

namespace PHI1Paper.StructuredGramRigidity

open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Choice.FiniteGram PSDGram MaskAlgebra
open StructuredGramBounds PositiveDefiniteFullRank

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

theorem finSum_ones (m : ℕ) : finSum (fun _ : Fin m => (1 : CutReal))=(m : CutReal) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change 1+finSum (fun _ : Fin m => (1 : CutReal))=((m+1 : ℕ) : CutReal)
    rw [ih,Nat.cast_add,Nat.cast_one]
    exact add_comm _ _

theorem form_ones_of_constant_rows {m : ℕ} (M : Fin m → Fin m → CutReal)
    (rho : CutReal) (hrow : ∀ i, dot (M i) (fun _ => 1)=rho)
    (a : Fin m → CutReal) : form M a (fun _ => 1)=rho*finSum a := by
  rw [form_nested]
  have he : (fun i => dot (M i) (fun _ => 1))=(fun _ => rho) := funext hrow
  rw [he,dot_constant_right]

theorem constant_row_sum_nonnegative (em : ∀ P : Prop, P ∨ ¬P)
    {m q : ℕ} (hm : 0<m) (w : Fin m → Fin q → CutReal)
    (rho : CutReal) (hrow : ∀ i, dot (gram w i) (fun _ => 1)=rho) : 0≤rho := by
  have hnonneg : 0≤form (gram w) (fun _ => 1) (fun _ => 1) :=
    (CutEuclideanGram.positiveSemidefinite_of_factor (gram w) w (fun _ _ => rfl)).2 _
  rw [form_ones_of_constant_rows (gram w) rho hrow,finSum_ones] at hnonneg
  have hinv : (m : CutReal)*NormalizedCompletion.natInverse m=1 :=
    NormalizedCompletion.natInverse_cancel hm
  have hh := mul_nonneg hnonneg (NormalizedCompletion.natInverse_positive hm).le
  rw [mul_assoc,hinv,mul_one] at hh
  exact hh

theorem zero_sum_of_zero_combination (em : ∀ P : Prop, P ∨ ¬P)
    {m q : ℕ} (w : Fin m → Fin q → CutReal) (rho : CutReal)
    (hrho : 0<rho) (hrow : ∀ i, dot (gram w i) (fun _ => 1)=rho)
    (a : Fin m → CutReal) (ha : combine w a=0) : finSum a=0 := by
  have hz : form (gram w) a (fun _ => 1)=0 := by
    rw [CutCoordinates.form_eq_coordinate_pairing (gram w) w (fun _ _ => rfl),ha,dot_zero_left]
  rw [form_ones_of_constant_rows (gram w) rho hrow] at hz
  obtain ⟨t,ht⟩ := SharpGramFactor.cut_inverse_witness em rho hrho.ne'
  have h := congrArg (fun z : CutReal => t*z) hz
  simpa only [← mul_assoc,ht,one_mul,mul_zero] using h

theorem positive_rows_strict_positive (em : ∀ P : Prop, P ∨ ¬P)
    {m q k : ℕ} (w : Fin m → Fin q → CutReal) (z : Fin m → Fin k → CutReal)
    (lam delta constant rho : CutReal)
    (h : ∀ i j, gram w i j=structured z lam delta constant i j)
    (hlam : 0<lam) (hdelta : 0≤delta) (hrho : 0<rho)
    (hrow : ∀ i, dot (gram w i) (fun _ => 1)=rho)
    (a : Fin m → CutReal) (ha : a≠0) : 0<form (gram w) a a := by
  have hn : 0≤form (gram w) a a :=
    (CutEuclideanGram.positiveSemidefinite_of_factor (gram w) w (fun _ _ => rfl)).2 a
  apply lt_of_le_of_ne hn
  intro he
  have hcomb : combine w a=0 := by
    apply (CutEuclideanGram.dot_self_zero_iff _).mp
    exact (CutCoordinates.form_eq_coordinate_pairing (gram w) w (fun _ _ => rfl) a a).symm.trans he.symm
  have hsum := zero_sum_of_zero_combination em w rho hrho hrow a hcomb
  have hmatrix : gram w=structured z lam delta constant := funext (fun i => funext (h i))
  have hform : form (gram w) a a=
      lam*dot a a+delta*dot (combine z a) (combine z a) := by
    rw [hmatrix,structured_form,hsum]
    simp only [mul_zero,add_zero]
  have hp : 0<lam*dot a a :=
    CutScalars.product_positive em _ _ hlam (dot_positive_of_ne_zero a ha)
  have hpn := add_pos_of_pos_of_nonneg hp
    (mul_nonneg hdelta (CutEuclideanGram.dot_self_nonnegative (combine z a)))
  rw [← hform,← he] at hpn
  exact lt_irrefl _ hpn

theorem positive_row_sum_dimension (em : ∀ P : Prop, P ∨ ¬P)
    {m q k : ℕ} (w : Fin m → Fin q → CutReal) (z : Fin m → Fin k → CutReal)
    (lam delta constant rho : CutReal)
    (h : ∀ i j, gram w i j=structured z lam delta constant i j)
    (hlam : 0<lam) (hdelta : 0≤delta) (hrho : 0<rho)
    (hrow : ∀ i, dot (gram w i) (fun _ => 1)=rho) : m≤q := by
  apply (positiveDefinite_factor_dimension_iff em (gram w) (fun _ _ => dot_comm _ _)
    (positive_rows_strict_positive em w z lam delta constant rho h hlam hdelta hrho hrow)).mp
  exact ⟨w,fun _ _ => rfl⟩

theorem row_sum_eq_zero_of_dimension_lt (em : ∀ P : Prop, P ∨ ¬P)
    {m q k : ℕ} (hm : 0<m) (w : Fin m → Fin q → CutReal)
    (z : Fin m → Fin k → CutReal) (lam delta constant rho : CutReal)
    (h : ∀ i j, gram w i j=structured z lam delta constant i j)
    (hlam : 0<lam) (hdelta : 0≤delta)
    (hrow : ∀ i, dot (gram w i) (fun _ => 1)=rho) (hq : q<m) : rho=0 := by
  rcases em (rho=0) with hz | hz
  · exact hz
  · have hrho : 0<rho := lt_of_le_of_ne
      (constant_row_sum_nonnegative em hm w rho hrow) (Ne.symm hz)
    exact False.elim (Nat.not_le_of_lt hq
      (positive_row_sum_dimension em w z lam delta constant rho h hlam hdelta hrho hrow))

end PHI1Paper.StructuredGramRigidity
