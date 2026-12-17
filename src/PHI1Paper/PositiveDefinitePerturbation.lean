module

public import PHI1Paper.Native.Geometry.ChoiceFreeCutMetricMatrix
public import PHI1Paper.FiniteCutContinuity
public import PHI1Paper.PositiveDefiniteFullRank
public import PHI1ACFree.IndexedCompletion

@[expose] public section

/-! # Positive rational perturbations of a strictly positive finite Gram matrix

Schur elimination supplies the inverse matrix.  The dual coordinate vectors
and finite Gram Cauchy--Schwarz give a quantitative coercivity bound.  An
absolute-entry bound then controls every finite symmetric perturbation.
-/

namespace PHI1Paper.PositiveDefinitePerturbation

open PhiMeans.ChoiceFree PHI1ACFree BracketedReal
open PHI1Choice.FiniteGram PSDGram MaskAlgebra
open PHI1Equivariance.PermutationRepresentation

local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
local instance : IsOrderedRing C := CutScalars.orderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

theorem finSum_mono {m : ℕ} (f g : Fin m → C) (h : ∀ i, f i≤g i) :
    finSum f≤finSum g := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    exact BracketedReal.add_le_add (h 0)
      (ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ))

theorem finSum_nonnegative {m : ℕ} (f : Fin m → C) (h : ∀ i, 0≤f i) :
    0≤finSum f := by
  have hh := finSum_mono (fun _ => 0) f h
  rwa [finSum_zero] at hh

theorem finSum_mul_right {m : ℕ} (f : Fin m → C) (c : C) :
    finSum (fun i => f i*c)=finSum f*c := by
  induction m with
  | zero => exact (zero_mul c).symm
  | succ m ih =>
    change f 0*c+finSum (fun i : Fin m => f i.succ*c)=_
    rw [ih]
    exact (add_mul _ _ _).symm

theorem abs_finSum_le {m : ℕ} (f : Fin m → C) :
    cutAbs (finSum f)≤finSum (fun i => cutAbs (f i)) := by
  induction m with
  | zero => exact ((cutAbs_eq_zero_iff (0 : C)).mpr rfl).le
  | succ m ih =>
    exact (cutAbs_add_le _ _).trans
      (BracketedReal.add_le_add le_rfl (ih (fun i => f i.succ)))

theorem coordinate_square_le_dot {m : ℕ} (a : Fin m → C) (i : Fin m) :
    a i*a i≤dot a a := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact le_add_of_nonneg_right (CutEuclideanGram.dot_self_nonnegative _)
    · exact (ih (fun k => a k.succ) j).trans
        (le_add_of_nonneg_left (BracketedReal.cutMul_self_nonneg (a 0)))

theorem coordinate_abs_le_norm {m : ℕ} (a : Fin m → C) (i : Fin m) :
    cutAbs (a i)≤CutEuclidean.norm a := by
  apply BracketedReal.le_of_cutMul_self_le_cutMul_self (CutEuclidean.norm_nonnegative a)
  rw [BracketedReal.cutAbs_mul_self,CutEuclidean.norm_mul_self]
  change a i*a i≤CutEuclidean.dot a a
  rw [CutEuclideanGram.native_dot_eq_recursive]
  exact coordinate_square_le_dot a i

theorem coordinate_product_abs_le_dot {m : ℕ} (a : Fin m → C) (i j : Fin m) :
    cutAbs (a i*a j)≤dot a a := by
  calc
    _ ≤ cutAbs (a i)*cutAbs (a j) := cutAbs_mul_le _ _
    _ ≤ CutEuclidean.norm a*CutEuclidean.norm a :=
      mul_le_mul (coordinate_abs_le_norm a i) (coordinate_abs_le_norm a j)
        (cutAbs_nonneg _) (CutEuclidean.norm_nonnegative a)
    _ = dot a a := (CutEuclidean.norm_mul_self a).trans
      (CutEuclideanGram.native_dot_eq_recursive a a)

theorem dot_cauchy_squared {m : ℕ} (a b : Fin m → C) :
    dot a b*dot a b≤dot a a*dot b b := by
  have h := CutEuclidean.abs_dot_le_norm_mul a b
  have hs := mul_le_mul h h (cutAbs_nonneg _)
    (mul_nonneg (CutEuclidean.norm_nonnegative a) (CutEuclidean.norm_nonnegative b))
  rw [BracketedReal.cutAbs_mul_self,CutEuclideanGram.native_dot_eq_recursive] at hs
  calc
    _ ≤ (CutEuclidean.norm a*CutEuclidean.norm b)*
        (CutEuclidean.norm a*CutEuclidean.norm b) := hs
    _ = (CutEuclidean.norm a*CutEuclidean.norm a)*
        (CutEuclidean.norm b*CutEuclidean.norm b) := by ring
    _ = _ := by
      rw [CutEuclidean.norm_mul_self,CutEuclidean.norm_mul_self]
      exact congrArg₂ (·*·) (CutEuclideanGram.native_dot_eq_recursive a a)
        (CutEuclideanGram.native_dot_eq_recursive b b)

theorem form_cauchy_squared (em : ∀ P : Prop, P ∨ ¬P) {m : ℕ}
    (M : Fin m → Fin m → C) (hM : PositiveSemidefinite M) (a b : Fin m → C) :
    form M a b*form M a b≤form M a a*form M b b := by
  obtain ⟨v,hv⟩ := CutCoordinates.exists_gram_factor em M hM
  rw [CutCoordinates.form_eq_coordinate_pairing M v hv,
    CutCoordinates.form_eq_coordinate_pairing M v hv,
    CutCoordinates.form_eq_coordinate_pairing M v hv]
  exact dot_cauchy_squared _ _

theorem form_eq_native_quadratic {m : ℕ} (M : Fin m → Fin m → C) (a : Fin m → C) :
    form M a a=CutEuclidean.dot a (CutEuclidean.matrixMap M a) := by
  rw [form_nested,CutEuclideanGram.native_dot_eq_recursive]
  apply congrArg (dot a)
  funext i
  exact (CutEuclideanGram.native_dot_eq_recursive (M i) a).symm

theorem native_positive_of_strict (em : ∀ P : Prop, P ∨ ¬P) {m : ℕ}
    (M : Fin m → Fin m → C) (hM : ∀ a, a≠0 → 0<form M a a) :
    CutEuclidean.IsPositiveDefiniteMatrix M := by
  intro a ha
  have hne : a≠0 := by
    intro he
    obtain ⟨i,r,hr,hi⟩ := ha
    have haz : cutAbs (a i)=0 := by
      rw [he,Pi.zero_apply]
      exact (cutAbs_eq_zero_iff (0 : C)).mpr rfl
    rw [haz] at hi
    exact (not_lt_of_ge hr.le) hi
  have hp := CutScalars.positive_lower_of_pos em (hM a hne)
  rwa [form_eq_native_quadratic] at hp

theorem combine_rows_eq_native_matrix {m : ℕ}
    (M : Fin m → Fin m → C) (hM : Symmetric M) (a : Fin m → C) :
    combine M a=CutEuclidean.matrixMap M a := by
  funext i
  rw [combine_apply]
  change dot a (fun j => M j i)=CutEuclidean.dot (M i) a
  rw [CutEuclideanGram.native_dot_eq_recursive,dot_comm (M i) a]
  apply congrArg (dot a)
  funext j
  exact hM j i

/-- A nonnegative finite constant bounds squared coordinate norm by the quadratic form.
The inverse and its dual coordinate family are supplied by explicit Schur elimination. -/
theorem exists_coercivity_bound (em : ∀ P : Prop, P ∨ ¬P) {m : ℕ}
    (M : Fin m → Fin m → C) (hs : Symmetric M)
    (hp : ∀ a, a≠0 → 0<form M a a) :
    ∃ D : C, 0≤D ∧ ∀ a, dot a a≤D*form M a a := by
  have hPSD : PositiveSemidefinite M := by
    refine ⟨hs,?_⟩
    intro a
    rcases em (a=0) with ha | ha
    · rw [ha,form_zero_left]
    · exact (hp a ha).le
  let E := CutEuclidean.positiveDefiniteMatrixEquiv M hs (native_positive_of_strict em M hp)
  let u : Fin m → Fin m → C := fun i => E.symm (unitCoefficient i)
  have hdual (i : Fin m) (a : Fin m → C) : form M (u i) a=a i := by
    rw [form,combine_rows_eq_native_matrix M hs]
    have he : CutEuclidean.matrixMap M (u i)=unitCoefficient i := E.apply_symm_apply _
    rw [he,dot_unit_left]
  let D := finSum (fun i => form M (u i) (u i))
  refine ⟨D,finSum_nonnegative _ (fun i => hPSD.2 (u i)),?_⟩
  intro a
  have h (i : Fin m) : a i*a i≤form M (u i) (u i)*form M a a := by
    have hh := form_cauchy_squared em M hPSD (u i) a
    rwa [hdual] at hh
  rw [IndexedCompletion.dot_eq_finSum]
  calc
    _ ≤ finSum (fun i => form M (u i) (u i)*form M a a) := finSum_mono _ _ h
    _ = _ := finSum_mul_right _ _

theorem form_finSum {m : ℕ} (M : Fin m → Fin m → C) (a : Fin m → C) :
    form M a a=finSum (fun i => finSum (fun j => M i j*(a i*a j))) := by
  rw [form_nested,IndexedCompletion.dot_eq_finSum]
  apply congrArg finSum
  funext i
  rw [IndexedCompletion.dot_eq_finSum,← finSum_mul_left]
  apply congrArg finSum
  funext j
  ring

def entryBound {m : ℕ} (M : Fin m → Fin m → C) : C :=
  finSum (fun i => finSum (fun j => cutAbs (M i j)))

theorem entryBound_nonnegative {m : ℕ} (M : Fin m → Fin m → C) :
    0≤entryBound M := finSum_nonnegative _
      (fun i => finSum_nonnegative _ (fun j => cutAbs_nonneg _))

theorem form_abs_le_entryBound {m : ℕ} (M : Fin m → Fin m → C) (a : Fin m → C) :
    cutAbs (form M a a)≤entryBound M*dot a a := by
  rw [form_finSum]
  calc
    _ ≤ finSum (fun i => cutAbs (finSum (fun j => M i j*(a i*a j)))) := abs_finSum_le _
    _ ≤ finSum (fun i => finSum (fun j => cutAbs (M i j*(a i*a j)))) :=
      finSum_mono _ _ (fun i => abs_finSum_le _)
    _ ≤ finSum (fun i => finSum (fun j => cutAbs (M i j)*dot a a)) := by
      apply finSum_mono
      intro i
      apply finSum_mono
      intro j
      exact (cutAbs_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (coordinate_product_abs_le_dot a i j) (cutAbs_nonneg _))
    _ = _ := by
      have hh (i : Fin m) := finSum_mul_right (fun j => cutAbs (M i j)) (dot a a)
      rw [show (fun i => finSum (fun j => cutAbs (M i j)*dot a a))=
        (fun i => finSum (fun j => cutAbs (M i j))*dot a a) from funext hh,
        finSum_mul_right]
      rfl

theorem form_perturb {m : ℕ} (M B : Fin m → Fin m → C) (δ : C) (a : Fin m → C) :
    form (fun i j => M i j+δ*B i j) a a=form M a a+δ*form B a a := by
  rw [form_finSum,form_finSum,form_finSum]
  have hi (i : Fin m) : finSum (fun j => (M i j+δ*B i j)*(a i*a j))=
      finSum (fun j => M i j*(a i*a j))+δ*finSum (fun j => B i j*(a i*a j)) := by
    rw [← finSum_mul_left,← finSum_add]
    apply congrArg finSum
    funext j
    ring
  rw [show (fun i => finSum (fun j => (M i j+δ*B i j)*(a i*a j)))=
      (fun i => finSum (fun j => M i j*(a i*a j))+δ*finSum (fun j => B i j*(a i*a j)))
      from funext hi,finSum_add,finSum_mul_left]

theorem ofBase_positive {r : Q} (hr : 0<r) : 0<q r :=
  lt_of_le_of_ne (ofBase_le_iff.mpr hr.le) (fun h => hr.ne (ofBase_injective h))

/-- Every fixed finite perturbation admits an actual positive rational scale.
This conclusion includes the scale and strict positivity for every nonzero vector. -/
theorem exists_positive_rational_perturbation
    (em : ∀ P : Prop, P ∨ ¬P) {m : ℕ}
    (M : Fin m → Fin m → C) (hs : Symmetric M)
    (hp : ∀ a, a≠0 → 0<form M a a) (B : Fin m → Fin m → C) :
    ∃ δ : Q, 0<δ ∧ ∀ a, a≠0 →
      0<form (fun i j => M i j+q δ*B i j) a a := by
  obtain ⟨D,hD,hcoercive⟩ := exists_coercivity_bound em M hs hp
  obtain ⟨η,hη,hηη⟩ := UniformSimpleApproximation.exists_rational_half
    ConstructiveRational.zero_lt_fraction_one
  obtain ⟨δ,hδ,hSmall⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance
    (entryBound B*D) hη
  have hδc : 0<q δ := ofBase_positive hδ
  have hηc : 0<q η := ofBase_positive hη
  have hhalf : q η+q η=1 := by rw [← ofBase_add,hηη]; rfl
  have hsmall : q δ*(entryBound B*D)≤q η := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (le_cutAbs _) hδc.le).trans hSmall
  refine ⟨δ,hδ,?_⟩
  intro a ha
  have hF : 0<form M a a := hp a ha
  have hbound : cutAbs (form B a a)≤(entryBound B*D)*form M a a := by
    calc
      _ ≤ entryBound B*dot a a := form_abs_le_entryBound B a
      _ ≤ entryBound B*(D*form M a a) :=
        mul_le_mul_of_nonneg_left (hcoercive a) (entryBound_nonnegative B)
      _ = _ := by ring
  have hneg : -form B a a≤(entryBound B*D)*form M a a := by
    have hh := le_cutAbs (-form B a a)
    rw [cutAbs_neg] at hh
    exact hh.trans hbound
  have hscaled : q δ*(-form B a a)≤q η*form M a a := by
    calc
      _ ≤ q δ*((entryBound B*D)*form M a a) := mul_le_mul_of_nonneg_left hneg hδc.le
      _ = (q δ*(entryBound B*D))*form M a a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall hF.le
  have hsum : 0≤q η*form M a a+q δ*form B a a := by
    calc
      0=q δ*(-form B a a)+q δ*form B a a := by ring
      _ ≤ _ := BracketedReal.add_le_add hscaled le_rfl
  have hlow : q η*form M a a≤form M a a+q δ*form B a a := by
    calc
      _ ≤ q η*form M a a+(q η*form M a a+q δ*form B a a) := le_add_of_nonneg_right hsum
      _ = (q η+q η)*form M a a+q δ*form B a a := by ring
      _ = _ := by rw [hhalf,one_mul]
  rw [form_perturb]
  exact (CutScalars.product_positive em _ _ hηc hF).trans_le hlow

end PHI1Paper.PositiveDefinitePerturbation
