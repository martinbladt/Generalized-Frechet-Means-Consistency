module

public import PHI1Paper.Native.ChoiceFreeIntegrableTruncation
@[expose] public section

/-! # Integrals of diagonal truncations

Restriction to an explicitly decidable measurable event preserves an L¹ representation.
A sufficiently late integer truncation has small integral of its absolute error.
-/

namespace PhiMeans.ChoiceFree

open Set BracketedReal

variable {X : Type*}

private local instance (priority := 2000) : IsOrderedRing ConstructiveRational :=
  BracketedReal.orderedRingOfStrictLinearOrder

private local instance : IsOrderedRing CutReal := FiniteMeasurablePartition.cutOrderedRing

/-- The restriction of a cut-valued function to an event with explicit membership decisions. -/
def cutEventRestrict (E : Set X) (dE : ∀ x, Decidable (x ∈ E)) (f : X → CutReal) (x : X) : CutReal :=
  @ite CutReal (x ∈ E) (dE x) (f x) 0

theorem cutEventRestrict_of_mem {E : Set X} (dE : ∀ x, Decidable (x ∈ E))
    (f : X → CutReal) {x : X} (hx : x ∈ E) : cutEventRestrict E dE f x = f x :=
  @if_pos _ (dE x) hx CutReal _ _

theorem cutEventRestrict_of_not_mem {E : Set X} (dE : ∀ x, Decidable (x ∈ E))
    (f : X → CutReal) {x : X} (hx : x ∉ E) : cutEventRestrict E dE f x = 0 :=
  @if_neg _ (dE x) hx CutReal _ _

theorem cutDistance_eventRestrict_le (E : Set X) (dE : ∀ x, Decidable (x ∈ E))
    (f g : X → CutReal) (x : X) :
    cutDistanceData.dist (cutEventRestrict E dE f x) (cutEventRestrict E dE g x) ≤
      cutDistanceData.dist (f x) (g x) := by
  cases dE x with
  | isTrue hx => rw [cutEventRestrict_of_mem _ _ hx, cutEventRestrict_of_mem _ _ hx]
  | isFalse hx =>
    rw [cutEventRestrict_of_not_mem _ _ hx, cutEventRestrict_of_not_mem _ _ hx,
      (cutDistanceData.eq_zero_iff _ _).mpr rfl]
    exact cutDistanceData.nonnegative _ _

variable [MeasurableSpace X]

namespace CutSimpleFunction

theorem restrict_measurable_cross (s : CutSimpleFunction X) (E : Set X) (hE : MeasurableSet E)
    (dE : ∀ x, Decidable (x ∈ E)) (i : Fin s.count) (j : Fin 2) :
    MeasurableSet (s.partition.cell i ∩ (indicator E hE dE 1).partition.cell j) :=
  FiniteMeasurablePartition.measurableSet_inter_of_stable (s.partition.measurable_cell i)
    ((indicator E hE dE 1).partition.measurable_cell j) (s.stable_cell i)
    ((indicator E hE dE 1).stable_cell j)

/-- Restrict a finite simple presentation to a decidable measurable event. -/
def restrict (s : CutSimpleFunction X) (E : Set X) (hE : MeasurableSet E)
    (dE : ∀ x, Decidable (x ∈ E)) : CutSimpleFunction X where
  count := s.count * 2
  partition := s.partition.joint (indicator E hE dE 1).partition (restrict_measurable_cross s E hE dE)
  coeff := fun i => s.coeff ((finProductEquiv s.count 2).symm i).1 *
    (indicator E hE dE 1).coeff ((finProductEquiv s.count 2).symm i).2
  toFun := cutEventRestrict E dE s.toFun
  represents := by
    intro i x hx
    let I := indicator E hE dE 1
    have hs := s.represents _ x hx.1
    have hi := I.represents _ x hx.2
    change cutEventRestrict E dE s.toFun x = s.coeff ((finProductEquiv s.count 2).symm i).1 *
      I.coeff ((finProductEquiv s.count 2).symm i).2
    rw [← hs, ← hi]
    cases dE x with
    | isTrue he =>
      have hie : I.toFun x = 1 := indicator_apply_mem _ _ _ _ he
      rw [cutEventRestrict_of_mem _ _ he, hie, mul_one]
    | isFalse he =>
      have hie : I.toFun x = 0 := indicator_apply_not_mem _ _ _ _ he
      rw [cutEventRestrict_of_not_mem _ _ he, hie, mul_zero]
  stable_cell := fun _i x hx =>
    ⟨s.stable_cell _ x (fun hn => hx (fun h => hn h.1)),
      (indicator E hE dE 1).stable_cell _ x (fun hn => hx (fun h => hn h.2))⟩

/-- Restriction contracts integrated absolute error. -/
theorem l1Distance_restrict_le (μ : CutMeasure X) (s t : CutSimpleFunction X)
    (E : Set X) (hE : MeasurableSet E) (dE : ∀ x, Decidable (x ∈ E)) :
    l1Distance μ (s.restrict E hE dE) (t.restrict E hE dE) ≤ l1Distance μ s t := by
  apply integral_mono μ
  intro x
  rw [pointwiseDistance_apply, pointwiseDistance_apply]
  exact cutDistance_eventRestrict_le E dE s.toFun t.toFun x

end CutSimpleFunction

private theorem cutAbs_of_nonneg {x : CutReal} (hx : 0 ≤ x) : cutAbs x = x := by
  have hn : -x ≤ 0 := by
    have h := BracketedReal.add_le_add (BracketedReal.le_refl (-x)) hx
    rwa [_root_.add_zero, neg_add_cancel] at h
  have hpart : posPart (-x) = 0 := by
    apply BracketedReal.le_antisymm _ (posPart_nonneg _)
    exact posPart_le_iff.mpr ⟨hn, BracketedReal.le_refl _⟩
  rw [cutAbs, posPart_of_nonneg hx, hpart, _root_.add_zero]

namespace SimpleL1Representation

variable {μ : CutMeasure X} {f g : X → CutReal}

/-- Pointwise equality of target functions preserves the represented integral. -/
theorem integral_congr_target (A : SimpleL1Representation μ f) (B : SimpleL1Representation μ g)
    (h : ∀ x, f x = g x) : A.integral = B.integral := by
  have he := funext h
  subst g
  exact A.integral_unique B

/-- Restriction to an explicitly decidable measurable event preserves integrability. -/
def restrict (A : SimpleL1Representation μ f) (E : Set X) (hE : MeasurableSet E)
    (dE : ∀ x, Decidable (x ∈ E)) : SimpleL1Representation μ (cutEventRestrict E dE f) where
  approximation :=
    { step := fun n => (A.approximation.step n).restrict E hE dE
      cauchy := by
        intro ε hε
        obtain ⟨N, hN⟩ := A.approximation.cauchy ε hε
        exact ⟨N, fun m hm n hn => (CutSimpleFunction.l1Distance_restrict_le _ _ _ E hE dE).trans
          (hN m hm n hn)⟩ }
  approaches := by
    intro ε hε η hη
    obtain ⟨N, hN⟩ := A.approaches ε hε η hη
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨F, hF, dF, hηF, hεF⟩ := hN n hn
    exact ⟨F, hF, dF, hηF, fun x hx =>
      (cutDistance_eventRestrict_le E dE _ _ x).trans (hεF x hx)⟩

/-- The integral of a represented nonnegative function is nonnegative. -/
theorem integral_nonneg (A : SimpleL1Representation μ f) (h : ∀ x, 0 ≤ f x) :
    0 ≤ A.integral := by
  have hmono : (CutSimpleFunction.const (X := X) 0).integral μ ≤ A.absolute.integral :=
    A.absolute.simple_integral_le (fun _ _ => cutAbs_nonneg _) _ (fun x => cutAbs_nonneg (f x))
  rw [CutSimpleFunction.integral_const, zero_mul] at hmono
  rwa [integral_congr_target A.absolute A (fun x => cutAbs_of_nonneg (h x))] at hmono

/-- Pointwise order of represented functions implies order of their integrals. -/
theorem integral_mono (A : SimpleL1Representation μ f) (B : SimpleL1Representation μ g)
    (h : ∀ x, f x ≤ g x) : A.integral ≤ B.integral := by
  have hp : 0 ≤ (B.add (smul (-1) A)).integral := integral_nonneg _ (fun x => by
    have he : g x + (-1) * f x = g x + -f x := by ring
    rw [he]
    have h' := BracketedReal.add_le_add (h x) (BracketedReal.le_refl (-f x))
    rwa [add_neg_cancel] at h')
  rw [integral_add, integral_smul] at hp
  have he : B.integral + (-1) * A.integral = B.integral + -A.integral := by ring
  rw [he] at hp
  have h' : (0 : CutReal) + A.integral ≤ B.integral + -A.integral + A.integral :=
    BracketedReal.add_le_add hp (BracketedReal.le_refl _)
  rwa [_root_.zero_add, _root_.add_assoc, neg_add_cancel, _root_.add_zero] at h'

/-- The absolute integral bounds the absolute value of the signed integral. -/
theorem cutAbs_integral_le_absolute_integral (A : SimpleL1Representation μ f) :
    cutAbs A.integral ≤ A.absolute.integral := by
  apply (cutAbs_le_iff (integral_nonneg A.absolute (fun x => cutAbs_nonneg _))).mpr
  refine ⟨A.integral_mono A.absolute (fun x => le_cutAbs (f x)), ?_⟩
  have hp : (smul (-1) A).integral ≤ A.absolute.integral := by
    apply integral_mono
    intro x
    calc
      (-1) * f x = -(f x) := by ring
      _ ≤ cutAbs (-(f x)) := le_cutAbs _
      _ = _ := cutAbs_neg _
  rw [integral_smul] at hp
  have he : (-1) * A.integral = -A.integral := by ring
  rwa [he] at hp

/-- The absolute difference of two represented integrable functions. -/
def absoluteDifference (A : SimpleL1Representation μ f) (B : SimpleL1Representation μ g) :
    SimpleL1Representation μ (fun x => cutAbs (f x + (-1) * g x)) := (A.add (smul (-1) B)).absolute

/-- The absolute integral of the difference bounds the distance between expectations. -/
theorem integral_dist_le_absoluteDifference (A : SimpleL1Representation μ f)
    (B : SimpleL1Representation μ g) :
    cutDistanceData.dist A.integral B.integral ≤ (A.absoluteDifference B).integral := by
  have h := (A.add (smul (-1) B)).cutAbs_integral_le_absolute_integral
  rw [integral_add, integral_smul] at h
  have he : A.integral + (-1) * B.integral = A.integral - B.integral := by ring
  rw [he] at h
  exact h

end SimpleL1Representation

private def decideComplement {E : Set X} (dE : ∀ x, Decidable (x ∈ E))
    (x : X) : Decidable (x ∈ Eᶜ) := by
  change Decidable (x ∉ E)
  exact @instDecidableNot _ (dE x)

/-- Diagonal integer truncation retains a value when its magnitude is below the threshold. -/
def integerTruncation (f : X → CutReal) (n : ℕ)
    (dE : ∀ k x, Decidable (x ∈ integerTruncationEvent f k)) : X → CutReal :=
  cutEventRestrict (integerTruncationEvent f n)ᶜ (decideComplement (dE n)) f

omit [MeasurableSpace X] in
theorem integerTruncation_of_mem (f : X → CutReal) (n : ℕ)
    (dE : ∀ k x, Decidable (x ∈ integerTruncationEvent f k))
    {x : X} (hx : x ∈ integerTruncationEvent f n) : integerTruncation f n dE x = 0 :=
  cutEventRestrict_of_not_mem _ _ (fun h => h hx)

omit [MeasurableSpace X] in
theorem integerTruncation_of_not_mem (f : X → CutReal) (n : ℕ)
    (dE : ∀ k x, Decidable (x ∈ integerTruncationEvent f k))
    {x : X} (hx : x ∉ integerTruncationEvent f n) : integerTruncation f n dE x = f x :=
  cutEventRestrict_of_mem _ _ hx

private theorem cut_le_of_not_ofBase_le {x : CutReal} {q : ConstructiveRational}
    (h : ¬ ofBase q ≤ x) : x ≤ ofBase q := by
  intro r hr
  change r < q
  by_cases hlt : r < q
  · exact hlt
  · exact (h (ofBase_le_of_lower (x.downward (le_of_not_gt hlt) hr))).elim

private theorem rationalNatCast_le {m n : ℕ} (hmn : m ≤ n) :
    (m : ConstructiveRational) ≤ n := by
  induction hmn with
  | refl => exact le_rfl
  | @step n _ ih =>
    apply ih.trans
    rw [Nat.cast_succ]
    exact le_add_of_nonneg_right (by decide : (0 : ConstructiveRational) ≤ 1)

omit [MeasurableSpace X] in
/-- Each truncated value is bounded by the chosen integer threshold in absolute value. -/
theorem cutAbs_integerTruncation_le (f : X → CutReal) (n : ℕ)
    (dE : ∀ k x, Decidable (x ∈ integerTruncationEvent f k)) (x : X) :
    cutAbs (integerTruncation f n dE x) ≤ ((n + 1 : ℕ) : CutReal) := by
  have he (m : ℕ) : (ofBase (m : ConstructiveRational) : CutReal) = (m : CutReal) :=
    map_natCast (ofBaseRingHom (Q := ConstructiveRational)) m
  cases dE n x with
  | isTrue hx =>
    rw [integerTruncation_of_mem f n dE hx, cutAbs_of_nonneg (BracketedReal.le_refl (0 : CutReal)), ← he]
    exact ofBase_le_iff.mpr (by
      rw [← Nat.cast_zero]
      exact rationalNatCast_le (Nat.zero_le (n + 1)))
  | isFalse hx =>
    rw [integerTruncation_of_not_mem f n dE hx, ← he]
    apply cut_le_of_not_ofBase_le
    rw [he]
    exact hx

namespace SimpleL1Representation

variable {μ : CutMeasure X} {f : X → CutReal}

/-- Diagonal truncation preserves the represented integral's domain. -/
def integerTruncate (A : SimpleL1Representation μ f) (n : ℕ)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (dE : ∀ k x, Decidable (x ∈ integerTruncationEvent f k)) :
    SimpleL1Representation μ (integerTruncation f n dE) :=
  A.restrict (integerTruncationEvent f n)ᶜ (hE n).compl (decideComplement (dE n))

private theorem integer_bound (C : ConstructiveRational) :
    ∃ N : ℕ, (ofBase C : CutReal) ≤ N := by
  have h1 : (0 : ConstructiveRational) < 1 := by decide
  obtain ⟨N, hN⟩ := Archimedean.arch C h1
  rw [nsmul_eq_mul, mul_one] at hN
  refine ⟨N, ?_⟩
  rw [← map_natCast (ofBaseRingHom (Q := ConstructiveRational)) N]
  exact ofBase_le_iff.mpr hN

private theorem cutAbs_le_twice_residual_of_twoBound {u v : CutReal}
    (h : cutAbs v + cutAbs v ≤ cutAbs u) :
    cutAbs u ≤ (2 : CutReal) * cutAbs (u + (-1) * v) := by
  let r := cutAbs (u + (-1) * v)
  have htri : cutAbs u ≤ r + cutAbs v := by
    rw [show cutAbs u = cutAbs ((u + (-1) * v) + v) by congr 1; ring]
    exact cutAbs_add_le _ _
  have hComp : cutAbs v ≤ r := by
    have hp := BracketedReal.add_le_add (h.trans htri) (BracketedReal.le_refl (-cutAbs v))
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using hp
  exact htri.trans (by simpa only [two_mul] using BracketedReal.add_le_add (BracketedReal.le_refl r) hComp)

/-- The integral of the absolute error of diagonal truncation tends to zero. -/
theorem integerTruncate_error_small (A : SimpleL1Representation μ f)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (dE : ∀ k x, Decidable (x ∈ integerTruncationEvent f k)) :
    ∀ ε : ConstructiveRational, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      (A.absoluteDifference (A.integerTruncate n hE dE)).integral ≤ ofBase ε := by
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := UniformSimpleApproximation.exists_rational_half hε
  obtain ⟨m, hm⟩ := A.exists_step_absoluteResidual_le hδ
  let s := A.approximation.step m
  let R := A.absoluteResidual s
  obtain ⟨B, _hB, hBnd⟩ := (s.map cutAbs).exists_rational_upper_bound
  obtain ⟨N, hN⟩ := integer_bound (B + B)
  have hb (x : X) : cutAbs (s.toFun x) + cutAbs (s.toFun x) ≤ (N : CutReal) := by
    calc
      _ ≤ ofBase B + ofBase B := BracketedReal.add_le_add (hBnd x) (hBnd x)
      _ = ofBase (B + B) := (ofBase_add _ _).symm
      _ ≤ _ := hN
  have h₂ : (0 : CutReal) ≤ 2 := by
    have hp : (0 : CutReal) ≤ ofBase (2 : ConstructiveRational) :=
      ofBase_le_iff.mpr (by decide : (0 : ConstructiveRational) ≤ 2)
    have he : (ofBase (2 : ConstructiveRational) : CutReal) = 2 :=
      map_natCast (ofBaseRingHom (Q := ConstructiveRational)) 2
    rwa [he] at hp
  refine ⟨N, fun n hn => ?_⟩
  have hmono : (A.absoluteDifference (A.integerTruncate n hE dE)).integral ≤ (smul 2 R).integral := by
    apply integral_mono
    intro x
    change cutAbs (f x + (-1) * integerTruncation f n dE x) ≤ 2 * cutAbs (f x + (-1) * s.toFun x)
    cases dE n x with
    | isTrue hx =>
      rw [integerTruncation_of_mem f n dE hx, mul_zero, _root_.add_zero]
      apply cutAbs_le_twice_residual_of_twoBound
      apply (hb x).trans
      apply BracketedReal.le_trans _ (show ((n + 1 : ℕ) : CutReal) ≤ cutAbs (f x) from hx)
      have hn' : (N : ConstructiveRational) ≤ (n + 1 : ℕ) := rationalNatCast_le (Nat.le_succ_of_le hn)
      have hp := (ofBase_le_iff.mpr hn' : (ofBase (N : ConstructiveRational) : CutReal) ≤
        ofBase ((n + 1 : ℕ) : ConstructiveRational))
      simpa only [← ofBaseRingHom_apply, map_natCast] using hp
    | isFalse hx =>
      rw [integerTruncation_of_not_mem f n dE hx, show f x + (-1) * f x = 0 by ring]
      rw [(cutAbs_eq_zero_iff (0 : CutReal)).mpr rfl]
      exact mul_nonneg h₂ (cutAbs_nonneg _)
  calc
    _ ≤ (smul 2 R).integral := hmono
    _ = 2 * R.integral := integral_smul _ _
    _ ≤ 2 * ofBase δ := mul_le_mul_of_nonneg_left hm h₂
    _ = ofBase ε := by rw [two_mul, ← ofBase_add, hδε]

/-- The expectations of the diagonal truncations converge to the original expectation. -/
theorem integral_integerTruncate_converges (A : SimpleL1Representation μ f)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (dE : ∀ k x, Decidable (x ∈ integerTruncationEvent f k)) :
    CutConvergesTo (fun n => (A.integerTruncate n hE dE).integral) A.integral := by
  apply cutConvergesTo_iff_dist.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := A.integerTruncate_error_small hE dE ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [cutDistanceData.symmetric]
  exact (A.integral_dist_le_absoluteDifference _).trans (hN n hn)

end SimpleL1Representation

end PhiMeans.ChoiceFree
