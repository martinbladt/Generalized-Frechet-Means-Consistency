module

public import PHI1ACFree.Native.ChoiceFreeL1Completion
@[expose] public section

/-! # Function-valued L¹ representations via convergence in measure

Each simple approximation may have a measurable exceptional event of small mass. Locally
supplied membership decisions make the corresponding indicator a finite presentation.
When two L¹-Cauchy sequences approximate the same target in this sense, the sequences
represent the same point of the L¹ completion.
-/

namespace PhiMeans.ChoiceFree

open Set BracketedReal

variable {X : Type*} [MeasurableSpace X]

private local instance (priority := 2000) : IsOrderedRing ConstructiveRational :=
  BracketedReal.orderedRingOfStrictLinearOrder

private local instance : IsOrderedRing CutReal := FiniteMeasurablePartition.cutOrderedRing

/-- Convergence in measure by measurable exceptional events with locally decidable membership.
There is no need to decide membership in the exact threshold event. -/
def ApproachesInMeasure (μ : CutMeasure X) (s : ℕ → CutSimpleFunction X) (f : X → CutReal) : Prop :=
  ∀ ε : ConstructiveRational, 0 < ε → ∀ η : ConstructiveRational, 0 < η →
    ∃ N : ℕ, ∀ n ≥ N, ∃ E : Set X, ∃ hE : MeasurableSet E,
      Nonempty (∀ x, Decidable (x ∈ E)) ∧ μ.value E hE ≤ ofBase η ∧
        ∀ x ∉ E, cutDistanceData.dist ((s n).toFun x) (f x) ≤ ofBase ε

namespace CutSimpleFunction

/-- Transfer a distance estimate outside small exceptional events to a bound on the integrated
error of a fixed pair. The constant `C` only bounds the fixed pair. -/
theorem l1Distance_le_of_exceptional (μ : CutMeasure X) (s t u v : CutSimpleFunction X)
    {C r : CutReal} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hBound : ∀ x, cutDistanceData.dist (s.toFun x) (t.toFun x) ≤ C)
    {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (decideE : ∀ x, Decidable (x ∈ E)) (decideF : ∀ x, Decidable (x ∈ F))
    (hOutside : ∀ x, x ∉ E → x ∉ F → cutDistanceData.dist (u.toFun x) (v.toFun x) ≤ r) :
    l1Distance μ s t ≤ l1Distance μ s u + l1Distance μ v t +
      (r * μ.total + C * (μ.value E hE + μ.value F hF)) := by
  let P := s.pointwiseDistance u
  let Q := v.pointwiseDistance t
  let I := indicator E hE decideE C
  let J := indicator F hF decideF C
  have h : (s.pointwiseDistance t).integral μ ≤
      (((P.add Q).add (const r)).add (I.add J)).integral μ := by
    apply integral_mono μ
    intro x
    change (s.pointwiseDistance t).toFun x ≤ P.toFun x + Q.toFun x + r + (I.toFun x + J.toFun x)
    rw [pointwiseDistance_apply]
    have hp : P.toFun x = cutDistanceData.dist (s.toFun x) (u.toFun x) := pointwiseDistance_apply _ _ _
    have hq : Q.toFun x = cutDistanceData.dist (v.toFun x) (t.toFun x) := pointwiseDistance_apply _ _ _
    have hz : 0 ≤ P.toFun x + Q.toFun x + r := by
      rw [hp, hq]
      exact BracketedReal.add_nonneg (BracketedReal.add_nonneg
        (cutDistanceData.nonnegative _ _) (cutDistanceData.nonnegative _ _)) hr
    have hi : 0 ≤ I.toFun x := indicator_nonneg E hE decideE hC x
    have hj : 0 ≤ J.toFun x := indicator_nonneg F hF decideF hC x
    cases decideE x with
    | isTrue hx =>
      have he : I.toFun x = C := indicator_apply_mem _ _ _ _ hx
      rw [he]
      apply (hBound x).trans
      simpa only [_root_.zero_add, _root_.add_zero] using
        BracketedReal.add_le_add hz (BracketedReal.add_le_add (BracketedReal.le_refl C) hj)
    | isFalse hx =>
      cases decideF x with
      | isTrue hy =>
        have hf : J.toFun x = C := indicator_apply_mem _ _ _ _ hy
        rw [hf]
        apply (hBound x).trans
        simpa only [_root_.zero_add, _root_.add_zero] using
          BracketedReal.add_le_add hz (BracketedReal.add_le_add hi (BracketedReal.le_refl C))
      | isFalse hy =>
        have he : I.toFun x = 0 := indicator_apply_not_mem _ _ _ _ hx
        have hf : J.toFun x = 0 := indicator_apply_not_mem _ _ _ _ hy
        rw [he, hf, _root_.zero_add, _root_.add_zero, hp, hq]
        calc
          _ ≤ cutDistanceData.dist (s.toFun x) (u.toFun x) +
              cutDistanceData.dist (u.toFun x) (t.toFun x) := cutDistanceData.triangle _ _ _
          _ ≤ cutDistanceData.dist (s.toFun x) (u.toFun x) +
              (cutDistanceData.dist (u.toFun x) (v.toFun x) +
                cutDistanceData.dist (v.toFun x) (t.toFun x)) :=
            BracketedReal.add_le_add (BracketedReal.le_refl _) (cutDistanceData.triangle _ _ _)
          _ ≤ cutDistanceData.dist (s.toFun x) (u.toFun x) +
              (r + cutDistanceData.dist (v.toFun x) (t.toFun x)) :=
            BracketedReal.add_le_add (BracketedReal.le_refl _)
              (BracketedReal.add_le_add (hOutside x hx hy) (BracketedReal.le_refl _))
          _ = _ := by abel
  rw [integral_add, integral_add, integral_add, integral_add, integral_const] at h
  have hI : I.integral μ = C * μ.value E hE := integral_indicator μ E hE decideE C
  have hJ : J.integral μ = C * μ.value F hF := integral_indicator μ F hF decideF C
  rw [hI, hJ, ← mul_add, _root_.add_assoc (P.integral μ + Q.integral μ)] at h
  exact h

end CutSimpleFunction

namespace SimpleL1Cauchy

open CutSimpleFunction UniformSimpleApproximation

variable {μ : CutMeasure X}

/-- Two L¹-Cauchy sequences approaching the same function in measure give the same L¹ point. -/
theorem equivalent_of_approachesInMeasure (A B : SimpleL1Cauchy μ) {f : X → CutReal}
    (hA : ApproachesInMeasure μ A.step f) (hB : ApproachesInMeasure μ B.step f) :
    A.Equivalent B := by
  intro ε hε
  obtain ⟨half, hhalf, hhalfε⟩ := exists_rational_half hε
  obtain ⟨δ, hδ, hδhalf⟩ := exists_rational_half hhalf
  obtain ⟨N₁, hN₁⟩ := A.cauchy δ hδ
  obtain ⟨N₂, hN₂⟩ := B.cauchy δ hδ
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  obtain ⟨C, hC, hBound⟩ := exists_rational_upper_bound ((A.step n).pointwiseDistance (B.step n))
  have hBound' (x : X) : cutDistanceData.dist ((A.step n).toFun x) ((B.step n).toFun x) ≤ ofBase C := by
    have h := hBound x
    rwa [pointwiseDistance_apply] at h
  obtain ⟨ρ, hρ, hρt⟩ := exists_twice_mul_total_tolerance μ hδ
  obtain ⟨η, hη, hηC⟩ := exists_scalar_mul_tolerance (ofBase (C + C)) hδ
  obtain ⟨M₁, hM₁⟩ := hA ρ hρ η hη
  obtain ⟨M₂, hM₂⟩ := hB ρ hρ η hη
  let m := max n (max M₁ M₂)
  have hnm : n ≤ m := le_max_left ..
  have hn₁ : N₁ ≤ n := (le_max_left ..).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right ..).trans hn
  obtain ⟨E, hE, ⟨dE⟩, hηE, hρE⟩ := hM₁ m ((le_max_left ..).trans (le_max_right ..))
  obtain ⟨F, hF, ⟨dF⟩, hηF, hρF⟩ := hM₂ m ((le_max_right ..).trans (le_max_right ..))
  have hr : 0 ≤ (ofBase (ρ + ρ) : CutReal) := ofBase_le_iff.mpr (add_nonneg hρ.le hρ.le)
  have hc : 0 ≤ (ofBase C : CutReal) := ofBase_le_iff.mpr hC.le
  have hOutside (x : X) (hx : x ∉ E) (hy : x ∉ F) :
      cutDistanceData.dist ((A.step m).toFun x) ((B.step m).toFun x) ≤ ofBase (ρ + ρ) := by
    have hb := hρF x hy
    rw [cutDistanceData.symmetric] at hb
    calc
      _ ≤ cutDistanceData.dist ((A.step m).toFun x) (f x) +
          cutDistanceData.dist (f x) ((B.step m).toFun x) := cutDistanceData.triangle _ _ _
      _ ≤ ofBase ρ + ofBase ρ := BracketedReal.add_le_add (hρE x hx) hb
      _ = _ := (ofBase_add _ _).symm
  have hMass : ofBase C * (μ.value E hE + μ.value F hF) ≤ ofBase δ := by
    calc
      _ ≤ ofBase C * (ofBase η + ofBase η) :=
        mul_le_mul_of_nonneg_left (BracketedReal.add_le_add hηE hηF) hc
      _ = ofBase (C + C) * ofBase η := by rw [ofBase_add]; ring
      _ ≤ cutAbs (ofBase (C + C)) * ofBase η :=
        mul_le_mul_of_nonneg_right (le_cutAbs _) (ofBase_le_iff.mpr hη.le)
      _ ≤ _ := hηC
  calc
    _ ≤ l1Distance μ (A.step n) (A.step m) + l1Distance μ (B.step m) (B.step n) +
        (ofBase (ρ + ρ) * μ.total + ofBase C * (μ.value E hE + μ.value F hF)) :=
      l1Distance_le_of_exceptional μ _ _ _ _ hc hr hBound' hE hF dE dF hOutside
    _ ≤ (ofBase δ + ofBase δ) + (ofBase δ + ofBase δ) :=
      BracketedReal.add_le_add
        (BracketedReal.add_le_add (hN₁ n hn₁ m (hn₁.trans hnm)) (hN₂ m (hn₂.trans hnm) n hn₂))
        (BracketedReal.add_le_add hρt hMass)
    _ = _ := by rw [← ofBase_add, hδhalf, ← ofBase_add, hhalfε]

end SimpleL1Cauchy

/-- A cut-valued function represented by explicit L¹-Cauchy simple approximations in measure. -/
structure SimpleL1Representation (μ : CutMeasure X) (f : X → CutReal) where
  approximation : SimpleL1Cauchy μ
  approaches : ApproachesInMeasure μ approximation.step f

namespace SimpleL1Representation

variable {μ : CutMeasure X} {f : X → CutReal}

/-- The completion point represented by the measurable limit. -/
def toSimpleL1 (A : SimpleL1Representation μ f) : SimpleL1 μ := SimpleL1.ofCauchy A.approximation

/-- Different simple representations in measure determine the same completion point. -/
theorem toSimpleL1_unique (A B : SimpleL1Representation μ f) : A.toSimpleL1 = B.toSimpleL1 :=
  Quotient.sound (A.approximation.equivalent_of_approachesInMeasure B.approximation A.approaches B.approaches)

/-- The integral of an explicitly represented L¹ function. -/
def integral (A : SimpleL1Representation μ f) : CutReal := A.toSimpleL1.integral

theorem integral_unique (A B : SimpleL1Representation μ f) : A.integral = B.integral :=
  congrArg SimpleL1.integral (toSimpleL1_unique A B)

end SimpleL1Representation

namespace UniformSimpleApproximation

variable {f : X → CutReal}

/-- A uniformly approximable function has an L¹ representation via empty exceptional events. -/
def toSimpleL1Representation (A : UniformSimpleApproximation f) (μ : CutMeasure X) :
    SimpleL1Representation μ f where
  approximation := A.toSimpleL1Cauchy μ
  approaches := by
    intro ε hε η hη
    obtain ⟨N, hN⟩ := A.uniform ε hε
    refine ⟨N, fun n hn => ⟨∅, MeasurableSet.empty, ⟨fun _ => isFalse id⟩, ?_, ?_⟩⟩
    · rw [μ.value_empty]
      exact ofBase_le_iff.mpr hη.le
    · intro x _
      exact hN n hn x trivial

theorem integral_toSimpleL1Representation (A : UniformSimpleApproximation f) (μ : CutMeasure X) :
    (A.toSimpleL1Representation μ).integral = A.integral μ := rfl

end UniformSimpleApproximation

end PhiMeans.ChoiceFree
