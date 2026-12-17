module

public import PHI1ACFree.Native.ChoiceFreeIntegrableRepresentation
@[expose] public section

/-! # Linearity and change of variables for function-valued L¹ representations -/

namespace PhiMeans.ChoiceFree

open Set BracketedReal

variable {X : Type*} [MeasurableSpace X]

private local instance (priority := 2000) : IsOrderedRing ConstructiveRational :=
  BracketedReal.orderedRingOfStrictLinearOrder

private local instance : IsOrderedRing CutReal := FiniteMeasurablePartition.cutOrderedRing

private def decideEventUnion {E F : Set X}
    (dE : ∀ x, Decidable (x ∈ E)) (dF : ∀ x, Decidable (x ∈ F))
    (x : X) : Decidable (x ∈ E ∪ F) := by
  change Decidable (x ∈ E ∨ x ∈ F)
  exact @instDecidableOr _ _ (dE x) (dF x)

/-- Binary subadditivity when membership in the events can be decided. -/
theorem value_union_le_add (μ : CutMeasure X) {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (dE : ∀ x, Decidable (x ∈ E)) (dF : ∀ x, Decidable (x ∈ F)) :
    μ.value (E ∪ F) (measurableSet_union hE hF) ≤ μ.value E hE + μ.value F hF := by
  let G := CutSimpleFunction.indicator (E ∪ F) (measurableSet_union hE hF) (decideEventUnion dE dF) 1
  let I := CutSimpleFunction.indicator E hE dE 1
  let J := CutSimpleFunction.indicator F hF dF 1
  have h : G.integral μ ≤ (I.add J).integral μ := by
    apply CutSimpleFunction.integral_mono μ
    intro x
    change G.toFun x ≤ I.toFun x + J.toFun x
    have h₁ : 0 ≤ (1 : CutReal) := ofBase_le_iff.mpr (by decide : (0 : ConstructiveRational) ≤ 1)
    have hI : 0 ≤ I.toFun x := CutSimpleFunction.indicator_nonneg E hE dE h₁ x
    have hJ : 0 ≤ J.toFun x := CutSimpleFunction.indicator_nonneg F hF dF h₁ x
    cases dE x with
    | isTrue hx =>
      have hg : G.toFun x = 1 := CutSimpleFunction.indicator_apply_mem _ _ _ _ (Or.inl hx)
      have hi : I.toFun x = 1 := CutSimpleFunction.indicator_apply_mem _ _ _ _ hx
      rw [hg, hi]
      simpa only [_root_.add_zero] using BracketedReal.add_le_add (BracketedReal.le_refl (1 : CutReal)) hJ
    | isFalse hx =>
      cases dF x with
      | isTrue hy =>
        have hg : G.toFun x = 1 := CutSimpleFunction.indicator_apply_mem _ _ _ _ (Or.inr hy)
        have hj : J.toFun x = 1 := CutSimpleFunction.indicator_apply_mem _ _ _ _ hy
        rw [hg, hj]
        simpa only [_root_.zero_add] using BracketedReal.add_le_add hI (BracketedReal.le_refl (1 : CutReal))
      | isFalse hy =>
        have hg : G.toFun x = 0 := CutSimpleFunction.indicator_apply_not_mem _ _ _ _
          (fun h => h.elim hx hy)
        rw [hg]
        exact BracketedReal.add_nonneg hI hJ
  have hg : G.integral μ = 1 * μ.value (E ∪ F) (measurableSet_union hE hF) :=
    CutSimpleFunction.integral_indicator μ _ _ _ _
  have hi : I.integral μ = 1 * μ.value E hE := CutSimpleFunction.integral_indicator μ _ _ _ _
  have hj : J.integral μ = 1 * μ.value F hF := CutSimpleFunction.integral_indicator μ _ _ _ _
  rwa [CutSimpleFunction.integral_add, hg, hi, hj, one_mul, one_mul, one_mul] at h

namespace SimpleL1Representation

open UniformSimpleApproximation

variable {μ : CutMeasure X} {f g : X → CutReal}

/-- Add integrable functions with separate simple approximating sequences. -/
def add (A : SimpleL1Representation μ f) (B : SimpleL1Representation μ g) :
    SimpleL1Representation μ (fun x => f x + g x) where
  approximation := A.approximation.add B.approximation
  approaches := by
    intro ε hε η hη
    obtain ⟨ε', hε', hεeq⟩ := exists_rational_half hε
    obtain ⟨η', hη', hηeq⟩ := exists_rational_half hη
    obtain ⟨N₁, hN₁⟩ := A.approaches ε' hε' η' hη'
    obtain ⟨N₂, hN₂⟩ := B.approaches ε' hε' η' hη'
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    obtain ⟨E, hE, ⟨dE⟩, hηE, hεE⟩ := hN₁ n ((le_max_left ..).trans hn)
    obtain ⟨F, hF, ⟨dF⟩, hηF, hεF⟩ := hN₂ n ((le_max_right ..).trans hn)
    refine ⟨E ∪ F, measurableSet_union hE hF, ⟨decideEventUnion dE dF⟩, ?_, ?_⟩
    · calc
        _ ≤ μ.value E hE + μ.value F hF := value_union_le_add μ hE hF dE dF
        _ ≤ ofBase η' + ofBase η' := BracketedReal.add_le_add hηE hηF
        _ = _ := by rw [← ofBase_add, hηeq]
    · intro x hx
      have he := hεE x (fun h => hx (Or.inl h))
      have hf := hεF x (fun h => hx (Or.inr h))
      let u := (A.approximation.step n).toFun x
      let v := (B.approximation.step n).toFun x
      change cutAbs ((u + v) - (f x + g x)) ≤ ofBase ε
      rw [show (u + v) - (f x + g x) = (u - f x) + (v - g x) by abel]
      calc
        _ ≤ cutAbs (u - f x) + cutAbs (v - g x) := cutAbs_add_le _ _
        _ ≤ ofBase ε' + ofBase ε' := BracketedReal.add_le_add he hf
        _ = _ := by rw [← ofBase_add, hεeq]

theorem integral_add (A : SimpleL1Representation μ f) (B : SimpleL1Representation μ g) :
    (A.add B).integral = A.integral + B.integral := A.approximation.integral_add B.approximation

/-- Multiply an integrable function by a cut scalar. -/
def smul (c : CutReal) (A : SimpleL1Representation μ f) :
    SimpleL1Representation μ (fun x => c * f x) where
  approximation := A.approximation.smul c
  approaches := by
    intro ε hε η hη
    obtain ⟨δ, hδ, ht⟩ := exists_scalar_mul_tolerance c hε
    obtain ⟨N, hN⟩ := A.approaches δ hδ η hη
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨E, hE, hd, hηE, hεE⟩ := hN n hn
    refine ⟨E, hE, hd, hηE, fun x hx => ?_⟩
    let u := (A.approximation.step n).toFun x
    change cutAbs (c * u - c * f x) ≤ ofBase ε
    rw [← mul_sub]
    calc
      _ ≤ cutAbs c * cutAbs (u - f x) := cutAbs_mul_le _ _
      _ ≤ cutAbs c * ofBase δ := mul_le_mul_of_nonneg_left (hεE x hx) (cutAbs_nonneg _)
      _ ≤ _ := ht

theorem integral_smul (c : CutReal) (A : SimpleL1Representation μ f) :
    (smul c A).integral = c * A.integral := A.approximation.integral_smul c

/-- Show unique integrability when the approximation is only known to exist propositionally. -/
theorem existsUnique_integral (h : Nonempty (SimpleL1Representation μ f)) :
    ∃! I : CutReal, ∃ A : SimpleL1Representation μ f, A.integral = I := by
  obtain ⟨A⟩ := h
  refine ⟨A.integral, ⟨A, rfl⟩, ?_⟩
  rintro I ⟨B, rfl⟩
  exact B.integral_unique A

end SimpleL1Representation

section Pullback

variable {Y : Type*} [MeasurableSpace Y]

namespace CutSimpleFunction

/-- Pull a finite simple presentation back along a measurable map. -/
def pullback (s : CutSimpleFunction X) (T : Y → X) (hT : Measurable T) : CutSimpleFunction Y where
  count := s.count
  partition := s.partition.pullback T hT
  coeff := s.coeff
  toFun := s.toFun ∘ T
  represents := fun i y hy => s.represents i (T y) hy
  stable_cell := fun i y hy => s.stable_cell i (T y) hy

/-- Integrating the pullback is integration against the pushforward measure. -/
theorem integral_pullback (ν : CutMeasure Y) (s : CutSimpleFunction X) (T : Y → X) (hT : Measurable T) :
    (s.pullback T hT).integral ν = s.integral (ν.map T hT) := rfl

/-- Changing variables preserves the simple L¹ error. -/
theorem l1Distance_pullback (ν : CutMeasure Y) (s t : CutSimpleFunction X) (T : Y → X)
    (hT : Measurable T) :
    l1Distance ν (s.pullback T hT) (t.pullback T hT) = l1Distance (ν.map T hT) s t := by
  calc
    _ = ((s.pointwiseDistance t).pullback T hT).integral ν := by
      apply integral_congr ν
      intro y
      change ((s.pullback T hT).pointwiseDistance (t.pullback T hT)).toFun y = (s.pointwiseDistance t).toFun (T y)
      rw [pointwiseDistance_apply, pointwiseDistance_apply]
      rfl
    _ = _ := integral_pullback ν _ T hT

end CutSimpleFunction

namespace ApproachesInMeasure

/-- Pulling back an approximation preserves convergence in measure under the pushforward law. -/
theorem pullback {ν : CutMeasure Y} {T : Y → X} {hT : Measurable T}
    {s : ℕ → CutSimpleFunction X} {f : X → CutReal} (h : ApproachesInMeasure (ν.map T hT) s f) :
    ApproachesInMeasure ν (fun n => (s n).pullback T hT) (f ∘ T) := by
  intro ε hε η hη
  obtain ⟨N, hN⟩ := h ε hε η hη
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨E, hE, ⟨dE⟩, hηE, hεE⟩ := hN n hn
  exact ⟨T ⁻¹' E, hT hE, ⟨fun y => dE (T y)⟩, hηE, fun y hy => hεE (T y) hy⟩

end ApproachesInMeasure

namespace SimpleL1Cauchy

/-- Pull back a simple L¹-Cauchy presentation to the space carrying the original measure. -/
def pullback {ν : CutMeasure Y} {T : Y → X} {hT : Measurable T}
    (A : SimpleL1Cauchy (ν.map T hT)) : SimpleL1Cauchy ν where
  step := fun n => (A.step n).pullback T hT
  cauchy := by
    intro ε hε
    obtain ⟨N, hN⟩ := A.cauchy ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [CutSimpleFunction.l1Distance_pullback]
    exact hN m hm n hn

theorem integral_pullback {ν : CutMeasure Y} {T : Y → X} {hT : Measurable T}
    (A : SimpleL1Cauchy (ν.map T hT)) : A.pullback.integral = A.integral := by
  apply A.pullback.integral_converges.unique
  simpa only [pullback, CutSimpleFunction.integral_pullback] using A.integral_converges

end SimpleL1Cauchy

namespace SimpleL1Representation

/-- Pull back an integrable function along a map with a supplied pushforward distribution. -/
def pullback {ν : CutMeasure Y} {T : Y → X} {hT : Measurable T} {f : X → CutReal}
    (A : SimpleL1Representation (ν.map T hT) f) : SimpleL1Representation ν (f ∘ T) where
  approximation := A.approximation.pullback
  approaches := A.approaches.pullback

/-- The expected value of a pulled-back function is its integral against the pushforward. -/
theorem integral_pullback {ν : CutMeasure Y} {T : Y → X} {hT : Measurable T} {f : X → CutReal}
    (A : SimpleL1Representation (ν.map T hT) f) : A.pullback.integral = A.integral :=
  A.approximation.integral_pullback

/-- Explicit change of variables under a supplied equality of distributions. -/
theorem integral_measurePreserving {ν : CutMeasure Y} {μ : CutMeasure X} {T : Y → X}
    (hT : Measurable T) (hμ : ν.map T hT = μ) {f : X → CutReal}
    (A : SimpleL1Representation μ f) :
    ∃ B : SimpleL1Representation ν (f ∘ T), B.integral = A.integral := by
  subst μ
  exact ⟨A.pullback, A.integral_pullback⟩

end SimpleL1Representation

end Pullback

end PhiMeans.ChoiceFree
