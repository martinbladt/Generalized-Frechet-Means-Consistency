module

public import PHI1ACFree.Native.ChoiceFreeIntegrableRepresentation
@[expose] public section

/-! # Markov's inequality for explicitly represented L¹ functions -/

namespace PhiMeans.ChoiceFree

open Set BracketedReal

variable {X : Type*} [MeasurableSpace X]

private local instance (priority := 2000) : IsOrderedRing ConstructiveRational :=
  BracketedReal.orderedRingOfStrictLinearOrder

private local instance : IsOrderedRing CutReal := FiniteMeasurablePartition.cutOrderedRing

/-- The cut absolute value is a contraction in the cut distance. -/
theorem cutDistanceData_cutAbs_le (x y : CutReal) :
    cutDistanceData.dist (cutAbs x) (cutAbs y) ≤ cutDistanceData.dist x y :=
  BracketedReal.cutDistanceData_cutAbs_le x y

namespace CutSimpleFunction

/-- Taking pointwise absolute values contracts the integrated absolute error. -/
theorem l1Distance_map_cutAbs_le (μ : CutMeasure X) (s t : CutSimpleFunction X) :
    l1Distance μ (s.map cutAbs) (t.map cutAbs) ≤ l1Distance μ s t := by
  apply integral_mono μ
  intro x
  rw [pointwiseDistance_apply, pointwiseDistance_apply]
  exact cutDistanceData_cutAbs_le _ _

end CutSimpleFunction

namespace SimpleL1Representation

open CutSimpleFunction UniformSimpleApproximation

variable {μ : CutMeasure X} {f : X → CutReal}

/-- Pointwise absolute value, with the same exceptional events and contracted L¹ differences. -/
def absolute (A : SimpleL1Representation μ f) :
    SimpleL1Representation μ (fun x => cutAbs (f x)) where
  approximation :=
    { step := fun n => (A.approximation.step n).map cutAbs
      cauchy := by
        intro ε hε
        obtain ⟨N, hN⟩ := A.approximation.cauchy ε hε
        exact ⟨N, fun m hm n hn => (l1Distance_map_cutAbs_le μ _ _).trans (hN m hm n hn)⟩ }
  approaches := by
    intro ε hε η hη
    obtain ⟨N, hN⟩ := A.approaches ε hε η hη
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨E, hE, hdec, hm, hεE⟩ := hN n hn
    exact ⟨E, hE, hdec, hm, fun x hx => (cutDistanceData_cutAbs_le _ _).trans (hεE x hx)⟩

/-- Markov's inequality for the absolute value of a represented integrable function, tested on any
measurable event with explicit membership decisions on which the threshold holds. -/
theorem markov (A : SimpleL1Representation μ f) {E : Set X} (hE : MeasurableSet E)
    (decideE : ∀ x, Decidable (x ∈ E)) {r : CutReal} (hr : 0 ≤ r)
    (hTail : ∀ x ∈ E, r ≤ cutAbs (f x)) : r * μ.value E hE ≤ A.absolute.integral := by
  have hlim : r * μ.value E hE ≤ A.absolute.integral + 0 := by
    apply limit_le_add_of_eventual (cutConvergesTo_constant (r * μ.value E hE))
      A.absolute.approximation.integral_converges
    intro ε hε
    obtain ⟨δ, hδ, hδε⟩ := exists_rational_half hε
    obtain ⟨ρ, hρ, hρt⟩ := exists_twice_mul_total_tolerance μ hδ
    obtain ⟨η, hη, hηr⟩ := exists_scalar_mul_tolerance r hδ
    have hρ' : 0 ≤ (ofBase ρ : CutReal) := ofBase_le_iff.mpr hρ.le
    have hρt' : ofBase ρ * μ.total ≤ ofBase δ := by
      apply BracketedReal.le_trans _ hρt
      apply mul_le_mul_of_nonneg_right _ (μ.nonnegative univ measurableSet_univ)
      apply ofBase_le_iff.mpr
      exact le_add_of_nonneg_right hρ.le
    obtain ⟨N, hN⟩ := A.approaches ρ hρ η hη
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨F, hF, ⟨dF⟩, hηF, hρF⟩ := hN n hn
    let s := (A.approximation.step n).map cutAbs
    let J := indicator F hF dF r
    have hval : (indicator E hE decideE r).integral μ ≤ ((s.add (const (ofBase ρ))).add J).integral μ := by
      apply CutSimpleFunction.integral_mono μ
      intro x
      change (indicator E hE decideE r).toFun x ≤ s.toFun x + ofBase ρ + J.toFun x
      have hs : 0 ≤ s.toFun x := cutAbs_nonneg _
      have hJ : 0 ≤ J.toFun x := indicator_nonneg F hF dF hr x
      have hz := BracketedReal.add_nonneg hs hρ'
      cases decideE x with
      | isFalse hx =>
        rw [indicator_apply_not_mem _ _ _ _ hx]
        exact BracketedReal.add_nonneg hz hJ
      | isTrue hx =>
        rw [indicator_apply_mem _ _ _ _ hx]
        cases dF x with
        | isTrue hy =>
          have he : J.toFun x = r := indicator_apply_mem _ _ _ _ hy
          rw [he]
          simpa only [_root_.zero_add] using BracketedReal.add_le_add hz (BracketedReal.le_refl r)
        | isFalse hy =>
          have he : J.toFun x = 0 := indicator_apply_not_mem _ _ _ _ hy
          rw [he, _root_.add_zero]
          exact (hTail x hx).trans (((cutDistanceData_dist_le_iff hρ').mp
            ((cutDistanceData_cutAbs_le ((A.approximation.step n).toFun x) (f x)).trans (hρF x hy))).2)
    rw [integral_indicator, CutSimpleFunction.integral_add, CutSimpleFunction.integral_add,
      CutSimpleFunction.integral_const] at hval
    have hJ : J.integral μ = r * μ.value F hF := integral_indicator μ F hF dF r
    rw [hJ] at hval
    have hFterm : r * μ.value F hF ≤ ofBase δ := calc
      _ ≤ r * ofBase η := mul_le_mul_of_nonneg_left hηF hr
      _ ≤ cutAbs r * ofBase η := mul_le_mul_of_nonneg_right (le_cutAbs _) (ofBase_le_iff.mpr hη.le)
      _ ≤ _ := hηr
    calc
      _ ≤ s.integral μ + ofBase ρ * μ.total + r * μ.value F hF := hval
      _ ≤ s.integral μ + ofBase δ + ofBase δ := BracketedReal.add_le_add
        (BracketedReal.add_le_add (BracketedReal.le_refl _) hρt') hFterm
      _ = _ := by
        change s.integral μ + ofBase δ + ofBase δ = s.integral μ + 0 + ofBase ε
        rw [_root_.add_zero, _root_.add_assoc, ← ofBase_add, hδε]
  rwa [_root_.add_zero] at hlim

end SimpleL1Representation

end PhiMeans.ChoiceFree
