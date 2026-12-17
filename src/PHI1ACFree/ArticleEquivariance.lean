module

public import PHI1ACFree.Native.ChoiceFreeCutExtendedEquivariance

@[expose] public section

/-! # PHI1's isometry-equivariance proposition over the actual native reals

The measure is supplied on the actual Borel sigma algebra. Measurability
of both directions is derived from distance preservation. Objective values
are extended lower cuts and may be infinite. No minimizer is selected.
-/

namespace PHI1ACFree.ArticleEquivariance

open PhiMeans.ChoiceFree
open PhiMeans.ChoiceFree.ExtendedCutIntegral

variable {X Y : Type*}
variable (dx : DistanceData CutReal X) (dy : DistanceData CutReal Y)

def imageLaw (e : X ≃ Y)
    (hIso : ∀ a b, dy.dist (e a) (e b)=dx.dist a b)
    (μ : @CutMeasure X (cutBorelSpace dx)) : @CutMeasure Y (cutBorelSpace dy) := by
  letI : MeasurableSpace X := cutBorelSpace dx
  letI : MeasurableSpace Y := cutBorelSpace dy
  exact μ.map e (cutBorel_isometryEquiv_measurable dx dy e hIso).1

theorem objective_equivariance (e : X ≃ Y)
    (hIso : ∀ a b, dy.dist (e a) (e b)=dx.dist a b)
    (μ : @CutMeasure X (cutBorelSpace dx)) (loss : CutReal → CutReal) (x : X) :
    @radialObjective Y (cutBorelSpace dy) (imageLaw dx dy e hIso μ) dy loss (e x) =
      @radialObjective X (cutBorelSpace dx) μ dx loss x := by
  letI : MeasurableSpace X := cutBorelSpace dx
  letI : MeasurableSpace Y := cutBorelSpace dy
  exact radialObjective_map_isometry μ dx dy e
    (cutBorel_isometryEquiv_measurable dx dy e hIso).1
    (cutBorel_isometryEquiv_measurable dx dy e hIso).2 hIso loss x

theorem minimizer_set_equivariance (e : X ≃ Y)
    (hIso : ∀ a b, dy.dist (e a) (e b)=dx.dist a b)
    (μ : @CutMeasure X (cutBorelSpace dx)) (loss : CutReal → CutReal) :
    @radialMinimizers Y (cutBorelSpace dy) (imageLaw dx dy e hIso μ) dy loss =
      e '' @radialMinimizers X (cutBorelSpace dx) μ dx loss := by
  letI : MeasurableSpace X := cutBorelSpace dx
  letI : MeasurableSpace Y := cutBorelSpace dy
  exact radialMinimizers_map_isometry μ dx dy e
    (cutBorel_isometryEquiv_measurable dx dy e hIso).1
    (cutBorel_isometryEquiv_measurable dx dy e hIso).2 hIso loss

/-- Literal two-part conclusion of PHI1 Proposition `equivariance`, for every
supplied finite Borel measure and hence every supplied probability law. -/
theorem equivariance (e : X ≃ Y)
    (hIso : ∀ a b, dy.dist (e a) (e b)=dx.dist a b)
    (μ : @CutMeasure X (cutBorelSpace dx)) (loss : CutReal → CutReal) :
    (∀ x, @radialObjective Y (cutBorelSpace dy) (imageLaw dx dy e hIso μ) dy loss (e x) =
      @radialObjective X (cutBorelSpace dx) μ dx loss x) ∧
    @radialMinimizers Y (cutBorelSpace dy) (imageLaw dx dy e hIso μ) dy loss =
      e '' @radialMinimizers X (cutBorelSpace dx) μ dx loss :=
  ⟨objective_equivariance dx dy e hIso μ loss,
    minimizer_set_equivariance dx dy e hIso μ loss⟩

end PHI1ACFree.ArticleEquivariance
