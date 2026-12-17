module

public import PHI1Paper.Native.ChoiceFreeSquareAverages
public import PHI1ACFree.Native.ChoiceFreeCutTopology

@[expose] public section

namespace PhiMeans.ChoiceFree

set_option autoImplicit false
variable {X : Type*}

/-- The literal empirical radial loss, averaged over the first observations.
Extracted from ChoiceFreeCutEmpiricalLocalization without its extra hypotheses. -/
def cutEmpiricalRadialCost (d : DistanceData CutReal X) (φ : CutReal → CutReal)
    (sample : ℕ → X) (n : ℕ) (x : X) : CutReal :=
  cutAverage (fun i => φ (d.dist x (sample i))) n

end PhiMeans.ChoiceFree
