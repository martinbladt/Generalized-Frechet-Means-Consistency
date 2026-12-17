module

public import PHI1Paper.IntegralDomination
public import PHI1Paper.MeanFunction

@[expose] public section

/-! # The two choice principles of the development, from the axiom of choice

This module is classical. It proves from `Classical.choice` the two choice-shaped hypotheses that
the choice-free development carries explicitly:

* `PointCC X`, countable choice for sequences of points of `X` (the hypothesis of the formal
  counterpart of Remark `rem:countable-base`);
* `HasDescriptions X`, the existence of a description operator on `X` (the hypothesis under which
  the continuous mean graph of Corollary `cor:continuous-loss-means` becomes a function).
-/

namespace PHI1Paper.ClassicalChoice

universe u

theorem pointCC (X : Type u) : PhiMeans.ChoiceFree.PHI1.IntegralDomination.PointCC X :=
  fun _ h => ⟨fun n => Classical.choose (h n), fun n => Classical.choose_spec (h n)⟩

theorem hasDescriptions (X : Type u) : PhiMeans.ChoiceFree.PHI1.HasDescriptions X :=
  ⟨fun _ h => Classical.choose h.exists, fun _ h => Classical.choose_spec h.exists⟩

end PHI1Paper.ClassicalChoice
