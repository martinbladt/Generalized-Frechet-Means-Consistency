/-
Verification of the formalisation.

Run `lean Check.lean` with the compiled library on the path (`bash check.sh --lean`, or `bash check.sh --recompile`,
which compiles everything first). For every numbered statement of the article this prints the axioms that the
proof of its Lean version depends on. Each line should read

  '<name>' depends on axioms: [propext, Quot.sound]

These are the axioms of Lean's core logic (propositional extensionality and soundness of quotients), and
`Classical.choice` does not occur. It occurs only in the declarations marked "twin" or "Mathlib" below: the same theorems without the hypotheses `em`, `PointCC`, `HasDescriptions`
(namespace `PHI1Classical`), and the statements for Mathlib's real numbers (`PHI1Paper.Bridge`,
`PHI1Paper.ClassicalHopfRinow`). An incomplete proof would show `sorryAx`, and an unproved assumption added as an
axiom would show up by its name. The expected output is in `expected_output.txt` (Lean breaks long lines; there they
are joined). The table in `README.md` gives the number of each result in the article.
-/
import PHI1ACFree.ArticleEquivariance
import PHI1Paper.ArgminTheorem
import PHI1Paper.ArticleCompactFamilies
import PHI1Paper.BasisGrowth
import PHI1Paper.BridgeDiametro
import PHI1Paper.BridgeSampling
import PHI1Paper.CenteredHausdorff
import PHI1Paper.CenteredVaryingLosses
import PHI1Paper.ChebyshevLimit
import PHI1Paper.ClassicalHopfRinow
import PHI1Paper.ClassicalWrappers
import PHI1Paper.EightClassification
import PHI1Paper.EightLifts
import PHI1Paper.ExponentialDominion
import PHI1Paper.FixedHausdorff
import PHI1Paper.GateArticle
import PHI1Paper.GrowthAppendix
import PHI1Paper.GrowthCharacteristic
import PHI1Paper.LengthConverse
import PHI1Paper.LossGrowth
import PHI1Paper.MeanFunction
import PHI1Paper.MinimizerContinuity
import PHI1Paper.Native.ChoiceFreePHI1TreeSymmetry
import PHI1Paper.OrdinaryVaryingLosses
import PHI1Paper.Population
import PHI1Paper.RoundAngularMeans
import PHI1Paper.SetPopulation
import PHI1Paper.TwoPointPowerInterval
import PHI1Paper.TwoPointScaleInvariance
import PHI1Paper.UniformErrorSuprema
import PHI1Paper.UniformHausdorff
import PHI1Paper.UniformLocalization

-- Proposition 2.2
#print axioms PHI1ACFree.ArticleEquivariance.equivariance
-- Theorem 3.1
#print axioms PhiMeans.ChoiceFree.PHI1.Cons_Hausdorff_of_complete
#print axioms PHI1Classical.PhiMeans.ChoiceFree.PHI1.Cons_Hausdorff_of_complete  -- twin without hypotheses
#print axioms PHI1Paper.Bridge.consistency_mathlib  -- Mathlib
-- Theorem 3.2
#print axioms PhiMeans.ChoiceFree.PHI1.UnifCons_Hausdorff
#print axioms PHI1Classical.PhiMeans.ChoiceFree.PHI1.UnifCons_Hausdorff  -- twin without hypotheses
#print axioms PHI1Paper.Bridge.uniformConsistency_mathlib  -- Mathlib
-- Theorem 3.3
#print axioms PhiMeans.ChoiceFree.PHI1.centered_consistency_Hausdorff
#print axioms PHI1Classical.PhiMeans.ChoiceFree.PHI1.centered_consistency_Hausdorff  -- twin without hypotheses
-- Corollary 1
#print axioms PhiMeans.ChoiceFree.PHI1.Minimizers.continuous
#print axioms PhiMeans.ChoiceFree.PHI1.SetTarget.ordinary
#print axioms PhiMeans.ChoiceFree.PHI1.SetTarget.centered
#print axioms PhiMeans.ChoiceFree.PHI1.meanFunction_of_graph
#print axioms PHI1Classical.PhiMeans.ChoiceFree.PHI1.meanFunction_of_graph  -- twin without hypotheses
-- Corollary 2
#print axioms PhiMeans.ChoiceFree.PHI1.ordinary_dataDependent_Hausdorff
#print axioms PhiMeans.ChoiceFree.PHI1.centered_dataDependent_Hausdorff
#print axioms PHI1Classical.PhiMeans.ChoiceFree.PHI1.ordinary_dataDependent_Hausdorff  -- twin without hypotheses
#print axioms PHI1Classical.PhiMeans.ChoiceFree.PHI1.centered_dataDependent_Hausdorff  -- twin without hypotheses
-- Proposition 3.4
#print axioms PhiMeans.ChoiceFree.CutEuclidean.cutRoundAngular_antipodalPair_meanSet
-- Lemma 4.1
#print axioms PhiMeans.ChoiceFree.PHI1.lemFinite_forward
#print axioms PhiMeans.ChoiceFree.PHI1.CountableCharts.growth_from_basis
#print axioms PHI1Classical.PhiMeans.ChoiceFree.PHI1.lemFinite_forward  -- twin without hypotheses
-- Remark 3
#print axioms PhiMeans.ChoiceFree.PHI1.lemFinite_converse_length_of_pointCC
#print axioms PHI1Classical.PhiMeans.ChoiceFree.PHI1.lemFinite_converse_length_of_pointCC  -- twin without hypotheses
#print axioms PHI1Paper.ClassicalHopfRinow.countable_base_of_length  -- Mathlib
-- Lemma 4.2
#print axioms PhiMeans.ChoiceFree.PHI1.lipschitz
#print axioms PHI1Classical.PhiMeans.ChoiceFree.PHI1.lipschitz  -- twin without hypotheses
-- Theorem 4.3
#print axioms PhiMeans.ChoiceFree.PHI1.diametro
#print axioms PHI1Classical.PhiMeans.ChoiceFree.PHI1.diametro  -- twin without hypotheses
#print axioms PHI1Paper.Bridge.diametro_mathlib  -- Mathlib
-- Lemma 4.4
#print axioms PhiMeans.ChoiceFree.PHI1.argmin_Hausdorff
#print axioms PHI1Classical.PhiMeans.ChoiceFree.PHI1.argmin_Hausdorff  -- twin without hypotheses
-- Lemma 4.5
#print axioms PhiMeans.ChoiceFree.PHI1.compactGC_errorSup
#print axioms PHI1Classical.PhiMeans.ChoiceFree.PHI1.compactGC_errorSup  -- twin without hypotheses
-- Lemma 4.6
#print axioms PhiMeans.ChoiceFree.PHI1.compactTight
#print axioms PHI1Classical.PhiMeans.ChoiceFree.PHI1.compactTight  -- twin without hypotheses
-- Lemma 4.7
#print axioms PhiMeans.ChoiceFree.PHI1.compactGCUnif_errorSup
#print axioms PHI1Classical.PhiMeans.ChoiceFree.PHI1.compactGCUnif_errorSup  -- twin without hypotheses
-- Lemma 4.8
#print axioms PhiMeans.ChoiceFree.PHI1.glivenko_errorSup
#print axioms PHI1Classical.PhiMeans.ChoiceFree.PHI1.glivenko_errorSup  -- twin without hypotheses
-- Lemma 4.9
#print axioms PhiMeans.ChoiceFree.PHI1.compactTightUnif
#print axioms PHI1Classical.PhiMeans.ChoiceFree.PHI1.compactTightUnif  -- twin without hypotheses
-- Lemma 4.10
#print axioms PhiMeans.ChoiceFree.PHI1.contt_continuousObjectives
#print axioms PHI1Classical.PhiMeans.ChoiceFree.PHI1.contt_continuousObjectives  -- twin without hypotheses
-- Lemma 4.11
#print axioms PhiMeans.ChoiceFree.PHI1.epi_continuousObjectives
#print axioms PHI1Classical.PhiMeans.ChoiceFree.PHI1.epi_continuousObjectives  -- twin without hypotheses
-- Proposition 5.1
#print axioms PhiMeans.ChoiceFree.PHI1.chebyshev
#print axioms PHI1Classical.PhiMeans.ChoiceFree.PHI1.chebyshev  -- twin without hypotheses
-- Proposition 5.2
#print axioms PhiMeans.ChoiceFree.PHI1.twoPointInterval_power_explicit
#print axioms PhiMeans.ChoiceFree.PHI1.twoPointInterval_power_existsUnique
#print axioms PHI1Classical.PhiMeans.ChoiceFree.PHI1.twoPointInterval_power_existsUnique  -- twin without hypotheses
-- Proposition 5.3
#print axioms PhiMeans.ChoiceFree.PHI1.twoPoint_scale_invariance
#print axioms PHI1Classical.PhiMeans.ChoiceFree.PHI1.twoPoint_scale_invariance  -- twin without hypotheses
-- Lemma 6.1
#print axioms PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Riemannian.bisector_null
-- Theorem 6.2
#print axioms PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Riemannian.symmetric_mean
-- Lemma A.1
#print axioms PhiMeans.ChoiceFree.PHI1.powergamma
#print axioms PHI1Classical.PhiMeans.ChoiceFree.PHI1.powergamma  -- twin without hypotheses
-- Lemma A.2
#print axioms PhiMeans.ChoiceFree.cutGrowthCharacteristic_exponential_dominion
-- Lemma A.3
#print axioms PhiMeans.ChoiceFree.cutGrowthCharacteristic_increment_le
#print axioms PhiMeans.ChoiceFree.cutLoss_midpoint_le_of_triangle
-- Proposition E.1
#print axioms PhiMeans.ChoiceFree.TreeSymmetry.projective_symmetry_iff_unique_leaf_relabeling
#print axioms PhiMeans.ChoiceFree.TreeSymmetry.conical_symmetry_iff_unique_leaf_relabeling
-- Appendix F
#print axioms PHI1Paper.CyclicEight.classification
-- Appendix G
#print axioms PHI1Paper.CyclicEight.impossible
#print axioms PHI1Paper.CyclicEight.lifts
