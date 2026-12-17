module

meta import PHI1Paper.ClassicalizeCmd
import PHI1Paper.ClassicalChoice
import PHI1Paper.ArgminTheorem
import PHI1Paper.ArticleCompactFamilies
import PHI1Paper.CenteredHausdorff
import PHI1Paper.CenteredVaryingLosses
import PHI1Paper.ChebyshevLimit
import PHI1Paper.EnvelopeArzelaAscoli
import PHI1Paper.FixedHausdorff
import PHI1Paper.GrowthAppendix
import PHI1Paper.LengthConverse
import PHI1Paper.MeanFunction
import PHI1Paper.MetricSymmetry
import PHI1Paper.OrdinaryVaryingLosses
import PHI1Paper.Population
import PHI1Paper.TwoPointPowerInterval
import PHI1Paper.TwoPointScaleInvariance
import PHI1Paper.UniformErrorSuprema
import PHI1Paper.UniformHausdorff
import PHI1Paper.UniformLocalization

/-! # The numbered results with excluded middle and the choice hypotheses discharged

Each line below re-derives, from the same declaration of the choice-free development, a theorem
`PHI1Classical.<name>` in which every hypothesis of the form `∀ P : Prop, P ∨ ¬ P`, `PointCC X` or
`HasDescriptions X` has been replaced by a proof from the axiom of choice. Nothing else changes.
The new theorems use `Classical.choice`; the originals do not.
-/

open PHI1Paper.Classicalize

classicalize PhiMeans.ChoiceFree.PHI1.Cons_Hausdorff_of_complete
classicalize PhiMeans.ChoiceFree.PHI1.UnifCons_Hausdorff
classicalize PhiMeans.ChoiceFree.PHI1.admissible_envelope_arzela_ascoli
classicalize PhiMeans.ChoiceFree.PHI1.centered_consistency_Hausdorff
classicalize PhiMeans.ChoiceFree.PHI1.centered_dataDependent_Hausdorff
classicalize PhiMeans.ChoiceFree.PHI1.ordinary_dataDependent_Hausdorff
classicalize PhiMeans.ChoiceFree.PHI1.lipschitz
classicalize PhiMeans.ChoiceFree.PHI1.diametro
classicalize PhiMeans.ChoiceFree.PHI1.argmin_Hausdorff
classicalize PhiMeans.ChoiceFree.PHI1.compactGC_errorSup
classicalize PhiMeans.ChoiceFree.PHI1.compactTight
classicalize PhiMeans.ChoiceFree.PHI1.compactGCUnif_errorSup
classicalize PhiMeans.ChoiceFree.PHI1.glivenko_errorSup
classicalize PhiMeans.ChoiceFree.PHI1.compactTightUnif
classicalize PhiMeans.ChoiceFree.PHI1.contt_continuousObjectives
classicalize PhiMeans.ChoiceFree.PHI1.epi_continuousObjectives
classicalize PhiMeans.ChoiceFree.PHI1.chebyshev
classicalize PhiMeans.ChoiceFree.PHI1.twoPoint_scale_invariance
classicalize PhiMeans.ChoiceFree.PHI1.symm_of_strictProfiles_cutBorelMetricSwaps
classicalize PhiMeans.ChoiceFree.PHI1.powergamma
classicalize PhiMeans.ChoiceFree.PHI1.lemFinite_forward
classicalize PhiMeans.ChoiceFree.PHI1.lemFinite_converse_length_of_pointCC
classicalize PhiMeans.ChoiceFree.PHI1.meanFunction_of_graph
classicalize PhiMeans.ChoiceFree.PHI1.ordinary_mean_graph
classicalize PhiMeans.ChoiceFree.PHI1.twoPointInterval_power_existsUnique
