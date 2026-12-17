# Lean formalisation of “Uniform Consistency of Generalized Fréchet Means”

A Lean 4 formalisation of *Uniform Consistency of Generalized Fréchet Means* (Aveni, Bladt, Mukherjee; Electronic Journal of Statistics, submission EJS2607-008) without the axiom of choice. Every theorem, proposition, lemma and corollary of the article is stated and proved in Lean 4.32.2 with Mathlib (commit `905b95818eb32af7874a58b427f50c1711a5e96c`), as are Remark 3 and the classification of Appendices F and G; the table at the end gives their Lean names. The Lean statements of the table, except the twins † and the Mathlib forms described below, are proved from the axioms `propext` and `Quot.sound` alone: not `Classical.choice`, not `sorry`. Excluded middle and two weak choice principles enter only as explicit hypotheses of the theorems that need them. The Lean files are in `src/`.

## Check

Run `bash check.sh` in this folder. It needs Python 3.9 or newer and takes a few seconds; it does not run Lean. The folder contains the record made when the library was compiled with Lean: for each of the 819 Lean files, the return code of Lean and the hashes of the source and of the log, and, for 53 audit modules, the axioms of all 26,720 declarations of the library, computed with Lean's `collectAxioms`. The script checks that the record is complete and agrees with the sources; that the sources contain no `sorry`, `axiom` or `native_decide`; that no declaration depends on `sorryAx` or on an axiom other than `propext`, `Quot.sound` and `Classical.choice`; and that `Classical.choice` occurs only in nine files, which hold the translations to Mathlib and the twins. It also compares the axioms of the 65 Lean statements of `Check.lean` with `expected_output.txt`, and ends with

```
OK: all 65 statements of Check.lean are proved; 39 of them depend only on propext and Quot.sound.
```

`bash check.sh --recompile` compiles the library again with Lean and Mathlib (several hours), checks the new build against the record, and runs `Check.lean` with Lean itself. `STATEMENTS.md` puts each statement of the article beside its Lean text and lists the differences.

## Reading the statements

The real numbers are Dedekind cuts (`C`, `CutReal`), not Mathlib's `ℝ`; a metric is `d : DistanceData C X`, a probability measure is a countably additive set function `μ : CutMeasure X` with `μ.total = 1`, and a loss is `φ : C → C`. Measures are supplied as hypotheses: the product space of an independent sample and the Lebesgue, Haar and Riemannian volume measures are not constructed. A sample is a sequence `T : ℕ → Ω → X` of pairwise independent measurable maps with law `μ` on a complete probability space `(Ω, ν)`, and “almost surely” is written as a measurable null set outside which the statement holds at every point. Where a Lean statement differs from the printed one, `STATEMENTS.md` says so.

Three hypotheses mark where classical logic or choice would otherwise enter: `em : ∀ P : Prop, P ∨ ¬ P` (excluded middle), `PointCC X` (countable choice for sequences of sets of points of `X`) and `HasDescriptions X` (a point that is uniquely specified can be extracted). They are hypotheses of the theorems that need them, not axioms. A theorem marked † has a twin `PHI1Classical.<full name>` without these hypotheses, proved with `Classical.choice`, and the statements for Mathlib's real numbers, measures and metric spaces use `Classical.choice` as well. Remark 3 says that countable choice makes the countable base of Lemma 4.1 redundant: `lemFinite_converse_length_of_pointCC` proves this from `PointCC`, and `growth_from_basis` is the converse of Lemma 4.1 with a countable base, without choice.

Not formalised: the deformed sphere of Section 6 (an example worked by hand; `STATEMENTS.md` has a computation that takes its distance and volumes as hypotheses), the data analysis of Section 7 with its computations and figures, the distance formula (9) on the four-leaf cone, the theorems that the article cites (Deza et al. on the symmetries of the metric cone, the empirical-process results quoted for Lemma 4.8), and the remaining examples and remarks of the running text (`STATEMENTS.md` lists those that are formalised).

The code refers to the results by descriptive names. This table gives their numbers in the article. The namespaces `PhiMeans.ChoiceFree.PHI1.`, `PhiMeans.ChoiceFree.` and `PHI1Paper.` are omitted; the full names are in `Check.lean`.

| Article | Lean | File (in `src/`) |
|---|---|---|
| Proposition 2.2 | `PHI1ACFree.ArticleEquivariance.equivariance` | `PHI1ACFree/ArticleEquivariance.lean` |
| Theorem 3.1 | `Cons_Hausdorff_of_complete`†; Mathlib: `Bridge.consistency_mathlib` | `PHI1Paper/FixedHausdorff.lean` |
| Theorem 3.2 | `UnifCons_Hausdorff`†; Mathlib: `Bridge.uniformConsistency_mathlib` | `PHI1Paper/UniformHausdorff.lean` |
| Theorem 3.3 | `centered_consistency_Hausdorff`† | `PHI1Paper/CenteredHausdorff.lean` |
| Corollary 1 | `Minimizers.continuous`, `SetTarget.ordinary`, `SetTarget.centered`, `meanFunction_of_graph`† | `PHI1Paper/MinimizerContinuity.lean`, `PHI1Paper/SetPopulation.lean`, `PHI1Paper/MeanFunction.lean` |
| Corollary 2 | `ordinary_dataDependent_Hausdorff`†, `centered_dataDependent_Hausdorff`† | `PHI1Paper/OrdinaryVaryingLosses.lean`, `PHI1Paper/CenteredVaryingLosses.lean` |
| Proposition 3.4 | `CutEuclidean.cutRoundAngular_antipodalPair_meanSet` | `PHI1Paper/RoundAngularMeans.lean` |
| Lemma 4.1 | `lemFinite_forward`†, `CountableCharts.growth_from_basis` | `PHI1Paper/Population.lean`, `PHI1Paper/BasisGrowth.lean` |
| Remark 3 | `lemFinite_converse_length_of_pointCC`†; Mathlib: `ClassicalHopfRinow.countable_base_of_length` | `PHI1Paper/LengthConverse.lean` |
| Lemma 4.2 | `lipschitz`† | `PHI1Paper/Population.lean` |
| Theorem 4.3 | `diametro`†; Mathlib: `Bridge.diametro_mathlib` | `PHI1Paper/Population.lean` |
| Lemma 4.4 | `argmin_Hausdorff`† | `PHI1Paper/ArgminTheorem.lean` |
| Lemma 4.5 | `compactGC_errorSup`† | `PHI1Paper/UniformErrorSuprema.lean` |
| Lemma 4.6 | `compactTight`† | `PHI1Paper/FixedHausdorff.lean` |
| Lemma 4.7 | `compactGCUnif_errorSup`† | `PHI1Paper/UniformErrorSuprema.lean` |
| Lemma 4.8 | `glivenko_errorSup`† | `PHI1Paper/UniformErrorSuprema.lean` |
| Lemma 4.9 | `compactTightUnif`† | `PHI1Paper/UniformLocalization.lean` |
| Lemma 4.10 | `contt_continuousObjectives`† | `PHI1Paper/ArticleCompactFamilies.lean` |
| Lemma 4.11 | `epi_continuousObjectives`† | `PHI1Paper/ArticleCompactFamilies.lean` |
| Proposition 5.1 | `chebyshev`† | `PHI1Paper/ChebyshevLimit.lean` |
| Proposition 5.2 | `twoPointInterval_power_explicit`, `twoPointInterval_power_existsUnique`† | `PHI1Paper/TwoPointPowerInterval.lean` |
| Proposition 5.3 | `twoPoint_scale_invariance`† | `PHI1Paper/TwoPointScaleInvariance.lean` |
| Lemma 6.1 | `Hausdorff.AtlasConstruction.Riemannian.bisector_null` | `PHI1Paper/GateArticle.lean` |
| Theorem 6.2 | `Hausdorff.AtlasConstruction.Riemannian.symmetric_mean` | `PHI1Paper/GateArticle.lean` |
| Lemma A.1 | `powergamma`† | `PHI1Paper/GrowthAppendix.lean` |
| Lemma A.2 | `cutGrowthCharacteristic_exponential_dominion` | `PHI1Paper/ExponentialDominion.lean` |
| Lemma A.3 | `cutGrowthCharacteristic_increment_le`, `cutLoss_midpoint_le_of_triangle` | `PHI1Paper/GrowthCharacteristic.lean`, `PHI1Paper/LossGrowth.lean` |
| Proposition E.1 | `TreeSymmetry.projective_symmetry_iff_unique_leaf_relabeling`, `TreeSymmetry.conical_symmetry_iff_unique_leaf_relabeling` | `PHI1Paper/Native/ChoiceFreePHI1TreeSymmetry.lean` |
| Appendix F | `CyclicEight.classification` | `PHI1Paper/EightClassification.lean` |
| Appendix G | `CyclicEight.impossible`, `CyclicEight.lifts` | `PHI1Paper/EightLifts.lean` |
