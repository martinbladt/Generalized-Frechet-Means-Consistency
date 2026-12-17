# Statements of the article and their Lean formalisations

This file puts each statement of “Uniform Consistency of Generalized Fréchet Means” beside the Lean statements that formalise it. `README.md` has the summary table and the check. Numbers such as Theorem 3.2 or Lemma 4.7 are those of the article. Each entry gives the statement of the article, quoted from the manuscript with its macros expanded, then each Lean declaration with its file and line, its transitive axioms, and its statement (the Lean text up to `:=`, with its docstring). A paragraph “Differences” says where the Lean statement is not literally the printed one.

## 1. Reading the Lean statements

Names are written without their namespace `PhiMeans.ChoiceFree.PHI1.` when that prefix is unambiguous; each entry gives the full name. The displayed Lean text starts at the docstring of the declaration; binders introduced by a `variable` command of the file (for instance `X`, `Ω`, `[MeasurableSpace X]`, `em`, `φ`) are not repeated, and universe levels are omitted. Some docstrings in the sources say "the archive": this means the present folder. The notation that occurs in nearly every statement:

| Lean | Meaning in the article |
|---|---|
| `C`, `CutReal` | The real numbers of the formalisation: Dedekind cuts of rational numbers. Not Mathlib's `ℝ`, except in the Mathlib forms. |
| `X`, `[MeasurableSpace X]` | The space (a type) and its σ-algebra of measurable sets. |
| `d : DistanceData C X` | The metric, with values in `C`. |
| `BorelCompatible d` | Every open set of `d` is measurable. |
| `ProperMetric d` | The Heine–Borel property: every closed ball of integer radius around a point has the finite-subcover property. |
| `μ : CutMeasure X`, `μ.total = 1` | A probability measure with values in `C`. |
| `φ : C → C`, `hφ : FiniteGrowthLoss φ` | A loss in Φ_ex: `AdmissibleLoss φ` (the class Φ) together with the finite unit-step bound (γ_φ < ∞). |
| `FiniteAt μ d φ p`, `FiniteSomewhere μ d φ` | The objective F^φ_μ(p) = ∫ φ(d(p,y)) μ(dy) is finite at `p`, respectively at some point. |
| `meanSet μ d φ` | The φ-mean set 𝔪^φ_μ, the set of minimizers of F^φ_μ. |
| `em : ∀ P : Prop, P ∨ ¬ P` | Excluded middle, an explicit hypothesis of the theorems that need it. It is not an axiom of the development. |
| `PointCC X`, `HasDescriptions X` | Countable choice for sequences of sets of points of `X`; the possibility of extracting a point that is uniquely specified. Hypotheses of the theorems that need them. |
| `T : ℕ → Ω → X`, `hT`, `hMap`, `hind` | The sample: measurable maps on a probability space `(Ω, ν)`, each with law `μ`, pairwise independent; `hComplete` says that `ν` is complete. |
| `∃ E, MeasurableSet E ∧ ν.value E = 0 ∧ ∀ ω ∉ E, …` | “Almost surely”: a measurable null set outside which the statement holds at every point. |
| `Intrinsic d`, `CompactAt d p`, `Basis d A` | `d` is a length metric; `p` has a compact neighbourhood; `A : ℕ → Set X` is a countable base. |
| `oneSidedHausdorff`, `CutConvergesTo` | The one-sided Hausdorff distance d_∞ of the article, and convergence of a sequence of cut reals. |

The objects are as follows. A *metric space* is a type with a distance valued in `C`; a set is compact when every open cover has a finite subcover. A *probability measure* is a countably additive set function of total mass one on a σ-algebra containing the Borel sets, supplied as a hypothesis; the development constructs finitely supported laws, summable mixtures of them and laws with a bounded density with respect to a supplied finite reference measure, and it does not construct Lebesgue, Haar or Riemannian volume measures or the product space of an independent sample. A *Riemannian manifold* is a connected Hausdorff space with an atlas of charts onto open subsets of ℝⁿ and a positive definite metric tensor whose first and second derivatives are continuous, the charts being compatible to first order; its distance is the infimum of lengths of piecewise C¹ curves, and the volume is a supplied Borel measure that is a normalized Hausdorff measure in the chart dimension. In the Mathlib forms (`PHI1Paper.Bridge.*`) the objects are Mathlib's: a proper metric space with `OpensMeasurableSpace`, a `Measure` that is a probability measure, losses `φ : ℝ → ℝ`, the lower Lebesgue integral, `ae` statements, `IsCompact`.

## 2. Statements of the article and their formalisations

### Proposition 2.2 (Equivariance under isometries)

**Article.**

```latex
Let $(\mathcal X,\rho_\mathcal X)$ and $(\mathcal Y,\rho_\mathcal Y)$ be metric spaces and let $T:\mathcal X\to\mathcal Y$ be an isometry (i.e.\ a distance-preserving bijection). Then for every $\phi\in\Phi$ and every $\mu\in\mathcal P(\mathcal X)$,
$$F^\phi_{T_\ast\mu}\circ T=F^\phi_\mu \qquad\text{and}\qquad \mathfrak m^\phi_{T_\ast\mu}=T(\mathfrak m^\phi_\mu).$$
```

**Lean.**

- `PHI1ACFree.ArticleEquivariance.equivariance` — `src/PHI1ACFree/ArticleEquivariance.lean:53` — axioms: `Quot.sound`, `propext`
```lean
/-- Literal two-part conclusion of PHI1 Proposition `equivariance`, for every
supplied finite Borel measure and hence every supplied probability law. -/
theorem equivariance (e : X ≃ Y)
    (hIso : ∀ a b, dy.dist (e a) (e b)=dx.dist a b)
    (μ : @CutMeasure X (cutBorelSpace dx)) (loss : CutReal → CutReal) :
    (∀ x, @radialObjective Y (cutBorelSpace dy) (imageLaw dx dy e hIso μ) dy loss (e x) =
      @radialObjective X (cutBorelSpace dx) μ dx loss x) ∧
    @radialMinimizers Y (cutBorelSpace dy) (imageLaw dx dy e hIso μ) dy loss =
      e '' @radialMinimizers X (cutBorelSpace dx) μ dx loss :=
```

### Theorem 3.1

**Article.**

```latex
Let $(\mathcal X,\rho)$ be a metric space with the Heine--Borel property, $\phi\in\Phi_{\mathrm{ex}}$, and $\mu\in\mathcal P(\mathcal X)$ be such that $F^\phi_\mu$ is finite somewhere. Then, as $n\to\infty$,
$$\rho_\infty\left(\mathfrak m^\phi_n,\mathfrak m^\phi\right)\overset{\boldsymbol\mu-\mathrm{as}}{\to}0.$$
```

**Lean.**

- `PhiMeans.ChoiceFree.PHI1.Cons_Hausdorff_of_complete` — `src/PHI1Paper/FixedHausdorff.lean:65` — axioms: `Quot.sound`, `propext`
```lean
/-- Article `Cons` with a literal cut-valued one-sided Hausdorff distance.
The positive sample sizes are indexed as `n+1`. The population and every
positive-prefix empirical mean set are nonempty and compact, proved rather
than assumed. The proof fields used in the distance are propositions. -/
theorem Cons_Hausdorff_of_complete (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (hComplete : MeasureUniqueness.IsCompleteCutMeasure ν)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (φ : C → C) (hφ : FiniteGrowthLoss φ) (hSome : FiniteSomewhere μ d φ)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    let A (ω : Ω) (n : ℕ) := cutArgminSet (cutEmpiricalRadialCost d φ (fun i => T i ω) (n+1)) univ
    let B := meanSet μ d φ
    ∃ hB : B.Nonempty, ∃ hBc : HasFiniteCutOpenSubcovers.{u,u} d B,
    ∃ hA : ∀ ω n, (A ω n).Nonempty ∧ HasFiniteCutOpenSubcovers.{u,u} d (A ω n),
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧ ∀ ω ∉ E,
      CutConvergesTo (fun n => oneSidedHausdorff em d (A ω n) B (hA ω n).1 (hA ω n).2 hB) 0 := by
```

- `PHI1Classical.PhiMeans.ChoiceFree.PHI1.Cons_Hausdorff_of_complete` — `src/PHI1Paper/ClassicalWrappers.lean:34` — axioms: `Classical.choice`, `Quot.sound`, `propext`
```lean
classicalize PhiMeans.ChoiceFree.PHI1.Cons_Hausdorff_of_complete
```
  *The same statement without the hypotheses `em`, `PointCC` and `HasDescriptions`, which are proved from `Classical.choice`.*

- `PHI1Paper.Bridge.consistency_mathlib` — `src/PHI1Paper/BridgeSampling.lean:134` — axioms: `Classical.choice`, `Quot.sound`, `propext`
```lean
/-- **Almost sure Hausdorff consistency** (Theorem `Cons_Hausdorff` of the archive) for Mathlib
measures.  `T k : Ω → X` are pairwise independent random variables with law `P` on a complete
probability space.  Almost surely the empirical mean sets of the first `n+1` observations lie
eventually in every `ε`-neighbourhood of the population mean set; all these mean sets are
non-empty and compact. -/
theorem consistency_mathlib (P : Measure X) [IsProbabilityMeasure P] (hφ : FiniteGrowthLossR φ)
    (hSome : ∃ p, radialL P φ p ≠ ⊤)
    (ν : Measure Ω) [IsProbabilityMeasure ν] [ν.IsComplete]
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k)) (hMap : ∀ k, ν.map (T k) = P)
    (hind : ∀ i j, i ≠ j → IndepFun (T i) (T j) ν) :
    (meanSetR P φ).Nonempty ∧ IsCompact (meanSetR P φ) ∧
    (∀ ω n, (empMeanSet φ (fun i => T i ω) (n + 1)).Nonempty ∧
        IsCompact (empMeanSet φ (fun i => T i ω) (n + 1))) ∧
    ∀ᵐ ω ∂ν, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ empMeanSet φ (fun i => T i ω) (n + 1),
      ∃ y ∈ meanSetR P φ, dist x y < ε := by
```
  *The statement for Mathlib's real numbers, metric spaces and measures; it uses `Classical.choice`.*

**Differences.** The conclusion is stated for a sample of pairwise independent measurable maps on a complete probability space, each with law μ: the population and the empirical mean sets are nonempty and compact, and there is a measurable null set outside which the one-sided Hausdorff distance tends to 0 at every sample point. In the Mathlib form the losses are the functions φ : ℝ → ℝ that are convex on [0,∞), vanish at 0, are nonnegative and strictly increasing there, and satisfy φ(x+1) ≤ G(φ(x)+φ(1)) for some G ≥ 1 (`FiniteGrowthLossR`); the mean set is the set of minimizers of the lower integral x ↦ ∫ φ(d(x,y)) dμ(y).

### Theorem 3.2

**Article.**

```latex
Let $(\mathcal X,\rho)$ be a metric space with the Heine--Borel property, $\mu\in\mathcal P(\mathcal X)$, and $\Psi\subseteq\Phi_{\mathrm{ex}}$ a non-empty compact family dominated from above by an envelope $\psi\in\Phi_{\mathrm{ex}}$ such that $F^\psi_\mu$ is finite at one, hence every, point of $\mathcal X$.  Assume that $F^\phi_\mu$ has a unique minimizer for every $\phi\in\Psi$. Then as $n\to\infty$,
$$\sup_{\phi\in\Psi}\rho_{\infty}(\mathfrak m_n^\phi,\mathfrak m^\phi)\overset{\boldsymbol\mu-\mathrm{as}}{\to}0.$$
```

**Lean.**

- `PhiMeans.ChoiceFree.PHI1.UnifCons_Hausdorff` — `src/PHI1Paper/UniformHausdorff.lean:112` — axioms: `Quot.sound`, `propext`
```lean
/-- Literal supremum-distance convergence for the article's dominated
compact family theorem, with an actual scalar sequence at every n+1. -/
theorem UnifCons_Hausdorff (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (hComplete : MeasureUniqueness.IsCompleteCutMeasure ν)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, FiniteGrowthLoss φ) (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) (hCompact : HasLossOpenSubcovers.{u} Ψ)
    (hUnique : ∀ φ : Ψ, ∀ x ∈ meanSet μ d φ.val, ∀ y ∈ meanSet μ d φ.val, x = y)
    (T : ℕ → Ω → X) (hT : ∀ i, Measurable (T i))
    (hMap : ∀ i, ν.map (T i) (hT i) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, CutConvergesTo
        (fun n => dominatedHausdorffSup em μ hProb d hBorel hProper Ψ hne ψ hψ hΨ hDom hSome hCompact (fun i => T i ω) n) 0 := by
```

- `PHI1Classical.PhiMeans.ChoiceFree.PHI1.UnifCons_Hausdorff` — `src/PHI1Paper/ClassicalWrappers.lean:35` — axioms: `Classical.choice`, `Quot.sound`, `propext`
```lean
classicalize PhiMeans.ChoiceFree.PHI1.UnifCons_Hausdorff
```
  *The same statement without the hypotheses `em`, `PointCC` and `HasDescriptions`, which are proved from `Classical.choice`.*

- `PHI1Paper.Bridge.uniformConsistency_mathlib` — `src/PHI1Paper/BridgeSampling.lean:268` — axioms: `Classical.choice`, `Quot.sound`, `propext`
```lean
/-- **Uniform consistency** (the headline theorem of the paper, `UnifCons` of the archive) for
Mathlib measures.  Let `Ψ` be a family of losses of the class `Φ_ex`, dominated by a loss `ψ`
for which the radial objective of `P` is finite somewhere, compact in the compact-open topology,
and such that every `φ ∈ Ψ` has a unique population mean.  Then almost surely, for every
`ε > 0` the empirical mean sets of all `φ ∈ Ψ` are, from some sample size on and simultaneously
for all `φ ∈ Ψ`, within `ε` of the population mean. -/
theorem uniformConsistency_mathlib (P : Measure X) [IsProbabilityMeasure P]
    (Ψ : Set (ℝ → ℝ)) {ψ : ℝ → ℝ} (hψ : FiniteGrowthLossR ψ)
    (hΨ : ∀ φ ∈ Ψ, FiniteGrowthLossR φ) (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : ∃ p, radialL P ψ p ≠ ⊤) (hCompact : HasLossOpenSubcoversR.{u} Ψ)
    (hUnique : ∀ φ ∈ Ψ, ∀ x ∈ meanSetR P φ, ∀ y ∈ meanSetR P φ, x = y)
    (ν : Measure Ω) [IsProbabilityMeasure ν] [ν.IsComplete]
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k)) (hMap : ∀ k, ν.map (T k) = P)
    (hind : ∀ i j, i ≠ j → IndepFun (T i) (T j) ν) :
    (∀ φ ∈ Ψ, (meanSetR P φ).Nonempty ∧ IsCompact (meanSetR P φ)) ∧
    ∀ᵐ ω ∂ν, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ φ ∈ Ψ,
      ∀ x ∈ empMeanSet φ (fun i => T i ω) (n + 1), ∀ y ∈ meanSetR P φ, dist x y < ε := by
```
  *The statement for Mathlib's real numbers, metric spaces and measures; it uses `Classical.choice`.*

**Differences.** The compactness of the family Ψ is the hypothesis `HasLossOpenSubcovers Ψ`: every cover of Ψ by sets that are open in the compact-open topology on [0,∞) (defined directly by uniform closeness on bounded intervals) has a finite subcover. In the Mathlib form it is `HasLossOpenSubcoversR`; its equivalence with `IsCompact` in a topology of Mathlib is not proved. The envelope ψ ∈ Φ_ex with F^ψ_μ finite somewhere and the unique minimizer of each F^φ_μ, φ ∈ Ψ, are hypotheses, as in the article.

### Theorem 3.3 (Consistency under a centred moment condition)

**Article.**

```latex
Let $(\mathcal X,\rho)$ have the Heine--Borel property, $\mu\in\mathcal P(\mathcal X)$, and $\Psi\subseteq\Phi$ be non-empty and compact. For $R>0$ define
\begin{equation}
H_R(r):=\sup_{\phi\in\Psi}\bigl[\phi(r+R)-\phi(r)\bigr],\qquad r\geq0.
\end{equation}
Assume that $\int H_R(\rho(z,y))\,\mu(\mathrm{d} y)<\infty$ for every $R>0$ at some $z\in\mathcal X$. Then the criteria $G^\phi_{\mu,z}$ are finite and continuous, with non-empty compact minimizer sets $\mathfrak m^\phi_{\mu,z}:=\operatorname*{arg\,min}_{x\in\mathcal X}G^\phi_{\mu,z}(x)$. If $\Psi$ is a singleton, or if each $\mathfrak m^\phi_{\mu,z}$ is a singleton, then
\[
\sup_{\phi\in\Psi}\rho_\infty(\mathfrak m^\phi_n,\mathfrak m^\phi_{\mu,z})
\overset{\boldsymbol\mu-\mathrm{as}}{\longrightarrow}0.
\]
```

**Lean.**

- `PhiMeans.ChoiceFree.PHI1.centered_consistency_Hausdorff` — `src/PHI1Paper/CenteredHausdorff.lean:155` — axioms: `Quot.sound`, `propext`
```lean
/-- Literal supremum-distance convergence from the article, under its
choice-free complete supplied sampling-space convention. Both the
singleton/nonunique and compact/unique branches are included. -/
theorem centered_consistency_Hausdorff (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (hComplete : MeasureUniqueness.IsCompleteCutMeasure ν)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z)
    (hRegular : Ψ.Subsingleton ∨ (∀ φ : Ψ,
      ∀ x ∈ cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ,
      ∀ y ∈ cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ, x = y))
    (T : ℕ → Ω → X) (hT : ∀ i, Measurable (T i))
    (hMap : ∀ i, ν.map (T i) (hT i) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, CutConvergesTo
        (fun n => centeredHausdorffSup em μ hProb d hBorel hProper Ψ hne hΨ hCompact z hMoment (fun i => T i ω) n) 0 := by
```

- `PHI1Classical.PhiMeans.ChoiceFree.PHI1.centered_consistency_Hausdorff` — `src/PHI1Paper/ClassicalWrappers.lean:37` — axioms: `Classical.choice`, `Quot.sound`, `propext`
```lean
classicalize PhiMeans.ChoiceFree.PHI1.centered_consistency_Hausdorff
```
  *The same statement without the hypotheses `em`, `PointCC` and `HasDescriptions`, which are proved from `Classical.choice`.*

### Corollary 1 (Continuity of population means)

**Article.**

```latex
Under the assumptions of Theorem 3.2 or Theorem 3.3, suppose the population minimizer is unique for each $\phi\in\Psi$. Denote it by $x_\phi$, using the corresponding population criterion. Then $\phi\mapsto x_\phi$ is continuous from $\Psi$ with the compact-open topology to $(\mathcal X,\rho)$.
```

**Lean.**

- `PhiMeans.ChoiceFree.PHI1.Minimizers.continuous` — `src/PHI1Paper/MinimizerContinuity.lean:36` — axioms: `Quot.sound`, `propext`
```lean
/-- For an arbitrary carrier, the continuous map assertion for any function
specified by its minimizing property. No recovery of data from Prop occurs. -/
theorem continuous (d : DistanceData C X) (M : Ψ → Set X)
    (h : ∃! G, ContinuousMeanGraph d M G)
    (f : Ψ → X) (m : ∀ φ, f φ∈M φ) :
    @Continuous Ψ X (lossWindowTopology Ψ) (cutDistanceTopology d) f ∧
    ∀ g : Ψ → X, (∀ φ, g φ∈M φ) → g=f := by
```

- `PhiMeans.ChoiceFree.PHI1.SetTarget.ordinary` — `src/PHI1Paper/SetPopulation.lean:83` — axioms: `Quot.sound`, `propext`
```lean
theorem ordinary (S : ZFSet.{u}) [MeasurableSpace (El S)] (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure (El S)) (hProb : μ.total = 1) (d : DistanceData C (El S))
    (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, FiniteGrowthLoss φ)
    (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) (hCompact : HasLossOpenSubcovers.{u+1} Ψ)
    (hUnique : ∀ φ : Ψ, ∀ x ∈ meanSet μ d φ.val, ∀ y ∈ meanSet μ d φ.val, x = y)
    :
    ∃! m : Ψ → (El S), (∀ φ, m φ ∈ (fun φ : Ψ => meanSet μ d φ.val) φ) ∧
      @Continuous Ψ (El S) (lossWindowTopology Ψ) (cutDistanceTopology d) m :=
```

- `PhiMeans.ChoiceFree.PHI1.SetTarget.centered` — `src/PHI1Paper/SetPopulation.lean:96` — axioms: `Quot.sound`, `propext`
```lean
theorem centered (S : ZFSet.{u}) [MeasurableSpace (El S)] (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure (El S)) (hProb : μ.total = 1) (d : DistanceData C (El S))
    (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u+1} Ψ) (z : (El S))
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z)
    (hUnique : ∀ φ : Ψ, ∀ x ∈ cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ,
      ∀ y ∈ cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ, x = y)
    :
    ∃! m : Ψ → (El S), (∀ φ, m φ ∈ (fun φ : Ψ => cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ) φ) ∧
      @Continuous Ψ (El S) (lossWindowTopology Ψ) (cutDistanceTopology d) m :=
```

- `PhiMeans.ChoiceFree.PHI1.meanFunction_of_graph` — `src/PHI1Paper/MeanFunction.lean:113` — axioms: `Quot.sound`, `propext`
```lean
/-- Existence and uniqueness of a continuous data-valued function whenever
the type has descriptions, with no supplied map of minimizers. -/
theorem meanFunction_of_graph (d : DistanceData C X) (M : Ψ → Set X)
    (h : ∃! G : Set (Ψ × X), ContinuousMeanGraph d M G) (hX : HasDescriptions X) :
    ∃! m : Ψ → X, (∀ φ, m φ ∈ M φ) ∧
      @Continuous Ψ X (lossWindowTopology Ψ) (cutDistanceTopology d) m := by
```

- `PHI1Classical.PhiMeans.ChoiceFree.PHI1.meanFunction_of_graph` — `src/PHI1Paper/ClassicalWrappers.lean:56` — axioms: `Classical.choice`, `Quot.sound`, `propext`
```lean
classicalize PhiMeans.ChoiceFree.PHI1.meanFunction_of_graph
```
  *The same statement without the hypotheses `em`, `PointCC` and `HasDescriptions`, which are proved from `Classical.choice`.*

**Differences.** The graph of φ ↦ x_φ is proved functional and continuous for every type of points (`SetTarget.ordinary`, `SetTarget.centered`, `Minimizers.continuous`). That it is a function on a set `X` in the usual sense is `meanFunction_of_graph`, with the hypothesis `HasDescriptions` (a point specified uniquely can be extracted); the form without hypotheses uses `Classical.choice`.

### Corollary 2 (Data-dependent losses)

**Article.**

```latex
Under the assumptions of Corollary 1, let $\hat\phi_n$ and $\phi_\infty$ be $\Psi$-valued random variables with $\hat\phi_n\to\phi_\infty$ almost surely in the compact-open topology. Then
\[
\rho_\infty\bigl(\mathfrak m_n^{\hat\phi_n},\{x_{\phi_\infty}\}\bigr)
\overset{\boldsymbol\mu-\mathrm{as}}{\longrightarrow}0.
\]
The losses $\hat\phi_n$ may be selected from the same observations used to form $\mathfrak m_n^{\hat\phi_n}$.
```

**Lean.**

- `PhiMeans.ChoiceFree.PHI1.ordinary_dataDependent_Hausdorff` — `src/PHI1Paper/OrdinaryVaryingLosses.lean:101` — axioms: `Quot.sound`, `propext`
```lean
/-- Literal Hausdorff convergence for data-dependent losses in the
ordinary envelope setting. The target is the original population mean
set of the limiting loss; the loss and empirical objective may use the
same observations. -/
theorem ordinary_dataDependent_Hausdorff (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (hComplete : MeasureUniqueness.IsCompleteCutMeasure ν)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, FiniteGrowthLoss φ)
    (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) (hCompact : HasLossOpenSubcovers.{u} Ψ)
    (hUnique : ∀ φ : Ψ, ∀ x ∈ meanSet μ d φ.val, ∀ y ∈ meanSet μ d φ.val, x = y)
    (T : ℕ → Ω → X) (hT : ∀ i, Measurable (T i))
    (hMap : ∀ i, ν.map (T i) (hT i) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j))
    (φn : Ω → ℕ → Ψ) (φlim : Ω → Ψ)
    (hLoss : ∃ L : Set Ω, ∃ hL : MeasurableSet L, ν.value L hL = 0 ∧
      ∀ ω ∉ L, LossWindowConverges (fun n => (φn ω n).val) (φlim ω).val) :
    let A (ω : Ω) (n : ℕ) := cutArgminSet (cutEmpiricalRadialCost d (φn ω (n+1)).val (fun i => T i ω) (n+1)) univ
    let P (ω : Ω) := meanSet μ d (φlim ω).val
    let hA (ω : Ω) (n : ℕ) := empirical_argmin_nonempty_compact_of_admissible em d hProper (φn ω (n+1)).val
      (hΨ _ (φn ω (n+1)).property).admissible (fun i => T i ω) (Nat.succ_pos n)
    let hP (ω : Ω) := (familyMean_nonempty_compact em μ hProb d hBorel hProper Ψ ψ hψ hΨ hDom hSome (φlim ω)).1
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, CutConvergesTo (fun n => oneSidedHausdorff em d (A ω n) (P ω) (hA ω n).1 (hA ω n).2 (hP ω)) 0 := by
```

- `PhiMeans.ChoiceFree.PHI1.centered_dataDependent_Hausdorff` — `src/PHI1Paper/CenteredVaryingLosses.lean:243` — axioms: `Quot.sound`, `propext`
```lean
/-- Literal one-sided Hausdorff convergence for data-dependent losses.
The limiting target is the unique population argmin set; no random
population minimizer function is chosen. -/
theorem centered_dataDependent_Hausdorff (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (hComplete : MeasureUniqueness.IsCompleteCutMeasure ν)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z)
    (hUnique : ∀ φ : Ψ, ∀ x ∈ cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ,
      ∀ y ∈ cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ, x = y)
    (T : ℕ → Ω → X) (hT : ∀ i, Measurable (T i))
    (hMap : ∀ i, ν.map (T i) (hT i) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j))
    (φn : Ω → ℕ → Ψ) (φlim : Ω → Ψ)
    (hLoss : ∃ L : Set Ω, ∃ hL : MeasurableSet L, ν.value L hL = 0 ∧
      ∀ ω ∉ L, LossWindowConverges (fun n => (φn ω n).val) (φlim ω).val) :
    let F := centeredObjective em μ d Ψ hne hΨ hCompact z hMoment
    let A (ω : Ω) (n : ℕ) := cutArgminSet (cutEmpiricalRadialCost d (φn ω (n+1)).val (fun i => T i ω) (n+1)) univ
    let P (ω : Ω) := cutArgminSet (F (φlim ω)) univ
    let hA (ω : Ω) (n : ℕ) := empirical_argmin_nonempty_compact_of_admissible em d hProper (φn ω (n+1)).val
      (hΨ _ (φn ω (n+1)).property) (fun i => T i ω) (Nat.succ_pos n)
    let hP (ω : Ω) := (centered_populationMin_nonempty_compact em μ hProb d hBorel hProper Ψ hne hΨ hCompact z hMoment (φlim ω)).1
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, CutConvergesTo (fun n => oneSidedHausdorff em d (A ω n) (P ω) (hA ω n).1 (hA ω n).2 (hP ω)) 0 := by
```

- `PHI1Classical.PhiMeans.ChoiceFree.PHI1.ordinary_dataDependent_Hausdorff` — `src/PHI1Paper/ClassicalWrappers.lean:39` — axioms: `Classical.choice`, `Quot.sound`, `propext`
```lean
classicalize PhiMeans.ChoiceFree.PHI1.ordinary_dataDependent_Hausdorff
```
  *The same statement without the hypotheses `em`, `PointCC` and `HasDescriptions`, which are proved from `Classical.choice`.*

- `PHI1Classical.PhiMeans.ChoiceFree.PHI1.centered_dataDependent_Hausdorff` — `src/PHI1Paper/ClassicalWrappers.lean:38` — axioms: `Classical.choice`, `Quot.sound`, `propext`
```lean
classicalize PhiMeans.ChoiceFree.PHI1.centered_dataDependent_Hausdorff
```
  *The same statement without the hypotheses `em`, `PointCC` and `HasDescriptions`, which are proved from `Classical.choice`.*

### Proposition 3.4 (An exact equatorial mean set on $\mathbb S^2$)

**Article.**

```latex
Let $N,S\in\mathbb S^2$ be antipodal points and let
\begin{align*}
\mu_{\mathrm{eq}}=\tfrac12\delta_N+\tfrac12\delta_S.
\end{align*}
For the squared loss $\phi(t)=t^2$, the $\phi$-mean set of $\mu_{\mathrm{eq}}$ is exactly the equator
\begin{align*}
E=\{x\in\mathbb S^2:d(x,N)=d(x,S)=\pi/2\}.
\end{align*}
```

**Lean.**

- `PhiMeans.ChoiceFree.CutEuclidean.cutRoundAngular_antipodalPair_meanSet` — `src/PHI1Paper/RoundAngularMeans.lean:151` — axioms: `Quot.sound`, `propext`
```lean
/-- The printed two-point formulation, allowing a supplied antipodal point q. -/
theorem cutRoundAngular_antipodalPair_meanSet (em : ∀ P : Prop, P ∨ ¬P)
    (p q : CutCartesianUnitSphere) (hpq : q.1 = -p.1) :
    let d := cutRoundAngularDistance em
    letI : MeasurableSpace CutCartesianUnitSphere := cutBorelSpace d
    ExtendedCutIntegral.radialMinimizers (cutEqualTwoAtomMeasure em p q) d (fun t => t*t) =
      {x : CutCartesianUnitSphere | d.dist x p = cutHalf*cutPi ∧ d.dist x q = cutHalf*cutPi} := by
```

### Lemma 4.1

**Article.**

```latex
Let $\mathcal X$ be a metric space with the Heine--Borel property.
If $\mu\in\mathcal P(\mathcal X)$ and $\phi\in\Phi_{\mathrm{ex}}$, then $F_\mu^\phi$ is finite somewhere iff it is finite everywhere. Conversely, if $\mathcal X$ is an unbounded, complete, locally compact, length metric space with a countable base, $\phi\in\Phi$, and for every $\mu\in\mathcal P(\mathcal X)$, $F^\phi_\mu$ is finite everywhere iff it is finite somewhere, then $\phi\in\Phi_{\mathrm{ex}}$.
```

**Lean.**

- `PhiMeans.ChoiceFree.PHI1.lemFinite_forward` — `src/PHI1Paper/Population.lean:139` — axioms: `Quot.sound`, `propext`
```lean
/-- PHI1 `lemFinite`, forward implication only. This theorem does not
claim the article's converse characterization on unbounded ray spaces. -/
theorem lemFinite_forward (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    (d : DistanceData C X) (φ : C → C) (hφ : FiniteGrowthLoss φ)
    (hSome : FiniteSomewhere μ d φ) : ∀ x, FiniteAt μ d φ x := by
```

- `PhiMeans.ChoiceFree.PHI1.CountableCharts.growth_from_basis` — `src/PHI1Paper/BasisGrowth.lean:97` — axioms: `Quot.sound`, `propext`
```lean
/-- No sequence of points, description principle, completeness or
countable choice. A countable local basis suffices. -/
theorem growth_from_basis (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (p : X) (length : Intrinsic d)
    (hu : ∀ R : C, ∃ x, R ≤ d.dist p x) (loc : ∀ x, CompactAt d x)
    (second : ∃ A : ℕ → Set X, Basis d A)
    (φ : C → C) (hφ : AdmissibleLoss φ) :
    letI : MeasurableSpace X := cutBorelSpace d
    (∀ μ : CutMeasure X, μ.total = 1 → FiniteSomewhere μ d φ → ∀ x, FiniteAt μ d φ x) →
      FiniteGrowthLoss φ := by
```

- `PHI1Classical.PhiMeans.ChoiceFree.PHI1.lemFinite_forward` — `src/PHI1Paper/ClassicalWrappers.lean:54` — axioms: `Classical.choice`, `Quot.sound`, `propext`
```lean
classicalize PhiMeans.ChoiceFree.PHI1.lemFinite_forward
```
  *The same statement without the hypotheses `em`, `PointCC` and `HasDescriptions`, which are proved from `Classical.choice`.*

**Differences.** `lemFinite_forward` is the forward part. `growth_from_basis` is the converse for an unbounded locally compact length space with a countable base; it does not use completeness. The proof in Section 4 passes through the Hopf–Rinow theorem and a geodesic ray; with a countable base this is formalized without choice (`Hausdorff.Rinow.hopf_rinow_graphs`, in section 3 below).

### Remark 3

**Article.**

```latex
Assuming the axiom of Countable Choice, the countable base assumption becomes redundant.
```

**Lean.**

- `PhiMeans.ChoiceFree.PHI1.lemFinite_converse_length_of_pointCC` — `src/PHI1Paper/LengthConverse.lean:220` — axioms: `Quot.sound`, `propext`
```lean
/-- The geometric clause of lemFinite with the explicitly stated
countable choice, restricted to sequences of sets of points of X. -/
theorem lemFinite_converse_length_of_pointCC (em : ∀ P : Prop, P ∨ ¬ P)
    (cc : PointCC X) (d : DistanceData C X) (p : X) (h : Intrinsic d)
    (hu : ∀ R : C, ∃ x, R ≤ d.dist p x) (hc : CompactAt d p)
    (φ : C → C) (hφ : AdmissibleLoss φ) :
    letI : MeasurableSpace X := cutBorelSpace d
    (∀ μ : CutMeasure X, μ.total = 1 → FiniteSomewhere μ d φ → ∀ x, FiniteAt μ d φ x) →
      FiniteGrowthLoss φ := by
```

- `PHI1Classical.PhiMeans.ChoiceFree.PHI1.lemFinite_converse_length_of_pointCC` — `src/PHI1Paper/ClassicalWrappers.lean:55` — axioms: `Classical.choice`, `Quot.sound`, `propext`
```lean
classicalize PhiMeans.ChoiceFree.PHI1.lemFinite_converse_length_of_pointCC
```
  *The same statement without the hypotheses `em`, `PointCC` and `HasDescriptions`, which are proved from `Classical.choice`.*

- `PHI1Paper.ClassicalHopfRinow.countable_base_of_length` — `src/PHI1Paper/ClassicalHopfRinow.lean:161` — axioms: `Classical.choice`, `Quot.sound`, `propext`
```lean
/-- **Remark `rem:countable-base`.** A complete, locally compact length space has the
Heine–Borel property and a countable base, so it is separable. The countable-base hypothesis of
Lemma `lemFinite` is therefore redundant. -/
theorem countable_base_of_length [CompleteSpace X] [LocallyCompactSpace X]
    (hX : IsLengthSpace X) :
    ProperSpace X ∧ SecondCountableTopology X ∧ TopologicalSpace.SeparableSpace X := by
```
  *A statement about Mathlib's metric spaces; it uses `Classical.choice`.*

**Differences.** `lemFinite_converse_length_of_pointCC` has the hypothesis `PointCC`, countable choice for sequences of sets of points of `X`; it gives the converse of Lemma 4.1 for every unbounded length space in which one point has a compact neighbourhood. The form without hypotheses removes `PointCC`, and `countable_base_of_length` is the argument of the remark for Mathlib's metric spaces: a complete locally compact length space is proper and has a countable base.

### Lemma 4.2

**Article.**

```latex
Let $\mathcal X$ be a metric space with the Heine--Borel property and $\mu\in\mathcal P(\mathcal X)$. For all $\phi\in\Phi_{\mathrm{ex}}$, if $F_\mu^\phi$ is finite somewhere, then it is finite everywhere and locally Lipschitz continuous.
```

**Lean.**

- `PhiMeans.ChoiceFree.PHI1.lipschitz` — `src/PHI1Paper/Population.lean:175` — axioms: `Quot.sound`, `propext`
```lean
/-- PHI1 `Lipschitz`: the actual finite extended objective is finite
everywhere and locally Lipschitz from precisely the finite-growth and
finite-somewhere assumptions. This part needs no properness hypothesis. -/
theorem lipschitz (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    (d : DistanceData C X) (φ : C → C) (hφ : FiniteGrowthLoss φ)
    (hSome : FiniteSomewhere μ d φ) :
    ∃ hFin : ∀ x, FiniteAt μ d φ x,
      ∀ p₀, ∃ L : C, 0 ≤ L ∧ ∀ p z,
        d.dist p₀ p ≤ cutPopulationHalf 1 → d.dist p₀ z ≤ cutPopulationHalf 1 →
        cutDistanceData.dist (finiteObjective em μ d φ hφ.admissible hFin p)
          (finiteObjective em μ d φ hφ.admissible hFin z) ≤ L*d.dist p z :=
```

- `PHI1Classical.PhiMeans.ChoiceFree.PHI1.lipschitz` — `src/PHI1Paper/ClassicalWrappers.lean:40` — axioms: `Classical.choice`, `Quot.sound`, `propext`
```lean
classicalize PhiMeans.ChoiceFree.PHI1.lipschitz
```
  *The same statement without the hypotheses `em`, `PointCC` and `HasDescriptions`, which are proved from `Classical.choice`.*

### Theorem 4.3

**Article.**

```latex
Let $\mathcal X$ be a metric space with the Heine--Borel property, $\mu\in\mathcal P(\mathcal X)$, and $\phi\in\Phi_{\mathrm{ex}}$. If $F^\phi_\mu$ is finite somewhere, then $\mathfrak m^\phi_\mu$ is a non-empty compact set with diameter bounded by
$$\mathrm{diam}(\mathfrak m^\phi_\mu)\leq 2\phi^{-1}\bigl(\inf_{x\in\mathcal X}F^\phi_\mu(x)\bigr).$$
```

**Lean.**

- `PhiMeans.ChoiceFree.PHI1.diametro` — `src/PHI1Paper/Population.lean:202` — axioms: `Quot.sound`, `propext`
```lean
/-- PHI1 `diametro`: compactness and nonemptiness of the entire mean
set, an attained greatest lower bound of the objective, an inverse at
that value, and the least upper bound of all pairwise distances. -/
theorem diametro (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (φ : C → C) (hφ : FiniteGrowthLoss φ) (hSome : FiniteSomewhere μ d φ) :
    HasFiniteCutOpenSubcovers.{u,u} d (meanSet μ d φ) ∧
      ∃ hFin : ∀ x, FiniteAt μ d φ x,
        ∃ m ∈ meanSet μ d φ, ∃ r : C, 0 ≤ r ∧
          φ r = finiteObjective em μ d φ hφ.admissible hFin m ∧
          IsGLB (Set.range (finiteObjective em μ d φ hφ.admissible hFin))
            (finiteObjective em μ d φ hφ.admissible hFin m) ∧
          ∃ D : C, IsLUB (cutPairDistances d (meanSet μ d φ)) D ∧ D ≤ r+r :=
```

- `PHI1Classical.PhiMeans.ChoiceFree.PHI1.diametro` — `src/PHI1Paper/ClassicalWrappers.lean:41` — axioms: `Classical.choice`, `Quot.sound`, `propext`
```lean
classicalize PhiMeans.ChoiceFree.PHI1.diametro
```
  *The same statement without the hypotheses `em`, `PointCC` and `HasDescriptions`, which are proved from `Classical.choice`.*

- `PHI1Paper.Bridge.diametro_mathlib` — `src/PHI1Paper/BridgeDiametro.lean:81` — axioms: `Classical.choice`, `Quot.sound`, `propext`
```lean
/-- **Theorem 4.3** for Mathlib metric spaces.  If `X` is proper, `P` is a Borel probability
measure, `φ ∈ Φ_ex` and the radial objective is finite at one point, then it is finite
everywhere, the mean set is non-empty and compact, and its diameter is at most `2 r` where
`φ r` is the minimal value of the objective. -/
theorem diametro_mathlib [ProperSpace X] (hφ : FiniteGrowthLossR φ)
    (hSome : ∃ p, radialL P φ p ≠ ⊤) :
    (∀ x, radialL P φ x ≠ ⊤) ∧ IsCompact (meanSetR P φ) ∧ (meanSetR P φ).Nonempty ∧
      ∃ m ∈ meanSetR P φ, ∃ r : ℝ, 0 ≤ r ∧ φ r = (radialL P φ m).toReal ∧
        (∀ z, (radialL P φ m).toReal ≤ (radialL P φ z).toReal) ∧
        ∀ x ∈ meanSetR P φ, ∀ y ∈ meanSetR P φ, dist x y ≤ 2 * r := by
```
  *The statement for Mathlib's real numbers, metric spaces and measures; it uses `Classical.choice`.*

**Differences.** The Mathlib form assumes a proper metric space whose measurable sets contain the open sets, a probability measure, and a loss with `FiniteGrowthLossR`; the mean set is the set of minimizers of the lower integral.

### Lemma 4.4 (Argmin convergence)

**Article.**

```latex
Let $\mathcal X$ be a metric space with the Heine--Borel property, $T$ a non-empty index set, and $(F^t)_{t\in T}$, $(F^t_n)_{t\in T,\,n\geq 1}$ two families of continuous functions $\mathcal X\to\mathbb R$. Assume:
\begin{enumerate}
\item[(H1)] For every $t\in T$, $\mathfrak m^t:=\operatorname*{arg\,min}_{x\in\mathcal X}F^t(x)$ is non-empty compact, $m_t:=\inf F^t>-\infty$, and $M:=\sup_{t\in T}m_t<\infty$.
\item[(H2)] (Uniform tightness.) There is a compact $A\subseteq\mathcal X$ with $\bigcup_{t\in T}\mathfrak m^t\subseteq A$ and a finite $N_0$ such that
$$\inf_{t\in T}\inf_{y\notin A}\min\bigl(F^t_n(y),F^t(y)\bigr)\geq M+1\qquad\text{for all }n\geq N_0.$$
\item[(H3)] (Uniform convergence on $A$.) $\displaystyle\sup_{t\in T}\sup_{x\in A}|F^t_n(x)-F^t(x)|\to 0$ as $n\to\infty$.
\item[(H4)] (Uniform well-separated minima.) For every $\varepsilon>0$,
$$\Delta(\varepsilon):=\inf_{t\in T}\Bigl(\inf_{\substack{x\in A\\ \rho(x,\mathfrak m^t)\geq\varepsilon}}F^t(x)-m_t\Bigr)>0,$$
with the convention that the inner infimum is $+\infty$ whenever its constraint set is empty.
\end{enumerate}
Then the sets $\mathfrak m^t_n:=\operatorname*{arg\,min}_{x\in\mathcal X}F^t_n(x)$ are non-empty and compact for all sufficiently large $n$, uniformly in $t\in T$. Moreover, $\displaystyle\sup_{t\in T}\rho_\infty(\mathfrak m^t_n,\mathfrak m^t)\to 0$.
```

**Lean.**

- `PhiMeans.ChoiceFree.PHI1.argmin_Hausdorff` — `src/PHI1Paper/ArgminTheorem.lean:184` — axioms: `Quot.sound`, `propext`
```lean
/-- PHI1 Lemma `argmin`, with H1--H4 expressed using actual finite and
extended extrema. The Heine--Borel premise and population continuity are
retained from the article, although the proof needs only the supplied
compact trap and continuity of the empirical objectives on it. No unique
minimizers, given moduli, chosen witnesses or early empirical attainment
are assumed. The conclusion constructs the literal supremum on a valid tail. -/
theorem argmin_Hausdorff
    (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X) (_hProper : ProperMetric d)
    (F : T → X → C) (G : ℕ → T → X → C) (hT : Nonempty T)
    (_hF : ∀ t, @Continuous X C (cutDistanceTopology d) (cutDistanceTopology cutDistanceData) (F t))
    (hG : ∀ n t, @Continuous X C (cutDistanceTopology d) (cutDistanceTopology cutDistanceData) (G n t))
    (hH1 : ∀ t, (cutArgminSet (F t) univ).Nonempty ∧
      HasFiniteCutOpenSubcovers.{u,u} d (cutArgminSet (F t) univ))
    (hBound : ∃ B : C, ∀ t, argminMinimumValue em (F t) (hH1 t).1 ≤ B)
    (A : Set X) (hCompact : HasFiniteCutOpenSubcovers.{u,u} d A)
    (hIn : ∀ t, cutArgminSet (F t) univ ⊆ A)
    (hH2 : ∃ N : ℕ, ∀ n ≥ N,
      finiteLowerCut (argminMinimumSup em F hT (fun t => (hH1 t).1) hBound+1) ⊆
        argminExteriorInfimum F G A n)
    (hH3 : ∀ η : C, HasPositiveLowerBound η → ∃ N : ℕ, ∀ n ≥ N,
      argminObjectiveErrorSup F G A n ⊆ finiteLowerCut η)
    (hH4 : ∀ ε : C, HasPositiveLowerBound ε →
      (0 : Q) ∈ argminSeparationInfimum em d F (fun t => (hH1 t).1) A ε) :
    ∃ N : ℕ,
    ∃ hEmp : ∀ n t, (cutArgminSet (G (n+N) t) univ).Nonempty ∧
      HasFiniteCutOpenSubcovers.{u,u} d (cutArgminSet (G (n+N) t) univ),
    ∃ hTailBound : ∀ n, ∃ B : C, ∀ t,
      oneSidedHausdorff em d (cutArgminSet (G (n+N) t) univ)
        (cutArgminSet (F t) univ) (hEmp n t).1 (hEmp n t).2 (hH1 t).1 ≤ B,
      (∀ n t, cutArgminSet (G (n+N) t) univ ⊆ A) ∧
      CutConvergesTo (argminTailHausdorffSup em d F G N hT (fun t => (hH1 t).1) hEmp hTailBound) 0 := by
```

- `PHI1Classical.PhiMeans.ChoiceFree.PHI1.argmin_Hausdorff` — `src/PHI1Paper/ClassicalWrappers.lean:42` — axioms: `Classical.choice`, `Quot.sound`, `propext`
```lean
classicalize PhiMeans.ChoiceFree.PHI1.argmin_Hausdorff
```
  *The same statement without the hypotheses `em`, `PointCC` and `HasDescriptions`, which are proved from `Classical.choice`.*

### Lemma 4.5

**Article.**

```latex
For any non-empty compact set $K\subseteq\mathcal X$ and $\phi\in\Phi_{\mathrm{ex}}$ such that $F^\phi_\mu$ is finite at one, hence every, point of $\mathcal X$, as $n\to\infty$,
$$\sup_{x\in K}\bigl|F^\phi_n(x)-F^\phi_\mu(x)\bigr|\overset{\boldsymbol\mu-\mathrm{as}}{\to}0.$$
```

**Lean.**

- `PhiMeans.ChoiceFree.PHI1.compactGC_errorSup` — `src/PHI1Paper/UniformErrorSuprema.lean:87` — axioms: `Quot.sound`, `propext`
```lean
/-- Fixed-loss compact Glivenko--Cantelli with an actual error-supremum
sequence. The original finite-somewhere hypothesis supplies all integrals. -/
theorem compactGC_errorSup (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (hComplete : MeasureUniqueness.IsCompleteCutMeasure ν)
    (d : DistanceData C X) (hBorel : BorelCompatible d)
    (φ : C → C) (hφ : FiniteGrowthLoss φ) (hSome : FiniteSomewhere μ d φ)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j))
    {K : Set X} (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) :
    ∃ hFin : ∀ x, FiniteAt μ d φ x,
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, ∀ η : C, HasPositiveLowerBound η → ∃ N : ℕ, ∀ n ≥ N,
        uniformErrorSup K (fun n => cutEmpiricalRadialCost d φ (fun i => T i ω) n)
          (finiteObjective em μ d φ hφ.admissible hFin) n ⊆ finiteLowerCut η := by
```

- `PHI1Classical.PhiMeans.ChoiceFree.PHI1.compactGC_errorSup` — `src/PHI1Paper/ClassicalWrappers.lean:43` — axioms: `Classical.choice`, `Quot.sound`, `propext`
```lean
classicalize PhiMeans.ChoiceFree.PHI1.compactGC_errorSup
```
  *The same statement without the hypotheses `em`, `PointCC` and `HasDescriptions`, which are proved from `Classical.choice`.*

### Lemma 4.6

**Article.**

```latex
Let $\phi\in\Phi_{\mathrm{ex}}$ be such that $F^\phi_\mu$ is finite at one, hence every, point of $\mathcal X$, and set $m:=\inf_{x\in\mathcal X}F^\phi_\mu(x)$. There is an a.s.\ finite random integer $N$ and a compact set $A\subseteq\mathcal X$ containing $\mathfrak m^\phi$ such that for all $n\geq N$,
$$\inf_{y\notin A}\min\bigl(F^\phi_\mu(y),F^\phi_n(y)\bigr)\geq m+1.$$
```

**Lean.**

- `PhiMeans.ChoiceFree.PHI1.compactTight` — `src/PHI1Paper/FixedHausdorff.lean:25` — axioms: `Quot.sound`, `propext`
```lean
/-- The literal compactTight threshold `m+1` in the manuscript. A universal
lower bound off the ball expresses the displayed infimum inequality,
including the empty-complement convention. Completeness is not needed. -/
theorem compactTight (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (φ : C → C) (hφ : FiniteGrowthLoss φ) (hSome : FiniteSomewhere μ d φ)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    ∃ hFin : ∀ x, FiniteAt μ d φ x,
    ∃ z ∈ meanSet μ d φ,
      let F := finiteObjective em μ d φ hφ.admissible hFin
      IsGLB (Set.range F) (F z) ∧
      ∃ R : ℕ, meanSet μ d φ ⊆ cutIntegerClosedBall d z R ∧
        HasFiniteCutOpenSubcovers.{u,u} d (cutIntegerClosedBall d z R) ∧
        ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
          ∀ ω ∉ E, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∉ cutIntegerClosedBall d z R,
            F z+1 ≤ F x ∧ F z+1 ≤ cutEmpiricalRadialCost d φ (fun i => T i ω) n x := by
```

- `PHI1Classical.PhiMeans.ChoiceFree.PHI1.compactTight` — `src/PHI1Paper/ClassicalWrappers.lean:44` — axioms: `Classical.choice`, `Quot.sound`, `propext`
```lean
classicalize PhiMeans.ChoiceFree.PHI1.compactTight
```
  *The same statement without the hypotheses `em`, `PointCC` and `HasDescriptions`, which are proved from `Classical.choice`.*

**Differences.** The random integer N is expressed by a measurable null set E: for every ω ∉ E there is an N with the stated inclusions for all n ≥ N.

### Lemma 4.7

**Article.**

```latex
Let $\Psi\subseteq\Phi_{\mathrm{ex}}$ be non-empty and dominated from above by an envelope $\psi\in\Phi_{\mathrm{ex}}$ such that $F^\psi_\mu$ is finite at one point. Then for any non-empty compact $K\subseteq\mathcal X$, as $n\to\infty$,
$$\sup_{\phi\in\Psi}\sup_{x\in K}|F^\phi_n(x)-F^\phi_\mu(x)|\overset{\boldsymbol\mu-\mathrm{as}}{\to}0.$$
```

**Lean.**

- `PhiMeans.ChoiceFree.PHI1.compactGCUnif_errorSup` — `src/PHI1Paper/UniformErrorSuprema.lean:107` — axioms: `Quot.sound`, `propext`
```lean
/-- Joint loss/centre uniform law with its actual all-index extended
error supremum. No compactness or nonemptiness of the loss family is added. -/
theorem compactGCUnif_errorSup (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (hComplete : MeasureUniqueness.IsCompleteCutMeasure ν)
    (d : DistanceData C X) (hBorel : BorelCompatible d)
    (Ψ : Set (C → C)) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) {K : Set X} (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    let hFin := family_finiteAt em μ d Ψ ψ hψ hSome hDom
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, ∀ η : C, HasPositiveLowerBound η → ∃ N : ℕ, ∀ n ≥ N,
        uniformErrorSup (univ : Set (Ψ × K))
          (fun n p => cutEmpiricalRadialCost d p.1.val (fun i => T i ω) n p.2.val)
          (fun p => finiteObjective em μ d p.1.val (hΨ p.1.val p.1.property) (hFin p.1) p.2.val)
          n ⊆ finiteLowerCut η := by
```

- `PHI1Classical.PhiMeans.ChoiceFree.PHI1.compactGCUnif_errorSup` — `src/PHI1Paper/ClassicalWrappers.lean:45` — axioms: `Classical.choice`, `Quot.sound`, `propext`
```lean
classicalize PhiMeans.ChoiceFree.PHI1.compactGCUnif_errorSup
```
  *The same statement without the hypotheses `em`, `PointCC` and `HasDescriptions`, which are proved from `Classical.choice`.*

### Lemma 4.8

**Article.**

```latex
Let $\mu\in\mathcal P(\mathcal X)$ and $\Psi\subseteq\Phi_{\mathrm{ex}}$ be non-empty and dominated from above by an envelope $\psi\in\Phi_{\mathrm{ex}}$ such that $F^\psi_\mu$ is finite at one point. Then for any $z\in\mathcal X$, the class of functions $\mathcal F:=\{f_\phi:x\mapsto\phi(\rho(z,x)):\phi\in\Psi\}$ is $\mu$-Glivenko--Cantelli.
```

**Lean.**

- `PhiMeans.ChoiceFree.PHI1.glivenko_errorSup` — `src/PHI1Paper/UniformErrorSuprema.lean:130` — axioms: `Quot.sound`, `propext`
```lean
/-- The one-centre Glivenko--Cantelli theorem with its actual supremum
over all dominated losses, on exactly the original almost-sure event. -/
theorem glivenko_errorSup (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (hComplete : MeasureUniqueness.IsCompleteCutMeasure ν)
    (d : DistanceData C X) (hBorel : BorelCompatible d)
    (Ψ : Set (C → C)) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) (z : X)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    let hFin := family_finiteAt em μ d Ψ ψ hψ hSome hDom
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, ∀ η : C, HasPositiveLowerBound η → ∃ N : ℕ, ∀ n ≥ N,
        uniformErrorSup (univ : Set Ψ)
          (fun n φ => cutEmpiricalRadialCost d φ.val (fun i => T i ω) n z)
          (fun φ => finiteObjective em μ d φ.val (hΨ φ.val φ.property) (hFin φ) z)
          n ⊆ finiteLowerCut η := by
```

- `PHI1Classical.PhiMeans.ChoiceFree.PHI1.glivenko_errorSup` — `src/PHI1Paper/ClassicalWrappers.lean:46` — axioms: `Classical.choice`, `Quot.sound`, `propext`
```lean
classicalize PhiMeans.ChoiceFree.PHI1.glivenko_errorSup
```
  *The same statement without the hypotheses `em`, `PointCC` and `HasDescriptions`, which are proved from `Classical.choice`.*

**Differences.** The proof in the article uses bracketing numbers; the formal proof uses finite approximations directly. The statement is the same.

### Lemma 4.9

**Article.**

```latex
Let $\Psi\subseteq\Phi_{\mathrm{ex}}$ be non-empty and dominated from above by an envelope $\psi\in\Phi_{\mathrm{ex}}$ such that $F^\psi_\mu$ is finite at one point, and non-degenerate, i.e.\ $\phi_*:=\inf_{\phi\in\Psi}\phi(1)>0$. Set $\lambda:=\inf F^\psi_\mu$. There is an a.s.\ finite random integer $N$ and a compact set $A\subseteq\mathcal X$ containing $\bigcup_{\phi\in\Psi}\mathfrak m^\phi$ such that for all $n\geq N$,
$$\inf_{\phi\in\Psi}\inf_{y\notin A}\min\bigl(F^\phi_\mu(y),F^\phi_n(y)\bigr)\geq \lambda+1.$$
```

**Lean.**

- `PhiMeans.ChoiceFree.PHI1.compactTightUnif` — `src/PHI1Paper/UniformLocalization.lean:137` — axioms: `Quot.sound`, `propext`
```lean
/-- Article `compactTightUnif`, in relational form: the envelope minimum
is attained, all population mean sets are trapped, and outside one compact
set both objectives are bounded below by the envelope minimum plus one.
We retain the stronger sublevel-trap conclusion for empirical minima. -/
theorem compactTightUnif (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) {a : C} (ha : HasPositiveLowerBound a)
    (haΨ : ∀ φ ∈ Ψ, a ≤ φ 1)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    let hFin := family_finiteAt em μ d Ψ ψ hψ hSome hDom
    let F (φ : Ψ) := finiteObjective em μ d φ.val (hΨ φ.val φ.property) (hFin φ)
    let G (ω : Ω) (n : ℕ) (φ : Ψ) := cutEmpiricalRadialCost d φ.val (fun i => T i ω) n
    let P := finiteObjective em μ d ψ hψ.admissible (lemFinite_forward em μ d ψ hψ hSome)
    ∃ z ∈ meanSet μ d ψ, IsGLB (Set.range P) (P z) ∧ ∃ K : Set X,
      HasFiniteCutOpenSubcovers.{u,u} d K ∧ (∀ φ : Ψ, meanSet μ d φ.val ⊆ K) ∧
      (∀ φ : Ψ, ∀ x ∉ K, P z+1 ≤ F φ x) ∧
      ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
        ∀ ω ∉ E, ∃ N : ℕ, ∀ n ≥ N, 0 < n ∧
          (∀ φ : Ψ, ∀ x ∉ K, P z+1 ≤ G ω n φ x) ∧
          (∀ φ : Ψ, cutArgminSet (G ω n φ) univ ⊆ K) := by
```

- `PHI1Classical.PhiMeans.ChoiceFree.PHI1.compactTightUnif` — `src/PHI1Paper/ClassicalWrappers.lean:47` — axioms: `Classical.choice`, `Quot.sound`, `propext`
```lean
classicalize PhiMeans.ChoiceFree.PHI1.compactTightUnif
```
  *The same statement without the hypotheses `em`, `PointCC` and `HasDescriptions`, which are proved from `Classical.choice`.*

**Differences.** As in Lemma 4.6, the random integer N is expressed by a measurable null set.

### Lemma 4.10

**Article.**

```latex
Let $\Psi\subseteq\Phi_{\mathrm{ex}}$ be compact and dominated from above by an envelope $\psi\in\Phi_{\mathrm{ex}}$ such that $F^\psi_\mu$ is finite at one point. Then for any non-empty compact $A\subseteq\mathcal X$, the family $\mathcal F:=\{F^\phi_\mu|_A:\phi\in\Psi\}$ is a compact subset of $C(A)$.
```

**Lean.**

- `PhiMeans.ChoiceFree.PHI1.contt_continuousObjectives` — `src/PHI1Paper/ArticleCompactFamilies.lean:21` — axioms: `Quot.sound`, `propext`
```lean
/-- Article `contt` in the actual native space of continuous functions
on K, equipped with its constructed supremum metric. Both continuity and
the required supremum bounds are derived, rather than supplied as data. -/
theorem contt_continuousObjectives [MeasurableSpace X]
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (hProb : μ.total = 1)
    (d : DistanceData C X) (hBorel : BorelCompatible d)
    (Ψ : Set (C → C)) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, FiniteGrowthLoss φ)
    (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) (hΨCompact : HasLossOpenSubcovers.{w} Ψ)
    {K : Set X} (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) (hKne : K.Nonempty) :
    let hFin := family_finiteAt em μ d Ψ ψ hψ hSome hDom
    let F (φ : Ψ) := finiteObjective em μ d φ.val (hΨ φ.val φ.property).admissible (hFin φ)
    HasFiniteCutOpenSubcovers.{u,w} (continuousObjectiveDistanceData em d hCompact hKne)
      (continuousObjectiveRestrictions d K (Set.range F)) := by
```

- `PHI1Classical.PhiMeans.ChoiceFree.PHI1.contt_continuousObjectives` — `src/PHI1Paper/ClassicalWrappers.lean:48` — axioms: `Classical.choice`, `Quot.sound`, `propext`
```lean
classicalize PhiMeans.ChoiceFree.PHI1.contt_continuousObjectives
```
  *The same statement without the hypotheses `em`, `PointCC` and `HasDescriptions`, which are proved from `Classical.choice`.*

### Lemma 4.11

**Article.**

```latex
Let $A$ be compact and let $\mathcal F\subseteq C(A)$ be compact in the sup norm. Assume every $F\in\mathcal F$ has a unique minimizer $x_F\in A$. Then for every $\varepsilon>0$,
\begin{align*}
\inf_{F\in\mathcal F}\Bigl(\inf_{\substack{x\in A\\ \rho(x,x_F)\geq\varepsilon}}F(x)-F(x_F)\Bigr)>0,
\end{align*}
with the convention that the inner infimum is $+\infty$ if the displayed set is empty.
```

**Lean.**

- `PhiMeans.ChoiceFree.PHI1.epi_continuousObjectives` — `src/PHI1Paper/ArticleCompactFamilies.lean:44` — axioms: `Quot.sound`, `propext`
```lean
/-- Article `epi` with compactness in the actual supremum metric on C(K)
and the literal extended nested separation infimum. Empty competitor
sets have the previously proved +infinity interpretation. -/
theorem epi_continuousObjectives (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {K : Set X}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) (hKne : K.Nonempty)
    (A : Set (X → C)) (hCont : ∀ f ∈ A, CutContinuousOn d K f)
    (hA : HasFiniteCutOpenSubcovers.{u,u} (continuousObjectiveDistanceData em d hCompact hKne)
      (continuousObjectiveRestrictions d K A))
    (hUnique : ∀ f ∈ A, UniqueMinOn K f)
    {ε : C} (hε : HasPositiveLowerBound ε) :
    (0 : Q) ∈ compactFamilySeparation d K A ε :=
```

- `PHI1Classical.PhiMeans.ChoiceFree.PHI1.epi_continuousObjectives` — `src/PHI1Paper/ClassicalWrappers.lean:49` — axioms: `Classical.choice`, `Quot.sound`, `propext`
```lean
classicalize PhiMeans.ChoiceFree.PHI1.epi_continuousObjectives
```
  *The same statement without the hypotheses `em`, `PointCC` and `HasDescriptions`, which are proved from `Classical.choice`.*

### Proposition 5.1

**Article.**

```latex
Let $\mathcal X$ be a Heine--Borel metric space, $\mu\in\mathcal P(\mathcal X)$ with compact support $K$, and $\phi_p(t):=t^p$ for $p\geq 1$. Then, as $p\to\infty$,
$$\rho_\infty\bigl(\mathfrak m^{\phi_p}_\mu,\,\mathfrak m^\infty_\mu\bigr)\to 0.$$
```

**Lean.**

- `PhiMeans.ChoiceFree.PHI1.chebyshev` — `src/PHI1Paper/ChebyshevLimit.lean:275` — axioms: `Quot.sound`, `propext`
```lean
/-- PHI1 `chebyshev`: actual finite one-sided Hausdorff convergence,
quantified over all real p >= 1 rather than over a sequence of exponents. -/
theorem chebyshev (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : CutBorelMeasurable d) (hProper : ProperMetric d)
    (hKc : HasFiniteCutOpenSubcovers.{u,u} d (cutMeasureSupport d μ)) :
    ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ p : C, ∀ hp : 1 ≤ p, (N : C) ≤ p →
      0 ≤ chebyshevHausdorff em μ hProb d hBorel hProper hKc p hp ∧
      chebyshevHausdorff em μ hProb d hBorel hProper hKc p hp ≤ q ε := by
```

- `PHI1Classical.PhiMeans.ChoiceFree.PHI1.chebyshev` — `src/PHI1Paper/ClassicalWrappers.lean:50` — axioms: `Classical.choice`, `Quot.sound`, `propext`
```lean
classicalize PhiMeans.ChoiceFree.PHI1.chebyshev
```
  *The same statement without the hypotheses `em`, `PointCC` and `HasDescriptions`, which are proved from `Classical.choice`.*

### Proposition 5.2 (Explicit two-point power mean)

**Article.**

```latex
Let $L>0$, let $a\in(0,1)$, and consider the probability measure
\begin{align*}
\mu=a\,\delta_0+(1-a)\,\delta_L
\end{align*}
on the interval $[0,L]$ with the Euclidean distance. For $p\ge1$, set
\begin{align*}
F_p(t):=a|t|^p+(1-a)|L-t|^p,\qquad t\in[0,L].
\end{align*}
If $p>1$, then $F_p$ has the unique minimizer
\begin{align*}
 t_p=
 \frac{(1-a)^{1/(p-1)}}{a^{1/(p-1)}+(1-a)^{1/(p-1)}}\,L, \quad\mbox{equivalently},\quad
\frac{t_p}{L-t_p}=\left(\frac{1-a}{a}\right)^{1/(p-1)}.
\end{align*}
For $p=1$, the minimizer is $0$ if $a>1/2$, is $L$ if $a<1/2$, and is the whole interval $[0,L]$ if $a=1/2$. Moreover, if $a\ne1/2$, then $t_p\to0$ as $p\downarrow1$ when $a>1/2$, while $t_p\to L$ as $p\downarrow1$ when $a<1/2$, and in all cases $t_p\to L/2$ as $p\to\infty$.
```

**Lean.**

- `PhiMeans.ChoiceFree.PHI1.twoPointInterval_power_explicit` — `src/PHI1Paper/TwoPointPowerInterval.lean:36` — axioms: `Quot.sound`, `propext`
```lean
/-- At every exponent greater than one there is exactly one power mean,
and its coordinate is the displayed closed-form split. -/
theorem twoPointInterval_power_explicit (em : ∀ P : Prop, P ∨ ¬ P) (L a : PositiveCut)
    (hb : HasPositiveLowerBound (1-a.1)) (p : C) (hp : 1 ≤ p)
    (hExp : HasPositiveLowerBound (p-1)) (x : TwoPointInterval L.1) :
    x ∈ radialMinimizers (twoPointIntervalMeasure em L a hb) (twoPointIntervalMetric L.1)
      (cutNonnegativePower p hp) ↔ x.1 =
        (cutTwoPointPowerPart L a ⟨1-a.1,hb⟩ ⟨p-1,hExp⟩).1 :=
```

- `PhiMeans.ChoiceFree.PHI1.twoPointInterval_power_existsUnique` — `src/PHI1Paper/TwoPointPowerInterval.lean:45` — axioms: `Quot.sound`, `propext`
```lean
theorem twoPointInterval_power_existsUnique (em : ∀ P : Prop, P ∨ ¬ P) (L a : PositiveCut)
    (hb : HasPositiveLowerBound (1-a.1)) (p : C) (hp : 1 ≤ p)
    (hExp : HasPositiveLowerBound (p-1)) :
    ∃! x : TwoPointInterval L.1, x ∈ radialMinimizers (twoPointIntervalMeasure em L a hb)
      (twoPointIntervalMetric L.1) (cutNonnegativePower p hp) := by
```

- `PHI1Classical.PhiMeans.ChoiceFree.PHI1.twoPointInterval_power_existsUnique` — `src/PHI1Paper/ClassicalWrappers.lean:58` — axioms: `Classical.choice`, `Quot.sound`, `propext`
```lean
classicalize PhiMeans.ChoiceFree.PHI1.twoPointInterval_power_existsUnique
```
  *The same statement without the hypotheses `em`, `PointCC` and `HasDescriptions`, which are proved from `Classical.choice`.*

### Proposition 5.3 (Scale invariance of two-point $\phi$-means)

**Article.**

```latex
Let $\phi\in\Phi$. For $w\in(0,1)$ and $L>0$, set
\[
A_\phi(w,L):=\left\{\frac{x}{L}:x\in\mathfrak m^\phi_{w\delta_0+(1-w)\delta_L}\right\},
\]
where the mean is taken on $[0,L]$ with the Euclidean distance. The set $A_\phi(w,L)$ is independent of $L>0$ for every $w\in(0,1)$ if and only if $\phi(t)=c\,t^p$ for some $c>0$ and $p\geq1$.
```

**Lean.**

- `PhiMeans.ChoiceFree.PHI1.twoPoint_scale_invariance` — `src/PHI1Paper/TwoPointScaleInvariance.lean:246` — axioms: `Quot.sound`, `propext`
```lean
/-- Literal native `prop:two-point-scale-invariance`, including the zero endpoint. -/
theorem twoPoint_scale_invariance (em : ∀ P : Prop, P ∨ ¬ P)
    {φ : C → C} (hφ : AdmissibleLoss φ) :
    ActualTwoPointScaleInvariant em φ ↔ ∃ (c p : C), HasPositiveLowerBound c ∧
      ∃ hp : 1 ≤ p, ∀ t : C, 0 ≤ t → φ t = c*cutNonnegativePower p hp t := by
```

- `PHI1Classical.PhiMeans.ChoiceFree.PHI1.twoPoint_scale_invariance` — `src/PHI1Paper/ClassicalWrappers.lean:51` — axioms: `Classical.choice`, `Quot.sound`, `propext`
```lean
classicalize PhiMeans.ChoiceFree.PHI1.twoPoint_scale_invariance
```
  *The same statement without the hypotheses `em`, `PointCC` and `HasDescriptions`, which are proved from `Classical.choice`.*

### Lemma 6.1

**Article.**

```latex
Let $\mathcal X$ be a complete connected Riemannian manifold and $p,q\in\mathcal X$ two distinct points. Then the bisector
$$\mathcal X^{p,q}:=\{z\in\mathcal X:\rho(z,p)=\rho(z,q)\}$$
has volume measure zero.
```

**Lean.**

- `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Riemannian.bisector_null` — `src/PHI1Paper/GateArticle.lean:103` — axioms: `Quot.sound`, `propext`
```lean
/-- PHI1, bisector. Second countability is the topological predicate.
The first conclusion has no volume parameter. -/
theorem Riemannian.bisector_null [SecondCountableTopology (↥Z)]
    (a : Riemannian J₀) (comp : Complete (a.canonical em)) {p q : ↥Z} (ne : p≠q)
    {c : C} (hc : 0≤c) :
    let d := a.canonical em
    letI : MeasurableSpace (↥Z) := cutBorelSpace d
    (∀ δ t : C, 0<δ → 0<t → Budget d n c (bisector d p q) δ t) ∧
    ∀ H : Supplied d n c, MeasurableSet (bisector d p q) ∧ H.mass (bisector d p q)=some 0 := by
```

**Differences.** Manifolds are given by atlases (see section 1); Lemma 6.1 assumes a countable base and sequential completeness. The formal proof covers the bisector directly by sets of small total volume; it is not the cut-locus argument of Appendix B.

### Theorem 6.2

**Article.**

```latex
Let $\mathcal X$ be a symmetric space and let $\mu=\mu_{f,\hat x}$. Let $\phi:\mathbb R_+\to\mathbb R_+$ be any strictly increasing function (\emph{not} necessarily convex or in $\Phi_{\mathrm{ex}}$) for which $F^\phi_\mu(x)<\infty$ for every $x\in\mathcal X$. Then the unique $\phi$-mean of $\mu$ is $\mathfrak m^\phi_\mu=\{\hat x\}$.
```

**Lean.**

- `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Riemannian.symmetric_mean` — `src/PHI1Paper/GateArticle.lean:122` — axioms: `Quot.sound`, `propext`
```lean
/-- PHI1, symmetric space. The proof uses no second countability or
completeness and no convexity, growth, or continuity of the loss. -/
theorem Riemannian.symmetric_mean (a : Riemannian J₀) (r : Reflections J₀ IsOpen)
    (p : ↥Z) (c : C) :
    let d := a.canonical em
    letI : MeasurableSpace (↥Z) := cutBorelSpace d
    ∀ (H : Supplied d n c) (μ : CutMeasure (↥Z)) (ρ φ : C → C),
    HasPositiveLowerBound μ.total →
    (∀ t, 0≤t → 0≤ρ t) → (∀ t, 0≤t → 0≤φ t) →
    StrictAntiOn ρ (range (d.dist p)) → StrictMonoOn φ (Ici 0) →
    ExtendedDensity μ (fun S => below (H.mass S)) (fun x => ρ (d.dist p x)) →
    (∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) →
    radialMinimizers μ d φ = {p} :=
```

**Differences.** At each point the formal statement assumes an involutive isometry fixing the point whose differential there is minus the identity.

### Lemma A.1

**Article.**

```latex
 For any $t>0$,
$$\Phi_{\mathrm{ex}}=\Bigl\{\phi\in\Phi:\gamma_{\phi}^{(t)}:=\sup_{x\in\mathbb R_+}\frac{\phi(x+t)}{\phi(x)+\phi(t)}<\infty\Bigr\}=\Bigl\{\phi\in\Phi:\limsup_{x\to\infty}\frac{\phi(x+t)}{\phi(x)}<\infty\Bigr\}.$$
```

**Lean.**

- `PhiMeans.ChoiceFree.PHI1.powergamma` — `src/PHI1Paper/GrowthAppendix.lean:24` — axioms: `Quot.sound`, `propext`
```lean
/-- PHI1 `powergamma`: the finite unit characteristic is equivalent to
existence of the actual finite supremum at any positive step, and to an
eventual finite bound on the unnormalised ratio. The last condition is the
finite-limsup formulation, expressed without an extended-limsup operator. -/
theorem powergamma (em : ∀ P : Prop, P ∨ ¬ P) {φ : C → C}
    (hφ : AdmissibleLoss φ) (t : PositiveCut) :
    (HasFiniteCutStepGrowth φ 1 ↔
      ∃ γ : C, IsLUB (cutStepGrowthRatios φ t.1 hφ.nonnegative (hφ.positiveAt t)) γ) ∧
    (HasFiniteCutStepGrowth φ 1 ↔ HasEventuallyBoundedCutStepRatio φ t.1) := by
```

- `PHI1Classical.PhiMeans.ChoiceFree.PHI1.powergamma` — `src/PHI1Paper/ClassicalWrappers.lean:53` — axioms: `Classical.choice`, `Quot.sound`, `propext`
```lean
classicalize PhiMeans.ChoiceFree.PHI1.powergamma
```
  *The same statement without the hypotheses `em`, `PointCC` and `HasDescriptions`, which are proved from `Classical.choice`.*

### Lemma A.2

**Article.**

```latex
Functions in $\Phi_{\mathrm{ex}}$ are dominated by exponentials. If $\phi\in\Phi_{\mathrm{ex}}$ with $\gamma=\gamma_\phi>1$, then
$$\phi(x)\leq \gamma\frac{\gamma^x-1}{\gamma-1}\phi(1)\qquad\forall x\geq 0.$$
For $\gamma=1$, $\phi(x)=x\phi(1)$.
```

**Lean.**

- `PhiMeans.ChoiceFree.cutGrowthCharacteristic_exponential_dominion` — `src/PHI1Paper/ExponentialDominion.lean:283` — axioms: `Quot.sound`, `propext`
```lean
/-- PHI1's sharp `dominion` bound with the actual supremum characteristic,
not an independently supplied upper coefficient. -/
theorem cutGrowthCharacteristic_exponential_dominion
    (em : ∀ P : Prop, P ∨ ¬ P) {φ : C → C}
    (hConvex : HasNonnegativeCutChordConvexity φ) (hZero : φ 0 = 0)
    (hNonnegative : ∀ t, 0 ≤ t → 0 ≤ φ t) (hLossOne : HasPositiveLowerBound (φ 1))
    (hGrowth : HasFiniteCutStepGrowth φ 1)
    (hGamma : HasPositiveLowerBound
      (cutGrowthCharacteristic em φ 1 hNonnegative hLossOne hGrowth - 1)) :
    let g : PositiveCut := ⟨cutGrowthCharacteristic em φ 1 hNonnegative hLossOne hGrowth,
      cutScaleBalance_onePositive.mono
        (cutGrowthCharacteristic_ge_one em hZero hNonnegative hLossOne hGrowth)⟩
    ∀ x, 0 ≤ x → φ x ≤ cutExponentialLossMajorant g hGamma (φ 1) x := by
```

**Differences.** The Lean statement is the bound of the article, γ(γ^x−1)/(γ−1)·φ(1), for every φ ∈ Φ_ex (one direction).

### Lemma A.3

**Article.**

```latex
Let $\phi\in\Phi_{\mathrm{ex}}$ with $\gamma=\gamma_\phi$. Then:
\begin{enumerate}
\item For any $h\in(0,1]$ and $x\geq0$,
$$\phi(x+h)-\phi(x)\leq h\bigl(\gamma\phi(1)+(\gamma-1)\phi(x)\bigr).$$
\item If $a,b,c\geq 0$ satisfy $a\leq b+c$, then $2\phi(a/2)\leq \phi(b)+\phi(c)$.
\end{enumerate}
```

**Lean.**

- `PhiMeans.ChoiceFree.cutGrowthCharacteristic_increment_le` — `src/PHI1Paper/GrowthCharacteristic.lean:208` — axioms: `Quot.sound`, `propext`
```lean
/-- The native exact version of `lemDifferences` (i) at the actual unit
characteristic. -/
theorem cutGrowthCharacteristic_increment_le
    (em : ∀ P : Prop, P ∨ ¬ P) {φ : C → C}
    (hConvex : HasNonnegativeCutChordConvexity φ)
    (hNonnegative : ∀ t, 0 ≤ t → 0 ≤ φ t) (hLossOne : HasPositiveLowerBound (φ 1))
    (hGrowth : HasFiniteCutStepGrowth φ 1) {x h : C}
    (hx : 0 ≤ x) (hh : 0 ≤ h) (hhOne : h ≤ 1) :
    let γ := cutGrowthCharacteristic em φ 1 hNonnegative hLossOne hGrowth
    φ (x + h) - φ x ≤ h * (γ * φ 1 + (γ - 1) * φ x) :=
```

- `PhiMeans.ChoiceFree.cutLoss_midpoint_le_of_triangle` — `src/PHI1Paper/LossGrowth.lean:90` — axioms: `Quot.sound`, `propext`
```lean
/-- PHI1, Lemma `lemDifferences` (ii). The argument uses the single
midpoint of `b,c`; it does not select between order cases. -/
theorem cutLoss_midpoint_le_of_triangle {φ : C → C}
    (hConvex : HasNonnegativeCutChordConvexity φ)
    (hMon : ∀ u v, 0 ≤ u → u ≤ v → φ u ≤ φ v)
    {a b c : C} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hTriangle : a ≤ b + c) :
    φ (cutHalf * a) + φ (cutHalf * a) ≤ φ b + φ c := by
```

### Proposition E.1 (Cellular ambient symmetry group of the standard ultrametric embedding)

**Article.**

```latex
For $n\ge3$, the natural action of $S_n$ induces an isomorphism
\begin{align*}
S_n\cong
\operatorname{Aut}^{\rm cell}_{\rm Euc (\Delta_N)}\bigl(\widetilde{\mathcal T}_n\bigr)=\operatorname{Aut}^{\rm cell}_{\rm Euc (\mathbb R^N)}\bigl({\mathcal T}_n\bigr),
\end{align*}
where the projective group consists of Euclidean affine isometries of $\Delta_N$ preserving the topology cells, and the conical group consists of linear orthogonal maps of $\mathbb R^N$ preserving the topology cones. Every such projective symmetry is induced by a unique relabeling of the leaves,
\begin{align*}
T(d)_{ij}=d_{\sigma^{-1}(i)\sigma^{-1}(j)}
\end{align*}
for some $\sigma\in S_n$.
For the standard conical embedding ${\mathcal T}_n\subset\mathbb R^N$, the cellular linear orthogonal symmetry group is again the natural copy of $S_n$.
```

**Lean.**

- `PhiMeans.ChoiceFree.TreeSymmetry.projective_symmetry_iff_unique_leaf_relabeling` — `src/PHI1Paper/Native/ChoiceFreePHI1TreeSymmetry.lean:131` — axioms: `Quot.sound`, `propext`
```lean
/-- PHI1 `prop:Un-symmetry`, projective clause: the actual cellular Euclidean
affine maps are precisely the uniquely determined natural leaf relabelings. -/
theorem projective_symmetry_iff_unique_leaf_relabeling
    (pairs : Fin N ≃ LeafPair n) (hn : 3 ≤ n)
    (T : Slice C N →ᵃ[C] Slice C N) :
    (Function.Injective T ∧ PreservesLCACells pairs T ∧ PreservesSquaredDistance T) ↔
      ∃! σ : Equiv.Perm (Fin n), T=leafAffine pairs σ := by
```

- `PhiMeans.ChoiceFree.TreeSymmetry.conical_symmetry_iff_unique_leaf_relabeling` — `src/PHI1Paper/Native/ChoiceFreePHI1TreeSymmetry.lean:141` — axioms: `Quot.sound`, `propext`
```lean
/-- PHI1 `prop:Un-symmetry`, conical clause: the actual orthogonal linear maps
preserving the full LCA-height cones are exactly the same faithful leaf action. -/
theorem conical_symmetry_iff_unique_leaf_relabeling
    (em : ∀ P : Prop, P ∨ ¬P) (pairs : Fin N ≃ LeafPair n) (hn : 3 ≤ n)
    (L : (Fin N → C) →ₗ[C] (Fin N → C)) :
    (Orthogonal L ∧ PreservesLCACones pairs L) ↔
      ∃! σ : Equiv.Perm (Fin n), L=leafLinear pairs σ := by
```

### Appendix F

**Article.**

```latex
We now classify the $\mathbb Z_3$-symmetric realizations of $\widetilde{\mathcal T}_4$ in $\mathbb R^3$ that are affine isometries on each full topology cell.

Consequently, there are exactly eight normalized $\mathbb Z_3$-equivariant cellwise isometric realizations.
```

**Lean.**

- `PHI1Paper.CyclicEight.classification` — `src/PHI1Paper/EightClassification.lean:58` — axioms: `Quot.sound`, `propext`
```lean
theorem classification {f : ProjectiveTree 4 → F} (p : PreservesFullCells f) (s : Ambient f) :
    ∃! i, Congruent f (model i) := by
```

### Appendix G

**Article.**

```latex
Consequently, none of the eight normalized $\mathbb Z_3$-symmetric isometric realizations of $\widetilde{\mathcal T}_4$ in $\mathbb R^3$ admits a radial lift that is a Euclidean isometry on each cell of ${\mathcal T}_4$ in the same ambient space $\mathbb R^3$.

There is, however, a canonical lift in one additional Euclidean dimension.  For a point $v$ of the projective slice, define
$$\widehat I(v)=\left(I(v),\frac{1}{\sqrt6}\right)\in\mathbb R^4.$$
Each cell contains $f=v_{1234}$ with $I(f)=0$. Hence for points $v,w$ in a common projective cell,
$$\langle \widehat I(v),\widehat I(w)\rangle=\langle I(v),I(w)\rangle+\frac{1}{6}=\langle v,w\rangle_{\mathbb R^6}.$$
Extending radially on each cone cell gives a $\mathbb Z_3$-equivariant cellwise isometric realization of ${\mathcal T}_4$ in $\mathbb R^4$. This realization is not injective: for every $\varepsilon>0$ there are two distinct points of the cone, both within distance $\varepsilon$ of $v_{1234}$, with the same image.
```

**Lean.**

- `PHI1Paper.CyclicEight.impossible` — `src/PHI1Paper/EightLifts.lean:32` — axioms: `Quot.sound`, `propext`
```lean
/-- The extension is impossible even if the whole slice has been moved
by an arbitrary Euclidean isometry. The apex position is unrestricted. -/
theorem impossible {f : ProjectiveTree 4 → F} (p : PreservesFullCells f) (s : Ambient f) :
    ¬∃ J : ConeTree 4 → F, PreservesFullConeCells J ∧
        ∀ x, J (includeProjective x)=f x := by
```

- `PHI1Paper.CyclicEight.lifts` — `src/PHI1Paper/EightLifts.lean:55` — axioms: `Quot.sound`, `propext`
```lean
theorem lifts (i : Case) :
    (¬∃ J : ConeTree 4 → F, PreservesFullConeCells J ∧
        ∀ x, J (includeProjective x)=model i x) ∧
    ∃ J : ConeTree 4 → Fin 4 → C, PreservesFullConeCells J ∧ J (origin 4)=0 ∧
      (∀ d, J (includeProjective d)=Fin.cases (radialScale four) (model i d)) ∧
      (∀ d, J (coneRelabel cycle d)=up (J d)) ∧ ¬Function.Injective J ∧
      ∀ ε : C, 0<ε → ∃ x y : ConeTree 4, x≠y ∧ J x=J y ∧
        distance (star em four).val x.val<ε ∧ distance (star em four).val y.val<ε := by
```

**Differences.** `impossible` is the nonexistence of a radial extension in ℝ³; `lifts` is the lift to ℝ⁴: it is a cellwise isometric realization that is not injective, since for every ε > 0 there are two distinct points of the cone within distance ε of v₁₂₃₄ with the same image.

## 3. Further statements of the article that are formalised

These are examples, remarks and computations of the running text that have no number of their own, and the Hopf–Rinow step used for the converse of Lemma 4.1. The numbered results of section 2 do not depend on them in the article.

### Increment bounds after Theorem 3.3: increments for t and t², bound R P(1+(r+R)^{P-1}) for powers, κR for Huber losses; compactness of the Huber family and its centred moment condition; squared loss needs a first moment; power envelope finite under a moment of order P−1; dominating envelope ⇒ centred moment condition

- `PhiMeans.ChoiceFree.PHI1.linearLoss_increment` — `src/PHI1Paper/IncrementExamples.lean:65` — axioms: `Quot.sound`, `propext`
```lean
theorem linearLoss_increment (r R : C) : linearLoss (r+R)-linearLoss r = R := by
```

- `PhiMeans.ChoiceFree.PHI1.squaredLoss_increment` — `src/PHI1Paper/IncrementExamples.lean:69` — axioms: `Quot.sound`, `propext`
```lean
theorem squaredLoss_increment (r R : C) :
    squaredLoss (r+R)-squaredLoss r = (R+R)*r+R*R := by
```

- `PhiMeans.ChoiceFree.PHI1.powerFamily_increment_le` — `src/PHI1Paper/IncrementExamples.lean:213` — axioms: `Quot.sound`, `propext`
```lean
/-- The manuscript power-family estimate for all real p in [1,P]. -/
theorem powerFamily_increment_le {p P r R : C} (hp : 1 ≤ p) (hpP : p ≤ P)
    (hr : 0 ≤ r) (hR : HasPositiveLowerBound R) :
    cutNonnegativePower p hp (r+R)-cutNonnegativePower p hp r ≤
      R*P*(1+(cutPower ⟨r+R,hR.mono (le_add_of_nonneg_left hr)⟩ (P-1)).1) := by
```

- `PhiMeans.ChoiceFree.PHI1.huberLoss_increment_le` — `src/PHI1Paper/IncrementExamples.lean:90` — axioms: `Quot.sound`, `propext`
```lean
/-- Every Huber increment is bounded by the parameter times the increment length. -/
theorem huberLoss_increment_le {κ r R : C} (hR : 0 ≤ R) :
    huberLoss κ (r+R)-huberLoss κ r ≤ κ*R := by
```

- `PhiMeans.ChoiceFree.PHI1.huberFamily_compact` — `src/PHI1Paper/HuberFamily.lean:217` — axioms: `Quot.sound`, `propext`
```lean
/-- The complete Huber parameter interval is compact in the exact loss-window topology. -/
theorem huberFamily_compact (em : ∀ P : Prop, P ∨ ¬ P) {lo hi : C}
    (hlo : 0 ≤ lo) (hInterval : lo ≤ hi) : HasLossOpenSubcovers.{u} (huberFamily lo hi) := by
```

- `PhiMeans.ChoiceFree.PHI1.huberFamily_hasCenteredMoment` — `src/PHI1Paper/HuberFamily.lean:263` — axioms: `Quot.sound`, `propext`
```lean
/-- The actual centred theorem applies to every positive compact Huber
parameter interval without any population moment assumption. -/
theorem huberFamily_hasCenteredMoment (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (d : DistanceData C X) (z : X)
    (lo hi : C) (hlo : HasPositiveLowerBound lo) (hInterval : lo ≤ hi) :
    HasCenteredMoment em μ d (huberFamily lo hi) (huberFamily_nonempty hInterval)
      (huberFamily_admissible em hlo) (huberFamily_compact.{u} em hlo.nonneg hInterval) z := by
```

- `PhiMeans.ChoiceFree.PHI1.squared_hasCenteredMoment_of_firstMoment` — `src/PHI1Paper/IncrementMoments.lean:94` — axioms: `Quot.sound`, `propext`
```lean
/-- A first moment suffices for the actual squared-loss centred envelope. -/
theorem squared_hasCenteredMoment_of_firstMoment (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (d : DistanceData C X) (z : X)
    (hMoment : HasFiniteValue μ (fun y => d.dist z y)) :
    HasCenteredMoment em μ d {squaredLoss} ⟨squaredLoss,mem_singleton squaredLoss⟩
      (lossSingleton_admissible squaredLoss squaredLoss_admissible)
      (lossSingleton_compact.{u} squaredLoss) z := by
```

- `PhiMeans.ChoiceFree.PHI1.powerIncrementEnvelope_finite_of_moment` — `src/PHI1Paper/IncrementMoments.lean:143` — axioms: `Quot.sound`, `propext`
```lean
/-- A finite moment of order P-1 suffices for the actual power-family
increment envelope, for every real P>1, including 1<P<2. -/
theorem powerIncrementEnvelope_finite_of_moment (em : ∀ A : Prop, A ∨ ¬ A)
    (μ : CutMeasure X) (d : DistanceData C X) (z : X) (P : C)
    (hP : HasPositiveLowerBound (P-1))
    (hMoment : HasFiniteValue μ (fun y => momentPower em (P-1) hP (d.dist z y)))
    (R : C) (hR : HasPositiveLowerBound R) :
    HasFiniteValue μ (fun y => powerIncrementEnvelope em P (sub_nonneg.mp hP.nonneg)
      R (d.dist z y) hR (d.nonnegative z y)) := by
```

- `PhiMeans.ChoiceFree.PHI1.dominated_envelope_hasCenteredMoment` — `src/PHI1Paper/CenteredAnchor.lean:349` — axioms: `Quot.sound`, `propext`
```lean
/-- The ordinary finite-growth envelope hypothesis implies the actual
centered moment condition at every anchor. No common growth constant for
the members of the family is required. -/
theorem dominated_envelope_hasCenteredMoment
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (d : DistanceData C X)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty) (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ)
    (hCompact : HasLossOpenSubcovers.{u} Ψ) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) (z : X) :
    HasCenteredMoment em μ d Ψ hne hΨ hCompact z := by
```

**Differences.** These are the examples of increments after Theorem 3.3 and the moment conditions of Section 3. The formal statements are the increment identities for φ(t)=t and φ(t)=t², the bound R·P·(1+(r+R)^{P−1}) for powers t^p with p ∈ [1,P], the bound κR for Huber losses, the compactness of the Huber family and its centred moment condition without a moment assumption, the reduction of the second moment to a first moment for squared loss, the finiteness of the power envelope under a moment of order P−1, and the passage from a dominating envelope to the centred moment condition.

### Compactness of envelope-dominated families (Arzelà–Ascoli, Section 3)

- `PhiMeans.ChoiceFree.PHI1.admissible_envelope_arzela_ascoli` — `src/PHI1Paper/EnvelopeArzelaAscoli.lean:258` — axioms: `Quot.sound`, `propext`
```lean
/-- Complete article endpoint: arbitrary envelope-dominated admissible
families have compact closure in the actual compact-open window topology,
and every closure member is an actual continuous convex nonnegative loss
profile. Strict increase need not survive taking the closure. -/
theorem admissible_envelope_arzela_ascoli (em : ∀ P : Prop, P ∨ ¬P)
    (Ψ : Set F) (ψ : F) (hψ : AdmissibleLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ)
    (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t) :
    HasLossOpenSubcovers.{v} (LossWindowClosure Ψ) ∧
      Ψ ⊆ LossWindowClosure Ψ ∧
      ∀ f ∈ LossWindowClosure Ψ, f ∈ ClosedConvexEnvelopeClass ψ ∧
        CutContinuousOn cutDistanceData (Set.Ici 0) f :=
```

- `PHI1Classical.PhiMeans.ChoiceFree.PHI1.admissible_envelope_arzela_ascoli` — `src/PHI1Paper/ClassicalWrappers.lean:36` — axioms: `Classical.choice`, `Quot.sound`, `propext`
```lean
classicalize PhiMeans.ChoiceFree.PHI1.admissible_envelope_arzela_ascoli
```
  *The same statement without the hypotheses `em`, `PointCC` and `HasDescriptions`, which are proved from `Classical.choice`.*

### Example φ_j(t)=t+e^j(t−j)_+ (growth characteristics unbounded)

- `PhiMeans.ChoiceFree.PHI1.hingeFamily_growthCharacteristics_unbounded` — `src/PHI1Paper/HingeLossCounterexample.lean:249` — axioms: `Quot.sound`, `propext`
```lean
theorem hingeFamily_growthCharacteristics_unbounded
    (em : ∀ P : Prop, P ∨ ¬ P) (M : C) :
    ∃ n : ℕ, M+1 ≤ growthCharacteristic em (hingeLoss n) (hingeLoss_finiteGrowthLoss n) := by
```

### Example φ_j(t)=t+t²/j (uniform error does not tend to zero)

- `PhiMeans.ChoiceFree.PHI1.perturbedLinear_odd_prefix_uniform_error` — `src/PHI1Paper/PerturbedLinearEmpirical.lean:318` — axioms: `Quot.sound`, `propext`
```lean
/-- At each odd sample size, the actual uniform error equals one half.
Consequently this family cannot satisfy uniform consistency. -/
theorem perturbedLinear_odd_prefix_uniform_error (em : ∀ P : Prop, P ∨ ¬ P)
    (b : ℕ → Bool) (m : ℕ) : perturbedLinearUniformMeanError em b m = cutHalf := by
```

### Circle example after Theorem 4.3 (equality in the diameter bound for the linear loss)

- `PhiMeans.ChoiceFree.CutEuclidean.cutEquatorial_sharpDiameter_example` — `src/PHI1Paper/EquatorialCircle.lean:160` — axioms: `Quot.sound`, `propext`
```lean
/-- There exists an actual Borel probability whose linear mean set is the
entire circle, with value pi/2 and diameter pi. -/
theorem cutEquatorial_sharpDiameter_example (em : ∀ P : Prop, P ∨ ¬P) (p : S) :
    let d := cutEquatorialDistance em p
    letI : MeasurableSpace (CutEquatorialCircle p) := cutBorelSpace d
    ∃ μ : CutMeasure (CutEquatorialCircle p), μ.total=1 ∧
      radialMinimizers μ d (fun t => t)=univ ∧
      (∀ z,radialObjective μ d (fun t => t) z={r : Q | (cutHalf*cutPi).lower r}) ∧
      IsLUB {r : C | ∃ x y : CutEquatorialCircle p, d.dist x y=r} cutPi := by
```

### Remark 2 (uniform law on the equator of S², antipodal poles)

- `PhiMeans.ChoiceFree.CutEuclidean.cutRoundAngular_equatorialBorelProbability_meanSet` — `src/PHI1Paper/RoundInvariantProbability.lean:214` — axioms: `Quot.sound`, `propext`
```lean
/-- Canonical Borel form: the only measure hypotheses are probability,
antipodal invariance, concentration, and full equatorial support. -/
theorem cutRoundAngular_equatorialBorelProbability_meanSet
    (em : ∀ P : Prop, P ∨ ¬P) (p : S) :
    letI : MeasurableSpace S := cutBorelSpace (cutRoundAngularDistance em)
    ∀ μ : CutMeasure S, μ.total=1 →
      μ.map cutCartesianAntipodeEquiv (cutCartesianAntipode_borel_measurable em)=μ →
      μ.value (cutSphereEquator p)ᶜ
        (cutSphereEquator_measurable em (cutBorelSpace_open_measurable (cutRoundAngularDistance em)) p).compl=0 →
      (∀ y ∈ cutSphereEquator p, y ∈ cutMeasureSupport (cutRoundAngularDistance em) μ) →
      radialMinimizers μ (cutRoundAngularDistance em) (fun t => t*t)=
        {z : S | z=p ∨ z=cutCartesianAntipode p} := by
```

### Remark 4 (the exchange argument of Theorem 6.2 in a metric space)

- `PhiMeans.ChoiceFree.PHI1.symm_of_strictProfiles_cutBorelMetricSwaps` — `src/PHI1Paper/MetricSymmetry.lean:526` — axioms: `Quot.sound`, `propext`
```lean
/-- The native Borel endpoint: only the geometric covariance of the supplied
volume restrictions is required of each explicit isometry. Its measurability
and inverse measurability are derived, as are all profile gap hypotheses. -/
theorem symm_of_strictProfiles_cutBorelMetricSwaps
    (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X) (p : X) :
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ (μ : CutMeasure X) (M : CutCoherentWindowMeasures X)
      (hAdmitted : M.admitted = cutMetricWindowSets d p)
      (ρ φ : C → C),
    (∀ t, 0 ≤ t → 0 ≤ ρ t) → (∀ t, 0 ≤ t → 0 ≤ φ t) →
    StrictAntiOn ρ (metricDistanceInterval d) → StrictMonoOn φ (Ici 0) →
    HasCoherentWindowDensity μ M (fun x => ρ (d.dist p x)) →
    (∀ y, y ≠ p → ∃ R : CutMetricSwap d p y,
      M.Covariant R.equiv R.borel_measurable.1
        (M.metric_preimage_admitted d p hAdmitted R.equiv R.borel_measurable.1 R.isometry)) →
    (∀ r : Q, 0 < r → ∀ hE : {x | d.dist p x ≤ ofBase r} ∈ M.admitted,
      HasPositiveLowerBound ((M.measure _ hE).value _ (M.measurable _ hE))) →
    (∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) →
    radialMinimizers μ d φ = {p} := by
```

- `PHI1Classical.PhiMeans.ChoiceFree.PHI1.symm_of_strictProfiles_cutBorelMetricSwaps` — `src/PHI1Paper/ClassicalWrappers.lean:52` — axioms: `Classical.choice`, `Quot.sound`, `propext`
```lean
classicalize PhiMeans.ChoiceFree.PHI1.symm_of_strictProfiles_cutBorelMetricSwaps
```
  *The same statement without the hypotheses `em`, `PointCC` and `HasDescriptions`, which are proved from `Classical.choice`.*

### Real, complex and quaternionic projective spaces as instances of Theorem 6.2

- `PHI1Paper.ProjectiveExchange.projective_means` — `src/PHI1Paper/ProjectiveMeans.lean:31` — axioms: `Quot.sound`, `propext`
```lean
/-- All three projective families with their intrinsic distances.
The dimensions and normalization factors refer to the Hausdorff laws.
There is no compactness, symmetry or geodesic premise. -/
theorem projective_means (n : ℕ) (u v w : C) :
    letI := order em
    letI := strict em
    letI := supSet em
    letI := complete em
    letI := left_strict (R := C)
    letI := right_strict (R := C)
    letI := weak_order (R := C)
    letI := inverse RealModel.split
    letI := intervalSpace C
    letI := interval_basis C
    letI := finEnumeration (n+1)
    letI : StarRing C := starRingOfComm
    letI : TrivialStar C := ⟨fun _ => rfl⟩
    letI := complexSpace (R := C)
    letI := quaternionSpace (R := C)
    (∀ x : Space C C (Fin (n+1)), CenterConclusion (metric (realParts (R := C))) x n u) ∧
    (∀ x : Space C (CPlane C) (Fin (n+1)), CenterConclusion (metric (complexParts (R := C))) x (2*n) v) ∧
    (∀ x : Space C (Quaternion C) (Fin (n+1)), CenterConclusion (metric (quaternionParts (R := C))) x (4*n) w) := by
```

### Section D.1: convexity of the cone M_n and of its slice

- `PHI1Paper.TreeConvexity.metricCone_convex` — `src/PHI1Paper/TreeConvexity.lean:82` — axioms: `Quot.sound`, `propext`
```lean
theorem metricCone_convex (hx : x ∈ metricCone n) (hy : y ∈ metricCone n)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : mix x y t ∈ metricCone n :=
```

- `PHI1Paper.TreeConvexity.pseudo_of_box` — `src/PHI1Paper/TreeConvexity.lean:90` — axioms: `Quot.sound`, `propext`
```lean
/-- Every symmetric matrix with zero diagonal whose off-diagonal entries lie
between `c` and `c+c` is a pseudometric. For positive `c` this is a box with
nonempty interior in the space of symmetric zero-diagonal matrices, so the
metric cone has the full dimension `n(n-1)/2`. -/
theorem pseudo_of_box (hc : 0 ≤ c) (hd : ∀ i, z i i = 0) (hs : ∀ i j, z i j = z j i)
    (hb : ∀ i j, i ≠ j → c ≤ z i j ∧ z i j ≤ c+c) : Pseudo z := by
```

- `PHI1Paper.TreeMetricPolytope.metricSlice_convex` — `src/PHI1Paper/TreeMetricPolytope.lean:40` — axioms: `Quot.sound`, `propext`
```lean
/-- The projectivized metric cone is closed under affine interpolation. -/
theorem metricSlice_convex (hx : x ∈ metricSlice n) (hy : y ∈ metricSlice n)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : mix x y t ∈ metricSlice n := by
```

- `PHI1Paper.TreeMetricPolytope.metricSlice_bounded` — `src/PHI1Paper/TreeMetricPolytope.lean:54` — axioms: `Quot.sound`, `propext`
```lean
/-- The entries of a pseudometric of total mass one are bounded. -/
theorem metricSlice_bounded (hx : x ∈ metricSlice n) (i j : Fin n) :
    0 ≤ x i j ∧ x i j ≤ 2 := by
```

- `PHI1Paper.TreeMetricPolytope.metricSlice_interior` — `src/PHI1Paper/TreeMetricPolytope.lean:79` — axioms: `Quot.sound`, `propext`
```lean
/-- The projectivized metric cone contains a relative neighbourhood of the equilateral
point in the hyperplane of total mass one. -/
theorem metricSlice_interior (em : ∀ P : Prop, P ∨ ¬P) (hn : 2 ≤ n) :
    ∃ e r : C, 0 < r ∧ equi e ∈ metricSlice n ∧
      ∀ z : Matrix C n, (∀ i, z i i = 0) → (∀ i j, z i j = z j i) → mass z = 1 →
        (∀ i j, i ≠ j → e - r ≤ z i j ∧ z i j ≤ e + r) → z ∈ metricSlice n := by
```

**Differences.** Formalized: the cone M_n is convex with nonempty interior among symmetric matrices with zero diagonal; its slice is convex and bounded, and contains a neighbourhood of the equilateral point in the hyperplane of total mass one.

### Section D.1: for n≥3 the cone T_n and its slice are not convex, and contain tripods

- `PHI1Paper.TreeConvexity.cone_not_convex` — `src/PHI1Paper/TreeConvexity.lean:198` — axioms: `Quot.sound`, `propext`
```lean
/-- For at least three leaves the ultrametric cone is not convex. -/
theorem cone_not_convex (em : ∀ P : Prop, P ∨ ¬P) (hn : 3 ≤ n) :
    ¬ ∀ x ∈ cone n, ∀ y ∈ cone n, ∀ t : C, 0 ≤ t → t ≤ 1 → mix x y t ∈ cone n := by
```

- `PHI1Paper.TreeConvexity.slice_not_convex` — `src/PHI1Paper/TreeConvexity.lean:191` — axioms: `Quot.sound`, `propext`
```lean
/-- For at least three leaves the unit slice of the ultrametric cone is not convex. -/
theorem slice_not_convex (em : ∀ P : Prop, P ∨ ¬P) (hn : 3 ≤ n) :
    ¬ ∀ x ∈ slice n, ∀ y ∈ slice n, ∀ t : C, 0 ≤ t → t ≤ 1 → mix x y t ∈ slice n := by
```

- `PHI1Paper.Tripod.all_tripods` — `src/PHI1Paper/TreeTripods.lean:93` — axioms: `Quot.sound`, `propext`
```lean
theorem all_tripods (hn : 3≤n) (inc : slice n ⊆ S) (sub : S ⊆ cone n) (r : Reachable S) :
    HasTripod (intrinsic em sub r) := by
```

**Differences.** Formalized: for n ≥ 3 neither T_n nor its slice is convex, and both contain tripods.

### Section D.1: support, maximal hierarchies and cells

- `PHI1Paper.TreeDimension.ultrametric_support` — `src/PHI1Paper/TreeDimension.lean:50` — axioms: `Quot.sound`, `propext`
```lean
/-- Every ultrametric matrix on `n` points has at most `n-2` nonzero canonical cluster
coordinates. With the mean level, which is the remaining coordinate of the centred
reconstruction, this bounds the dimension of the ultrametric cone by `n-1`. -/
theorem ultrametric_support (em : ∀ P : Prop, P ∨ ¬P) {n k : ℕ} (hn : 2 ≤ n)
    (d : NativeClusterCoefficients.Matrix n) (hd : TreeClusterGeometry.IsUltrametric d)
    (p : Fin k → Fin (ProperClusterIndex.size n)) (inj : Function.Injective p)
    (nz : ∀ j, coordinates d (p j) ≠ 0) : k + 2 ≤ n :=
```

- `PHI1Paper.TreeMaximal.maximal_hierarchy_size` — `src/PHI1Paper/TreeMaximal.lean:514` — axioms: `Quot.sound`, `propext`
```lean
/-- A maximal hierarchy on `n` leaves, in the sense of the collision criterion, has
exactly `n-2` clusters. These are the hierarchies of rooted binary trees. -/
theorem maximal_hierarchy_size (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2 ≤ n)
    (H : Fin (ProperClusterIndex.size n) → Prop) (hH : MaximalHierarchy H) :
    ∃ p : Fin (n-2) → Fin (ProperClusterIndex.size n), Function.Injective p ∧
      ∀ i, H i ↔ ∃ j, p j = i := by
```

- `PHI1Paper.TreeMaximal.cell_in_full_cell` — `src/PHI1Paper/TreeMaximal.lean:459` — axioms: `Quot.sound`, `propext`
```lean
/-- Every cell of the unit slice is a face of a cell with exactly `n-2` clusters:
the nonzero coordinates of any point are nonzero coordinates of a point whose
support has `n-2` members. -/
theorem cell_in_full_cell (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 3 ≤ n)
    (x : ProjectiveTree n) :
    ∃ y : ProjectiveTree n, (∀ i, coordinates x.val i ≠ 0 → coordinates y.val i ≠ 0) ∧
      ∃ p : Fin (n-2) → Fin (ProperClusterIndex.size n), Function.Injective p ∧
        ∀ j, coordinates y.val (p j) ≠ 0 := by
```

**Differences.** Formalized: besides its mean level, every ultrametric on n points has at most n−2 nonzero cluster coordinates; every maximal hierarchy has exactly n−2 proper clusters; every cell of the slice is a face of a cell with n−2 clusters.

### Section D.1: decomposition into cut vectors; convexity of topology cells

- `PHI1Paper.TreeCutDecomposition.cut_decomposition` — `src/PHI1Paper/TreeCutDecomposition.lean:252` — axioms: `Quot.sound`, `propext`
```lean
/-- Every ultrametric is a finite sum of positive multiples of cut matrices of its own
threshold partitions. Each summand is an ultrametric with the clusters of `d`. -/
theorem cut_decomposition (em : ∀ P : Prop, P ∨ ¬P) (d : Matrix C n) (hd : Ultra d) :
    ∃ L : List (Matrix C n), (∀ c ∈ L, CutMatrix c ∧ c ∈ cell d) ∧
      (∀ i j, d i j = (L.map (fun c => c i j)).sum) ∧ mass d = (L.map mass).sum := by
```

- `PHI1Paper.TreeCutDecomposition.slice_cut_decomposition` — `src/PHI1Paper/TreeCutDecomposition.lean:262` — axioms: `Quot.sound`, `propext`
```lean
/-- On the unit slice the summands have total masses adding up to one. Dividing each
summand by its total mass therefore writes the point as a convex combination of
normalized cut matrices of its own cell. -/
theorem slice_cut_decomposition (em : ∀ P : Prop, P ∨ ¬P) (d : Matrix C n) (hd : d ∈ slice n) :
    ∃ L : List (Matrix C n), (∀ c ∈ L, CutMatrix c ∧ c ∈ cell d) ∧
      (∀ i j, d i j = (L.map (fun c => c i j)).sum) ∧ (L.map mass).sum = 1 := by
```

- `PHI1Paper.TreeCellConvexity.topologyCell_cut_decomposition` — `src/PHI1Paper/TreeCellConvexity.lean:265` — axioms: `Quot.sound`, `propext`
```lean
/-- Every point of a topology cell is a finite sum of positive multiples of cut
matrices of the same cell. -/
theorem topologyCell_cut_decomposition (em : ∀ P : Prop, P ∨ ¬P) (hd : d ∈ topologyCell F) :
    ∃ L : List (Matrix C n), (∀ c ∈ L, CutMatrix c ∧ c ∈ topologyCell F) ∧
      (∀ i j, d i j = (L.map (fun c => c i j)).sum) ∧ mass d = (L.map mass).sum := by
```

- `PHI1Paper.TreeCellConvexity.topologyCell_convex` — `src/PHI1Paper/TreeCellConvexity.lean:246` — axioms: `Quot.sound`, `propext`
```lean
/-- A topology cell of pairwise nested or disjoint clusters is closed under affine
interpolation. -/
theorem topologyCell_convex (em : ∀ P : Prop, P ∨ ¬P) (hF : ∀ a b, Compat (F a) (F b))
    (hx : x ∈ topologyCell F) (hy : y ∈ topologyCell F) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    mix x y t ∈ topologyCell F := by
```

**Differences.** Formalized: every ultrametric d is a finite sum of positive multiples of cut vectors of its own partitions into classes of d_ij ≤ t, with total masses adding up to one on the slice; each summand lies in every topology cell that contains d; the topology cell of a laminar family is convex. Together these give the description of a projective cell as the convex hull of its normalized cut vectors. The formula (9) for the distance on the four-leaf cone is not formalized.

### Section 6, conditional computation for the deformed sphere (not a formalization of the example)

- `PhiMeans.ChoiceFree.PHI1.Hausdorff.Polar.counterexample_of_area` — `src/PHI1Paper/PolarProbability.lean:111` — axioms: `Quot.sound`, `propext`
```lean
/-- No probability law, normalization constant, marginal, or objective
formula is supplied to the pole comparison. -/
theorem counterexample_of_area (p : 1<L) (q : L≤2)
    (h : PolarMetric d B₀ L) (area : CapArea H B₀.north L) :
    let u := h.poles em
    ∃ c, 0<c ∧ 8*(20-L)*c=5*P ∧ ∃ μ : CutMeasure X, μ.total=1 ∧
      ExtendedDensity μ (fun S => below (H.mass S)) (fun x => c*tilt (d.dist B₀.north x)) ∧
      (∀ x, HasFiniteValue μ (fun y => (d.dist x y)^2)) ∧
      8*(20-L)*(objective em μ u B₀.south-objective em μ u B₀.north)=15*(1-L) ∧
      StrictAntiOn (fun t => c*tilt t) (Icc (0:C) 1) ∧
      objective em μ u B₀.south<objective em μ u B₀.north ∧
      B₀.north∉radialMinimizers μ d (fun t => t^2) ∧
      (L=2 → 48*(objective em μ u B₀.south-objective em μ u B₀.north)= -5) := by
```

**Differences.** This is a conditional computation, not a formalization of the example of Section 6. It takes two identities as hypotheses: that the distance is the infimum of the polar path costs for ds² + h_λ(s)² dθ², and that the volume of the cap {s ≤ t} is 2π ∫₀ᵗ h_λ. Under them it constructs the law μ_λ from the reference volume and proves the loss difference, its value −5/48 at λ = 2, and that the pole `a` is not in the mean set. It does not construct the deformed sphere as a Riemannian manifold, and it does not prove the two identities, the smooth extension across the poles or the values of the curvature there.

### Hopf–Rinow step of the converse of Lemma 4.1 (countable base, no choice)

- `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.hopf_rinow_graphs` — `src/PHI1Paper/CompleteGeometry.lean:45` — axioms: `Quot.sound`, `propext`
```lean
theorem hopf_rinow_graphs (l : Intrinsic d) (basis : Basis d U) (loc : ∀ x, CompactAt d x)
    (comp : CompleteGraphs d) :
    BallCompact d ∧ (∀ x y, ∃ G, SegmentGraph d x y G) ∧
    ∀ x, (∀ R, ∃ y, R≤d.dist x y) → ∃ G, RayGraph d x G := by
```

## 4. Axioms of the whole library

The audit modules in `src/PHI1Paper/Audits/` import all the modules of the library with their private and generated declarations, apply Lean's `collectAxioms` to every declaration that originates in them, and fail to compile if an axiom outside their allow-list occurs. 26,720 declarations were audited in 765 modules (all but `PHI1Paper.ClassicalizeCmd`, a meta-program that generates the 25 theorems `PHI1Classical.*`; those theorems are audited in `PHI1Paper.ClassicalWrappers`). The axioms on which they depend are:

| Axioms | Declarations |
|---|---|
| `Quot.sound`, `propext` | 17,837 |
| none | 6,699 |
| `propext` | 1,801 |
| `Classical.choice`, `Quot.sound`, `propext` | 191 |
| `Quot.sound` | 190 |
| `Classical.choice` | 2 |

No declaration depends on `sorryAx` or on any axiom other than `propext`, `Quot.sound` and `Classical.choice`. The sources contain no `sorry`, no `axiom` declaration and no `native_decide`.

`Classical.choice` occurs in 193 of the 26,720 declarations, and only in the following nine modules (declarations with `Classical.choice` / audited declarations of the module). Every other module depends only on `propext` and `Quot.sound`; the audits of those modules are compiled with the allow-list `propext`, `Quot.sound`, so a use of `Classical.choice` there would stop the compilation.

| Module | Content | With `Classical.choice` / audited |
|---|---|---|
| `PHI1Paper.BridgeReal` | the Dedekind-cut reals are isomorphic to Mathlib's `ℝ` as an ordered ring | 50 / 60 |
| `PHI1Paper.BridgeMeasure` | Mathlib measures as cut measures; the integral | 34 / 49 |
| `PHI1Paper.BridgeMetric` | Mathlib metric spaces as distance data; compactness, properness, Borel compatibility | 34 / 35 |
| `PHI1Paper.ClassicalWrappers` | the 25 theorems `PHI1Classical.*`: the choice-free theorems restated without the hypotheses `em`, `PointCC`, `HasDescriptions` | 25 / 25 |
| `PHI1Paper.BridgeRat` | rational numbers of the formalisation and of Mathlib | 18 / 24 |
| `PHI1Paper.BridgeSampling` | Theorems 3.1 and 3.2 for Mathlib | 18 / 26 |
| `PHI1Paper.BridgeDiametro` | Theorem 4.3 for Mathlib | 7 / 7 |
| `PHI1Paper.ClassicalHopfRinow` | Hopf–Rinow theorem and the argument of Remark 3 for Mathlib's metric spaces | 5 / 8 |
| `PHI1Paper.ClassicalChoice` | `PointCC` and `HasDescriptions` proved from `Classical.choice` | 2 / 2 |

The statements of sections 2 and 3 that are not marked as using `Classical.choice` depend only on `propext` and `Quot.sound`; excluded middle enters them only as the explicit hypothesis `em`, and countable choice only as the hypotheses `PointCC` and `HasDescriptions` in the statements that name them. The statements without these hypotheses and the statements for Mathlib's real numbers use `Classical.choice`; the axioms printed for each declaration in sections 2 and 3 are exactly those recorded by the audit. This concerns the formal proofs only; it says nothing about the choice principles used in the printed proofs.
