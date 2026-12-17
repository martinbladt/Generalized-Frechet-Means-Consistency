module

public import PHI1ACFree.Native.ChoiceFreeSimplePresentation
public import PHI1ACFree.Native.ChoiceFreeUniformConvergence
public import PHI1ACFree.Native.ChoiceFreeCutAdditiveLinear
public import PHI1ACFree.Native.ChoiceFreeCutNorm
@[expose] public section

/-! # The uniform completion of the cut-valued simple integral

The approximating sequence is explicit data. Completeness of bracketed cuts
gives the limit, and the total-mass estimate makes the limit independent of
the sequence. No approximation is selected from a mere existence proof.
-/

namespace PhiMeans.ChoiceFree

open Set BracketedReal

variable {X : Type*} [MeasurableSpace X]

private def cutDist : CutReal → CutReal → CutReal := cutDistanceData.dist

private local instance (priority := 2000) : IsOrderedRing ConstructiveRational :=
  BracketedReal.orderedRingOfStrictLinearOrder

private local instance : IsOrderedRing CutReal := FiniteMeasurablePartition.cutOrderedRing

/-- A sequence of finite simple presentations that converges uniformly to the target function. -/
structure UniformSimpleApproximation (f : X → CutReal) where
  step : ℕ → CutSimpleFunction X
  uniform : CutUniformConvergenceOn (univ : Set X) (fun n => (step n).toFun) f

namespace UniformSimpleApproximation

variable {f g : X → CutReal}

private theorem ofBase_nonneg {r : ConstructiveRational} (hr : 0 ≤ r) : 0 ≤ ofBase r :=
  ofBase_le_iff.mpr hr

theorem exists_pos_ofBase_ge (x : CutReal) :
    ∃ B : ConstructiveRational, 0 < B ∧ x ≤ ofBase B := by
  have h₁ : (0 : ConstructiveRational) < 1 := by decide
  obtain ⟨_, u, _, hu, _⟩ := x.bracket h₁
  exact ⟨max u 1, h₁.trans_le (le_max_right _ _),
    (le_ofBase_of_not_lower hu).trans (ofBase_le_iff.mpr (le_max_left _ _))⟩

private theorem thirds {ε : ConstructiveRational} (hε : 0 < ε) :
    ∃ δ : ConstructiveRational, 0 < δ ∧ δ + δ + δ = ε := by
  have h₃ : (0 : ConstructiveRational) < 3 := by decide
  let δ := fieldRatio ε 3
  have hδ : 0 < δ := fieldRatio_pos hε h₃
  refine ⟨δ, hδ, ?_⟩
  calc
    _ = δ * 3 := by ring
    _ = _ := fieldRatio_mul_cancel _ _ h₃.ne'

theorem exists_rational_half {ε : ConstructiveRational} (hε : 0 < ε) :
    ∃ δ : ConstructiveRational, 0 < δ ∧ δ + δ = ε := by
  have h₂ : (0 : ConstructiveRational) < 2 := by decide
  let δ := fieldRatio ε 2
  have hδ : 0 < δ := fieldRatio_pos hε h₂
  refine ⟨δ, hδ, ?_⟩
  calc
    _ = δ * 2 := by ring
    _ = _ := fieldRatio_mul_cancel _ _ h₂.ne'

theorem exists_twice_mul_total_tolerance (μ : CutMeasure X) {ε : ConstructiveRational} (hε : 0 < ε) :
    ∃ δ : ConstructiveRational, 0 < δ ∧ ofBase (δ + δ) * μ.total ≤ ofBase ε := by
  obtain ⟨B, hB, htotal⟩ := exists_pos_ofBase_ge μ.total
  let δ := fieldRatio ε (B + B)
  have hBB : 0 < B + B := add_pos hB hB
  have hδ : 0 < δ := fieldRatio_pos hε hBB
  refine ⟨δ, hδ, ?_⟩
  calc
    _ ≤ ofBase (δ + δ) * ofBase B :=
      mul_le_mul_of_nonneg_left htotal (ofBase_nonneg (add_nonneg hδ.le hδ.le))
    _ = ofBase ε := by
      rw [← ofBase_mul]
      congr 1
      calc
        _ = δ * (B + B) := by ring
        _ = _ := fieldRatio_mul_cancel _ _ hBB.ne'

theorem cauchy_integrals (A : UniformSimpleApproximation f) (μ : CutMeasure X) :
    IsCutCauchy (fun n => (A.step n).integral μ) := by
  intro ε hε
  obtain ⟨δ, hδ, ht⟩ := exists_twice_mul_total_tolerance μ hε
  obtain ⟨N, hN⟩ := A.uniform δ hδ
  refine ⟨N, fun m hm n hn => ?_⟩
  have hd (x : X) : cutDist ((A.step m).toFun x) ((A.step n).toFun x) ≤ ofBase (δ + δ) := by
    have h₁ := hN m hm x trivial
    have h₂ := hN n hn x trivial
    calc
      _ ≤ cutDist ((A.step m).toFun x) (f x) + cutDist (f x) ((A.step n).toFun x) :=
        cutDistanceData.triangle _ _ _
      _ ≤ ofBase δ + ofBase δ := by
        apply BracketedReal.add_le_add h₁
        rwa [cutDist, cutDistanceData.symmetric (f x) ((A.step n).toFun x)]
      _ = _ := (ofBase_add _ _).symm
  have h := (CutSimpleFunction.integral_dist_le μ (ofBase_nonneg (add_nonneg hδ.le hδ.le)) hd).trans ht
  exact ((cutDistanceData_dist_le_iff (ofBase_nonneg hε.le)).mp h).1

/-- Integrate by taking the cut limit of the simple integrals. -/
def integral (A : UniformSimpleApproximation f) (μ : CutMeasure X) : CutReal :=
  limitOfCutCauchy (fun n => (A.step n).integral μ) (A.cauchy_integrals μ)

theorem integral_converges (A : UniformSimpleApproximation f) (μ : CutMeasure X) :
    CutConvergesTo (fun n => (A.step n).integral μ) (A.integral μ) :=
  limitOfCutCauchy_converges (A.cauchy_integrals μ)

theorem limit_le_add_of_eventual {u v : ℕ → CutReal} {x y r : CutReal}
    (hu : CutConvergesTo u x) (hv : CutConvergesTo v y)
    (h : ∀ ε : ConstructiveRational, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      u n ≤ v n + r + ofBase ε) : x ≤ y + r := by
  apply BracketedReal.le_of_forall_le_add_ofBase
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := thirds hε
  obtain ⟨Nu, hNu⟩ := hu δ hδ
  obtain ⟨Nv, hNv⟩ := hv δ hδ
  obtain ⟨Nh, hNh⟩ := h δ hδ
  let n := max (max Nu Nv) Nh
  have hnU : Nu ≤ n := (le_max_left Nu Nv).trans (le_max_left ..)
  have hnV : Nv ≤ n := (le_max_right Nu Nv).trans (le_max_left ..)
  have hnH : Nh ≤ n := le_max_right ..
  calc
    _ ≤ u n + ofBase δ := (hNu n hnU).2
    _ ≤ v n + r + ofBase δ + ofBase δ :=
      BracketedReal.add_le_add (hNh n hnH) (BracketedReal.le_refl _)
    _ ≤ (y + ofBase δ) + r + ofBase δ + ofBase δ :=
      BracketedReal.add_le_add
        (BracketedReal.add_le_add (BracketedReal.add_le_add (hNv n hnV).1
          (BracketedReal.le_refl _)) (BracketedReal.le_refl _)) (BracketedReal.le_refl _)
    _ = (y + r) + (ofBase δ + ofBase δ + ofBase δ) := by abel
    _ = _ := by rw [← ofBase_add, ← ofBase_add, hδε]

private theorem eventually_integral_dist_le (μ : CutMeasure X)
    (A : UniformSimpleApproximation f) (B : UniformSimpleApproximation g)
    {r : CutReal} (hr : 0 ≤ r) (h : ∀ x, cutDist (f x) (g x) ≤ r)
    {ε : ConstructiveRational} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      cutDist ((A.step n).integral μ) ((B.step n).integral μ) ≤ r * μ.total + ofBase ε := by
  obtain ⟨δ, hδ, ht⟩ := exists_twice_mul_total_tolerance μ hε
  obtain ⟨NA, hNA⟩ := A.uniform δ hδ
  obtain ⟨NB, hNB⟩ := B.uniform δ hδ
  refine ⟨max NA NB, fun n hn => ?_⟩
  have hd (x : X) : cutDist ((A.step n).toFun x) ((B.step n).toFun x) ≤ r + ofBase (δ + δ) := by
    have hA := hNA n ((le_max_left ..).trans hn) x trivial
    have hB := hNB n ((le_max_right ..).trans hn) x trivial
    calc
      _ ≤ cutDist ((A.step n).toFun x) (f x) + cutDist (f x) ((B.step n).toFun x) :=
        cutDistanceData.triangle _ _ _
      _ ≤ cutDist ((A.step n).toFun x) (f x) + (cutDist (f x) (g x) +
          cutDist (g x) ((B.step n).toFun x)) :=
        BracketedReal.add_le_add (BracketedReal.le_refl _) (cutDistanceData.triangle _ _ _)
      _ ≤ ofBase δ + (r + ofBase δ) := by
        refine BracketedReal.add_le_add hA (BracketedReal.add_le_add (h x) ?_)
        rwa [cutDist, cutDistanceData.symmetric (g x) ((B.step n).toFun x)]
      _ = _ := by rw [ofBase_add]; abel
  calc
    _ ≤ (r + ofBase (δ + δ)) * μ.total :=
      CutSimpleFunction.integral_dist_le μ (BracketedReal.add_nonneg hr (ofBase_nonneg (add_nonneg hδ.le hδ.le))) hd
    _ = r * μ.total + ofBase (δ + δ) * μ.total := by rw [add_mul]
    _ ≤ _ := BracketedReal.add_le_add (BracketedReal.le_refl _) ht

/-- A uniform error of size r changes the limit integral by at most r times total mass. -/
theorem integral_dist_le (μ : CutMeasure X)
    (A : UniformSimpleApproximation f) (B : UniformSimpleApproximation g)
    {r : CutReal} (hr : 0 ≤ r) (h : ∀ x, cutDist (f x) (g x) ≤ r) :
    cutDist (A.integral μ) (B.integral μ) ≤ r * μ.total := by
  have hnon := mul_nonneg hr (μ.nonnegative univ measurableSet_univ)
  apply (cutDistanceData_dist_le_iff hnon).mpr
  constructor
  · apply limit_le_add_of_eventual (A.integral_converges μ) (B.integral_converges μ)
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_integral_dist_le μ A B hr h hε
    refine ⟨N, fun n hn => ?_⟩
    have he := ((cutDistanceData_dist_le_iff (BracketedReal.add_nonneg hnon (ofBase_nonneg hε.le))).mp
      (hN n hn)).1
    rwa [← _root_.add_assoc] at he
  · apply limit_le_add_of_eventual (B.integral_converges μ) (A.integral_converges μ)
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_integral_dist_le μ A B hr h hε
    refine ⟨N, fun n hn => ?_⟩
    have he := ((cutDistanceData_dist_le_iff (BracketedReal.add_nonneg hnon (ofBase_nonneg hε.le))).mp
      (hN n hn)).2
    rwa [← _root_.add_assoc] at he

/-- Different uniform simple approximations of the same function give the same integral. -/
theorem integral_unique (μ : CutMeasure X) (A B : UniformSimpleApproximation f) :
    A.integral μ = B.integral μ := by
  apply (cutDistanceData.eq_zero_iff _ _).mp
  have hd := integral_dist_le μ A B (r := 0) (BracketedReal.le_refl _) (fun x =>
    ((cutDistanceData.eq_zero_iff (f x) (f x)).mpr rfl).le)
  rw [zero_mul] at hd
  exact BracketedReal.le_antisymm hd (cutDistanceData.nonnegative _ _)

/-- The uniform integral is monotone in the target function. -/
theorem integral_mono (μ : CutMeasure X)
    (A : UniformSimpleApproximation f) (B : UniformSimpleApproximation g)
    (h : ∀ x, f x ≤ g x) : A.integral μ ≤ B.integral μ := by
  have hlim : A.integral μ ≤ B.integral μ + 0 := by
    apply limit_le_add_of_eventual (A.integral_converges μ) (B.integral_converges μ)
    intro ε hε
    obtain ⟨δ, hδ, ht⟩ := exists_twice_mul_total_tolerance μ hε
    obtain ⟨NA, hNA⟩ := A.uniform δ hδ
    obtain ⟨NB, hNB⟩ := B.uniform δ hδ
    refine ⟨max NA NB, fun n hn => ?_⟩
    have hp (x : X) : (A.step n).toFun x ≤ (B.step n).toFun x + ofBase (δ + δ) := by
      have ha := ((cutDistanceData_dist_le_iff (ofBase_nonneg hδ.le)).mp
        (hNA n ((le_max_left ..).trans hn) x trivial)).1
      have hb := ((cutDistanceData_dist_le_iff (ofBase_nonneg hδ.le)).mp
        (hNB n ((le_max_right ..).trans hn) x trivial)).2
      calc
        _ ≤ f x + ofBase δ := ha
        _ ≤ g x + ofBase δ := BracketedReal.add_le_add (h x) (BracketedReal.le_refl _)
        _ ≤ (B.step n).toFun x + ofBase δ + ofBase δ :=
          BracketedReal.add_le_add hb (BracketedReal.le_refl _)
        _ = _ := by rw [_root_.add_assoc, ← ofBase_add]
    have hi : (A.step n).integral μ ≤
        (CutSimpleFunction.add (B.step n) (CutSimpleFunction.const (ofBase (δ + δ)))).integral μ :=
      CutSimpleFunction.integral_mono μ hp
    rw [CutSimpleFunction.integral_add, CutSimpleFunction.integral_const] at hi
    calc
      _ ≤ (B.step n).integral μ + ofBase (δ + δ) * μ.total := hi
      _ ≤ (B.step n).integral μ + ofBase ε :=
        BracketedReal.add_le_add (BracketedReal.le_refl _) ht
      _ = _ := by rw [_root_.add_zero]
  rwa [_root_.add_zero] at hlim

private theorem dist_self (x : CutReal) : cutDist x x = 0 :=
  (cutDistanceData.eq_zero_iff x x).mpr rfl

private theorem dist_add_bound (u v x y : CutReal) :
    cutDist (u + v) (x + y) ≤ cutDist u x + cutDist v y := by
  change cutAbs ((u + v) - (x + y)) ≤ cutAbs (u - x) + cutAbs (v - y)
  rw [show (u + v) - (x + y) = (u - x) + (v - y) by abel]
  exact cutAbs_add_le _ _

private theorem dist_mul_left_bound (c x y : CutReal) :
    cutDist (c * x) (c * y) ≤ cutAbs c * cutDist x y := by
  change cutAbs (c * x - c * y) ≤ cutAbs c * cutAbs (x - y)
  rw [← mul_sub]
  exact cutAbs_mul_le _ _

theorem cutConvergesTo_constant (c : CutReal) : CutConvergesTo (fun _ => c) c := by
  apply cutConvergesTo_iff_dist.mpr
  intro ε hε
  refine ⟨0, fun _ _ => ?_⟩
  change cutDist c c ≤ ofBase ε
  rw [dist_self]
  exact ofBase_nonneg hε.le

theorem cutConvergesTo_add {u v : ℕ → CutReal} {x y : CutReal}
    (hu : CutConvergesTo u x) (hv : CutConvergesTo v y) :
    CutConvergesTo (fun n => u n + v n) (x + y) := by
  apply cutConvergesTo_iff_dist.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := exists_rational_half hε
  obtain ⟨Nu, hNu⟩ := cutConvergesTo_iff_dist.mp hu δ hδ
  obtain ⟨Nv, hNv⟩ := cutConvergesTo_iff_dist.mp hv δ hδ
  refine ⟨max Nu Nv, fun n hn => ?_⟩
  calc
    cutDist (u n + v n) (x + y) ≤ cutDist (u n) x + cutDist (v n) y := dist_add_bound _ _ _ _
    _ ≤ ofBase δ + ofBase δ := BracketedReal.add_le_add
      (hNu n ((le_max_left ..).trans hn)) (hNv n ((le_max_right ..).trans hn))
    _ = _ := by rw [← ofBase_add, hδε]

theorem exists_scalar_mul_tolerance (c : CutReal) {ε : ConstructiveRational} (hε : 0 < ε) :
    ∃ δ : ConstructiveRational, 0 < δ ∧ cutAbs c * ofBase δ ≤ ofBase ε := by
  obtain ⟨B, hB, hc⟩ := exists_pos_ofBase_ge (cutAbs c)
  let δ := fieldRatio ε B
  have hδ : 0 < δ := fieldRatio_pos hε hB
  refine ⟨δ, hδ, ?_⟩
  calc
    _ ≤ ofBase B * ofBase δ := mul_le_mul_of_nonneg_right hc (ofBase_nonneg hδ.le)
    _ = _ := by
      rw [← ofBase_mul]
      exact congrArg ofBase ((mul_comm B δ).trans (fieldRatio_mul_cancel _ _ hB.ne'))

theorem cutConvergesTo_mul_left (c : CutReal) {u : ℕ → CutReal} {x : CutReal}
    (hu : CutConvergesTo u x) : CutConvergesTo (fun n => c * u n) (c * x) := by
  apply cutConvergesTo_iff_dist.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδc⟩ := exists_scalar_mul_tolerance c hε
  obtain ⟨N, hN⟩ := cutConvergesTo_iff_dist.mp hu δ hδ
  refine ⟨N, fun n hn => ?_⟩
  calc
    _ ≤ cutAbs c * cutDist (u n) x := dist_mul_left_bound _ _ _
    _ ≤ cutAbs c * ofBase δ := mul_le_mul_of_nonneg_left (hN n hn) (cutAbs_nonneg _)
    _ ≤ _ := hδc

/-- A simple function is its own uniform approximation. -/
def ofSimple (s : CutSimpleFunction X) : UniformSimpleApproximation s.toFun where
  step := fun _ => s
  uniform := by
    intro ε hε
    refine ⟨0, fun _ _ x _ => ?_⟩
    change cutDist (s.toFun x) (s.toFun x) ≤ ofBase ε
    rw [dist_self]
    exact ofBase_nonneg hε.le

/-- The uniform integral extends the finite simple integral. -/
theorem integral_ofSimple (μ : CutMeasure X) (s : CutSimpleFunction X) :
    (ofSimple s).integral μ = s.integral μ := by
  apply ((ofSimple s).integral_converges μ).unique
  change CutConvergesTo (fun _ => s.integral μ) (s.integral μ)
  exact cutConvergesTo_constant _

/-- Constant functions admit uniform simple approximations. -/
def const (c : CutReal) : UniformSimpleApproximation (fun _ : X => c) :=
  ofSimple (CutSimpleFunction.const c)

theorem integral_const (μ : CutMeasure X) (c : CutReal) :
    (const (X := X) c).integral μ = c * μ.total :=
  (integral_ofSimple μ _).trans (CutSimpleFunction.integral_const μ c)

/-- Add independently presented uniform simple approximations. -/
def add (A : UniformSimpleApproximation f) (B : UniformSimpleApproximation g) :
    UniformSimpleApproximation (fun x => f x + g x) where
  step := fun n => CutSimpleFunction.add (A.step n) (B.step n)
  uniform := by
    intro ε hε
    obtain ⟨δ, hδ, hδε⟩ := exists_rational_half hε
    obtain ⟨NA, hNA⟩ := A.uniform δ hδ
    obtain ⟨NB, hNB⟩ := B.uniform δ hδ
    refine ⟨max NA NB, fun n hn x hx => ?_⟩
    calc
      _ ≤ cutDist ((A.step n).toFun x) (f x) + cutDist ((B.step n).toFun x) (g x) :=
        dist_add_bound _ _ _ _
      _ ≤ ofBase δ + ofBase δ := BracketedReal.add_le_add
        (hNA n ((le_max_left ..).trans hn) x hx) (hNB n ((le_max_right ..).trans hn) x hx)
      _ = _ := by rw [← ofBase_add, hδε]

theorem integral_add (μ : CutMeasure X) (A : UniformSimpleApproximation f)
    (B : UniformSimpleApproximation g) :
    (A.add B).integral μ = A.integral μ + B.integral μ := by
  apply ((A.add B).integral_converges μ).unique
  simpa only [add, CutSimpleFunction.integral_add] using
    cutConvergesTo_add (A.integral_converges μ) (B.integral_converges μ)

/-- Multiply an approximation by a cut scalar. -/
def smul (c : CutReal) (A : UniformSimpleApproximation f) :
    UniformSimpleApproximation (fun x => c * f x) where
  step := fun n => CutSimpleFunction.smul c (A.step n)
  uniform := by
    intro ε hε
    obtain ⟨δ, hδ, hδc⟩ := exists_scalar_mul_tolerance c hε
    obtain ⟨N, hN⟩ := A.uniform δ hδ
    refine ⟨N, fun n hn x hx => ?_⟩
    calc
      _ ≤ cutAbs c * cutDist ((A.step n).toFun x) (f x) := dist_mul_left_bound _ _ _
      _ ≤ cutAbs c * ofBase δ := mul_le_mul_of_nonneg_left (hN n hn x hx) (cutAbs_nonneg _)
      _ ≤ _ := hδc

theorem integral_smul (μ : CutMeasure X) (c : CutReal) (A : UniformSimpleApproximation f) :
    (smul c A).integral μ = c * A.integral μ := by
  apply ((smul c A).integral_converges μ).unique
  simpa only [smul, CutSimpleFunction.integral_smul] using
    cutConvergesTo_mul_left c (A.integral_converges μ)

/-- Pointwise equality extends the same approximation to an equal target. -/
def congr (A : UniformSimpleApproximation f) (h : ∀ x, f x = g x) :
    UniformSimpleApproximation g where
  step := A.step
  uniform := by rw [← funext h]; exact A.uniform

theorem integral_congr_target (μ : CutMeasure X) (A : UniformSimpleApproximation f)
    (B : UniformSimpleApproximation g) (h : ∀ x, f x = g x) : A.integral μ = B.integral μ :=
  (show A.integral μ = (A.congr h).integral μ from rfl).trans ((A.congr h).integral_unique μ B)

theorem integral_nonneg (μ : CutMeasure X) (A : UniformSimpleApproximation f)
    (h : ∀ x, 0 ≤ f x) : 0 ≤ A.integral μ := by
  have hc := integral_mono μ (const 0) A h
  rwa [integral_const, zero_mul] at hc

end UniformSimpleApproximation

/-- The uniform integral can be given as a relation when an approximation is only known
to exist propositionally. -/
def HasUniformIntegral (μ : CutMeasure X) (f : X → CutReal) (I : CutReal) : Prop :=
  ∃ A : UniformSimpleApproximation f, A.integral μ = I

theorem existsUnique_hasUniformIntegral (μ : CutMeasure X) {f : X → CutReal}
    (h : Nonempty (UniformSimpleApproximation f)) : ∃! I, HasUniformIntegral μ f I := by
  obtain ⟨A⟩ := h
  refine ⟨A.integral μ, ⟨A, rfl⟩, ?_⟩
  rintro I ⟨B, hB⟩
  exact hB.symm.trans (B.integral_unique μ A)

end PhiMeans.ChoiceFree
