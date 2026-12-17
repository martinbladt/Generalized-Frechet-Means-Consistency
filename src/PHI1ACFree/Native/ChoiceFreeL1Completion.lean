module

public import PHI1ACFree.Native.ChoiceFreeSimpleL1
@[expose] public section

/-! # The cut-valued L¹ completion of finite simple functions

A point is a Cauchy sequence of the finite simple presentations, modulo vanishing
integrated absolute difference. Taking the cut limit extends the integral to this
completion and retains its contraction estimate. All sequences are supplied data.
-/

namespace PhiMeans.ChoiceFree

open Set BracketedReal

variable {X : Type*} [MeasurableSpace X]

private local instance (priority := 2000) : IsOrderedRing ConstructiveRational :=
  BracketedReal.orderedRingOfStrictLinearOrder

private local instance : IsOrderedRing CutReal := FiniteMeasurablePartition.cutOrderedRing

/-- A sequence of finite simple functions, Cauchy for integrated absolute error. -/
structure SimpleL1Cauchy (μ : CutMeasure X) where
  step : ℕ → CutSimpleFunction X
  cauchy : ∀ ε : ConstructiveRational, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
    CutSimpleFunction.l1Distance μ (step m) (step n) ≤ ofBase ε

namespace SimpleL1Cauchy

open CutSimpleFunction

variable {μ : CutMeasure X}

/-- Two Cauchy presentations are equivalent if the integrated distance tends to zero. -/
def Equivalent (A B : SimpleL1Cauchy μ) : Prop :=
  ∀ ε : ConstructiveRational, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    l1Distance μ (A.step n) (B.step n) ≤ ofBase ε

theorem equivalent_refl (A : SimpleL1Cauchy μ) : A.Equivalent A := by
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  rw [l1Distance_self]
  exact ofBase_le_iff.mpr hε.le

theorem equivalent_symm {A B : SimpleL1Cauchy μ} (h : A.Equivalent B) : B.Equivalent A := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => (l1Distance_symm μ _ _) ▸ (hN n hn)⟩

theorem equivalent_trans {A B C : SimpleL1Cauchy μ}
    (hAB : A.Equivalent B) (hBC : B.Equivalent C) : A.Equivalent C := by
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := UniformSimpleApproximation.exists_rational_half hε
  obtain ⟨N₁, hN₁⟩ := hAB δ hδ
  obtain ⟨N₂, hN₂⟩ := hBC δ hδ
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  calc
    _ ≤ l1Distance μ (A.step n) (B.step n) + l1Distance μ (B.step n) (C.step n) :=
      l1Distance_triangle μ _ _ _
    _ ≤ ofBase δ + ofBase δ := BracketedReal.add_le_add (hN₁ n ((le_max_left ..).trans hn))
      (hN₂ n ((le_max_right ..).trans hn))
    _ = _ := by rw [← ofBase_add, hδε]

instance setoid (μ : CutMeasure X) : Setoid (SimpleL1Cauchy μ) where
  r := Equivalent
  iseqv := ⟨equivalent_refl, equivalent_symm, equivalent_trans⟩

/-- Constant sequences embed finite simple functions into the completion. -/
def ofSimple (μ : CutMeasure X) (s : CutSimpleFunction X) : SimpleL1Cauchy μ where
  step := fun _ => s
  cauchy := by
    intro ε hε
    refine ⟨0, fun _ _ _ _ => ?_⟩
    rw [l1Distance_self]
    exact ofBase_le_iff.mpr hε.le

/-- Addition of approximating sequences, using the common refinement at each step. -/
def add (A B : SimpleL1Cauchy μ) : SimpleL1Cauchy μ where
  step n := CutSimpleFunction.add (A.step n) (B.step n)
  cauchy := by
    intro ε hε
    obtain ⟨δ, hδ, hδε⟩ := UniformSimpleApproximation.exists_rational_half hε
    obtain ⟨N₁, hN₁⟩ := A.cauchy δ hδ
    obtain ⟨N₂, hN₂⟩ := B.cauchy δ hδ
    refine ⟨max N₁ N₂, fun m hm n hn => ?_⟩
    calc
      _ ≤ l1Distance μ (A.step m) (A.step n) + l1Distance μ (B.step m) (B.step n) :=
        l1Distance_add_le μ _ _ _ _
      _ ≤ ofBase δ + ofBase δ := BracketedReal.add_le_add
        (hN₁ m ((le_max_left ..).trans hm) n ((le_max_left ..).trans hn))
        (hN₂ m ((le_max_right ..).trans hm) n ((le_max_right ..).trans hn))
      _ = _ := by rw [← ofBase_add, hδε]

/-- Scalar multiplication on approximating sequences. -/
def smul (c : CutReal) (A : SimpleL1Cauchy μ) : SimpleL1Cauchy μ where
  step n := CutSimpleFunction.smul c (A.step n)
  cauchy := by
    intro ε hε
    obtain ⟨δ, hδ, hδε⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance c hε
    obtain ⟨N, hN⟩ := A.cauchy δ hδ
    refine ⟨N, fun m hm n hn => ?_⟩
    exact (l1Distance_smul_le μ c _ _).trans
      ((mul_le_mul_of_nonneg_left (hN m hm n hn) (cutAbs_nonneg c)).trans hδε)

theorem equivalent_add {A A' B B' : SimpleL1Cauchy μ}
    (hA : A.Equivalent A') (hB : B.Equivalent B') : (A.add B).Equivalent (A'.add B') := by
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := UniformSimpleApproximation.exists_rational_half hε
  obtain ⟨N₁, hN₁⟩ := hA δ hδ
  obtain ⟨N₂, hN₂⟩ := hB δ hδ
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  calc
    _ ≤ l1Distance μ (A.step n) (A'.step n) + l1Distance μ (B.step n) (B'.step n) :=
      l1Distance_add_le μ _ _ _ _
    _ ≤ ofBase δ + ofBase δ := BracketedReal.add_le_add (hN₁ n ((le_max_left ..).trans hn))
      (hN₂ n ((le_max_right ..).trans hn))
    _ = _ := by rw [← ofBase_add, hδε]

theorem equivalent_smul {A B : SimpleL1Cauchy μ} (c : CutReal) (h : A.Equivalent B) :
    (smul c A).Equivalent (smul c B) := by
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance c hε
  obtain ⟨N, hN⟩ := h δ hδ
  refine ⟨N, fun n hn => ?_⟩
  exact (l1Distance_smul_le μ c _ _).trans
    ((mul_le_mul_of_nonneg_left (hN n hn) (cutAbs_nonneg c)).trans hδε)

theorem cauchy_integrals (A : SimpleL1Cauchy μ) : IsCutCauchy (fun n => (A.step n).integral μ) := by
  intro ε hε
  obtain ⟨N, hN⟩ := A.cauchy ε hε
  refine ⟨N, fun m hm n hn => ?_⟩
  exact ((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mp
    ((integral_dist_le_l1Distance μ _ _).trans (hN m hm n hn))).1

/-- The integral of an L¹-Cauchy presentation, defined by the cut limit of its simple integrals. -/
def integral (A : SimpleL1Cauchy μ) : CutReal :=
  limitOfCutCauchy (fun n => (A.step n).integral μ) A.cauchy_integrals

theorem integral_converges (A : SimpleL1Cauchy μ) :
    CutConvergesTo (fun n => (A.step n).integral μ) A.integral :=
  limitOfCutCauchy_converges A.cauchy_integrals

/-- A common eventual bound on integrated absolute error controls the limit integrals. -/
theorem integral_dist_le_of_eventual (A B : SimpleL1Cauchy μ) {r : CutReal} (hr : 0 ≤ r)
    (h : ∀ ε : ConstructiveRational, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      l1Distance μ (A.step n) (B.step n) ≤ r + ofBase ε) :
    cutDistanceData.dist A.integral B.integral ≤ r := by
  have hstep {ε : ConstructiveRational} (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N,
      (A.step n).integral μ ≤ (B.step n).integral μ + r + ofBase ε ∧
      (B.step n).integral μ ≤ (A.step n).integral μ + r + ofBase ε := by
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hp := BracketedReal.add_nonneg hr (ofBase_le_iff.mpr hε.le)
    have hb := (cutDistanceData_dist_le_iff hp).mp
      ((integral_dist_le_l1Distance μ (A.step n) (B.step n)).trans (hN n hn))
    simpa only [← _root_.add_assoc] using hb
  apply (cutDistanceData_dist_le_iff hr).mpr
  constructor
  · apply UniformSimpleApproximation.limit_le_add_of_eventual A.integral_converges B.integral_converges
    intro ε hε
    obtain ⟨N, hN⟩ := hstep hε
    exact ⟨N, fun n hn => (hN n hn).1⟩
  · apply UniformSimpleApproximation.limit_le_add_of_eventual B.integral_converges A.integral_converges
    intro ε hε
    obtain ⟨N, hN⟩ := hstep hε
    exact ⟨N, fun n hn => (hN n hn).2⟩

theorem integral_congr {A B : SimpleL1Cauchy μ} (h : A.Equivalent B) : A.integral = B.integral := by
  have he : cutDistanceData.dist A.integral B.integral ≤ 0 := by
    apply integral_dist_le_of_eventual A B (BracketedReal.le_refl _)
    intro ε hε
    rw [_root_.zero_add]
    exact h ε hε
  exact (cutDistanceData.eq_zero_iff _ _).mp
    (BracketedReal.le_antisymm he (cutDistanceData.nonnegative _ _))

theorem integral_ofSimple (s : CutSimpleFunction X) : (ofSimple μ s).integral = s.integral μ := by
  apply (integral_converges (ofSimple μ s)).unique
  change CutConvergesTo (fun _ => s.integral μ) (s.integral μ)
  exact UniformSimpleApproximation.cutConvergesTo_constant _

theorem integral_add (A B : SimpleL1Cauchy μ) : (A.add B).integral = A.integral + B.integral := by
  apply ((A.add B).integral_converges).unique
  simpa only [add, CutSimpleFunction.integral_add] using
    UniformSimpleApproximation.cutConvergesTo_add A.integral_converges B.integral_converges

theorem integral_smul (c : CutReal) (A : SimpleL1Cauchy μ) :
    (smul c A).integral = c * A.integral := by
  apply ((smul c A).integral_converges).unique
  simpa only [smul, CutSimpleFunction.integral_smul] using
    UniformSimpleApproximation.cutConvergesTo_mul_left c A.integral_converges

end SimpleL1Cauchy

/-- The Cauchy completion of finite simple functions for the integrated absolute error. -/
def SimpleL1 (μ : CutMeasure X) := Quotient (SimpleL1Cauchy.setoid μ)

namespace SimpleL1

variable {μ : CutMeasure X}

/-- Introduce a point of the completion using a Cauchy presentation. -/
def ofCauchy (A : SimpleL1Cauchy μ) : SimpleL1 μ := Quotient.mk _ A

/-- The integral on the completion, independent of the Cauchy presentation. -/
def integral : SimpleL1 μ → CutReal := Quotient.lift SimpleL1Cauchy.integral
  (fun _ _ h => SimpleL1Cauchy.integral_congr h)

theorem integral_ofCauchy (A : SimpleL1Cauchy μ) : (ofCauchy A).integral = A.integral := rfl

/-- Add elements of the completion. -/
def add (u v : SimpleL1 μ) : SimpleL1 μ :=
  Quotient.liftOn₂ u v (fun a b => ofCauchy (a.add b))
    (fun _ _ _ _ ha hb => Quotient.sound (SimpleL1Cauchy.equivalent_add ha hb))

/-- Multiply an element of the completion by a cut scalar. -/
def smul (c : CutReal) : SimpleL1 μ → SimpleL1 μ :=
  Quotient.lift (fun a => ofCauchy (SimpleL1Cauchy.smul c a))
    (fun _ _ h => Quotient.sound (SimpleL1Cauchy.equivalent_smul c h))

theorem integral_add (u v : SimpleL1 μ) : (u.add v).integral = u.integral + v.integral := by
  refine Quotient.inductionOn₂ u v ?_
  intro A B
  exact A.integral_add B

theorem integral_smul (c : CutReal) (u : SimpleL1 μ) : (smul c u).integral = c * u.integral := by
  refine Quotient.inductionOn u ?_
  intro A
  exact A.integral_smul c

end SimpleL1

namespace UniformSimpleApproximation

variable {f : X → CutReal}

/-- Uniformly convergent simple approximations are L¹-Cauchy for any finite cut measure. -/
def toSimpleL1Cauchy (A : UniformSimpleApproximation f) (μ : CutMeasure X) : SimpleL1Cauchy μ where
  step := A.step
  cauchy := by
    intro ε hε
    obtain ⟨δ, hδ, ht⟩ := exists_twice_mul_total_tolerance μ hε
    obtain ⟨N, hN⟩ := A.uniform δ hδ
    refine ⟨N, fun m hm n hn => ?_⟩
    apply (CutSimpleFunction.l1Distance_le_mul_total μ _ _ ?_).trans ht
    intro x
    have h₁ := hN m hm x trivial
    have h₂ : cutDistanceData.dist (f x) ((A.step n).toFun x) ≤ ofBase δ := by
      rw [cutDistanceData.symmetric]
      exact hN n hn x trivial
    calc
      _ ≤ cutDistanceData.dist ((A.step m).toFun x) (f x) +
          cutDistanceData.dist (f x) ((A.step n).toFun x) := cutDistanceData.triangle _ _ _
      _ ≤ ofBase δ + ofBase δ := BracketedReal.add_le_add h₁ h₂
      _ = _ := (ofBase_add _ _).symm

theorem integral_toSimpleL1Cauchy (A : UniformSimpleApproximation f) (μ : CutMeasure X) :
    (A.toSimpleL1Cauchy μ).integral = A.integral μ := rfl

end UniformSimpleApproximation

end PhiMeans.ChoiceFree
