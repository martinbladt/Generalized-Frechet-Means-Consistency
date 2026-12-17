module

public import PHI1Paper.Native.ChoiceFreeTruncatedSecondMoment
public import PHI1Paper.Native.ChoiceFreeSimpleVariance
@[expose] public section

/-! # Products of bounded represented functions and independent samples -/

namespace PhiMeans.ChoiceFree

open Set BracketedReal

variable {X Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]

private local instance (priority := 2000) : IsOrderedRing ConstructiveRational :=
  BracketedReal.orderedRingOfStrictLinearOrder

private local instance : IsOrderedRing CutReal := FiniteMeasurablePartition.cutOrderedRing

/-- Pairwise independence stated on the measurable events of the two marginal spaces. -/
def CutEventIndependent (ν : CutMeasure Ω) {T : Ω → X} {U : Ω → Y}
    (hT : Measurable T) (hU : Measurable U) : Prop :=
  ∀ (E : Set X) (hE : MeasurableSet E) (F : Set Y) (hF : MeasurableSet F)
    (hEF : MeasurableSet (T ⁻¹' E ∩ U ⁻¹' F)),
    ν.value (T ⁻¹' E ∩ U ⁻¹' F) hEF = ν.value (T ⁻¹' E) (hT hE) * ν.value (U ⁻¹' F) (hU hF)

namespace CutSimpleFunction

theorem product_measurable_cross (s t : CutSimpleFunction X) (i : Fin s.count) (j : Fin t.count) :
    MeasurableSet (s.partition.cell i ∩ t.partition.cell j) :=
  FiniteMeasurablePartition.measurableSet_inter_of_stable (s.partition.measurable_cell i)
    (t.partition.measurable_cell j) (s.stable_cell i) (t.stable_cell j)

/-- Multiply finite simple functions on a common refinement of their presentations. -/
def mul (s t : CutSimpleFunction X) : CutSimpleFunction X where
  count := s.count * t.count
  partition := s.partition.joint t.partition (product_measurable_cross s t)
  coeff := fun i => s.coeff ((finProductEquiv s.count t.count).symm i).1 *
    t.coeff ((finProductEquiv s.count t.count).symm i).2
  toFun := fun x => s.toFun x * t.toFun x
  represents := fun _i x hx => congrArg₂ (· * ·) (s.represents _ x hx.1) (t.represents _ x hx.2)
  stable_cell := fun _i x hx => ⟨s.stable_cell _ x (fun hn => hx (fun h => hn h.1)),
    t.stable_cell _ x (fun hn => hx (fun h => hn h.2))⟩

/-- Independence factors the integral of the product of two finite simple pullbacks. -/
theorem integral_mul_pullback_of_independent (ν : CutMeasure Ω) {T : Ω → X} {U : Ω → Y}
    (hT : Measurable T) (hU : Measurable U) (hind : CutEventIndependent ν hT hU)
    (s : CutSimpleFunction X) (t : CutSimpleFunction Y) :
    ((s.pullback T hT).mul (t.pullback U hU)).integral ν =
      s.integral (ν.map T hT) * t.integral (ν.map U hU) := by
  let p := s.pullback T hT
  let q := t.pullback U hU
  change (p.mul q).integral ν = p.integral ν * q.integral ν
  exact FiniteMeasurablePartition.integral_joint_mul_of_mass_factorization ν p.partition q.partition
    (product_measurable_cross p q) p.coeff q.coeff (fun i j =>
      hind _ (s.partition.measurable_cell i) _ (t.partition.measurable_cell j) (product_measurable_cross p q i j))

end CutSimpleFunction

namespace SimpleL1Representation

variable {μ : CutMeasure X} {f g : X → CutReal}

/-- A pointwise product of two bounded represented integrable functions is represented. -/
def mulBounded (A : SimpleL1Representation μ f) (B : SimpleL1Representation μ g)
    {c d : CutReal} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hf : ∀ x, cutAbs (f x) ≤ c) (hg : ∀ x, cutAbs (g x) ≤ d) :
    SimpleL1Representation μ (fun x => f x * g x) := by
  let s := (A.add B).squareBounded (BracketedReal.add_nonneg hc hd) (fun x =>
    (cutAbs_add_le _ _).trans (BracketedReal.add_le_add (hf x) (hg x)))
  let p := A.squareBounded hc hf
  let q := B.squareBounded hd hg
  let r : ConstructiveRational := fieldRatio 1 2
  have h₂ : (2 : ConstructiveRational) ≠ 0 := by decide
  have hr : (ofBase r : CutReal) * 2 = 1 := by
    have he : (ofBase (2 : ConstructiveRational) : CutReal) = 2 :=
      map_natCast (ofBaseRingHom (Q := ConstructiveRational)) 2
    rw [← he, ← ofBase_mul, fieldRatio_mul_cancel _ _ h₂]
    rfl
  have he : (fun x => ofBase r * ((f x + g x) ^ 2 + (-1) * f x ^ 2 + (-1) * g x ^ 2)) =
      fun x => f x * g x := by
    funext x
    calc
      _ = ofBase r * (2 * (f x * g x)) := by congr 1; ring
      _ = _ := by rw [← mul_assoc, hr, one_mul]
  exact he ▸ smul (ofBase r) ((s.add (smul (-1) p)).add (smul (-1) q))

/-- Subtract the integral of a represented function from the function. -/
def centered (A : SimpleL1Representation μ f) :
    SimpleL1Representation μ (fun x => f x - A.integral) := by
  let B : SimpleL1Representation μ (fun _ : X => -A.integral) :=
    (UniformSimpleApproximation.const (-A.integral)).toSimpleL1Representation μ
  exact (funext fun x => (sub_eq_add_neg (f x) A.integral).symm) ▸ A.add B

/-- The centered expectation vanishes on a probability space. -/
theorem integral_centered (A : SimpleL1Representation μ f) (hprob : μ.total = 1) :
    A.centered.integral = 0 := by
  let B : SimpleL1Representation μ (fun _ : X => -A.integral) :=
    (UniformSimpleApproximation.const (-A.integral)).toSimpleL1Representation μ
  have hB : B.integral = -A.integral := by
    change ((UniformSimpleApproximation.const (X := X) (-A.integral)).toSimpleL1Representation μ).integral = _
    rw [UniformSimpleApproximation.integral_toSimpleL1Representation,
      UniformSimpleApproximation.integral_const, hprob, mul_one]
  calc
    _ = (A.add B).integral := integral_congr_target _ _ (fun x => sub_eq_add_neg (f x) A.integral)
    _ = _ := by rw [integral_add, hB, add_neg_cancel]

/-- Subtracting the integral preserves boundedness in cut absolute value. -/
theorem centered_bound (A : SimpleL1Representation μ f) {c : CutReal}
    (h : ∀ x, cutAbs (f x) ≤ c) (x : X) :
    cutAbs (f x - A.integral) ≤ c + cutAbs A.integral := by
  rw [sub_eq_add_neg]
  apply (cutAbs_add_le _ _).trans
  rw [cutAbs_neg]
  exact BracketedReal.add_le_add (h x) (BracketedReal.le_refl _)

end SimpleL1Representation

private theorem cutDist_product_le {a b s t C D : CutReal}
    (hD : cutAbs b ≤ D) (hC : cutAbs s ≤ C) :
    cutDistanceData.dist (a * b) (s * t) ≤
      D * cutDistanceData.dist a s + C * cutDistanceData.dist b t := by
  calc
    _ = cutDistanceData.dist (b * a) (t * s) := by rw [mul_comm a b, mul_comm s t]
    _ ≤ cutAbs b * cutDistanceData.dist a s + cutDistanceData.dist b t * cutAbs s :=
      cutDistanceData_mul_dist_le b a t s
    _ ≤ _ := by
      rw [mul_comm C]
      exact BracketedReal.add_le_add (mul_le_mul_of_nonneg_right hD (cutDistanceData.nonnegative _ _))
        (mul_le_mul_of_nonneg_left hC (cutDistanceData.nonnegative _ _))

private theorem absSub_eq_dist (a b : CutReal) : cutAbs (a + (-1) * b) = cutDistanceData.dist a b := by
  change cutAbs (a + (-1) * b) = cutAbs (a - b)
  congr 1
  ring

private theorem small_mul_tolerance (c : CutReal) {ε : ConstructiveRational} (hε : 0 < ε) :
    ∃ δ : ConstructiveRational, 0 < δ ∧ c * ofBase δ ≤ ofBase ε := by
  obtain ⟨δ, hδ, ht⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance c hε
  exact ⟨δ, hδ, (mul_le_mul_of_nonneg_right (le_cutAbs _) (ofBase_le_iff.mpr hδ.le)).trans ht⟩

private def simpleL1 {X : Type*} [MeasurableSpace X] (μ : CutMeasure X)
    (s : CutSimpleFunction X) : SimpleL1Representation μ s.toFun :=
  (UniformSimpleApproximation.ofSimple s).toSimpleL1Representation μ

private theorem integral_simpleL1 {X : Type*} [MeasurableSpace X] (μ : CutMeasure X)
    (s : CutSimpleFunction X) : (simpleL1 μ s).integral = s.integral μ := by
  change ((UniformSimpleApproximation.ofSimple s).toSimpleL1Representation μ).integral = _
  rw [UniformSimpleApproximation.integral_toSimpleL1Representation, UniformSimpleApproximation.integral_ofSimple]

private theorem integral_dist_le_simpleResidual {X : Type*} [MeasurableSpace X] {μ : CutMeasure X}
    {f : X → CutReal} (A : SimpleL1Representation μ f) (s : CutSimpleFunction X) :
    cutDistanceData.dist A.integral (s.integral μ) ≤ (A.absoluteResidual s).integral := by
  have h := A.integral_dist_le_absoluteDifference (simpleL1 μ s)
  rwa [integral_simpleL1] at h

namespace SimpleL1Representation

variable {ν : CutMeasure Ω} {T : Ω → X} {U : Ω → Y} {hT : Measurable T} {hU : Measurable U}
variable {f : X → CutReal} {g : Y → CutReal}

/-- Independent samples factor product expectations. A bound on the second observable suffices
when a representation of the product is already supplied. -/
theorem integral_mul_pullback_of_independent
    (A : SimpleL1Representation (ν.map T hT) f) (B : SimpleL1Representation (ν.map U hU) g)
    (hind : CutEventIndependent ν hT hU) {d : CutReal} (hg : ∀ y, cutAbs (g y) ≤ d)
    (P : SimpleL1Representation ν (fun ω => f (T ω) * g (U ω))) :
    P.integral = A.integral * B.integral := by
  apply (cutDistanceData.eq_zero_iff _ _).mp
  apply BracketedReal.le_antisymm _ (cutDistanceData.nonnegative _ _)
  apply BracketedReal.le_of_forall_le_add_ofBase
  intro ε hε
  rw [_root_.zero_add]
  obtain ⟨half, hhalf, hhalfε⟩ := UniformSimpleApproximation.exists_rational_half hε
  obtain ⟨quarter, hquarter, hquarterHalf⟩ := UniformSimpleApproximation.exists_rational_half hhalf
  obtain ⟨D, hD, hDb⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge (d ⊔ cutAbs B.integral)
  have hDf (y : Y) : cutAbs (g y) ≤ ofBase D := (hg y).trans (le_sup_left.trans hDb)
  have hDi : cutAbs B.integral ≤ ofBase D := le_sup_right.trans hDb
  have hD₀ : (0 : CutReal) ≤ ofBase D := ofBase_le_iff.mpr hD.le
  obtain ⟨δ, hδ, hδD⟩ := small_mul_tolerance (ofBase D) hquarter
  obtain ⟨m, hm⟩ := A.exists_step_absoluteResidual_le hδ
  let s := A.approximation.step m
  obtain ⟨K, _hK, hKb⟩ := (s.map cutAbs).exists_rational_upper_bound
  obtain ⟨C, hC, hCb⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge
    (ofBase K ⊔ cutAbs (s.integral (ν.map T hT)))
  have hCf (x : X) : cutAbs (s.toFun x) ≤ ofBase C := (hKb x).trans (le_sup_left.trans hCb)
  have hCi : cutAbs (s.integral (ν.map T hT)) ≤ ofBase C := le_sup_right.trans hCb
  have hC₀ : (0 : CutReal) ≤ ofBase C := ofBase_le_iff.mpr hC.le
  obtain ⟨η, hη, hηC⟩ := small_mul_tolerance (ofBase C) hquarter
  obtain ⟨n, hn⟩ := B.exists_step_absoluteResidual_le hη
  let t := B.approximation.step n
  let q := (s.pullback T hT).mul (t.pullback U hU)
  let Q := simpleL1 ν q
  have hQi : Q.integral = s.integral (ν.map T hT) * t.integral (ν.map U hU) :=
    (integral_simpleL1 ν q).trans (CutSimpleFunction.integral_mul_pullback_of_independent ν hT hU hind s t)
  let R : SimpleL1Representation ν (fun ω => cutAbs (f (T ω) + (-1) * s.toFun (T ω))) :=
    (A.absoluteResidual s).pullback
  let W : SimpleL1Representation ν (fun ω => cutAbs (g (U ω) + (-1) * t.toFun (U ω))) :=
    (B.absoluteResidual t).pullback
  have hR : R.integral = (A.absoluteResidual s).integral := integral_pullback _
  have hW : W.integral = (B.absoluteResidual t).integral := integral_pullback _
  have hAbs : (P.absoluteDifference Q).integral ≤
      ((smul (ofBase D) R).add (smul (ofBase C) W)).integral := by
    apply integral_mono
    intro ω
    change cutAbs (f (T ω) * g (U ω) + (-1) * (s.toFun (T ω) * t.toFun (U ω))) ≤
      ofBase D * cutAbs (f (T ω) + (-1) * s.toFun (T ω)) +
        ofBase C * cutAbs (g (U ω) + (-1) * t.toFun (U ω))
    rw [absSub_eq_dist, absSub_eq_dist, absSub_eq_dist]
    exact cutDist_product_le (hDf (U ω)) (hCf (T ω))
  have hDsmall : ofBase D * (A.absoluteResidual s).integral ≤ ofBase quarter :=
    (mul_le_mul_of_nonneg_left hm hD₀).trans hδD
  have hCsmall : ofBase C * (B.absoluteResidual t).integral ≤ ofBase quarter :=
    (mul_le_mul_of_nonneg_left hn hC₀).trans hηC
  have hP : cutDistanceData.dist P.integral Q.integral ≤ ofBase half := by
    rw [integral_add, integral_smul, integral_smul, hR, hW] at hAbs
    calc
      _ ≤ (P.absoluteDifference Q).integral := P.integral_dist_le_absoluteDifference Q
      _ ≤ _ := hAbs
      _ ≤ ofBase quarter + ofBase quarter := BracketedReal.add_le_add hDsmall hCsmall
      _ = _ := by rw [← ofBase_add, hquarterHalf]
  have hQ : cutDistanceData.dist Q.integral (A.integral * B.integral) ≤ ofBase half := by
    rw [hQi, cutDistanceData.symmetric]
    calc
      _ ≤ ofBase D * cutDistanceData.dist A.integral (s.integral (ν.map T hT)) +
          ofBase C * cutDistanceData.dist B.integral (t.integral (ν.map U hU)) := cutDist_product_le hDi hCi
      _ ≤ ofBase D * (A.absoluteResidual s).integral + ofBase C * (B.absoluteResidual t).integral :=
        BracketedReal.add_le_add
          (mul_le_mul_of_nonneg_left (integral_dist_le_simpleResidual A s) hD₀)
          (mul_le_mul_of_nonneg_left (integral_dist_le_simpleResidual B t) hC₀)
      _ ≤ ofBase quarter + ofBase quarter := BracketedReal.add_le_add hDsmall hCsmall
      _ = _ := by rw [← ofBase_add, hquarterHalf]
  calc
    _ ≤ cutDistanceData.dist P.integral Q.integral + cutDistanceData.dist Q.integral (A.integral * B.integral) :=
      cutDistanceData.triangle _ _ _
    _ ≤ ofBase half + ofBase half := BracketedReal.add_le_add hP hQ
    _ = _ := by rw [← ofBase_add, hhalfε]

/-- The product of two centered bounded observables pulled back to the sampling space. -/
def centeredMulPullback
    (A : SimpleL1Representation (ν.map T hT) f) (B : SimpleL1Representation (ν.map U hU) g)
    {c d : CutReal} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hf : ∀ x, cutAbs (f x) ≤ c) (hg : ∀ y, cutAbs (g y) ≤ d) :
    SimpleL1Representation ν (fun ω => (f (T ω) - A.integral) * (g (U ω) - B.integral)) :=
  (A.centered.pullback (T := T) (hT := hT)).mulBounded (B.centered.pullback (T := U) (hT := hU))
    (BracketedReal.add_nonneg hc (cutAbs_nonneg _)) (BracketedReal.add_nonneg hd (cutAbs_nonneg _))
    (fun ω => A.centered_bound hf (T ω)) (fun ω => B.centered_bound hg (U ω))

/-- The centered product has expectation zero under measurable-event independence. -/
theorem integral_centeredMulPullback_eq_zero
    (A : SimpleL1Representation (ν.map T hT) f) (B : SimpleL1Representation (ν.map U hU) g)
    (hprobA : (ν.map T hT).total = 1) (hprobB : (ν.map U hU).total = 1)
    (hind : CutEventIndependent ν hT hU)
    {c d : CutReal} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hf : ∀ x, cutAbs (f x) ≤ c) (hg : ∀ y, cutAbs (g y) ≤ d) :
    (A.centeredMulPullback B hc hd hf hg).integral = 0 := by
  rw [integral_mul_pullback_of_independent A.centered B.centered hind (B.centered_bound hg),
    integral_centered _ hprobA, integral_centered _ hprobB, zero_mul]

/-- Construct the represented centered mixed term using supplied marginal distributions. -/
def centeredMulOfMaps {μ : CutMeasure X} {η : CutMeasure Y}
    (A : SimpleL1Representation μ f) (B : SimpleL1Representation η g)
    (hMapT : ν.map T hT = μ) (hMapU : ν.map U hU = η)
    {c d : CutReal} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hf : ∀ x, cutAbs (f x) ≤ c) (hg : ∀ y, cutAbs (g y) ≤ d) :
    SimpleL1Representation ν (fun ω => (f (T ω) - A.integral) * (g (U ω) - B.integral)) := by
  subst μ
  subst η
  exact A.centeredMulPullback B hc hd hf hg

/-- Measurable-event independence and equality of the marginal probability laws give the
vanishing centered cross moment on the sampling space. -/
theorem integral_centeredMulOfMaps_eq_zero {μ : CutMeasure X} {η : CutMeasure Y}
    (A : SimpleL1Representation μ f) (B : SimpleL1Representation η g)
    (hMapT : ν.map T hT = μ) (hMapU : ν.map U hU = η)
    (hprobA : μ.total = 1) (hprobB : η.total = 1) (hind : CutEventIndependent ν hT hU)
    {c d : CutReal} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hf : ∀ x, cutAbs (f x) ≤ c) (hg : ∀ y, cutAbs (g y) ≤ d) :
    (A.centeredMulOfMaps B hMapT hMapU hc hd hf hg).integral = 0 := by
  subst μ
  subst η
  exact A.integral_centeredMulPullback_eq_zero B hprobA hprobB hind hc hd hf hg

end SimpleL1Representation

end PhiMeans.ChoiceFree
