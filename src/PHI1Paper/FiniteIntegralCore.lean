module

public import PHI1ACFree.Native.ChoiceFreeCutExtendedEquivariance
public import PHI1Paper.CutSupremum
public import PHI1Paper.Native.ChoiceFreeCutWindowLowerApproximation
public import PHI1Paper.Native.ChoiceFreeCutDominatedRelationalApproximation

@[expose] public section

/-! Concrete finite lower integral, extracted from the historical finite-integral
bridge. This source preserves the scalar/measure statements and drops unrelated
radial and manifold import dependencies. It makes no unbounded representation
or choice-of-minorants assumption. -/
namespace PhiMeans.ChoiceFree.ExtendedCutIntegral
open Set BracketedReal
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2000) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2000) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H

variable {X : Type*} [MeasurableSpace X]

/-- The nonnegative extended integral has a finite upper bound. -/
def HasFiniteValue (μ : CutMeasure X) (f : X → C) : Prop :=
  ∃ B : C, ∀ s : CutSimpleFunction X, Minorant f s → s.integral μ ≤ B

/-- Failure of a finite upper bound is the literal infinite lower cut.
Only propositional excluded middle is used; no unbounded sequence of simple
minorants is selected. -/
theorem lowerIntegral_eq_univ_iff_not_hasFiniteValue
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (f : X → C) :
    lowerIntegral μ f = univ ↔ ¬ HasFiniteValue μ f := by
  constructor
  · intro hTop hFin
    obtain ⟨B,hB⟩ := hFin
    obtain ⟨l,u,hl,hu,hGap⟩ := B.bracket ConstructiveRational.zero_lt_fraction_one
    have hMember : u ∈ lowerIntegral μ f := by rw [hTop]; trivial
    obtain ⟨s,hs,hLower⟩ := hMember
    exact hu (hB s hs u hLower)
  · intro hInfinite
    apply Set.eq_univ_of_forall
    intro r
    rcases em (r ∈ lowerIntegral μ f) with h | h
    · exact h
    · exact (hInfinite ⟨q r,fun s hs =>
        le_ofBase_of_not_lower (fun hLower => h ⟨s,hs,hLower⟩)⟩).elim

private def minorantValues (μ : CutMeasure X) (f : X → C) (v : C) : Prop :=
  ∃ s : CutSimpleFunction X, Minorant f s ∧ v = s.integral μ

theorem finiteMinorantValues_nonempty (μ : CutMeasure X) {f : X → C} (hf : ∀ x, 0 ≤ f x) :
    ∃ v, minorantValues μ f v :=
  ⟨_,CutSimpleFunction.const 0,fun x => ⟨le_rfl,hf x⟩,rfl⟩

theorem finiteMinorantValues_bounded (μ : CutMeasure X) {f : X → C} (h : HasFiniteValue μ f) :
    ∃ B : C, ∀ v, minorantValues μ f v → v ≤ B := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,?_⟩
  rintro v ⟨s,hs,rfl⟩
  exact hB s hs

/-- Construct the finite value by the union of lower cuts, not by choice. -/
def finiteValue (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (f : X → C)
    (hf : ∀ x, 0 ≤ f x) (h : HasFiniteValue μ f) : C :=
  cutSupOfBoundedEM em (minorantValues μ f) (finiteMinorantValues_nonempty μ hf) (finiteMinorantValues_bounded μ h)

theorem finiteValue_spec (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) {f : X → C}
    (hf : ∀ x, 0 ≤ f x) (h : HasFiniteValue μ f) :
    (∀ s : CutSimpleFunction X, Minorant f s → s.integral μ ≤ finiteValue em μ f hf h) ∧
    (∀ B : C, (∀ s : CutSimpleFunction X, Minorant f s → s.integral μ ≤ B) →
      finiteValue em μ f hf h ≤ B) := by
  have hL := cutSupOfBoundedEM_spec em (minorantValues μ f)
    (finiteMinorantValues_nonempty μ hf) (finiteMinorantValues_bounded μ h)
  refine ⟨fun s hs => hL.1 _ ⟨s,hs,rfl⟩,fun B hB => hL.2 B ?_⟩
  rintro v ⟨s,hs,rfl⟩
  exact hB s hs

theorem finiteValue_lower (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) {f : X → C}
    (hf : ∀ x, 0 ≤ f x) (h : HasFiniteValue μ f) :
    lowerIntegral μ f = {r | (finiteValue em μ f hf h).lower r} := by
  apply Set.ext
  intro r
  change (∃ s : CutSimpleFunction X, Minorant f s ∧ (s.integral μ).lower r) ↔
    ∃ v : C, minorantValues μ f v ∧ v.lower r
  constructor
  · rintro ⟨s,hs,hr⟩
    exact ⟨_,⟨s,hs,rfl⟩,hr⟩
  · rintro ⟨v,⟨s,hs,rfl⟩,hr⟩
    exact ⟨s,hs,hr⟩

theorem finiteValue_mono (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f g : X → C} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hF : HasFiniteValue μ f) (hG : HasFiniteValue μ g) (h : ∀ x, f x ≤ g x) :
    finiteValue em μ f hf hF ≤ finiteValue em μ g hg hG :=
  (finiteValue_spec em μ hf hF).2 _ (fun s hs =>
    (finiteValue_spec em μ hg hG).1 s (fun x => ⟨(hs x).1,(hs x).2.trans (h x)⟩))

theorem hasFiniteValue_mono (μ : CutMeasure X) {f g : X → C}
    (hG : HasFiniteValue μ g) (h : ∀ x, f x ≤ g x) : HasFiniteValue μ f := by
  obtain ⟨B,hB⟩ := hG
  exact ⟨B,fun s hs => hB s (fun x => ⟨(hs x).1,(hs x).2.trans (h x)⟩)⟩

/-- A represented nonnegative observable has a finite extended value. -/
theorem minorant_le_representation (μ : CutMeasure X) {f : X → C}
    (A : SimpleL1Representation μ f) (s : CutSimpleFunction X) (hs : Minorant f s) :
    s.integral μ ≤ A.integral := by
  have h := SimpleL1Representation.integral_mono
    ((UniformSimpleApproximation.ofSimple s).toSimpleL1Representation μ) A (fun x => (hs x).2)
  rw [UniformSimpleApproximation.integral_toSimpleL1Representation,
    UniformSimpleApproximation.integral_ofSimple] at h
  exact h

theorem hasFiniteValue_of_representation (μ : CutMeasure X) {f : X → C}
    (A : SimpleL1Representation μ f) : HasFiniteValue μ f :=
  ⟨A.integral,fun s hs => minorant_le_representation μ A s hs⟩

/-- A representation with simple lower steps gives exactly the extended integral. -/
theorem finiteValue_eq_of_minorantSteps (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f : X → C} (hf : ∀ x, 0 ≤ f x) (A : SimpleL1Representation μ f)
    (hSteps : ∀ n, Minorant f (A.approximation.step n)) (h : HasFiniteValue μ f) :
    finiteValue em μ f hf h = A.integral := by
  let I := finiteValue em μ f hf h
  apply BracketedReal.le_antisymm
  · exact (finiteValue_spec em μ hf h).2 _ (fun s hs => minorant_le_representation μ A s hs)
  · have hlim : A.integral ≤ I + 0 := by
      apply UniformSimpleApproximation.limit_le_add_of_eventual A.approximation.integral_converges
        (UniformSimpleApproximation.cutConvergesTo_constant I)
      intro ε hε
      refine ⟨0,fun n _ => ?_⟩
      rw [_root_.add_zero]
      exact ((finiteValue_spec em μ hf h).1 _ (hSteps n)).trans
        (le_add_of_nonneg_right (ofBase_le_iff.mpr hε.le))
    rwa [_root_.add_zero] at hlim

private theorem nat_nonnegative (n : ℕ) : (0 : Q) ≤ n := by
  induction n with
  | zero => rw [Nat.cast_zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    exact _root_.add_nonneg ih ConstructiveRational.zero_lt_fraction_one.le

/-- Canonical lower quantization of a represented observable makes the two
integration interfaces agree, without selecting a representation family. -/
theorem finiteValue_eq_representation (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f : X → C} (hf : ∀ x, 0 ≤ f x) (hm : HasMeasurableCutThresholds f)
    (A : SimpleL1Representation μ f) (h : HasFiniteValue μ f) :
    finiteValue em μ f hf h = A.integral := by
  let B := HasMeasurableCutThresholds.dominatedL1OfEM em hm A hf (fun _ => le_rfl)
  have hSteps : ∀ n, Minorant f (B.approximation.step n) := by
    intro n x
    let S := B.approximation.step n
    obtain ⟨i,hi⟩ := S.partition.covers x
    have he : S.toFun x = q ((i.val : Q)*natReciprocal n) := S.represents i x hi
    have hlo : q ((i.val : Q)*natReciprocal n) ≤ f x := by
      change q ((i.val : Q)*natReciprocal n) ≤ f x ∧ _ at hi
      exact hi.1
    change 0 ≤ S.toFun x ∧ S.toFun x ≤ f x
    rw [he]
    exact ⟨ofBase_le_iff.mpr (mul_nonneg (nat_nonnegative i.val) (natReciprocal_pos n).le),hlo⟩
  exact (finiteValue_eq_of_minorantSteps em μ hf B hSteps h).trans (B.integral_unique A)

theorem lowerIntegral_eq_representation (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f : X → C} (hf : ∀ x, 0 ≤ f x) (hm : HasMeasurableCutThresholds f)
    (A : SimpleL1Representation μ f) : lowerIntegral μ f = {r | A.integral.lower r} := by
  let h := hasFiniteValue_of_representation μ A
  rw [finiteValue_lower em μ hf h,finiteValue_eq_representation em μ hf hm A h]

/-- Finite extended integrals are stable under positive affine domination.
Rescale a single simple minorant; no integrability representation is assumed. -/
theorem affine_minorant_bound (μ : CutMeasure X) {f g : X → C} {a b B : C}
    (hf : ∀ x, 0 ≤ f x) (ha : HasPositiveLowerBound a) (hb : 0 ≤ b)
    (hB : ∀ s : CutSimpleFunction X, Minorant f s → s.integral μ ≤ B)
    (hDom : ∀ x, g x ≤ a*f x+b) (s : CutSimpleFunction X) (hs : Minorant g s) :
    s.integral μ ≤ a*B+b*μ.total := by
  let t := s.map (fun v => cutRatio (posPart (v-b)) a ha)
  have ht : Minorant f t := by
    intro x
    change 0 ≤ cutRatio (posPart (s.toFun x-b)) a ha ∧
      cutRatio (posPart (s.toFun x-b)) a ha ≤ f x
    constructor
    · apply le_of_cut_mul_le_mul_right ha
      rw [zero_mul,cutRatio_mul_cancel]
      exact posPart_nonneg _
    · apply le_of_cut_mul_le_mul_right ha
      rw [cutRatio_mul_cancel,mul_comm (f x) a]
      exact posPart_le_iff.mpr ⟨sub_le_iff_le_add.mpr ((hs x).2.trans (hDom x)),
        mul_nonneg ha.nonneg (hf x)⟩
  have hPoint : ∀ x, s.toFun x ≤ ((t.smul a).add (CutSimpleFunction.const b)).toFun x := by
    intro x
    change s.toFun x ≤ a*cutRatio (posPart (s.toFun x-b)) a ha+b
    rw [mul_comm a _,cutRatio_mul_cancel]
    exact sub_le_iff_le_add.mp (le_posPart (s.toFun x-b))
  have hi : s.integral μ ≤ ((t.smul a).add (CutSimpleFunction.const b)).integral μ :=
    CutSimpleFunction.integral_mono μ hPoint
  rw [CutSimpleFunction.integral_add,CutSimpleFunction.integral_smul,CutSimpleFunction.integral_const] at hi
  exact hi.trans (BracketedReal.add_le_add (mul_le_mul_of_nonneg_left (hB t ht) ha.nonneg) le_rfl)

theorem hasFiniteValue_of_affine_domination (μ : CutMeasure X) {f g : X → C} {a b : C}
    (hf : ∀ x, 0 ≤ f x) (ha : HasPositiveLowerBound a) (hb : 0 ≤ b)
    (hF : HasFiniteValue μ f) (hDom : ∀ x, g x ≤ a*f x+b) : HasFiniteValue μ g := by
  obtain ⟨B,hB⟩ := hF
  exact ⟨_,fun s hs => affine_minorant_bound μ hf ha hb hB hDom s hs⟩

/-- The window and extended lower integrals have the same test values for a
finite measure: use the whole measurable space as the supporting window. -/
private theorem allWindow_test_value (μ : CutMeasure X) {f : X → C}
    {s : CutSimpleFunction X} (hs : (CutIntegralWindows.allMeasurable μ).LowerTest f s) :
    (representedCutPositiveIntegral μ).value s.toFun
      ((CutIntegralWindows.allMeasurable μ).test_integrable hs) = s.integral μ := by
  rw [representedCutPositiveIntegral_value μ _
      ((UniformSimpleApproximation.ofSimple s).toSimpleL1Representation μ),
    UniformSimpleApproximation.integral_toSimpleL1Representation,
    UniformSimpleApproximation.integral_ofSimple]

private theorem allWindow_test (μ : CutMeasure X) {f : X → C}
    {s : CutSimpleFunction X} (hs : Minorant f s) :
    (CutIntegralWindows.allMeasurable μ).LowerTest f s :=
  ⟨hs,univ,measurableSet_univ,fun _ h => (h trivial).elim⟩

theorem allWindow_finite_iff (μ : CutMeasure X) (f : X → C) :
    (CutIntegralWindows.allMeasurable μ).FiniteLower f ↔ HasFiniteValue μ f := by
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨B,fun s hs => ?_⟩
    have ht := allWindow_test μ hs
    have H := hB _ ⟨s,ht,rfl⟩
    rw [allWindow_test_value μ ht] at H
    exact H
  · rintro ⟨B,hB⟩
    refine ⟨B,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    rw [allWindow_test_value μ hs]
    exact hB s hs.1

theorem finiteValue_eq_window (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f : X → C} (hf : ∀ x, 0 ≤ f x) (h : HasFiniteValue μ f)
    (hW : (CutIntegralWindows.allMeasurable μ).FiniteLower f) :
    finiteValue em μ f hf h = (CutIntegralWindows.allMeasurable μ).lowerIntegral em f hf hW := by
  let W := CutIntegralWindows.allMeasurable μ
  apply BracketedReal.le_antisymm
  · apply (finiteValue_spec em μ hf h).2
    intro s hs
    have ht := allWindow_test μ hs
    have H := W.test_le_integral em hf hW ht
    rw [allWindow_test_value μ ht] at H
    exact H
  · apply (W.lowerIntegral_spec em hf hW).2
    rintro _ ⟨s,hs,rfl⟩
    rw [allWindow_test_value μ hs]
    exact (finiteValue_spec em μ hf h).1 s hs.1

/-- The actual extended finite domain is closed under addition of measurable
nonnegative observables, with no supplied L¹ representation. -/
theorem hasFiniteValue_add (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f g : X → C} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hmf : HasMeasurableCutThresholds f) (hmg : HasMeasurableCutThresholds g)
    (hF : HasFiniteValue μ f) (hG : HasFiniteValue μ g) :
    HasFiniteValue μ (fun x => f x+g x) := by
  let W := CutIntegralWindows.allMeasurable μ
  exact (allWindow_finite_iff μ _).mp
    (W.finiteLower_add em hf hg ((allWindow_finite_iff μ _).mpr hF)
      ((allWindow_finite_iff μ _).mpr hG)
      (W.hasLocalLowerApprox_of_thresholds em hmf hf)
      (W.hasLocalLowerApprox_of_thresholds em hmg hg))

theorem finiteValue_add (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f g : X → C} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hmf : HasMeasurableCutThresholds f) (hmg : HasMeasurableCutThresholds g)
    (hF : HasFiniteValue μ f) (hG : HasFiniteValue μ g)
    (hSum : HasFiniteValue μ (fun x => f x+g x)) :
    finiteValue em μ (fun x => f x+g x) (fun x => BracketedReal.add_nonneg (hf x) (hg x)) hSum =
      finiteValue em μ f hf hF + finiteValue em μ g hg hG := by
  let W := CutIntegralWindows.allMeasurable μ
  let hFW := (allWindow_finite_iff μ f).mpr hF
  let hGW := (allWindow_finite_iff μ g).mpr hG
  let hSW := (allWindow_finite_iff μ (fun x => f x+g x)).mpr hSum
  rw [finiteValue_eq_window em μ _ hSum hSW,finiteValue_eq_window em μ hf hF hFW,
    finiteValue_eq_window em μ hg hG hGW]
  exact W.lowerIntegral_add em hf hg hFW hGW
    (W.hasLocalLowerApprox_of_thresholds em hmf hf)
    (W.hasLocalLowerApprox_of_thresholds em hmg hg) hSW

/-- Positivity follows by testing the zero simple minorant. -/
theorem finiteValue_nonnegative (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f : X → C} (hf : ∀ x, 0 ≤ f x) (hFin : HasFiniteValue μ f) :
    0 ≤ finiteValue em μ f hf hFin := by
  have H := (finiteValue_spec em μ hf hFin).1 (CutSimpleFunction.const 0)
    (fun x => ⟨le_rfl,hf x⟩)
  rw [CutSimpleFunction.integral_const,zero_mul] at H
  exact H

/-- Affine domination at the actual finite extended-integral interface. -/
theorem finiteValue_le_affine (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f g : X → C} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hF : HasFiniteValue μ f) (hG : HasFiniteValue μ g) {a b : C}
    (ha : HasPositiveLowerBound a) (hb : 0 ≤ b)
    (hDom : ∀ x, g x ≤ a*f x+b) :
    finiteValue em μ g hg hG ≤ a*finiteValue em μ f hf hF+b*μ.total := by
  apply (finiteValue_spec em μ hg hG).2
  intro s hs
  exact affine_minorant_bound μ hf ha hb (finiteValue_spec em μ hf hF).1 hDom s hs


end PhiMeans.ChoiceFree.ExtendedCutIntegral
