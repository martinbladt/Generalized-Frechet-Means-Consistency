module

public import PHI1Paper.RoundAngularMeans
public import PHI1Paper.ExchangeDominance
public import PHI1Paper.SupportIntegral
public import PHI1Paper.FiniteIntegralZero
public import PHI1Paper.ProperSupportCore
public import PHI1Paper.Native.ChoiceFreeCutBorelRadialObservables

@[expose] public section

/-! # Actual integral identities for antipodal-invariant probabilities

All quantities below are the finite values of the extended lower integral.
An invariant supplied probability is sufficient; no product measure, choice
of simple approximations, or construction of a uniform law is used.
-/
namespace PHI1Paper.AntipodalProbability
open Set PhiMeans.ChoiceFree BracketedReal ExtendedCutIntegral
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2500) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2500) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H

variable {X : Type u} [MeasurableSpace X]

/-- A global bound supplies a finite upper bound for every simple minorant. -/
theorem bounded_finite (μ : CutMeasure X) {f : X → C} {B : C}
    (hB : ∀ x, f x ≤ B) : HasFiniteValue μ f := by
  refine ⟨B*μ.total,fun s hs => ?_⟩
  have H := CutSimpleFunction.integral_mono μ (t := CutSimpleFunction.const B)
    (fun x => (hs x).2.trans (hB x))
  rwa [CutSimpleFunction.integral_const] at H

/-- The actual finite lower integral of a nonnegative constant. -/
theorem constant_value (em : ∀ P : Prop, P ∨ ¬P) (μ : CutMeasure X)
    (c : C) (hc : 0 ≤ c) (hC : HasFiniteValue μ (fun _ => c)) :
    finiteValue em μ (fun _ => c) (fun _ => hc) hC = c*μ.total := by
  apply BracketedReal.le_antisymm
  · apply (finiteValue_spec em μ (fun _ => hc) hC).2
    intro s hs
    have H := CutSimpleFunction.integral_mono μ (t := CutSimpleFunction.const c)
      (fun x => (hs x).2)
    rwa [CutSimpleFunction.integral_const] at H
  · have H := (finiteValue_spec em μ (fun _ => hc) hC).1
      (CutSimpleFunction.const c) (fun _ => ⟨hc,le_rfl⟩)
    rwa [CutSimpleFunction.integral_const] at H

/-- Invariance transfers to the actual finite lower value. -/
theorem invariant_value (em : ∀ P : Prop, P ∨ ¬P) (μ : CutMeasure X)
    (e : X ≃ X) (he : Measurable e) (hi : Measurable e.symm)
    (hInv : μ.map e he = μ) {f : X → C} (hf : ∀ x, 0 ≤ f x)
    (hF : HasFiniteValue μ f) (hFe : HasFiniteValue μ (fun x => f (e x))) :
    finiteValue em μ (fun x => f (e x)) (fun x => hf (e x)) hFe =
      finiteValue em μ f hf hF := by
  have H := lowerIntegral_map_equiv μ e he hi f
  rw [hInv,finiteValue_lower em μ hf hF,
    finiteValue_lower em μ (fun x => hf (e x)) hFe] at H
  exact BracketedReal.le_antisymm
    (fun r hr => (Set.ext_iff.mp H r).mpr hr)
    (fun r hr => (Set.ext_iff.mp H r).mp hr)

/-- Complementary nonnegative observables have mean half their constant sum. -/
theorem complementary_linear_value (em : ∀ P : Prop, P ∨ ¬P) (μ : CutMeasure X)
    (hProb : μ.total = 1) (e : X ≃ X) (he : Measurable e) (hi : Measurable e.symm)
    (hInv : μ.map e he = μ) {a : X → C} {L : C}
    (ha : ∀ x, 0 ≤ a x) (hL : 0 ≤ L) (hm : HasMeasurableCutLowerRays a)
    (hSum : ∀ x, a x+a (e x)=L) (hF : HasFiniteValue μ a) :
    finiteValue em μ a ha hF = cutHalf*L := by
  have hAe : HasFiniteValue μ (fun x => a (e x)) := bounded_finite μ
    (fun x => (le_add_of_nonneg_left (ha x)).trans_eq (hSum x))
  have hmE := hm.comp he
  have hS := hasFiniteValue_add em μ ha (fun x => ha (e x))
    (hm.thresholds em) (hmE.thresholds em) hF hAe
  have hC : HasFiniteValue μ (fun _ : X => L) := bounded_finite μ (fun _ => le_rfl)
  have H := finiteValue_add em μ ha (fun x => ha (e x))
    (hm.thresholds em) (hmE.thresholds em) hF hAe hS
  have HE := finiteValue_congr em μ
    (fun x => BracketedReal.add_nonneg (ha x) (ha (e x))) (fun _ => hL) hS hC hSum
  rw [HE,constant_value em μ L hL hC,hProb,mul_one,
    invariant_value em μ e he hi hInv ha hF hAe] at H
  have H' := congrArg (fun t : C => cutHalf*t) H
  rw [mul_add,cutHalf_mul_add_self] at H'
  exact H'.symm

/-- The variance formula for complementary observables is an identity of
actual finite lower values, derived from invariance and finite additivity. -/
theorem complementary_square_value (em : ∀ P : Prop, P ∨ ¬P) (μ : CutMeasure X)
    (hProb : μ.total = 1) (e : X ≃ X) (he : Measurable e) (hi : Measurable e.symm)
    (hInv : μ.map e he = μ) {a : X → C} {L : C}
    (hm : HasMeasurableCutLowerRays a) (hSum : ∀ x, a x+a (e x)=L)
    (hF : HasFiniteValue μ (fun x => a x*a x))
    (hFe : HasFiniteValue μ (fun x => a (e x)*a (e x)))
    (hV : HasFiniteValue μ (fun x => (a x-cutHalf*L)*(a x-cutHalf*L))) :
    finiteValue em μ (fun x => a x*a x) (fun x => cutMul_self_nonneg _) hF =
      (cutHalf*L)*(cutHalf*L) + finiteValue em μ
        (fun x => (a x-cutHalf*L)*(a x-cutHalf*L))
        (fun x => cutMul_self_nonneg _) hV := by
  let H : C := cutHalf*L
  let c : C := H*H
  let v : X → C := fun x => (a x-H)*(a x-H)
  have hc : 0 ≤ c := cutMul_self_nonneg _
  have hv (x : X) : 0 ≤ v x := cutMul_self_nonneg _
  have hC : HasFiniteValue μ (fun _ : X => c) := bounded_finite μ (fun _ => le_rfl)
  have hmA := hm.mul em hm
  have hmE := hmA.comp he
  have hmD := hm.sub em (HasMeasurableCutLowerRays.const em H)
  have hmV : HasMeasurableCutLowerRays v := hmD.mul em hmD
  have hmC := HasMeasurableCutLowerRays.const (X := X) em c
  have hmCV := hmC.add em hmV
  have hCV := hasFiniteValue_add em μ (fun _ => hc) hv
    (hmC.thresholds em) (hmV.thresholds em) hC hV
  have hSS := hasFiniteValue_add em μ (fun x => cutMul_self_nonneg (a x))
    (fun x => cutMul_self_nonneg (a (e x)))
    (hmA.thresholds em) (hmE.thresholds em) hF hFe
  have hVV := hasFiniteValue_add em μ
    (fun x => BracketedReal.add_nonneg hc (hv x))
    (fun x => BracketedReal.add_nonneg hc (hv x))
    (hmCV.thresholds em) (hmCV.thresholds em) hCV hCV
  have hPoint (x : X) : a x*a x+a (e x)*a (e x) = (c+v x)+(c+v x) := by
    have hAe : a (e x) = L-a x := by rw [← hSum x]; ring
    have hHH : H+H=L := cutHalf_mul_add_self L
    rw [hAe]
    dsimp [c,v]
    rw [← hHH]
    ring
  have HE := finiteValue_congr em μ
    (fun x => BracketedReal.add_nonneg (cutMul_self_nonneg (a x)) (cutMul_self_nonneg (a (e x))))
    (fun x => BracketedReal.add_nonneg (BracketedReal.add_nonneg hc (hv x))
      (BracketedReal.add_nonneg hc (hv x))) hSS hVV hPoint
  rw [finiteValue_add em μ (fun x => cutMul_self_nonneg (a x))
      (fun x => cutMul_self_nonneg (a (e x))) (hmA.thresholds em) (hmE.thresholds em) hF hFe hSS,
    finiteValue_add em μ (fun x => BracketedReal.add_nonneg hc (hv x))
      (fun x => BracketedReal.add_nonneg hc (hv x)) (hmCV.thresholds em) (hmCV.thresholds em) hCV hCV hVV,
    invariant_value em μ e he hi hInv (fun x => cutMul_self_nonneg (a x)) hF hFe] at HE
  have HH := congrArg (fun t : C => cutHalf*t) HE
  rw [mul_add,mul_add,cutHalf_mul_add_self,cutHalf_mul_add_self] at HH
  rw [HH,finiteValue_add em μ (fun _ => hc) hv
    (hmC.thresholds em) (hmV.thresholds em) hC hV hCV,
    constant_value em μ c hc hC,hProb,mul_one]

/-- Equality on a full-mass measurable set gives the actual constant value. -/
theorem constant_on_full_mass (em : ∀ P : Prop, P ∨ ¬P) (μ : CutMeasure X)
    {K : Set X} (hK : MeasurableSet K) (hNull : μ.value Kᶜ hK.compl = 0)
    {f : X → C} {c : C} (hf : ∀ x, 0 ≤ f x) (hc : 0 ≤ c)
    (hF : HasFiniteValue μ f) (hEq : ∀ x ∈ K, f x=c) :
    finiteValue em μ f hf hF = c*μ.total := by
  apply BracketedReal.le_antisymm
  · exact PHI1.support_finiteValue_le_const em μ hK hNull hf hF hc
      (fun x hx => (hEq x hx).le)
  · have hC : HasFiniteValue μ (fun _ : X => c) := bounded_finite μ (fun _ => le_rfl)
    have H := PHI1.support_finiteValue_le_add em μ hK hNull
      (fun _ => hc) hf hC hF (le_rfl : (0 : C) ≤ 0)
      (fun x hx => (hEq x hx).symm.le.trans_eq (_root_.add_zero _).symm)
    rwa [constant_value em μ c hc hC,zero_mul,_root_.add_zero] at H

end PHI1Paper.AntipodalProbability
