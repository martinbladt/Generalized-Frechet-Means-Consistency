module

public import PHI1Paper.FiniteIntegralCore
public import PHI1Paper.Native.ChoiceFreeCutRelationalSimple

@[expose] public section

/-! # Lower integrals on a full-mass measurable support

Only a bound for the individual simple minorant is used outside the support.
No bound or integrability of the original observable outside it is needed.
-/
namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2500) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2500) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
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

/-- If `f ≤ g + e` on a full-mass set, transform each minorant of `f`
into a minorant of `g` using a bounded null-set penalty. -/
theorem support_affine_minorant_bound (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) {K : Set X} (hK : MeasurableSet K)
    (hNull : μ.value Kᶜ hK.compl = 0) {f g : X → C} {e B : C}
    (hg : ∀ y, 0 ≤ g y) (he : 0 ≤ e)
    (hB : ∀ t : CutSimpleFunction X, Minorant g t → t.integral μ ≤ B)
    (hDom : ∀ y ∈ K, f y ≤ g y + e)
    (s : CutSimpleFunction X) (hs : Minorant f s) :
    s.integral μ ≤ B + e*μ.total := by
  obtain ⟨b,hb,hbS⟩ := s.exists_rational_upper_bound
  let I := CutSimpleFunction.relationalIndicator em Kᶜ hK.compl (q b)
  let t := ((s.add (CutSimpleFunction.const (-e))).add (I.smul (-1))).map posPart
  have hI0 : I.integral μ = 0 := by
    dsimp only [I]
    rw [CutSimpleFunction.relationalIndicator_integral,hNull,mul_zero]
  have htValue (y : X) : t.toFun y = posPart (s.toFun y-e-I.toFun y) := by
    change posPart (s.toFun y + -e + (-1)*I.toFun y) = _
    congr 1
    ring
  have ht : Minorant g t := by
    intro y
    rw [htValue]
    refine ⟨posPart_nonneg _,?_⟩
    apply posPart_le_iff.mpr
    refine ⟨?_,hg y⟩
    rcases em (y ∈ K) with hy | hy
    · have hI : I.toFun y = 0 := CutSimpleFunction.relationalIndicator_not_mem em Kᶜ hK.compl _ (fun h => h hy)
      rw [hI,sub_zero]
      exact sub_le_iff_le_add.mpr ((hs y).2.trans (hDom y hy))
    · have hI : I.toFun y = q b := CutSimpleFunction.relationalIndicator_mem em Kᶜ hK.compl _ hy
      rw [hI]
      exact (sub_nonpos.mpr ((sub_le_self _ he).trans (hbS y))).trans (hg y)
  have hPoint : ∀ y, s.toFun y ≤ ((t.add (CutSimpleFunction.const e)).add I).toFun y := by
    intro y
    change s.toFun y ≤ t.toFun y + e + I.toFun y
    rw [htValue]
    have h := BracketedReal.add_le_add (BracketedReal.add_le_add
      (le_posPart (s.toFun y-e-I.toFun y)) (le_rfl : e ≤ e)) (le_rfl : I.toFun y ≤ I.toFun y)
    have hEq : s.toFun y-e-I.toFun y+e+I.toFun y = s.toFun y := by ring
    rwa [hEq] at h
  have hi := CutSimpleFunction.integral_mono μ hPoint
  rw [CutSimpleFunction.integral_add,CutSimpleFunction.integral_add,
    CutSimpleFunction.integral_const,hI0,_root_.add_zero] at hi
  exact hi.trans (BracketedReal.add_le_add (hB t ht) le_rfl)

/-- Boundedness on a full-mass set implies finiteness of the actual lower integral. -/
theorem support_hasFiniteValue_of_bound (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) {K : Set X} (hK : MeasurableSet K)
    (hNull : μ.value Kᶜ hK.compl = 0) {f : X → C} {b : C}
    (hb : 0 ≤ b) (hDom : ∀ y ∈ K, f y ≤ b) : HasFiniteValue μ f := by
  refine ⟨b*μ.total,fun s hs => ?_⟩
  have h := support_affine_minorant_bound em μ hK hNull
    (g := fun _ => b) (e := 0) (fun _ => hb) le_rfl
    (B := b*μ.total) (fun t ht => by
      have H := CutSimpleFunction.integral_mono μ (t := CutSimpleFunction.const b) (fun x => (ht x).2)
      rwa [CutSimpleFunction.integral_const] at H)
    (fun y hy => (hDom y hy).trans_eq (_root_.add_zero b).symm) s hs
  rwa [zero_mul,_root_.add_zero] at h

/-- A one-sided comparison on the support, with the original finite lower values. -/
theorem support_finiteValue_le_add (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) {K : Set X} (hK : MeasurableSet K)
    (hNull : μ.value Kᶜ hK.compl = 0) {f g : X → C} {e : C}
    (hf : ∀ y, 0 ≤ f y) (hg : ∀ y, 0 ≤ g y)
    (hF : HasFiniteValue μ f) (hG : HasFiniteValue μ g) (he : 0 ≤ e)
    (hDom : ∀ y ∈ K, f y ≤ g y+e) :
    finiteValue em μ f hf hF ≤ finiteValue em μ g hg hG + e*μ.total :=
  (finiteValue_spec em μ hf hF).2 _ (fun s hs =>
    support_affine_minorant_bound em μ hK hNull hg he
      (finiteValue_spec em μ hg hG).1 hDom s hs)

/-- Literal essential upper bound, with no supplied simple L1 representation. -/
theorem support_finiteValue_le_const (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) {K : Set X} (hK : MeasurableSet K)
    (hNull : μ.value Kᶜ hK.compl = 0) {f : X → C} {b : C}
    (hf : ∀ y, 0 ≤ f y) (hF : HasFiniteValue μ f)
    (hb : 0 ≤ b) (hDom : ∀ y ∈ K, f y ≤ b) :
    finiteValue em μ f hf hF ≤ b*μ.total :=
  (finiteValue_spec em μ hf hF).2 _ (fun s hs => by
    have h := support_affine_minorant_bound em μ hK hNull
      (g := fun _ => b) (e := 0) (fun _ => hb) le_rfl
      (B := b*μ.total) (fun t ht => by
        have H := CutSimpleFunction.integral_mono μ (t := CutSimpleFunction.const b) (fun x => (ht x).2)
        rwa [CutSimpleFunction.integral_const] at H)
      (fun y hy => (hDom y hy).trans_eq (_root_.add_zero b).symm) s hs
    rwa [zero_mul,_root_.add_zero] at h)

/-- Positive mass lower bound using a relational indicator, not decisions. -/
theorem finiteValue_ge_mul_mass (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) {f : X → C} (hf : ∀ y, 0 ≤ f y)
    (hF : HasFiniteValue μ f) (E : Set X) (hE : MeasurableSet E)
    {c : C} (hc : 0 ≤ c) (hDom : ∀ y ∈ E, c ≤ f y) :
    c*μ.value E hE ≤ finiteValue em μ f hf hF := by
  let s := CutSimpleFunction.relationalIndicator em E hE c
  have hs : Minorant f s := by
    intro y
    rcases em (y ∈ E) with hy | hy
    · change 0 ≤ s.toFun y ∧ s.toFun y ≤ f y
      rw [show s.toFun y = c from CutSimpleFunction.relationalIndicator_mem em E hE c hy]
      exact ⟨hc,hDom y hy⟩
    · change 0 ≤ s.toFun y ∧ s.toFun y ≤ f y
      rw [show s.toFun y = 0 from CutSimpleFunction.relationalIndicator_not_mem em E hE c hy]
      exact ⟨le_rfl,hf y⟩
  have H := (finiteValue_spec em μ hf hF).1 s hs
  change (CutSimpleFunction.relationalIndicator em E hE c).integral μ ≤ _ at H
  rwa [CutSimpleFunction.relationalIndicator_integral] at H

end PhiMeans.ChoiceFree.PHI1
