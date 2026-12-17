module

public import PHI1Paper.Native.ChoiceFreeCutWindowLowerIntegral
@[expose] public section

/-! # Truncated simple minorants, including unbounded observables
Candidate, not kernel checked. A cut is capped by a lattice formula, not by
selecting an order decision. Measurability of a threshold suffices.
-/
namespace PhiMeans.ChoiceFree
open Set BracketedReal
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder

/-- The meet in the cut order, expressed using the existing join. -/
def cutWindowCap (B t : C) : C := -(-t ⊔ -B)

theorem cutWindowCap_le_input (B t : C) : cutWindowCap B t ≤ t := by
  simpa only [cutWindowCap,neg_neg] using neg_le_neg (le_sup_left (a := -t) (b := -B))

theorem cutWindowCap_le_ceiling (B t : C) : cutWindowCap B t ≤ B := by
  simpa only [cutWindowCap,neg_neg] using neg_le_neg (le_sup_right (a := -t) (b := -B))

theorem le_cutWindowCap {B t a : C} (ht : a ≤ t) (hB : a ≤ B) : a ≤ cutWindowCap B t := by
  simpa only [cutWindowCap,neg_neg] using neg_le_neg (sup_le (neg_le_neg ht) (neg_le_neg hB))

theorem cutWindowCap_eq_input {B t : C} (h : t ≤ B) : cutWindowCap B t = t :=
  BracketedReal.le_antisymm (cutWindowCap_le_input B t) (le_cutWindowCap le_rfl h)

theorem cutWindowCap_eq_ceiling {B t : C} (h : B ≤ t) : cutWindowCap B t = B :=
  BracketedReal.le_antisymm (cutWindowCap_le_ceiling B t) (le_cutWindowCap h le_rfl)

variable {X : Type*} [MeasurableSpace X]

/-- Capping preserves rational lower-threshold measurability. -/
theorem HasMeasurableCutThresholds.windowCap (em : ∀ P : Prop, P ∨ ¬ P)
    {f : X → C} (hm : HasMeasurableCutThresholds f) (B : C) :
    HasMeasurableCutThresholds (fun x => cutWindowCap B (f x)) := by
  intro a
  rcases em (q a ≤ B) with ha | ha
  · have he : {x | q a ≤ cutWindowCap B (f x)} = {x | q a ≤ f x} :=
      Set.ext (fun x => ⟨fun hx => hx.trans (cutWindowCap_le_input B (f x)),
        fun hx => le_cutWindowCap hx ha⟩)
    rw [he]
    exact hm a
  · have he : {x : X | q a ≤ cutWindowCap B (f x)} = ∅ := Set.ext (fun x =>
      ⟨fun hx => (ha (hx.trans (cutWindowCap_le_ceiling B (f x)))).elim,False.elim⟩)
    rw [he]
    exact MeasurableSet.empty

/-- Capping preserves rational closed-sublevel measurability. -/
theorem HasMeasurableCutSublevels.windowCap (em : ∀ P : Prop, P ∨ ¬ P)
    {f : X → C} (hm : HasMeasurableCutSublevels f) (B : C) :
    HasMeasurableCutSublevels (fun x => cutWindowCap B (f x)) := by
  intro a
  rcases em (B ≤ q a) with ha | ha
  · have he : {x : X | cutWindowCap B (f x) ≤ q a} = univ :=
      Set.ext (fun x => ⟨fun _ => trivial,fun _ => (cutWindowCap_le_ceiling B (f x)).trans ha⟩)
    rw [he]
    exact measurableSet_univ
  · have he : {x | cutWindowCap B (f x) ≤ q a} = {x | f x ≤ q a} := by
      apply Set.ext
      intro x
      constructor
      · intro hx
        rcases em (B ≤ f x) with hb | hb
        · exact (ha ((cutWindowCap_eq_ceiling hb).symm.trans_le hx)).elim
        · exact (cutWindowCap_eq_input (FiniteMeasurablePartition.cut_le_of_not_ge hb)).symm.trans_le hx
      · exact fun hx => (cutWindowCap_le_input B (f x)).trans hx
    rw [he]
    exact hm a

/-- A nonnegative bounded threshold-measurable function admits a simple
minorant with any prescribed uniform additive accuracy. Uses the previous
canonical uniform approximation and a positive-part correction. -/
theorem exists_bounded_simple_minorant (em : ∀ P : Prop, P ∨ ¬ P)
    {f : X → C} (hm : HasMeasurableCutThresholds f) (hf : ∀ x, 0 ≤ f x)
    {B : C} (hB : ∀ x, f x ≤ B) {ε : Q} (hε : 0 < ε) :
    ∃ s : CutSimpleFunction X, ∀ x, 0 ≤ s.toFun x ∧ s.toFun x ≤ f x ∧
      f x ≤ s.toFun x + q ε := by
  obtain ⟨δ,hδ,hδε⟩ := UniformSimpleApproximation.exists_rational_half hε
  let A := HasMeasurableCutThresholds.uniformOfBounded em hm hf hB
  obtain ⟨N,hN⟩ := A.uniform δ hδ
  let s := (A.step N).map (fun t => posPart (t-q δ))
  have hδ0 : (0 : C) ≤ q δ := ofBase_le_iff.mpr hδ.le
  refine ⟨s,fun x => ?_⟩
  have hClose := (cutDistanceData_dist_le_iff hδ0).mp (hN N le_rfl x trivial)
  change 0 ≤ posPart ((A.step N).toFun x-q δ) ∧
    posPart ((A.step N).toFun x-q δ) ≤ f x ∧
    f x ≤ posPart ((A.step N).toFun x-q δ)+q ε
  refine ⟨posPart_nonneg _,posPart_le_iff.mpr ⟨sub_le_iff_le_add.mpr hClose.1,hf x⟩,?_⟩
  calc
    f x ≤ (A.step N).toFun x + q δ := hClose.2
    _ = ((A.step N).toFun x-q δ)+(q δ+q δ) := by ring
    _ ≤ posPart ((A.step N).toFun x-q δ)+(q δ+q δ) :=
      BracketedReal.add_le_add (le_posPart _) le_rfl
    _ = _ := by rw [← ofBase_add,hδε]

namespace CutIntegralWindows
variable {I : CutPositiveIntegral X} (W : CutIntegralWindows I)

/-- Every nonnegative threshold-measurable observable admits truncated local
lower approximations, even if it is unbounded on an admitted window. -/
theorem hasLocalLowerApprox_of_thresholds (em : ∀ P : Prop, P ∨ ¬ P)
    {f : X → C} (hm : HasMeasurableCutThresholds f) (hf : ∀ x, 0 ≤ f x) :
    W.HasLocalLowerApprox f := by
  intro K hK B hB ε hε
  obtain ⟨s,hs⟩ := exists_bounded_simple_minorant em (HasMeasurableCutThresholds.windowCap em hm B)
    (fun x => le_cutWindowCap (hf x) hB) (fun x => cutWindowCap_le_ceiling B (f x)) hε
  refine ⟨W.windowStep em K hK s,?_,fun x hx => W.windowStep_not_mem em K hK s hx,?_⟩
  · intro x
    rcases em (x ∈ K) with hx | hx
    · rw [W.windowStep_mem em K hK s hx]
      exact ⟨(hs x).1,(hs x).2.1.trans (cutWindowCap_le_input B (f x))⟩
    · rw [W.windowStep_not_mem em K hK s hx]
      exact ⟨le_rfl,hf x⟩
  · intro x hx a haB haf
    rw [W.windowStep_mem em K hK s hx]
    exact (le_cutWindowCap haf haB).trans (hs x).2.2

/-- The usual locally finite reference interface has a finite-measure instance.
Every finite simple function is represented by its constant approximation. -/
def allMeasurable (μ : CutMeasure X) : CutIntegralWindows (representedCutPositiveIntegral μ) where
  admitted := {K | MeasurableSet K}
  measurable _ hK := hK
  empty_mem := MeasurableSet.empty
  union_mem _ _ hK hL := measurableSet_union hK hL
  simple_integrable _ _ s _ := ⟨(UniformSimpleApproximation.ofSimple s).toSimpleL1Representation μ⟩

end CutIntegralWindows

/-- Uniform lower approximation of a product of two bounded nonnegative
threshold-measurable functions, without a product threshold presentation. -/
theorem exists_bounded_product_minorant (em : ∀ P : Prop, P ∨ ¬ P)
    {f g : X → C} (hmF : HasMeasurableCutThresholds f) (hmG : HasMeasurableCutThresholds g)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) {A B : C}
    (hA : ∀ x, f x ≤ A) (hB : ∀ x, g x ≤ B) {ε : Q} (hε : 0 < ε) :
    ∃ s : CutSimpleFunction X, ∀ x, 0 ≤ s.toFun x ∧ s.toFun x ≤ f x*g x ∧
      f x*g x ≤ s.toFun x + q ε := by
  obtain ⟨δ,hδ,hCost⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance (A+B) hε
  obtain ⟨u,hu⟩ := exists_bounded_simple_minorant em hmF hf hA hδ
  obtain ⟨v,hv⟩ := exists_bounded_simple_minorant em hmG hg hB hδ
  have hd : (0 : C) ≤ q δ := ofBase_le_iff.mpr hδ.le
  refine ⟨u.mul v,fun x => ?_⟩
  change 0 ≤ u.toFun x*v.toFun x ∧ u.toFun x*v.toFun x ≤ f x*g x ∧
    f x*g x ≤ u.toFun x*v.toFun x+q ε
  refine ⟨mul_nonneg (hu x).1 (hv x).1,
    (mul_le_mul_of_nonneg_right (hu x).2.1 (hv x).1).trans
      (mul_le_mul_of_nonneg_left (hv x).2.1 (hf x)),?_⟩
  have hErr : q δ*(A+B) ≤ q ε := calc
    _ = (A+B)*q δ := by ring
    _ ≤ cutAbs (A+B)*q δ := mul_le_mul_of_nonneg_right (le_cutAbs _) hd
    _ ≤ _ := hCost
  calc
    f x*g x ≤ (u.toFun x+q δ)*g x := mul_le_mul_of_nonneg_right (hu x).2.2 (hg x)
    _ = u.toFun x*g x+q δ*g x := by ring
    _ ≤ u.toFun x*(v.toFun x+q δ)+q δ*g x := BracketedReal.add_le_add
      (mul_le_mul_of_nonneg_left (hv x).2.2 (hu x).1) le_rfl
    _ = u.toFun x*v.toFun x+q δ*(u.toFun x+g x) := by ring
    _ ≤ u.toFun x*v.toFun x+q δ*(A+B) := BracketedReal.add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (BracketedReal.add_le_add ((hu x).2.1.trans (hA x)) (hB x)) hd)
    _ ≤ _ := BracketedReal.add_le_add le_rfl hErr

end PhiMeans.ChoiceFree
