module

public import PHI1Paper.Native.ChoiceFreeCutMonotoneMeasurableRays
public import PHI1ACFree.Native.ChoiceFreeCutAdditiveLinear
@[expose] public section

/-! # Lower integration from finite windows

Candidate (not kernel checked). A reference functional is required only on
finite-window simple functions; no assumption that the reference mass of
all of X is finite. Finite nonnegative lower integrals are defined by a cut
supremum of simple minorants. All choices of minorants are existential
inside proofs. The underlying measure/functional is supplied, not constructed.
-/
namespace PhiMeans.ChoiceFree
open Set BracketedReal

local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder

variable {X : Type*} [MeasurableSpace X]

/-- Finite measurable windows for a supplied positive reference integral.
Only simple functions supported in one admitted window must be integrable. -/
structure CutIntegralWindows (I : CutPositiveIntegral X) where
  admitted : Set (Set X)
  measurable : ∀ K ∈ admitted, MeasurableSet K
  empty_mem : (∅ : Set X) ∈ admitted
  union_mem : ∀ K L, K ∈ admitted → L ∈ admitted → K ∪ L ∈ admitted
  simple_integrable : ∀ K ∈ admitted, ∀ s : CutSimpleFunction X,
    (∀ x ∉ K, s.toFun x = 0) → I.Integrable s.toFun

namespace CutIntegralWindows
variable {I : CutPositiveIntegral X} (W : CutIntegralWindows I)

/-- The nonnegative simple tests supported in an admitted window. -/
def LowerTest (f : X → C) (s : CutSimpleFunction X) : Prop :=
  (∀ x, 0 ≤ s.toFun x ∧ s.toFun x ≤ f x) ∧
  ∃ K, K ∈ W.admitted ∧ ∀ x ∉ K, s.toFun x = 0

theorem test_integrable {f : X → C} {s : CutSimpleFunction X} (hs : W.LowerTest f s) :
    I.Integrable s.toFun := by
  obtain ⟨K,hK,hSupport⟩ := hs.2
  exact W.simple_integrable K hK s hSupport

/-- Set of integral values; no sequence of tests is selected. -/
def LowerValues (f : X → C) (v : C) : Prop :=
  ∃ s : CutSimpleFunction X, ∃ hs : W.LowerTest f s,
    v = I.value s.toFun (W.test_integrable hs)

/-- Finiteness of the nonnegative lower integral. -/
def FiniteLower (f : X → C) : Prop :=
  ∃ B : C, ∀ v, W.LowerValues f v → v ≤ B

theorem zero_test {f : X → C} (hf : ∀ x, 0 ≤ f x) :
    W.LowerTest f (CutSimpleFunction.const 0) :=
  ⟨fun x => ⟨le_rfl,hf x⟩,∅,W.empty_mem,fun _ _ => rfl⟩

/-- The lower integral is an actual cut, not an extracted supremum witness. -/
def lowerIntegral (em : ∀ P : Prop, P ∨ ¬ P) (f : X → C)
    (hf : ∀ x, 0 ≤ f x) (hFin : W.FiniteLower f) : C :=
  cutSupOfBoundedEM em (W.LowerValues f)
    ⟨_,CutSimpleFunction.const 0,W.zero_test hf,rfl⟩ hFin

theorem lowerIntegral_spec (em : ∀ P : Prop, P ∨ ¬ P) {f : X → C}
    (hf : ∀ x, 0 ≤ f x) (hFin : W.FiniteLower f) :
    (∀ v, W.LowerValues f v → v ≤ W.lowerIntegral em f hf hFin) ∧
    ∀ b, (∀ v, W.LowerValues f v → v ≤ b) → W.lowerIntegral em f hf hFin ≤ b :=
  cutSupOfBoundedEM_spec em (W.LowerValues f)
    ⟨_,CutSimpleFunction.const 0,W.zero_test hf,rfl⟩ hFin

theorem test_le_integral (em : ∀ P : Prop, P ∨ ¬ P) {f : X → C}
    (hf : ∀ x, 0 ≤ f x) (hFin : W.FiniteLower f)
    {s : CutSimpleFunction X} (hs : W.LowerTest f s) :
    I.value s.toFun (W.test_integrable hs) ≤ W.lowerIntegral em f hf hFin :=
  (W.lowerIntegral_spec em hf hFin).1 _ ⟨s,hs,rfl⟩

/-- A supplied integrable majorant suffices, without decisions for exceptional sets. -/
theorem finiteLower_of_integrable_majorant {f H : X → C}
    (hH : I.Integrable H) (hDom : ∀ x, f x ≤ H x) : W.FiniteLower f := by
  refine ⟨I.value H hH,?_⟩
  rintro _ ⟨s,hs,rfl⟩
  exact I.value_mono (W.test_integrable hs) hH (fun x => (hs.1 x).2.trans (hDom x))

theorem lowerIntegral_le_majorant (em : ∀ P : Prop, P ∨ ¬ P) {f H : X → C}
    (hf : ∀ x, 0 ≤ f x) (hFin : W.FiniteLower f)
    (hH : I.Integrable H) (hDom : ∀ x, f x ≤ H x) :
    W.lowerIntegral em f hf hFin ≤ I.value H hH := by
  apply (W.lowerIntegral_spec em hf hFin).2
  rintro _ ⟨s,hs,rfl⟩
  exact I.value_mono (W.test_integrable hs) hH (fun x => (hs.1 x).2.trans (hDom x))

theorem lowerIntegral_nonneg (em : ∀ P : Prop, P ∨ ¬ P) {f : X → C}
    (hf : ∀ x, 0 ≤ f x) (hFin : W.FiniteLower f) : 0 ≤ W.lowerIntegral em f hf hFin := by
  have h := W.test_le_integral em hf hFin (W.zero_test hf)
  change I.value (fun _ => 0) _ ≤ _ at h
  rw [I.value_zero] at h
  exact h

theorem test_mono {f g : X → C} {s : CutSimpleFunction X}
    (hs : W.LowerTest f s) (h : ∀ x, f x ≤ g x) : W.LowerTest g s :=
  ⟨fun x => ⟨(hs.1 x).1,(hs.1 x).2.trans (h x)⟩,hs.2⟩

theorem finiteLower_mono {f g : X → C} (hg : W.FiniteLower g)
    (h : ∀ x, f x ≤ g x) : W.FiniteLower f := by
  obtain ⟨B,hB⟩ := hg
  refine ⟨B,?_⟩
  rintro _ ⟨s,hs,rfl⟩
  exact hB _ ⟨s,W.test_mono hs h,rfl⟩

theorem lowerIntegral_mono (em : ∀ P : Prop, P ∨ ¬ P) {f g : X → C}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hF : W.FiniteLower f) (hG : W.FiniteLower g) (h : ∀ x, f x ≤ g x) :
    W.lowerIntegral em f hf hF ≤ W.lowerIntegral em g hg hG := by
  apply (W.lowerIntegral_spec em hf hF).2
  rintro _ ⟨s,hs,rfl⟩
  exact W.test_le_integral em hg hG (W.test_mono hs h)

theorem lowerIntegral_of_simple (em : ∀ P : Prop, P ∨ ¬ P)
    (s : CutSimpleFunction X) (hs : W.LowerTest s.toFun s)
    (hFin : W.FiniteLower s.toFun) :
    W.lowerIntegral em s.toFun (fun x => (hs.1 x).1) hFin =
      I.value s.toFun (W.test_integrable hs) :=
  BracketedReal.le_antisymm (W.lowerIntegral_le_majorant em _ hFin (W.test_integrable hs) (fun _ => le_rfl))
    (W.test_le_integral em _ hFin hs)

/-- Localizing a finite presentation uses a relational indicator, not a membership decision. -/
def windowStep (em : ∀ P : Prop, P ∨ ¬ P) (K : Set X) (hK : K ∈ W.admitted)
    (s : CutSimpleFunction X) : CutSimpleFunction X :=
  s.mul (CutSimpleFunction.relationalIndicator em K (W.measurable K hK) 1)

theorem windowStep_mem (em : ∀ P : Prop, P ∨ ¬ P) (K : Set X) (hK : K ∈ W.admitted)
    (s : CutSimpleFunction X) {x : X} (hx : x ∈ K) :
    (W.windowStep em K hK s).toFun x = s.toFun x := by
  change s.toFun x * (CutSimpleFunction.relationalIndicator em K (W.measurable K hK) 1).toFun x = _
  rw [CutSimpleFunction.relationalIndicator_mem _ _ _ _ hx,mul_one]

theorem windowStep_not_mem (em : ∀ P : Prop, P ∨ ¬ P) (K : Set X) (hK : K ∈ W.admitted)
    (s : CutSimpleFunction X) {x : X} (hx : x ∉ K) :
    (W.windowStep em K hK s).toFun x = 0 := by
  change s.toFun x * (CutSimpleFunction.relationalIndicator em K (W.measurable K hK) 1).toFun x = _
  rw [CutSimpleFunction.relationalIndicator_not_mem _ _ _ _ hx,mul_zero]

/-- Uniform lower approximation after truncating at any finite cap on any finite window.
The approximation is existential at each accuracy, not a selected sequence. -/
def HasLocalLowerApprox (f : X → C) : Prop :=
  ∀ K ∈ W.admitted, ∀ B : C, 0 ≤ B → ∀ ε : Q, 0 < ε →
    ∃ s : CutSimpleFunction X,
      (∀ x, 0 ≤ s.toFun x ∧ s.toFun x ≤ f x) ∧
      (∀ x ∉ K, s.toFun x = 0) ∧
      ∀ x ∈ K, ∀ a : C, a ≤ B → a ≤ f x → a ≤ s.toFun x + q ε

/-- An actual finite lower test is itself locally approximable, by restriction. -/
theorem simple_hasLocalLowerApprox (em : ∀ P : Prop, P ∨ ¬ P)
    (s : CutSimpleFunction X) (hs : ∀ x, 0 ≤ s.toFun x) :
    W.HasLocalLowerApprox s.toFun := by
  intro K hK B hB ε hε
  refine ⟨W.windowStep em K hK s,?_,fun x hx => W.windowStep_not_mem em K hK s hx,?_⟩
  · intro x
    rcases em (x ∈ K) with hx | hx
    · rw [W.windowStep_mem em K hK s hx]
      exact ⟨hs x,le_rfl⟩
    · rw [W.windowStep_not_mem em K hK s hx]
      exact ⟨le_rfl,hs x⟩
  · intro x hx a _ ha
    rw [W.windowStep_mem em K hK s hx]
    exact ha.trans (le_add_of_nonneg_right (ofBase_le_iff.mpr hε.le))

/-- A sum of lower tests is supported in the finite union. -/
theorem test_add {f g : X → C} {s t : CutSimpleFunction X}
    (hs : W.LowerTest f s) (ht : W.LowerTest g t) :
    W.LowerTest (fun x => f x + g x) (s.add t) := by
  refine ⟨fun x => ⟨BracketedReal.add_nonneg (hs.1 x).1 (ht.1 x).1,
    BracketedReal.add_le_add (hs.1 x).2 (ht.1 x).2⟩,?_⟩
  obtain ⟨K,hK,hKs⟩ := hs.2
  obtain ⟨L,hL,hLt⟩ := ht.2
  refine ⟨K ∪ L,W.union_mem K L hK hL,?_⟩
  intro x hx
  change s.toFun x + t.toFun x = 0
  rw [hKs x (fun h => hx (Or.inl h)),hLt x (fun h => hx (Or.inr h)),_root_.zero_add]

/-- Pointwise clipping of two nonnegative targets dominates any test of their sum.
This statement avoids requiring a data-valued order decision on cuts. -/
private theorem bound_sum_of_truncated_tests (em : ∀ P : Prop, P ∨ ¬ P)
    {a b B u v t e : C} (htB : t ≤ B) (ht : t ≤ a+b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : 0 ≤ e)
    (hU : ∀ z : C, z ≤ B → z ≤ a → z ≤ u+e)
    (hV : ∀ z : C, z ≤ B → z ≤ b → z ≤ v+e) :
    t ≤ u+v+(e+e) := by
  have hExtraU : u+e ≤ u+v+(e+e) := by
    calc
      _ = u+0+(e+0) := by ring
      _ ≤ _ := BracketedReal.add_le_add (BracketedReal.add_le_add le_rfl hv)
        (BracketedReal.add_le_add le_rfl he)
  have hExtraV : v+e ≤ u+v+(e+e) := by
    calc
      _ = 0+v+(0+e) := by ring
      _ ≤ _ := BracketedReal.add_le_add (BracketedReal.add_le_add hu le_rfl)
        (BracketedReal.add_le_add he le_rfl)
  rcases em (B ≤ a) with hA | hA
  · exact htB.trans ((hU B le_rfl hA).trans hExtraU)
  rcases em (B ≤ b) with hB | hB
  · exact htB.trans ((hV B le_rfl hB).trans hExtraV)
  calc
    t ≤ a+b := ht
    _ ≤ (u+e)+(v+e) := BracketedReal.add_le_add
      (hU a (FiniteMeasurablePartition.cut_le_of_not_ge hA) le_rfl)
      (hV b (FiniteMeasurablePartition.cut_le_of_not_ge hB) le_rfl)
    _ = _ := by ring

/-- Every simple test of a sum is bounded by the sum of the lower integrals.
Only local truncated approximation of the two summands is needed. -/
theorem test_sum_le (em : ∀ P : Prop, P ∨ ¬ P) {f g : X → C}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hF : W.FiniteLower f) (hG : W.FiniteLower g)
    (hAf : W.HasLocalLowerApprox f) (hAg : W.HasLocalLowerApprox g)
    (s : CutSimpleFunction X) (hs : W.LowerTest (fun x => f x+g x) s) :
    I.value s.toFun (W.test_integrable hs) ≤
      W.lowerIntegral em f hf hF + W.lowerIntegral em g hg hG := by
  obtain ⟨K,hK,hS⟩ := hs.2
  obtain ⟨B,hB,hBound⟩ := s.exists_rational_upper_bound
  let J := CutSimpleFunction.relationalIndicator em K (W.measurable K hK) 1
  have hJ : I.Integrable J.toFun := W.simple_integrable K hK J
    (fun x hx => CutSimpleFunction.relationalIndicator_not_mem _ _ _ _ hx)
  apply BracketedReal.le_of_forall_le_add_ofBase
  intro ε hε
  obtain ⟨a,ha,hCost⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance
    (I.value J.toFun hJ) hε
  obtain ⟨δ,hδ,hδa⟩ := UniformSimpleApproximation.exists_rational_half ha
  obtain ⟨u,hu,hU,hUa⟩ := hAf K hK (q B) (ofBase_le_iff.mpr hB.le) δ hδ
  obtain ⟨v,hv,hV,hVa⟩ := hAg K hK (q B) (ofBase_le_iff.mpr hB.le) δ hδ
  have huTest : W.LowerTest f u := ⟨hu,K,hK,hU⟩
  have hvTest : W.LowerTest g v := ⟨hv,K,hK,hV⟩
  have hDom : ∀ x, s.toFun x ≤ u.toFun x+v.toFun x+q a*J.toFun x := by
    intro x
    rcases em (x ∈ K) with hx | hx
    · change s.toFun x ≤ u.toFun x+v.toFun x+q a*
        (CutSimpleFunction.relationalIndicator em K (W.measurable K hK) 1).toFun x
      rw [CutSimpleFunction.relationalIndicator_mem _ _ _ _ hx,mul_one,← hδa,ofBase_add]
      exact bound_sum_of_truncated_tests em (hBound x) (hs.1 x).2 (hu x).1 (hv x).1
        (ofBase_le_iff.mpr hδ.le) (hUa x hx) (hVa x hx)
    · rw [hS x hx,hU x hx,hV x hx]
      change 0 ≤ 0+0+q a*(CutSimpleFunction.relationalIndicator em K (W.measurable K hK) 1).toFun x
      rw [CutSimpleFunction.relationalIndicator_not_mem _ _ _ _ hx,mul_zero,
        _root_.zero_add,_root_.zero_add]
  have huI : I.Integrable u.toFun := W.test_integrable huTest
  have hvI : I.Integrable v.toFun := W.test_integrable hvTest
  have huvI := I.integrable_add huI hvI
  have haJ := I.integrable_smul (q a) hJ
  have hInt := I.value_mono (W.test_integrable hs) (I.integrable_add huvI haJ) hDom
  rw [I.value_add huvI haJ,I.value_add huI hvI,I.value_smul (q a) hJ] at hInt
  have hMass : q a * I.value J.toFun hJ ≤ q ε := by
    calc
      _ = I.value J.toFun hJ * q a := by ring
      _ ≤ cutAbs (I.value J.toFun hJ) * q a :=
        mul_le_mul_of_nonneg_right (le_cutAbs _) (ofBase_le_iff.mpr ha.le)
      _ ≤ _ := hCost
  exact hInt.trans (BracketedReal.add_le_add (BracketedReal.add_le_add
    (W.test_le_integral em hf hF huTest) (W.test_le_integral em hg hG hvTest)) hMass)

/-- Sums of finite lower-integrable locally approximable functions are finite. -/
theorem finiteLower_add (em : ∀ P : Prop, P ∨ ¬ P) {f g : X → C}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hF : W.FiniteLower f) (hG : W.FiniteLower g)
    (hAf : W.HasLocalLowerApprox f) (hAg : W.HasLocalLowerApprox g) :
    W.FiniteLower (fun x => f x+g x) := by
  refine ⟨W.lowerIntegral em f hf hF + W.lowerIntegral em g hg hG,?_⟩
  rintro _ ⟨s,hs,rfl⟩
  exact W.test_sum_le em hf hg hF hG hAf hAg s hs

/-- Take two independent suprema without selecting a maximizing sequence. -/
theorem sum_integrals_le_of_tests (em : ∀ P : Prop, P ∨ ¬ P) {f g : X → C}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hF : W.FiniteLower f) (hG : W.FiniteLower g) (b : C)
    (h : ∀ s t : CutSimpleFunction X, ∀ hs : W.LowerTest f s, ∀ ht : W.LowerTest g t,
      I.value s.toFun (W.test_integrable hs) + I.value t.toFun (W.test_integrable ht) ≤ b) :
    W.lowerIntegral em f hf hF + W.lowerIntegral em g hg hG ≤ b := by
  have hFixed (s : CutSimpleFunction X) (hs : W.LowerTest f s) :
      W.lowerIntegral em g hg hG ≤ b-I.value s.toFun (W.test_integrable hs) := by
    apply (W.lowerIntegral_spec em hg hG).2
    rintro _ ⟨t,ht,rfl⟩
    apply le_sub_iff_add_le.mpr
    simpa only [_root_.add_comm] using h s t hs ht
  have hSup : W.lowerIntegral em f hf hF ≤ b-W.lowerIntegral em g hg hG := by
    apply (W.lowerIntegral_spec em hf hF).2
    rintro _ ⟨s,hs,rfl⟩
    apply le_sub_iff_add_le.mpr
    have hh := le_sub_iff_add_le.mp (hFixed s hs)
    simpa only [_root_.add_comm] using hh
  exact le_sub_iff_add_le.mp hSup

/-- Additivity on the nonnegative, locally approximable, finite domain. -/
theorem lowerIntegral_add (em : ∀ P : Prop, P ∨ ¬ P) {f g : X → C}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hF : W.FiniteLower f) (hG : W.FiniteLower g)
    (hAf : W.HasLocalLowerApprox f) (hAg : W.HasLocalLowerApprox g)
    (hSum : W.FiniteLower (fun x => f x+g x)) :
    W.lowerIntegral em (fun x => f x+g x) (fun x => BracketedReal.add_nonneg (hf x) (hg x)) hSum =
      W.lowerIntegral em f hf hF + W.lowerIntegral em g hg hG := by
  apply BracketedReal.le_antisymm
  · apply (W.lowerIntegral_spec em _ hSum).2
    rintro _ ⟨s,hs,rfl⟩
    exact W.test_sum_le em hf hg hF hG hAf hAg s hs
  · apply W.sum_integrals_le_of_tests em hf hg hF hG
    intro s t hs ht
    rw [← I.value_add (W.test_integrable hs) (W.test_integrable ht)]
    exact W.test_le_integral em _ hSum (W.test_add hs ht)

end CutIntegralWindows
end PhiMeans.ChoiceFree
