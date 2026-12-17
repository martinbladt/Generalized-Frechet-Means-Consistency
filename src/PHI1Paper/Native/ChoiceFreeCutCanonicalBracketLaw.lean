module

public import PHI1Paper.Native.ChoiceFreeCutMeasureLimitsOfEM
public import PHI1Paper.Native.ChoiceFreeUniformStrongLaw
public import PHI1ACFree.Native.ChoiceFreeSummableBounds
@[expose] public section

/-! # A canonical-event uniform strong law from existential finite brackets

UNVERIFIED CANDIDATE. Each accuracy uses an existential list of actual
bracket endpoints of an arbitrary type, not a chosen countable catalog.
Only the finite-sample uniform deviation events must be measurable. Scalar
strong laws are hypotheses here; no probability or sequence of null events
is constructed by choice. -/
namespace PhiMeans.ChoiceFree.MeasureUniqueness

open Set BracketedReal
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)

variable {Ω Θ ι : Type*} [MeasurableSpace Ω]

/-- Finitely many existential null certificates combine without a
    function selecting the certificates. -/
theorem exists_nullCover_for_list (em : ∀ P : Prop, P ∨ ¬ P)
    (ν : CutMeasure Ω) (L : List ι) (P : Ω → ι → Prop)
    (h : ∀ i ∈ L, ∃ E : Set Ω, ∃ hE : MeasurableSet E,
      ν.value E hE = 0 ∧ ∀ ω ∉ E, P ω i) :
    ∃ E : Set Ω, ∃ hE : MeasurableSet E,
      ν.value E hE = 0 ∧ ∀ ω ∉ E, ∀ i ∈ L, P ω i := by
  induction L with
  | nil =>
    exact ⟨∅,MeasurableSet.empty,ν.value_empty,fun _ _ _ hi => (List.not_mem_nil hi).elim⟩
  | cons i L ih =>
    obtain ⟨E,hE,h0E,hgoodE⟩ := h i List.mem_cons_self
    obtain ⟨F,hF,h0F,hgoodF⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    refine ⟨E ∪ F,measurableSet_union hE hF,
      value_union_zero_of_em em ν hE hF h0E h0F,?_⟩
    intro ω hω j hj
    rcases List.mem_cons.mp hj with hj | hj
    · subst j
      exact hgoodE ω (fun he => hω (Or.inl he))
    · exact hgoodF ω (fun hf => hω (Or.inr hf)) j hj

private theorem eventually_all_list {P : ℕ → ι → Prop} (L : List ι)
    (h : ∀ i ∈ L, ∃ N : ℕ, ∀ n ≥ N, P n i) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ i ∈ L, P n i := by
  induction L with
  | nil => exact ⟨0,fun _ _ _ hi => (List.not_mem_nil hi).elim⟩
  | cons i L ih =>
    obtain ⟨A,hA⟩ := h i List.mem_cons_self
    obtain ⟨B,hB⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    refine ⟨max A B,fun n hn j hj => ?_⟩
    rcases List.mem_cons.mp hj with he | hj
    · subst j
      exact hA n ((le_max_left A B).trans hn)
    · exact hB n ((le_max_right A B).trans hn) j hj

/-- A canonical finite-time failure event; it requires neither a supremum
    value nor decidable equality of parameters. -/
def uniformDeviationEvent (active : Set Θ) (F : ℕ → Ω → Θ → C)
    (limit : Θ → C) (ε : Q) (n : ℕ) : Set Ω :=
  {ω | ∃ θ ∈ active, ¬ cutDistanceData.dist (F n ω θ) (limit θ) ≤ q ε}

/-- At one accuracy, a finite actual list of brackets and their scalar
    null-exception laws imply an existential null cover of the canonical
    infinitely-often deviation event. -/
theorem exists_nullCover_uniformDeviation_limsup (em : ∀ P : Prop, P ∨ ¬ P)
    (ν : CutMeasure Ω) {active : Set Θ} {F : ℕ → Ω → Θ → C} {limit : Θ → C}
    (test : ℕ → Ω → ι → C) (target : ι → C)
    (hpoint : ∀ i : ι, ∃ E : Set Ω, ∃ hE : MeasurableSet E,
      ν.value E hE = 0 ∧ ∀ ω ∉ E, CutConvergesTo (fun n => test n ω i) (target i))
    (ε : Q) (hε : 0 < ε)
    (hbrackets : ∀ η : Q, 0 < η → ∃ L : List (ι × ι), ∀ θ ∈ active,
      ∃ p ∈ L, target p.1 ≤ limit θ ∧ limit θ ≤ target p.2 ∧
        target p.2 ≤ target p.1 + q η ∧
        ∀ n ω, test n ω p.1 ≤ F n ω θ ∧ F n ω θ ≤ test n ω p.2) :
    ∃ E : Set Ω, ∃ hE : MeasurableSet E,
      ν.value E hE = 0 ∧ infinitelyOftenEvent (uniformDeviationEvent active F limit ε) ⊆ E := by
  obtain ⟨η,hη,hηε⟩ := UniformSimpleApproximation.exists_rational_half hε
  obtain ⟨L,hL⟩ := hbrackets η hη
  let P (ω : Ω) (p : ι × ι) : Prop :=
    CutConvergesTo (fun n => test n ω p.1) (target p.1) ∧
    CutConvergesTo (fun n => test n ω p.2) (target p.2)
  have hp (p : ι × ι) : ∃ E : Set Ω, ∃ hE : MeasurableSet E,
      ν.value E hE = 0 ∧ ∀ ω ∉ E, P ω p := by
    obtain ⟨E,hE,h0E,hgoodE⟩ := hpoint p.1
    obtain ⟨H,hH,h0H,hgoodH⟩ := hpoint p.2
    exact ⟨E ∪ H,measurableSet_union hE hH,value_union_zero_of_em em ν hE hH h0E h0H,
      fun ω hω => ⟨hgoodE ω (fun he => hω (Or.inl he)),hgoodH ω (fun hh => hω (Or.inr hh))⟩⟩
  obtain ⟨E,hE,h0E,hgood⟩ := exists_nullCover_for_list em ν L P (fun p _ => hp p)
  refine ⟨E,hE,h0E,?_⟩
  intro ω hω
  rcases em (ω ∈ E) with he | he
  · exact he
  · have hη0 : (0 : C) ≤ q η := ofBase_le_iff.mpr hη.le
    let close (n : ℕ) (p : ι × ι) : Prop :=
      cutDistanceData.dist (test n ω p.1) (target p.1) ≤ q η ∧
      cutDistanceData.dist (test n ω p.2) (target p.2) ≤ q η
    have htests (p : ι × ι) (hpL : p ∈ L) : ∃ N : ℕ, ∀ n ≥ N, close n p := by
      obtain ⟨hlo,hhi⟩ := hgood ω he p hpL
      obtain ⟨A,hA⟩ := cutConvergesTo_iff_dist.mp hlo η hη
      obtain ⟨B,hB⟩ := cutConvergesTo_iff_dist.mp hhi η hη
      exact ⟨max A B,fun n hn => ⟨hA n ((le_max_left A B).trans hn),hB n ((le_max_right A B).trans hn)⟩⟩
    obtain ⟨N,hN⟩ := eventually_all_list L htests
    have hbound (n : ℕ) (hn : N ≤ n) (θ : Θ) (hθ : θ ∈ active) :
        cutDistanceData.dist (F n ω θ) (limit θ) ≤ q ε := by
      obtain ⟨p,hpL,hlo,hhi,hw,hF⟩ := hL θ hθ
      obtain ⟨hl,hu⟩ := hN n hn p hpL
      have hl' := (cutDistanceData_dist_le_iff hη0).mp hl
      have hu' := (cutDistanceData_dist_le_iff hη0).mp hu
      apply (cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mpr
      constructor
      · calc
          F n ω θ ≤ test n ω p.2 := (hF n ω).2
          _ ≤ target p.2 + q η := hu'.1
          _ ≤ (target p.1 + q η) + q η := BracketedReal.add_le_add hw le_rfl
          _ ≤ (limit θ + q η) + q η := BracketedReal.add_le_add (BracketedReal.add_le_add hlo le_rfl) le_rfl
          _ = limit θ + q ε := by rw [BracketedReal.add_assoc,← ofBase_add,hηε]
      · calc
          limit θ ≤ target p.2 := hhi
          _ ≤ target p.1 + q η := hw
          _ ≤ (test n ω p.1 + q η) + q η := BracketedReal.add_le_add hl'.2 le_rfl
          _ ≤ (F n ω θ + q η) + q η := BracketedReal.add_le_add (BracketedReal.add_le_add (hF n ω).1 le_rfl) le_rfl
          _ = F n ω θ + q ε := by rw [BracketedReal.add_assoc,← ofBase_add,hηε]
    have hlate : ω ∈ ⋃ k : ℕ, uniformDeviationEvent active F limit ε (N+k) := hω N
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hlate
    obtain ⟨θ,hθ,hbad⟩ := hk
    exact (hbad (hbound (N+k) (Nat.le_add_right N k) θ hθ)).elim

/-- Selector-free uniform law: the tests may be indexed by any type and
    each accuracy merely admits a finite bracket list. The measurable
    exception is a fixed union of the canonical limsup events. -/
theorem uniform_cut_limit_of_existential_finite_brackets (em : ∀ P : Prop, P ∨ ¬ P)
    (ν : CutMeasure Ω) {active : Set Θ} {F : ℕ → Ω → Θ → C} {limit : Θ → C}
    (test : ℕ → Ω → ι → C) (target : ι → C)
    (hpoint : ∀ i : ι, ∃ E : Set Ω, ∃ hE : MeasurableSet E,
      ν.value E hE = 0 ∧ ∀ ω ∉ E, CutConvergesTo (fun n => test n ω i) (target i))
    (hbrackets : ∀ η : Q, 0 < η → ∃ L : List (ι × ι), ∀ θ ∈ active,
      ∃ p ∈ L, target p.1 ≤ limit θ ∧ limit θ ≤ target p.2 ∧
        target p.2 ≤ target p.1 + q η ∧
        ∀ n ω, test n ω p.1 ≤ F n ω θ ∧ F n ω θ ≤ test n ω p.2)
    (hMeas : ∀ k n : ℕ, MeasurableSet (uniformDeviationEvent active F limit (natReciprocal k) n)) :
    ∃ B : Set Ω, ∃ hB : MeasurableSet B, ν.value B hB = 0 ∧
      ∀ ω ∉ B, CutUniformConvergenceOn active (fun n θ => F n ω θ) limit := by
  let B (k : ℕ) := infinitelyOftenEvent (uniformDeviationEvent active F limit (natReciprocal k))
  have hB (k : ℕ) : MeasurableSet (B k) := measurable_infinitelyOften_of_em em _ (hMeas k)
  have hZ : ν.value (⋃ k, B k) (MeasurableSpace.measurableSet_iUnion _ B hB) = 0 :=
    canonicalNullUnion_of_pointwise_nullCover em ν B hB (fun k =>
      exists_nullCover_uniformDeviation_limsup em ν test target hpoint
        (natReciprocal k) (natReciprocal_pos k) hbrackets)
  refine ⟨⋃ k, B k,MeasurableSpace.measurableSet_iUnion _ B hB,hZ,?_⟩
  intro ω hω ε hε
  obtain ⟨k,hk⟩ := exists_mul_natReciprocal_lt 1 hε
  have hkε : natReciprocal k ≤ ε := by
    simpa only [one_mul] using (hk k le_rfl).le
  have hOutside : ω ∉ B k := fun h => hω (Set.mem_iUnion.mpr ⟨k,h⟩)
  obtain ⟨N,hN⟩ := eventually_not_mem_infinitelyOften_of_em em
    (uniformDeviationEvent active F limit (natReciprocal k)) hOutside
  refine ⟨N,fun n hn θ hθ => ?_⟩
  have he : cutDistanceData.dist (F n ω θ) (limit θ) ≤ q (natReciprocal k) := by
    rcases em (cutDistanceData.dist (F n ω θ) (limit θ) ≤ q (natReciprocal k)) with h | h
    · exact h
    · exact (hN n hn ⟨θ,hθ,h⟩).elim
  exact he.trans (ofBase_le_iff.mpr hkε)

section Integrable
variable {X : Type*} [MeasurableSpace X] {μ : CutMeasure X}

/-- Actual bracket endpoints are allowed to be arbitrary represented
    integrable functions. No enumeration of them, or data-valued choice of
    representations for all integrable functions, is required: take `ι` to
    be the type of actual representations if desired. -/
theorem uniform_cutAverage_of_existential_integrable_brackets (em : ∀ P : Prop, P ∨ ¬ P)
    (ν : CutMeasure Ω) {f : Θ → X → C} (A : ∀ θ, SimpleL1Representation μ (f θ))
    {g : ι → X → C} (G : ∀ i, SimpleL1Representation μ (g i)) (active : Set Θ)
    (T : ℕ → Ω → X)
    (hpoint : ∀ i : ι, ∃ E : Set Ω, ∃ hE : MeasurableSet E,
      ν.value E hE = 0 ∧ ∀ ω ∉ E,
        CutConvergesTo (fun n => cutAverage (fun j => g i (T j ω)) n) (G i).integral)
    (hbrackets : ∀ η : Q, 0 < η → ∃ L : List (ι × ι), ∀ θ ∈ active,
      ∃ p ∈ L, (∀ x, g p.1 x ≤ f θ x ∧ f θ x ≤ g p.2 x) ∧
        (G p.2).integral ≤ (G p.1).integral + q η)
    (hMeas : ∀ k n : ℕ, MeasurableSet (uniformDeviationEvent active
      (fun n ω θ => cutAverage (fun j => f θ (T j ω)) n) (fun θ => (A θ).integral)
      (natReciprocal k) n)) :
    ∃ B : Set Ω, ∃ hB : MeasurableSet B, ν.value B hB = 0 ∧
      ∀ ω ∉ B, CutUniformConvergenceOn active
        (fun n θ => cutAverage (fun j => f θ (T j ω)) n) (fun θ => (A θ).integral) := by
  refine uniform_cut_limit_of_existential_finite_brackets em ν
    (fun n ω i => cutAverage (fun j => g i (T j ω)) n) (fun i => (G i).integral) hpoint ?_ hMeas
  intro η hη
  obtain ⟨L,hL⟩ := hbrackets η hη
  refine ⟨L,fun θ hθ => ?_⟩
  obtain ⟨p,hp,hpt,hw⟩ := hL θ hθ
  exact ⟨p,hp,(G p.1).integral_mono (A θ) (fun x => (hpt x).1),
    (A θ).integral_mono (G p.2) (fun x => (hpt x).2),hw,
    fun n ω => ⟨cutAverage_mono (fun j => (hpt (T j ω)).1) n,
      cutAverage_mono (fun j => (hpt (T j ω)).2) n⟩⟩

end Integrable
end PhiMeans.ChoiceFree.MeasureUniqueness
