module

public import PHI1ACFree.Native.ChoiceFreeIntegrableOperations
public import PHI1ACFree.Native.ChoiceFreeCutTopology
@[expose] public section

/-!
# Extended radial integrals and isometry equivariance

The nonnegative integral is represented by its strict rational lower cut,
formed from all finite measurable simple minorants. It may be infinite.
Transport of the minorants through a measurable equivalence proves change
of variables, including infinite values. No minorant sequence is selected.

The Borel sigma algebra is generated directly by the native metric topology.
Measurability of an isometry is proved from these generators, without a
countable basis or a separability assumption.
-/

namespace PhiMeans.ChoiceFree

open Set BracketedReal
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational

private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

variable {X Y : Type*}

/-- Borel sets of the native cut-valued metric. -/
@[instance_reducible] def cutBorelSpace (d : DistanceData C X) : MeasurableSpace X :=
  MeasurableSpace.generateFrom {U | @IsOpen X (cutDistanceTopology d) U}

/-- Metric isometries are Borel measurable, with no countable basis. -/
theorem cutBorel_measurable_isometry (dx : DistanceData C X) (dy : DistanceData C Y)
    (f : X → Y) (hf : ∀ a b, dy.dist (f a) (f b) = dx.dist a b) :
    @Measurable X Y (cutBorelSpace dx) (cutBorelSpace dy) f := by
  intro U hU
  change MeasurableSpace.GenerateMeasurable _ U at hU
  induction hU with
  | basic U hU =>
      apply MeasurableSpace.GenerateMeasurable.basic
      intro x hx
      obtain ⟨r, hr, hball⟩ := hU (f x) hx
      refine ⟨r, hr, fun y hy => hball (f y) ?_⟩
      rwa [hf]
  | empty => exact MeasurableSpace.GenerateMeasurable.empty
  | compl U _ ih => exact MeasurableSpace.GenerateMeasurable.compl _ ih
  | iUnion U _ ih =>
      have he : f ⁻¹' (⋃ n, U n) = ⋃ n, f ⁻¹' U n := by
        apply Set.ext
        intro x
        constructor
        · intro hx
          obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
          exact Set.mem_iUnion.mpr ⟨n, hn⟩
        · intro hx
          obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
          exact Set.mem_iUnion.mpr ⟨n, hn⟩
      rw [he]
      exact MeasurableSpace.GenerateMeasurable.iUnion _ ih

namespace ExtendedCutIntegral

variable [MeasurableSpace X] [MeasurableSpace Y]

/-- Nonnegative finite measurable simple minorants of a function. -/
def Minorant (f : X → C) (s : CutSimpleFunction X) : Prop :=
  ∀ x, 0 ≤ s.toFun x ∧ s.toFun x ≤ f x

/-- The extended lower integral, with no finiteness or location premise. -/
def lowerIntegral (μ : CutMeasure X) (f : X → C) : Set Q :=
  {r | ∃ s : CutSimpleFunction X, Minorant f s ∧ (s.integral μ).lower r}

theorem lowerIntegral_mono (μ : CutMeasure X) {f g : X → C}
    (h : ∀ x, f x ≤ g x) : lowerIntegral μ f ⊆ lowerIntegral μ g := by
  rintro r ⟨s, hs, hr⟩
  exact ⟨s, fun x => ⟨(hs x).1, (hs x).2.trans (h x)⟩, hr⟩

theorem lowerIntegral_congr (μ : CutMeasure X) {f g : X → C}
    (h : ∀ x, f x = g x) : lowerIntegral μ f = lowerIntegral μ g := by
  have he : f = g := funext h
  rw [he]

/-- Simple integrals agree with this definition of the extended integral. -/
theorem lowerIntegral_simple (μ : CutMeasure X) (s : CutSimpleFunction X)
    (hs : ∀ x, 0 ≤ s.toFun x) :
    lowerIntegral μ s.toFun = {r | (s.integral μ).lower r} := by
  apply Set.ext
  intro r
  constructor
  · rintro ⟨t, ht, hr⟩
    exact CutSimpleFunction.integral_mono μ (fun x => (ht x).2) r hr
  · intro hr
    exact ⟨s, fun x => ⟨hs x, le_rfl⟩, hr⟩

theorem lowerIntegral_downward (μ : CutMeasure X) (f : X → C)
    {a b : Q} (hab : a ≤ b) (hb : b ∈ lowerIntegral μ f) :
    a ∈ lowerIntegral μ f := by
  obtain ⟨s, hs, hb⟩ := hb
  exact ⟨s, hs, (s.integral μ).downward hab hb⟩

theorem lowerIntegral_rounded (μ : CutMeasure X) (f : X → C)
    {a : Q} (ha : a ∈ lowerIntegral μ f) :
    ∃ b, a < b ∧ b ∈ lowerIntegral μ f := by
  obtain ⟨s, hs, ha⟩ := ha
  obtain ⟨b, hab, hb⟩ := (s.integral μ).rounded ha
  exact ⟨b, hab, s, hs, hb⟩

/-- Change of variables for an arbitrary supplied finite measure. The
integral itself is allowed to be infinite. -/
theorem lowerIntegral_map_equiv (μ : CutMeasure X) (e : X ≃ Y)
    (he : Measurable e) (hi : Measurable e.symm) (g : Y → C) :
    lowerIntegral (μ.map e he) g = lowerIntegral μ (fun x => g (e x)) := by
  apply Set.ext
  intro r
  constructor
  · rintro ⟨s, hs, hr⟩
    exact ⟨s.pullback e he, fun x => hs (e x), hr⟩
  · rintro ⟨s, hs, hr⟩
    let t := s.pullback e.symm hi
    have ht : Minorant g t := by
      intro y
      change 0 ≤ s.toFun (e.symm y) ∧ s.toFun (e.symm y) ≤ g y
      have h := hs (e.symm y)
      simpa only [e.apply_symm_apply] using h
    have heq : t.integral (μ.map e he) = s.integral μ := by
      change (t.pullback e he).integral μ = s.integral μ
      apply CutSimpleFunction.integral_congr μ
      intro x
      change s.toFun (e.symm (e x)) = s.toFun x
      rw [e.symm_apply_apply]
    exact ⟨t, ht, heq.symm ▸ hr⟩

/-- Extended radial objectives, ordered by inclusion of lower cuts. -/
def radialObjective (μ : CutMeasure X) (d : DistanceData C X)
    (loss : C → C) (x : X) : Set Q :=
  lowerIntegral μ (fun z => loss (d.dist x z))

def radialMinimizers (μ : CutMeasure X) (d : DistanceData C X)
    (loss : C → C) : Set X :=
  {x | ∀ y, radialObjective μ d loss x ⊆ radialObjective μ d loss y}

theorem radialObjective_map_isometry (μ : CutMeasure X)
    (dx : DistanceData C X) (dy : DistanceData C Y) (e : X ≃ Y)
    (he : Measurable e) (hi : Measurable e.symm)
    (hIso : ∀ a b, dy.dist (e a) (e b) = dx.dist a b)
    (loss : C → C) (x : X) :
    radialObjective (μ.map e he) dy loss (e x) = radialObjective μ dx loss x := by
  unfold radialObjective
  rw [lowerIntegral_map_equiv μ e he hi]
  exact lowerIntegral_congr μ (fun z => congrArg loss (hIso x z))

/-- PHI1 equivariance: the whole minimizer set is transported, including
the case where all or some objective values are infinite. -/
theorem radialMinimizers_map_isometry (μ : CutMeasure X)
    (dx : DistanceData C X) (dy : DistanceData C Y) (e : X ≃ Y)
    (he : Measurable e) (hi : Measurable e.symm)
    (hIso : ∀ a b, dy.dist (e a) (e b) = dx.dist a b) (loss : C → C) :
    radialMinimizers (μ.map e he) dy loss = e '' radialMinimizers μ dx loss := by
  apply Set.ext
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  constructor
  · intro hx
    refine ⟨x, fun z => ?_, rfl⟩
    rw [← radialObjective_map_isometry μ dx dy e he hi hIso loss x,
      ← radialObjective_map_isometry μ dx dy e he hi hIso loss z]
    exact hx (e z)
  · rintro ⟨a, ha, hea⟩ z
    have hax : a = x := e.injective hea
    subst a
    obtain ⟨t, rfl⟩ := e.surjective z
    rw [radialObjective_map_isometry μ dx dy e he hi hIso loss x,
      radialObjective_map_isometry μ dx dy e he hi hIso loss t]
    exact ha t

/-- Invariance of a law under one isometry implies invariance of its
entire mean set. -/
theorem radialMinimizers_isometry_invariant (μ : CutMeasure X)
    (d : DistanceData C X) (e : X ≃ X)
    (he : Measurable e) (hi : Measurable e.symm)
    (hIso : ∀ a b, d.dist (e a) (e b) = d.dist a b)
    (hLaw : μ.map e he = μ) (loss : C → C) :
    e '' radialMinimizers μ d loss = radialMinimizers μ d loss := by
  have h := radialMinimizers_map_isometry μ d d e he hi hIso loss
  rw [hLaw] at h
  exact h.symm

/-- A transitive family of law-preserving isometries makes the objective
constant. Each isometry witness is used locally inside the proof. -/
theorem radialObjective_constant_of_transitive (μ : CutMeasure X)
    (d : DistanceData C X) (loss : C → C)
    (hTrans : ∀ x y : X, ∃ e : X ≃ X, ∃ he : Measurable e,
      Measurable e.symm ∧ (∀ a b, d.dist (e a) (e b) = d.dist a b) ∧
        μ.map e he = μ ∧ e x = y) (x y : X) :
    radialObjective μ d loss x = radialObjective μ d loss y := by
  obtain ⟨e, he, hi, hIso, hLaw, hxy⟩ := hTrans x y
  have h := radialObjective_map_isometry μ d d e he hi hIso loss x
  rw [hLaw, hxy] at h
  exact h.symm

theorem radialMinimizers_eq_univ_of_transitive (μ : CutMeasure X)
    (d : DistanceData C X) (loss : C → C)
    (hTrans : ∀ x y : X, ∃ e : X ≃ X, ∃ he : Measurable e,
      Measurable e.symm ∧ (∀ a b, d.dist (e a) (e b) = d.dist a b) ∧
        μ.map e he = μ ∧ e x = y) :
    radialMinimizers μ d loss = univ := by
  apply Set.ext
  intro x
  constructor
  · intro _
    trivial
  · intro _ y r hr
    have he := radialObjective_constant_of_transitive μ d loss hTrans x y
    exact Eq.mp (congrArg (fun S : Set Q => r ∈ S) he) hr

end ExtendedCutIntegral

/-- In the actual Borel sigma algebras the measurability assumptions above
are consequences of the isometry, in both directions. -/
theorem cutBorel_isometryEquiv_measurable (dx : DistanceData C X)
    (dy : DistanceData C Y) (e : X ≃ Y)
    (hIso : ∀ a b, dy.dist (e a) (e b) = dx.dist a b) :
    @Measurable X Y (cutBorelSpace dx) (cutBorelSpace dy) e ∧
    @Measurable Y X (cutBorelSpace dy) (cutBorelSpace dx) e.symm := by
  refine ⟨cutBorel_measurable_isometry dx dy e hIso,
    cutBorel_measurable_isometry dy dx e.symm ?_⟩
  intro a b
  have h := hIso (e.symm a) (e.symm b)
  rw [e.apply_symm_apply, e.apply_symm_apply] at h
  exact h.symm

end PhiMeans.ChoiceFree
