module

public import PHI1Paper.Native.ChoiceFreeRationalEnumeration
public import PHI1Paper.Native.ChoiceFreeCutRelationalQuantization
public import PHI1Paper.Native.ChoiceFreeCutRelationalTruncation
public import PHI1Paper.Native.ChoiceFreeCutMeasureFiniteGluing
@[expose] public section

/-! # Measurable arithmetic of cut-valued observables

Measurability is expressed by rational open lower rays.  Countable unions
use the fixed, already constructed rational enumeration.  Addition,
negation and multiplication are treated through the defining rational
witnesses of the cut operations, so no countable base or witness sequence
is selected.  Propositional EM is explicit throughout.
-/

namespace PhiMeans.ChoiceFree

open Set BracketedReal
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Native scalar Borel measurability, presented by its rational open rays. -/
def HasMeasurableCutLowerRays (f : X → C) : Prop :=
  ∀ r : Q, MeasurableSet {x | (f x).lower r}

private theorem measurable_constant_predicate
    (em : ∀ P : Prop, P ∨ ¬ P) (P : Prop) : MeasurableSet {x : X | P} := by
  rcases em P with h | h
  · have he : {x : X | P} = univ := Set.ext (fun _ => ⟨fun _ => trivial, fun _ => h⟩)
    exact he.symm ▸ measurableSet_univ
  · have he : {x : X | P} = ∅ := Set.ext (fun _ => ⟨fun hp => (h hp).elim, False.elim⟩)
    exact he.symm ▸ MeasurableSet.empty

private theorem measurable_and_predicate
    (em : ∀ P : Prop, P ∨ ¬ P) {P R : X → Prop}
    (hP : MeasurableSet {x | P x}) (hR : MeasurableSet {x | R x}) :
    MeasurableSet {x | P x ∧ R x} :=
  measurableSet_inter_of_em em hP hR

/-- Existential quantification over the explicitly enumerable rationals
preserves event measurability, with no choice of enumeration. -/
theorem measurable_exists_cutRational (P : Q → X → Prop)
    (hP : ∀ r, MeasurableSet {x | P r x}) : MeasurableSet {x | ∃ r, P r x} := by
  have he : {x | ∃ r, P r x} = ⋃ n : ℕ, {x | P (SquareIndexing.rationalAt n) x} := by
    apply Set.ext
    intro x
    constructor
    · rintro ⟨r, hr⟩
      obtain ⟨n, hn⟩ := SquareIndexing.rationalAt_surjective r
      exact Set.mem_iUnion.mpr ⟨n, hn.symm ▸ hr⟩
    · intro hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      exact ⟨SquareIndexing.rationalAt n, hn⟩
  rw [he]
  exact MeasurableSpace.measurableSet_iUnion _ _ (fun n => hP (SquareIndexing.rationalAt n))

namespace HasMeasurableCutLowerRays

variable {f g : X → C}

theorem const (em : ∀ P : Prop, P ∨ ¬ P) (c : C) : HasMeasurableCutLowerRays (fun _ : X => c) :=
  fun r => measurable_constant_predicate em (c.lower r)

theorem comp (hf : HasMeasurableCutLowerRays f) {T : Y → X} (hT : Measurable T) :
    HasMeasurableCutLowerRays (fun y => f (T y)) := fun r => hT (hf r)

/-- Rational weak lower thresholds are countable intersections of the
strict rational rays.  Excluded middle acts only on membership propositions. -/
theorem thresholds (em : ∀ P : Prop, P ∨ ¬ P) (hf : HasMeasurableCutLowerRays f) : HasMeasurableCutThresholds f := by
  intro a
  let B : Set X := {x | ∃ r : Q, r < a ∧ ¬ (f x).lower r}
  have hB : MeasurableSet B := measurable_exists_cutRational _ (fun r =>
    measurable_and_predicate em (measurable_constant_predicate em (r < a)) (hf r).compl)
  have he : {x | q a ≤ f x} = Bᶜ := by
    apply Set.ext
    intro x
    constructor
    · intro hx hbad
      obtain ⟨r, hra, hr⟩ := hbad
      exact hr (hx r hra)
    · intro hx r hra
      rcases em ((f x).lower r) with h | h
      · exact h
      · exact (hx ⟨r, hra, h⟩).elim
  rw [he]
  exact hB.compl

theorem neg (em : ∀ P : Prop, P ∨ ¬ P) (hf : HasMeasurableCutLowerRays f) :
    HasMeasurableCutLowerRays (fun x => -f x) := by
  intro r
  have he : {x | (-f x).lower r} = {x | ∃ a : Q, ¬ (f x).lower a ∧ r < -a} :=
    Set.ext (fun x => neg_lower)
  rw [he]
  exact measurable_exists_cutRational _ (fun a =>
    measurable_and_predicate em (hf a).compl (measurable_constant_predicate em (r < -a)))

theorem add (em : ∀ P : Prop, P ∨ ¬ P) (hf : HasMeasurableCutLowerRays f) (hg : HasMeasurableCutLowerRays g) :
    HasMeasurableCutLowerRays (fun x => f x + g x) := by
  intro r
  have he : {x | (f x + g x).lower r} =
      {x | ∃ a b : Q, (f x).lower a ∧ (g x).lower b ∧ r < a+b} :=
    Set.ext (fun x => add_lower)
  rw [he]
  apply measurable_exists_cutRational
  intro a
  apply measurable_exists_cutRational
  intro b
  exact measurable_and_predicate em (hf a)
    (measurable_and_predicate em (hg b) (measurable_constant_predicate em (r < a+b)))

theorem sub (em : ∀ P : Prop, P ∨ ¬ P) (hf : HasMeasurableCutLowerRays f) (hg : HasMeasurableCutLowerRays g) :
    HasMeasurableCutLowerRays (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using add em hf (neg em hg)

theorem sup (hf : HasMeasurableCutLowerRays f) (hg : HasMeasurableCutLowerRays g) :
    HasMeasurableCutLowerRays (fun x => f x ⊔ g x) :=
  fun r => measurableSet_union (hf r) (hg r)

theorem positivePart (em : ∀ P : Prop, P ∨ ¬ P) (hf : HasMeasurableCutLowerRays f) :
    HasMeasurableCutLowerRays (fun x => posPart (f x)) := sup hf (const em 0)

theorem absolute (em : ∀ P : Prop, P ∨ ¬ P) (hf : HasMeasurableCutLowerRays f) :
    HasMeasurableCutLowerRays (fun x => cutAbs (f x)) :=
  add em (positivePart em hf) (positivePart em (neg em hf))

theorem mulNonnegative (em : ∀ P : Prop, P ∨ ¬ P) (hf : HasMeasurableCutLowerRays f)
    (hg : HasMeasurableCutLowerRays g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    HasMeasurableCutLowerRays (fun x => mulNonneg (f x) (g x) (hf0 x) (hg0 x)) := by
  intro r
  have he : {x | (mulNonneg (f x) (g x) (hf0 x) (hg0 x)).lower r} =
      {x | ∃ a b : Q, 0 ≤ a ∧ 0 ≤ b ∧ q a ≤ f x ∧ q b ≤ g x ∧ r < a*b} :=
    Set.ext (fun x => mulNonneg_lower (hx := hf0 x) (hy := hg0 x))
  rw [he]
  apply measurable_exists_cutRational
  intro a
  apply measurable_exists_cutRational
  intro b
  exact measurable_and_predicate em (measurable_constant_predicate em (0 ≤ a))
    (measurable_and_predicate em (measurable_constant_predicate em (0 ≤ b))
      (measurable_and_predicate em (thresholds em hf a)
        (measurable_and_predicate em (thresholds em hg b)
          (measurable_constant_predicate em (r < a*b)))))

theorem mul (em : ∀ P : Prop, P ∨ ¬ P) (hf : HasMeasurableCutLowerRays f) (hg : HasMeasurableCutLowerRays g) :
    HasMeasurableCutLowerRays (fun x => f x * g x) := by
  have hfp := positivePart em hf
  have hfn := positivePart em (neg em hf)
  have hgp := positivePart em hg
  have hgn := positivePart em (neg em hg)
  have h₁ := mulNonnegative em hfp hgp (fun x => posPart_nonneg (f x)) (fun x => posPart_nonneg (g x))
  have h₂ := mulNonnegative em hfp hgn (fun x => posPart_nonneg (f x)) (fun x => posPart_nonneg (-g x))
  have h₃ := mulNonnegative em hfn hgp (fun x => posPart_nonneg (-f x)) (fun x => posPart_nonneg (g x))
  have h₄ := mulNonnegative em hfn hgn (fun x => posPart_nonneg (-f x)) (fun x => posPart_nonneg (-g x))
  exact sub em (sub em h₁ h₂) (sub em h₃ h₄)

theorem sumPrefix (em : ∀ P : Prop, P ∨ ¬ P) {a : ℕ → X → C} (ha : ∀ i, HasMeasurableCutLowerRays (a i)) (n : ℕ) :
    HasMeasurableCutLowerRays (fun x => partialSum (fun i => a i x) n) := by
  induction n with
  | zero => exact const em 0
  | succ n ih => exact add em ih (ha n)

theorem average (em : ∀ P : Prop, P ∨ ¬ P) {a : ℕ → X → C} (ha : ∀ i, HasMeasurableCutLowerRays (a i)) (n : ℕ) :
    HasMeasurableCutLowerRays (fun x => cutAverage (fun i => a i x) n) :=
  mul em (sumPrefix em ha n) (const em (q (fieldInverse (n : Q))))

/-- Relational restriction preserves measurable scalar rays.  It needs only
the event's measurability; no data-valued membership decision is used. -/
theorem restrict (em : ∀ P : Prop, P ∨ ¬ P) (hf : HasMeasurableCutLowerRays f) (E : Set X) (hE : MeasurableSet E) :
    HasMeasurableCutLowerRays (cutRelationalRestrict em E hE f) := by
  intro r
  have he : {x | (cutRelationalRestrict em E hE f x).lower r} =
      {x | x ∈ E ∧ (f x).lower r} ∪ {x | x ∉ E ∧ (0 : C).lower r} := by
    apply Set.ext
    intro x
    change (cutRelationalRestrict em E hE f x).lower r ↔
      (x ∈ E ∧ (f x).lower r) ∨ (x ∉ E ∧ (0 : C).lower r)
    rcases em (x ∈ E) with hx | hx
    · rw [cutRelationalRestrict_mem em E hE f hx]
      exact ⟨fun h => Or.inl ⟨hx, h⟩,
        fun h => h.elim And.right (fun h => (h.1 hx).elim)⟩
    · rw [cutRelationalRestrict_not_mem em E hE f hx]
      exact ⟨fun h => Or.inr ⟨hx, h⟩,
        fun h => h.elim (fun h => (hx h.1).elim) And.right⟩
  rw [he]
  exact measurableSet_union (measurable_and_predicate em hE (hf r))
    (measurable_and_predicate em hE.compl (measurable_constant_predicate em ((0 : C).lower r)))

theorem integerTail (em : ∀ P : Prop, P ∨ ¬ P) (hf : HasMeasurableCutLowerRays f) (n : ℕ) :
    MeasurableSet (integerTruncationEvent f n) := by
  have h := thresholds em (absolute em hf) ((n+1 : ℕ) : Q)
  have he : q ((n+1 : ℕ) : Q) = ((n+1 : ℕ) : C) :=
    map_natCast (show Q →+* C from ofBaseRingHom) (n+1)
  simpa only [integerTruncationEvent, he] using h

theorem integerTruncate (em : ∀ P : Prop, P ∨ ¬ P) (hf : HasMeasurableCutLowerRays f)
    (hE : ∀ n, MeasurableSet (integerTruncationEvent f n)) (n : ℕ) :
    HasMeasurableCutLowerRays (relationalIntegerTruncation f n hE em) :=
  restrict em hf (integerTruncationEvent f n)ᶜ (hE n).compl

end HasMeasurableCutLowerRays

/-- Closed rational lower thresholds also generate all strict lower rays.
Thus the new measurable-arithmetic interface is equivalent to the existing
threshold interface under explicit EM. -/
theorem HasMeasurableCutThresholds.lowerRays
    (em : ∀ P : Prop, P ∨ ¬ P) {f : X → C} (hf : HasMeasurableCutThresholds f) :
    HasMeasurableCutLowerRays f := by
  intro a
  have he : {x | (f x).lower a} = {x | ∃ r : Q, a < r ∧ q r ≤ f x} := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      obtain ⟨r, har, hr⟩ := (f x).rounded hx
      exact ⟨r, har, ofBase_le_of_lower hr⟩
    · rintro ⟨r, har, hr⟩
      exact hr a har
  rw [he]
  exact measurable_exists_cutRational _ (fun r =>
    measurable_and_predicate em (measurable_constant_predicate em (a < r)) (hf r))

end PhiMeans.ChoiceFree
