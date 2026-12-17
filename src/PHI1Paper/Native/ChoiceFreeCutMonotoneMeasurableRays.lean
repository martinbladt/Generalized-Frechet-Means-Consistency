module

public import PHI1Paper.Native.ChoiceFreeCutFiniteMeasureRadialAdapter
public import PHI1Paper.CutSupremum
@[expose] public section

/-! # Monotone radial threshold measurability under explicit excluded middle

Candidate source, not kernel checked. A bounded family of cuts has a
supremum constructed as the union of its lower predicates. Excluded middle
is used only in finite crossing arguments and measurable-set proofs.
The rational enumeration is copied from the existing radial-loss catalog.
-/
namespace PhiMeans.ChoiceFree

open Set BracketedReal

local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h

private def decodeRayInteger (n : ℕ) : Int :=
  let p := localizedIndexSplit n
  (p.1 : Int) - (p.2 : Int)

private def encodeRayInteger (z : Int) : ℕ := localizedIndexPair z.toNat (-z).toNat

private theorem decodeRayInteger_encode (z : Int) : decodeRayInteger (encodeRayInteger z) = z := by
  unfold encodeRayInteger decodeRayInteger
  rw [localizedIndex_split_pair]
  change (z.toNat : Int) - ((-z).toNat : Int) = z
  omega

/-- A fixed rational enumeration. No enumeration of a family of measurable sets is selected. -/
def cutRayRational (n : ℕ) : Q :=
  let p := localizedIndexSplit n
  ConstructiveRational.fraction (decodeRayInteger p.1) (Int.ofNat (p.2+1))
    (Int.natCast_pos.mpr (Nat.succ_pos _))

theorem cutRayRational_surjective : Function.Surjective cutRayRational := by
  intro x
  refine Quotient.inductionOn x ?_
  rintro ⟨num,den,hDenPos⟩
  have hDen : Int.ofNat (den.toNat-1+1) = den := by
    change ((den.toNat-1+1 : ℕ) : Int) = den
    omega
  refine ⟨localizedIndexPair (encodeRayInteger num) (den.toNat-1),?_⟩
  unfold cutRayRational
  apply Quotient.sound
  let p := localizedIndexSplit (localizedIndexPair (encodeRayInteger num) (den.toNat-1))
  change decodeRayInteger p.1*den = num*Int.ofNat (p.2+1)
  unfold p
  rw [localizedIndex_split_pair,decodeRayInteger_encode,hDen]

variable {X : Type*} [MeasurableSpace X]

/-- Rational closed sublevels of a scalar observable are measurable. -/
def HasMeasurableCutSublevels (f : X → C) : Prop :=
  ∀ a : Q, MeasurableSet {x | f x ≤ q a}

private theorem measurable_guard (em : ∀ P : Prop, P ∨ ¬ P) (P : Prop)
    {E : Set X} (hE : MeasurableSet E) : MeasurableSet {x | P ∧ x ∈ E} := by
  rcases em P with hp | hp
  · have he : {x | P ∧ x ∈ E} = E := Set.ext (fun _ => ⟨And.right,fun hx => ⟨hp,hx⟩⟩)
    exact he.symm ▸ hE
  · have he : {x : X | P ∧ x ∈ E} = ∅ :=
      Set.ext (fun _ => ⟨fun hx => (hp hx.1).elim,False.elim⟩)
    exact he.symm ▸ MeasurableSet.empty

namespace HasMeasurableCutSublevels

variable {f : X → C}

/-- All cut-radius closed sublevels are countable intersections of guarded rational sublevels. -/
theorem closed (em : ∀ P : Prop, P ∨ ¬ P)
    (hf : HasMeasurableCutSublevels f) (a : C) : MeasurableSet {x | f x ≤ a} := by
  let E (n : ℕ) : Set X := {x | ¬ a.lower (cutRayRational n) ∧ ¬ f x ≤ q (cutRayRational n)}
  have hE (n : ℕ) : MeasurableSet (E n) :=
    measurable_guard em (¬ a.lower (cutRayRational n)) (hf (cutRayRational n)).compl
  have he : {x | f x ≤ a} = (⋃ n, E n)ᶜ := by
    apply Set.ext
    intro x
    constructor
    · intro h hx
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
      exact hn.2 (h.trans (le_ofBase_of_not_lower hn.1))
    · intro h r hr
      rcases em (a.lower r) with ha | ha
      · exact ha
      · obtain ⟨n,hn⟩ := cutRayRational_surjective r
        apply (h (Set.mem_iUnion.mpr ⟨n,?_⟩)).elim
        change ¬ a.lower (cutRayRational n) ∧ ¬ f x ≤ q (cutRayRational n)
        rw [hn]
        exact ⟨ha,fun hh => (lt_irrefl r) (hh r hr)⟩
  rw [he]
  exact MeasurableSet.compl (MeasurableSpace.measurableSet_iUnion _ E hE)

/-- Strict lower rays use the rational witnesses already contained in a cut. -/
theorem openBelow (em : ∀ P : Prop, P ∨ ¬ P)
    (hf : HasMeasurableCutSublevels f) (a : C) : MeasurableSet {x | ¬ a ≤ f x} := by
  let E (n : ℕ) : Set X := {x | a.lower (cutRayRational n) ∧ f x ≤ q (cutRayRational n)}
  have hE (n : ℕ) : MeasurableSet (E n) :=
    measurable_guard em (a.lower (cutRayRational n)) (hf (cutRayRational n))
  have he : {x | ¬ a ≤ f x} = ⋃ n, E n := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      rcases em (∃ r : Q, a.lower r ∧ ¬ (f x).lower r) with hex | hex
      · obtain ⟨r,hr,hfr⟩ := hex
        obtain ⟨n,hn⟩ := cutRayRational_surjective r
        refine Set.mem_iUnion.mpr ⟨n,?_⟩
        change a.lower (cutRayRational n) ∧ f x ≤ q (cutRayRational n)
        rw [hn]
        exact ⟨hr,le_ofBase_of_not_lower hfr⟩
      · apply (hx (fun r hr => ?_)).elim
        rcases em ((f x).lower r) with hh | hh
        · exact hh
        · exact (hex ⟨r,hr,hh⟩).elim
    · intro hx h
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
      exact (lt_irrefl (cutRayRational n)) (hn.2 _ (h _ hn.1))
  rw [he]
  exact MeasurableSpace.measurableSet_iUnion _ E hE

/-- Pullback of any downward subset of a bounded cut interval is measurable.
The set is not assumed to come with an endpoint or a membership decision. -/
theorem downwardInterval (em : ∀ P : Prop, P ∨ ¬ P)
    (hf : HasMeasurableCutSublevels f) (cap : C) (hRange : ∀ x, f x ∈ Icc 0 cap)
    (S : C → Prop)
    (hDown : ∀ {s t}, s ∈ Icc 0 cap → t ∈ Icc 0 cap → s ≤ t → S t → S s) :
    MeasurableSet {x | S (f x)} := by
  let F (t : C) := t ∈ Icc 0 cap ∧ S t
  rcases em (∃ t, F t) with hne | he
  · have hb : ∃ B : C, ∀ t, F t → t ≤ B := ⟨cap,fun t ht => ht.1.2⟩
    let a := cutSupOfBoundedEM em F hne hb
    have hSpec := cutSupOfBoundedEM_spec em F hne hb
    have hA : a ∈ Icc 0 cap := by
      obtain ⟨t,ht⟩ := hne
      exact ⟨ht.1.1.trans (hSpec.1 t ht),hSpec.2 cap (fun t ht => ht.1.2)⟩
    have hBelow (t : C) (ht : t ∈ Icc 0 cap) (h : ¬ a ≤ t) : S t := by
      rcases em (∃ z, F z ∧ ¬ z ≤ t) with hZ | hZ
      · obtain ⟨z,hz,hzt⟩ := hZ
        exact hDown ht hz.1 (FiniteMeasurablePartition.cut_le_of_not_ge hzt) hz.2
      · apply (h (hSpec.2 t (fun z hz => ?_))).elim
        rcases em (z ≤ t) with hh | hh
        · exact hh
        · exact (hZ ⟨z,hz,hh⟩).elim
    rcases em (S a) with ha | ha
    · have he : {x | S (f x)} = {x | f x ≤ a} := by
        apply Set.ext
        intro x
        exact ⟨fun hx => hSpec.1 _ ⟨hRange x,hx⟩,fun hx => hDown (hRange x) hA hx ha⟩
      rw [he]
      exact closed em hf a
    · have he : {x | S (f x)} = {x | ¬ a ≤ f x} := by
        apply Set.ext
        intro x
        refine ⟨fun hx hax => ha ?_,fun hx => hBelow _ (hRange x) hx⟩
        exact hDown hA (hRange x) hax hx
      rw [he]
      exact openBelow em hf a
  · have he' : {x | S (f x)} = ∅ := Set.ext (fun x =>
      ⟨fun hx => (he ⟨f x,hRange x,hx⟩).elim,False.elim⟩)
    rw [he']
    exact MeasurableSet.empty

/-- Antitone bounded-interval transforms have measurable weak lower thresholds. -/
theorem antitoneThresholds (em : ∀ P : Prop, P ∨ ¬ P)
    (hf : HasMeasurableCutSublevels f) (cap : C) (hRange : ∀ x, f x ∈ Icc 0 cap)
    (φ : C → C) (hφ : AntitoneOn φ (Icc 0 cap)) :
    HasMeasurableCutThresholds (fun x => φ (f x)) := by
  intro b
  exact downwardInterval em hf cap hRange (fun t => q b ≤ φ t)
    (fun hs ht hst hb => hb.trans (hφ hs ht hst))

/-- Monotone transforms use the complement of a downward ray; EM eliminates double negation. -/
theorem monotoneThresholds (em : ∀ P : Prop, P ∨ ¬ P)
    (hf : HasMeasurableCutSublevels f) (cap : C) (hRange : ∀ x, f x ∈ Icc 0 cap)
    (φ : C → C) (hφ : MonotoneOn φ (Icc 0 cap)) :
    HasMeasurableCutThresholds (fun x => φ (f x)) := by
  intro b
  let E : Set X := {x | ¬ q b ≤ φ (f x)}
  have hE : MeasurableSet E := downwardInterval em hf cap hRange (fun t => ¬ q b ≤ φ t)
    (fun hs ht hst hb hs' => hb (hs'.trans (hφ hs ht hst)))
  have he : {x | q b ≤ φ (f x)} = Eᶜ := by
    apply Set.ext
    intro x
    constructor
    · exact fun hx hn => hn hx
    · intro hx
      rcases em (q b ≤ φ (f x)) with hh | hh
      · exact hh
      · exact (hx hh).elim
  rw [he]
  exact hE.compl

end HasMeasurableCutSublevels
end PhiMeans.ChoiceFree
