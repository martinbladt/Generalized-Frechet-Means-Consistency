module

public import PHI1Paper.CutSupremum

@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := PHI1ACFree.CutScalars.orderedRing

/-- Embed a finite real into the extended lower-cut representation. -/
def finiteLowerCut (a : C) : Set Q := {r | a.lower r}

/-- Actual extended infimum, including +infinity for the empty family and
-infinity for a family without a finite lower bound. -/
def extendedInfimum (S : Set C) : Set Q :=
  {r | ∃ s : Q, r < s ∧ ∀ x ∈ S, q s ≤ x}

/-- Actual extended supremum. The empty-family value is -infinity. -/
def extendedSupremum (S : Set C) : Set Q :=
  {r | ∃ x ∈ S, x.lower r}

theorem extendedInfimum_downward {S : Set C} {a b : Q}
    (hab : a ≤ b) (hb : b ∈ extendedInfimum S) : a ∈ extendedInfimum S := by
  obtain ⟨s,hs,hS⟩ := hb
  exact ⟨s,hab.trans_lt hs,hS⟩

theorem extendedInfimum_rounded {S : Set C} {a : Q}
    (ha : a ∈ extendedInfimum S) : ∃ b : Q, a < b ∧ b ∈ extendedInfimum S := by
  obtain ⟨s,hs,hS⟩ := ha
  obtain ⟨b,hab,hbs⟩ := exists_between hs
  exact ⟨b,hab,s,hbs,hS⟩

theorem extendedSupremum_downward {S : Set C} {a b : Q}
    (hab : a ≤ b) (hb : b ∈ extendedSupremum S) : a ∈ extendedSupremum S := by
  obtain ⟨x,hx,hb⟩ := hb
  exact ⟨x,hx,x.downward hab hb⟩

theorem extendedSupremum_rounded {S : Set C} {a : Q}
    (ha : a ∈ extendedSupremum S) : ∃ b : Q, a < b ∧ b ∈ extendedSupremum S := by
  obtain ⟨x,hx,ha⟩ := ha
  obtain ⟨b,hab,hb⟩ := x.rounded ha
  exact ⟨b,hab,x,hx,hb⟩

theorem extendedInfimum_empty : extendedInfimum (∅ : Set C) = univ := by
  apply Set.ext
  intro r
  constructor
  · intro _; trivial
  · intro _
    exact ⟨r+1,lt_add_of_pos_right r ConstructiveRational.zero_lt_fraction_one,
      fun _ h => h.elim⟩

theorem extendedSupremum_empty : extendedSupremum (∅ : Set C) = ∅ := by
  apply Set.ext
  intro r
  constructor
  · rintro ⟨x,hx,_⟩; exact hx
  · intro h; exact h.elim

theorem extendedInfimum_subset_of_mem {S : Set C} {x : C} (hx : x ∈ S) :
    extendedInfimum S ⊆ finiteLowerCut x := by
  intro r hr
  obtain ⟨s,hrs,hS⟩ := hr
  exact hS x hx r hrs

/-- The extended infimum has exactly the common finite lower bounds.
This also fixes its interpretation when the family is empty. -/
theorem finiteLowerCut_subset_extendedInfimum_iff (S : Set C) (a : C) :
    finiteLowerCut a ⊆ extendedInfimum S ↔ ∀ x ∈ S, a ≤ x := by
  constructor
  · intro h x hx r hr
    exact extendedInfimum_subset_of_mem hx (h hr)
  · intro h r hr
    obtain ⟨s,hrs,hs⟩ := a.rounded hr
    exact ⟨s,hrs,fun x hx => (ofBase_le_of_lower hs).trans (h x hx)⟩

/-- The extended supremum has exactly the common finite upper bounds. -/
theorem extendedSupremum_subset_finiteLowerCut_iff (S : Set C) (a : C) :
    extendedSupremum S ⊆ finiteLowerCut a ↔ ∀ x ∈ S, x ≤ a := by
  constructor
  · intro h x hx r hr
    exact h ⟨x,hx,hr⟩
  · rintro h r ⟨x,hx,hr⟩
    exact h x hx r hr

/-- Strict positivity of the actual extended infimum is equivalent to
one positive rational uniform lower bound, including the empty family. -/
theorem zero_mem_extendedInfimum_iff (S : Set C) :
    (0 : Q) ∈ extendedInfimum S ↔ ∃ δ : Q, 0 < δ ∧ ∀ x ∈ S, q δ ≤ x := Iff.rfl

/-- An attained or otherwise supplied finite GLB represents the actual
extended infimum. This identification itself uses no excluded middle. -/
theorem extendedInfimum_eq_finiteLowerCut_of_isGLB {S : Set C} {a : C}
    (h : IsGLB S a) : extendedInfimum S = finiteLowerCut a := by
  apply Set.ext
  intro r
  constructor
  · rintro ⟨s,hrs,hs⟩
    exact h.2 hs r hrs
  · intro hr
    exact (finiteLowerCut_subset_extendedInfimum_iff S a).mpr h.1 hr

/-- A finite LUB represents the actual extended supremum. EM is needed
only to turn failure of a lower-cut witness into a common rational bound. -/
theorem extendedSupremum_eq_finiteLowerCut_of_isLUB
    (em : ∀ P : Prop, P ∨ ¬ P) {S : Set C} {a : C} (h : IsLUB S a) :
    extendedSupremum S = finiteLowerCut a := by
  apply Set.ext
  intro r
  constructor
  · intro hr
    exact (extendedSupremum_subset_finiteLowerCut_iff S a).mpr h.1 hr
  · intro hr
    rcases em (∃ x ∈ S, x.lower r) with hw | hn
    · exact hw
    · have hBound : ∀ x ∈ S, x ≤ q r := fun x hx =>
        le_ofBase_of_not_lower (fun hxr => hn ⟨x,hx,hxr⟩)
      exact (lt_irrefl r (h.2 hBound r hr)).elim

/-- Nested infimum of extended lower cuts, expressed by its finite lower
bounds. Each member can itself be +infinity. -/
def extendedInfimumFamily {I : Type u} (L : I → Set Q) : Set Q :=
  {r | ∃ s : Q, r < s ∧ ∀ i, finiteLowerCut (q s) ⊆ L i}

/-- Flattening nested infima agrees with their actual lower cuts. -/
theorem extendedInfimumFamily_eq_flat {I : Type u} (S : I → Set C) :
    extendedInfimumFamily (fun i => extendedInfimum (S i)) =
      extendedInfimum {x | ∃ i, x ∈ S i} := by
  apply Set.ext
  intro r
  constructor
  · rintro ⟨s,hrs,hs⟩
    refine ⟨s,hrs,fun x hx => ?_⟩
    obtain ⟨i,hi⟩ := hx
    exact (finiteLowerCut_subset_extendedInfimum_iff (S i) (q s)).mp (hs i) x hi
  · rintro ⟨s,hrs,hs⟩
    exact ⟨s,hrs,fun i => (finiteLowerCut_subset_extendedInfimum_iff (S i) (q s)).mpr
      (fun x hx => hs x ⟨i,hx⟩)⟩

/-- Translating the objective by a finite minimum translates all lower
bounds by that same value. This is the infimum-minus-minimum convention. -/
theorem finiteLowerCut_subset_extendedInfimum_sub_iff (S : Set C) (a b : C) :
    finiteLowerCut a ⊆ extendedInfimum ((fun x => x-b) '' S) ↔
      ∀ x ∈ S, a+b ≤ x := by
  rw [finiteLowerCut_subset_extendedInfimum_iff]
  constructor
  · intro h x hx
    exact (le_sub_iff_add_le).mp (h (x-b) ⟨x,hx,rfl⟩)
  · rintro h t ⟨x,hx,rfl⟩
    exact (le_sub_iff_add_le).mpr (h x hx)

end PhiMeans.ChoiceFree.PHI1
