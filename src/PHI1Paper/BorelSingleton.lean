module

public import PHI1ACFree.CutScalars
public import PHI1ACFree.Native.ChoiceFreeCutExtendedEquivariance

@[expose] public section

/-! Singletons in the actual native metric Borel sigma algebra. The proof
uses the positive rational lower witness of a nonzero distance, rather
than a choice-dependent metric-space instance or a countable base. -/

namespace PhiMeans.ChoiceFree

open Set BracketedReal
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

theorem cutBorel_measurable_singleton {X : Type*} (d : DistanceData C X)
    (em : ∀ P : Prop, P ∨ ¬P) (z : X) :
    letI : MeasurableSpace X := cutBorelSpace d
    MeasurableSet ({z} : Set X) := by
  letI : MeasurableSpace X := cutBorelSpace d
  have ho : @IsOpen X (cutDistanceTopology d) ({z} : Set X)ᶜ := by
    intro x hx
    have hn : d.dist x z ≠ 0 := fun h => hx ((d.eq_zero_iff x z).mp h)
    have hp : HasPositiveLowerBound (d.dist x z) :=
      PHI1ACFree.CutScalars.positive_lower_of_pos em
        (lt_of_le_of_ne (d.nonnegative x z) (Ne.symm hn))
    obtain ⟨r, hr, hLower⟩ := hp
    refine ⟨r, hr, fun y hxy hy => ?_⟩
    change y = z at hy
    subst y
    exact (lt_irrefl r) (hxy r hLower)
  have hm : MeasurableSet (({z} : Set X)ᶜ) :=
    MeasurableSpace.GenerateMeasurable.basic _ ho
  have he : (({z} : Set X)ᶜ)ᶜ = {z} := by
    apply Set.ext
    intro x
    constructor
    · intro h
      exact (em (x ∈ ({z} : Set X))).elim id (fun hn => (h hn).elim)
    · intro h hn
      exact hn h
  exact he ▸ hm.compl

end PhiMeans.ChoiceFree
