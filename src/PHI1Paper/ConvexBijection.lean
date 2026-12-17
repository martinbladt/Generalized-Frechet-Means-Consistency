module

public import PHI1Paper.Population
public import PHI1Paper.BorelDistanceTools

@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral PHI1ACFree.CompactAnalysis
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2000) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2000) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H

private theorem convexBij_positive_ne_zero {a : C} (ha : HasPositiveLowerBound a) : a ≠ 0 := by
  intro hz
  obtain ⟨r,hr,hl⟩ := ha
  have H := ofBase_le_of_lower hl
  rw [hz] at H
  exact (not_le_of_gt hr) (ofBase_le_iff.mp H)

/-- Nonnegative convexity, a zero at the origin and injectivity give
the native strict-increase condition. -/
theorem admissible_of_convex_zero_injective (em : ∀ P : Prop, P ∨ ¬ P)
    {φ : C → C} (hc : HasNonnegativeCutChordConvexity φ) (hz : φ 0 = 0)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t) (hi : Set.InjOn φ {t : C | 0 ≤ t}) :
    AdmissibleLoss φ := by
  refine ⟨hc,hz,hn,?_⟩
  intro a b ha hab
  have hle : a ≤ b := sub_nonneg.mp hab.nonneg
  have hb : 0 ≤ b := ha.trans hle
  have hm := cutLoss_monotone_of_convex_zero_of_em hc hz hn em a b ha hle
  apply hasPositiveLowerBound_of_nonzero_of_em em (sub_nonneg.mpr hm)
  intro he
  have heq : b = a := hi hb ha (sub_eq_zero.mp he)
  exact convexBij_positive_ne_zero hab (by rw [heq,sub_self])

/-- A bijective nonnegative convex function has its zero at the origin.
Shift at an arbitrary zero, construct the inverse of that shifted admissible
loss by its lower cut, then use injectivity. No family of witnesses is chosen. -/
theorem convex_bijective_nonnegative_zero (em : ∀ P : Prop, P ∨ ¬ P)
    {φ : C → C} (hc : HasNonnegativeCutChordConvexity φ)
    (hb : Set.BijOn φ {t : C | 0 ≤ t} {t : C | 0 ≤ t}) : φ 0 = 0 := by
  have hzero_image : (0 : C) ∈ φ '' {t : C | 0 ≤ t} := hb.surjOn (show (0 : C) ≤ 0 from le_rfl)
  obtain ⟨a,ha,hza⟩ := hzero_image
  let ψ : C → C := fun t => φ (a+t)
  have hcψ : HasNonnegativeCutChordConvexity ψ := by
    intro x y t hx hy ht ht1
    have H := hc (a+x) (a+y) t (_root_.add_nonneg ha hx) (_root_.add_nonneg ha hy) ht ht1
    have he : (1-t)*(a+x)+t*(a+y) = a+((1-t)*x+t*y) := by ring
    rw [he] at H
    exact H
  have hzψ : ψ 0 = 0 := by simpa only [ψ,_root_.add_zero] using hza
  have hnψ : ∀ t, 0 ≤ t → 0 ≤ ψ t := fun t ht => hb.mapsTo (_root_.add_nonneg ha ht)
  have hiψ : Set.InjOn ψ {t : C | 0 ≤ t} := by
    intro x hx y hy he
    have hax : (0 : C) ≤ a+x := _root_.add_nonneg ha hx
    have hay : (0 : C) ≤ a+y := _root_.add_nonneg ha hy
    have H : a+x = a+y := hb.injOn hax hay he
    exact add_left_cancel H
  have hψ := admissible_of_convex_zero_injective em hcψ hzψ hnψ hiψ
  obtain ⟨t,ht,he⟩ := hψ.surjectiveNonnegative em (φ 0) (hb.mapsTo (show (0 : C) ≤ 0 from le_rfl))
  have ha0 : a+t = 0 := hb.injOn (_root_.add_nonneg ha ht) (show (0 : C) ≤ 0 from le_rfl) he
  have haZero : a = 0 := BracketedReal.le_antisymm
    ((le_add_of_nonneg_right ht).trans_eq ha0) ha
  simpa only [haZero] using hza

/-- Exact correspondence with the article's original definition of Phi:
convex bijections of the nonnegative real ray, with no supplied monotonicity,
normalization or unboundedness assumptions. -/
theorem admissible_iff_convex_bijective_nonnegative
    (em : ∀ P : Prop, P ∨ ¬ P) (φ : C → C) :
    AdmissibleLoss φ ↔ HasNonnegativeCutChordConvexity φ ∧ Set.BijOn φ {t : C | 0 ≤ t} {t : C | 0 ≤ t} := by
  constructor
  · intro hφ
    refine ⟨hφ.convex,?_,?_,?_⟩
    · exact fun _ ht => hφ.nonnegative _ ht
    · intro a ha b hb he
      exact hφ.injectiveNonnegative ha hb he
    · intro m hm
      exact hφ.surjectiveNonnegative em m hm
  · rintro ⟨hc,hb⟩
    exact admissible_of_convex_zero_injective em hc
      (convex_bijective_nonnegative_zero em hc hb) (fun _ ht => hb.mapsTo ht) hb.injOn

end PhiMeans.ChoiceFree.PHI1
