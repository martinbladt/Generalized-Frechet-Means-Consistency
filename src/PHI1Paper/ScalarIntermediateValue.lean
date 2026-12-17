module

public import PHI1Paper.CutSupremum
public import PHI1ACFree.Native.ChoiceFreeCutAdditiveLinear
public import PHI1ACFree.Native.ChoiceFreeSimpleIntegralBounds
public import PHI1ACFree.CompactMinimum

@[expose] public section

/-! A scalar intermediate value theorem on a closed CutReal interval.
The supremum is a cut predicate. All nearby points are used existentially,
so neither a bisection sequence nor a point selector is required. -/
namespace PhiMeans.ChoiceFree

open Set BracketedReal PHI1ACFree.CompactAnalysis
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := PHI1ACFree.CutScalars.orderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

/-- Explicit EM gives a positive rational witness for a nonzero nonnegative cut. -/
theorem sphereScalar_positive_of_nonzero_of_em
    (em : ∀ P : Prop, P ∨ ¬P) {z : C} (hz : 0 ≤ z) (hne : z ≠ 0) :
    HasPositiveLowerBound z := by
  rcases em (HasPositiveLowerBound z) with h | h
  · exact h
  · exact (hne (BracketedReal.le_antisymm
      (PHI1ACFree.CutScalars.nonpos_of_no_positive_lower h) hz)).elim

/-- Single-accuracy approximation to a supremum, with no chosen family. -/
theorem cutSup_near_of_em (em : ∀ P : Prop, P ∨ ¬ P) {F : C → Prop}
    {r : C} (hub : ∀ t, F t → t ≤ r)
    (hlub : ∀ b, (∀ t, F t → t ≤ b) → r ≤ b)
    {e : Q} (he : 0 < e) : ∃ t, F t ∧ r ≤ t+q e := by
  rcases em (∃ t, F t ∧ r ≤ t+q e) with h | h
  · exact h
  · have hsmall : r ≤ r-q e := hlub _ (fun t ht => by
      apply le_sub_iff_add_le.mpr
      exact FiniteMeasurablePartition.cut_le_of_not_ge (fun hh => h ⟨t,ht,hh⟩))
    have hbad : r+q e ≤ r := by
      have H := BracketedReal.add_le_add hsmall (le_rfl : q e ≤ q e)
      simpa only [sub_add_cancel] using H
    exact (cut_positive_gap_irrefl he hbad).elim

/-- Intermediate values from actual pointwise continuity on a closed interval.
The domain endpoints and desired value may be arbitrary cuts. -/
theorem cutScalar_intermediateValue_of_localModulus
    (em : ∀ P : Prop, P ∨ ¬ P) (f : C → C) (a b v : C)
    (hab : a ≤ b) (hfa : f a ≤ v) (hfb : v ≤ f b)
    (hLocal : ∀ r, a ≤ r → r ≤ b → ∀ η : Q, 0 < η →
      ∃ δ : Q, 0 < δ ∧ ∀ t, a ≤ t → t ≤ b →
        cutDistanceData.dist r t ≤ q δ → cutDistanceData.dist (f r) (f t) ≤ q η) :
    ∃ r : C, a ≤ r ∧ r ≤ b ∧ f r = v := by
  let F (t : C) : Prop := a ≤ t ∧ t ≤ b ∧ f t ≤ v
  have hne : ∃ t, F t := ⟨a,le_rfl,hab,hfa⟩
  have hb : ∃ B, ∀ t, F t → t ≤ B := ⟨b,fun _ ht => ht.2.1⟩
  let r := cutSupOfBoundedEM em F hne hb
  have hs := cutSupOfBoundedEM_spec em F hne hb
  have har : a ≤ r := hs.1 a ⟨le_rfl,hab,hfa⟩
  have hrb : r ≤ b := hs.2 b (fun _ ht => ht.2.1)
  refine ⟨r,har,hrb,BracketedReal.le_antisymm ?_ ?_⟩
  · apply BracketedReal.le_of_forall_le_add_ofBase
    intro η hη
    obtain ⟨e,he,hMod⟩ := hLocal r har hrb η hη
    obtain ⟨t,ht,hNear⟩ := cutSup_near_of_em em hs.1 hs.2 he
    have he0 : (0 : C) ≤ q e := ofBase_le_iff.mpr he.le
    have hd : cutDistanceData.dist r t ≤ q e :=
      (cutDistanceData_dist_le_iff he0).mpr
        ⟨hNear,(hs.1 t ht).trans (le_add_of_nonneg_right he0)⟩
    exact ((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hη.le)).mp
      (hMod t ht.1 ht.2.1 hd)).1.trans (BracketedReal.add_le_add ht.2.2 le_rfl)
  · rcases em (v ≤ f r) with h | h
    · exact h
    · obtain ⟨η,hη,hGap⟩ := exists_positive_cut_gap_of_not_le_of_em em h
      obtain ⟨δ,hδ,hMod⟩ := hLocal r har hrb η hη
      have hNot : ¬ b ≤ r := by
        intro hbr
        have he : r = b := BracketedReal.le_antisymm hrb hbr
        exact h (he.symm ▸ hfb)
      obtain ⟨κ,hκ,hRoom⟩ := exists_positive_cut_gap_of_not_le_of_em em hNot
      let e := min δ κ
      have he : 0 < e := lt_min hδ hκ
      have he0 : (0 : C) ≤ q e := ofBase_le_iff.mpr he.le
      have ha : a ≤ r+q e := har.trans (le_add_of_nonneg_right he0)
      have hb' : r+q e ≤ b :=
        (BracketedReal.add_le_add le_rfl (ofBase_le_iff.mpr (min_le_right δ κ))).trans hRoom
      have hd : cutDistanceData.dist r (r+q e) ≤ q δ :=
        ((cutDistanceData_dist_le_iff he0).mpr
          ⟨(le_add_of_nonneg_right he0).trans (le_add_of_nonneg_right he0),le_rfl⟩).trans
          (ofBase_le_iff.mpr (min_le_left δ κ))
      have hf : f (r+q e) ≤ v :=
        ((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hη.le)).mp
          (hMod _ ha hb' hd)).2.trans hGap
      exact (cut_positive_gap_irrefl he (hs.1 (r+q e) ⟨ha,hb',hf⟩)).elim

end PhiMeans.ChoiceFree
