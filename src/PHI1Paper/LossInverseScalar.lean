module

public import PHI1Paper.CutSupremum
public import PHI1Paper.LossGrowth
public import PHI1Paper.Native.ChoiceFreeCutConvexBalance
public import PHI1ACFree.CompactArgminCompactness

@[expose] public section

namespace PhiMeans.ChoiceFree
open Set BracketedReal PHI1ACFree.CompactAnalysis
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2000) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2000) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H

private theorem inverse_one_positive : HasPositiveLowerBound (1 : C) :=
  ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one

/-- The sublevel whose supremum is the inverse radius. -/
def cutLossSublevel (φ : C → C) (m : C) (t : C) : Prop := 0 ≤ t ∧ φ t ≤ m

theorem inverse_sublevel_nonempty {φ : C → C} (h0 : φ 0 = 0)
    {m : C} (hm : 0 ≤ m) : ∃ t, cutLossSublevel φ m t :=
  ⟨0,le_rfl,by rw [h0]; exact hm⟩

theorem inverse_sublevel_bounded (em : ∀ P : Prop, P ∨ ¬ P) {φ : C → C}
    (hc : HasNonnegativeCutChordConvexity φ) (h0 : φ 0 = 0)
    (hmono : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    (h1 : HasPositiveLowerBound (φ 1)) {m : C} (hm : 0 ≤ m) :
    ∃ B, ∀ t, cutLossSublevel φ m t → t ≤ B := by
  let a := cutRatio m (φ 1) h1
  have ha : 0 ≤ a := by
    apply le_of_cut_mul_le_mul_right h1
    rw [zero_mul,cutRatio_mul_cancel]
    exact hm
  let B := a+1
  have hB : 1 ≤ B := le_add_of_nonneg_left ha
  have hLoss : m+φ 1 ≤ φ B := by
    calc
      _ = B*φ 1 := by
        change _ = (a+1)*φ 1
        rw [add_mul,one_mul,show a*φ 1 = m from cutRatio_mul_cancel _ _ _]
      _ ≤ _ := cutLoss_linear_lower hc h0 hB
  refine ⟨B,fun t ht => ?_⟩
  rcases cut_le_total_of_em em t B with h | h
  · exact h
  · obtain ⟨e,he,hLower⟩ := h1
    have he' : m+q e ≤ m+φ 1 := BracketedReal.add_le_add le_rfl (ofBase_le_of_lower hLower)
    exact (cut_positive_gap_irrefl he (he'.trans (hLoss.trans
      ((hmono _ _ (inverse_one_positive.nonneg.trans hB) h).trans ht.2)))).elim

/-- The actual inverse cut, not an extracted existential preimage. -/
def cutLossInverse (em : ∀ P : Prop, P ∨ ¬ P) (φ : C → C)
    (hc : HasNonnegativeCutChordConvexity φ) (h0 : φ 0 = 0)
    (hmono : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    (h1 : HasPositiveLowerBound (φ 1)) (m : C) (hm : 0 ≤ m) : C :=
  cutSupOfBoundedEM em (cutLossSublevel φ m) (inverse_sublevel_nonempty h0 hm)
    (inverse_sublevel_bounded em hc h0 hmono h1 hm)

/-- Supremum approximation, entirely existential at a single accuracy. -/
private theorem inverse_near_sup (em : ∀ P : Prop, P ∨ ¬ P) {F : C → Prop}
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

/-- Two-sided local variation, obtained from the same convex secant bound
as the audited radial measurability proof. -/
private theorem inverse_local_modulus {φ : C → C}
    (hc : HasNonnegativeCutChordConvexity φ)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hm : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    (s : C) (hs : 0 ≤ s) {η : Q} (hη : 0 < η) :
    ∃ e : Q, 0 < e ∧ ∀ t, 0 ≤ t → cutDistanceData.dist s t ≤ q e →
      cutDistanceData.dist (φ s) (φ t) ≤ q η := by
  have hOneQ : (0 : Q) < 1 := ConstructiveRational.zero_lt_fraction_one
  have hOne : (0 : C) ≤ 1 := inverse_one_positive.nonneg
  let a := s+1
  let L := φ (a+1)
  have hsa : s ≤ a := le_add_of_nonneg_right hOne
  have hL : 0 ≤ L := hn _ (BracketedReal.add_nonneg (hs.trans hsa) hOne)
  obtain ⟨δ,hδ,hSmall⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance L hη
  refine ⟨min δ 1,lt_min hδ hOneQ,fun t ht hst => ?_⟩
  have hst₁ : cutDistanceData.dist s t ≤ 1 := hst.trans (ofBase_le_iff.mpr (min_le_right δ 1))
  have hta : t ≤ a := ((cutDistanceData_dist_le_iff hOne).mp hst₁).2
  have hstδ : cutDistanceData.dist s t ≤ q δ := hst.trans (ofBase_le_iff.mpr (min_le_left δ 1))
  exact (cutAbs_loss_sub_le_of_convex_domination hc hn hm hm
    (fun _ _ => le_rfl) ht hs hta hsa).trans
    ((mul_le_mul_of_nonneg_left hstδ hL).trans
      ((mul_le_mul_of_nonneg_right (le_cutAbs L) (ofBase_le_iff.mpr hδ.le)).trans hSmall))

/-- The constructed inverse is nonnegative and really attains the level.
Propositional EM is explicit; no choice of roots at countably many levels. -/
theorem cutLossInverse_spec (em : ∀ P : Prop, P ∨ ¬ P) (φ : C → C)
    (hc : HasNonnegativeCutChordConvexity φ) (h0 : φ 0 = 0)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hm : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    (h1 : HasPositiveLowerBound (φ 1)) (m : C) (hm0 : 0 ≤ m) :
    0 ≤ cutLossInverse em φ hc h0 hm h1 m hm0 ∧
      φ (cutLossInverse em φ hc h0 hm h1 m hm0) = m := by
  let r := cutLossInverse em φ hc h0 hm h1 m hm0
  have hSpec := cutSupOfBoundedEM_spec em (cutLossSublevel φ m)
    (inverse_sublevel_nonempty h0 hm0) (inverse_sublevel_bounded em hc h0 hm h1 hm0)
  have hr : 0 ≤ r := hSpec.1 0 ⟨le_rfl,by rw [h0]; exact hm0⟩
  refine ⟨hr,BracketedReal.le_antisymm ?_ ?_⟩
  · apply BracketedReal.le_of_forall_le_add_ofBase
    intro η hη
    obtain ⟨e,he,hMod⟩ := inverse_local_modulus hc hn hm r hr hη
    obtain ⟨t,ht,hNear⟩ := inverse_near_sup em hSpec.1 hSpec.2 he
    have he0 : (0 : C) ≤ q e := ofBase_le_iff.mpr he.le
    have hDist : cutDistanceData.dist r t ≤ q e := (cutDistanceData_dist_le_iff he0).mpr
      ⟨hNear,(hSpec.1 t ht).trans (le_add_of_nonneg_right he0)⟩
    have hLoss := ((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hη.le)).mp
      (hMod t ht.1 hDist)).1
    exact hLoss.trans (BracketedReal.add_le_add ht.2 le_rfl)
  · rcases em (m ≤ φ r) with h | h
    · exact h
    · obtain ⟨η,hη,hGap⟩ := exists_positive_cut_gap_of_not_le_of_em em h
      obtain ⟨e,he,hMod⟩ := inverse_local_modulus hc hn hm r hr hη
      have he0 : (0 : C) ≤ q e := ofBase_le_iff.mpr he.le
      have ht : 0 ≤ r+q e := BracketedReal.add_nonneg hr he0
      have hDist : cutDistanceData.dist r (r+q e) ≤ q e :=
        (cutDistanceData_dist_le_iff he0).mpr
          ⟨(le_add_of_nonneg_right he0).trans (le_add_of_nonneg_right he0),le_rfl⟩
      have hLoss := ((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hη.le)).mp
        (hMod _ ht hDist)).2.trans hGap
      exact (cut_positive_gap_irrefl he (hSpec.1 (r+q e) ⟨ht,hLoss⟩)).elim

/-- Strict increase implies uniqueness of the constructed inverse value. -/
theorem cutLoss_inverse_unique {φ : C → C}
    (hStrict : ∀ a b, 0 ≤ a → HasPositiveLowerBound (b-a) →
      HasPositiveLowerBound (φ b-φ a))
    {r t : C} (hr : 0 ≤ r) (ht : 0 ≤ t) (hEq : φ r = φ t) : r = t := by
  apply BracketedReal.le_antisymm
  · apply sub_nonpos.mp
    apply cut_le_zero_of_not_hasPositiveLowerBound
    intro hp
    have H := hStrict t r ht hp
    rw [hEq,sub_self] at H
    obtain ⟨e,he,hLower⟩ := H
    exact (not_le_of_gt he) (ofBase_le_iff.mp (ofBase_le_of_lower hLower))
  · apply sub_nonpos.mp
    apply cut_le_zero_of_not_hasPositiveLowerBound
    intro hp
    have H := hStrict r t hr hp
    rw [hEq,sub_self] at H
    obtain ⟨e,he,hLower⟩ := H
    exact (not_le_of_gt he) (ofBase_le_iff.mp (ofBase_le_of_lower hLower))

end PhiMeans.ChoiceFree
