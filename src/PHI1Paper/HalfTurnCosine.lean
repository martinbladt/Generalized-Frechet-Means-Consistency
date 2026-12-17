module

public import PHI1Paper.CosineContinuity
public import PHI1Paper.LossElementary
public import PHI1Paper.Native.ChoiceFreeCutRelationalSimple

@[expose] public section

/-! # The cosine inverse on the closed half-turn

The inverse is defined by a unique cut predicate. All comparisons of arbitrary
cuts that need excluded middle take it as an explicit proposition parameter.
No angle or polar representative is selected from a bare existence proof.
-/

namespace PhiMeans.ChoiceFree.CutEuclidean

open BracketedReal PHI1ACFree.CompactAnalysis

local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "V₃" => Point Q 3

private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

private theorem angular_half_positive : HasPositiveLowerBound (cutHalf : C) :=
  ofBase_hasPositiveLowerBound (natReciprocal_pos 1)

private theorem angular_positive_not_le_zero {a : C}
    (ha : HasPositiveLowerBound a) : ¬ a ≤ 0 := by
  obtain ⟨q,hq,hl⟩ := ha
  intro h
  exact (not_lt_of_ge hq.le) (h q hl)

/-- The midpoint of the exact half-turn has zero cosine. -/
theorem cutCos_half_pi_zero : cutCos (cutHalf*cutPi) = 0 := by
  have hsum : cutHalf*cutPi+cutHalf*cutPi=cutPi := cutHalf_mul_add_self _
  have harg : cutPi-cutHalf*cutPi=cutHalf*cutPi := by
    calc
      _ = (cutHalf*cutPi+cutHalf*cutPi)-cutHalf*cutPi := by rw [hsum]
      _ = _ := by ring
  have he := cutCos_cutPi_sub (cutHalf*cutPi)
  rw [harg] at he
  have hzero : cutCos (cutHalf*cutPi)+cutCos (cutHalf*cutPi)=0 :=
    (congrArg (fun z => z+cutCos (cutHalf*cutPi)) he).trans (neg_add_cancel _)
  calc
    _ = cutHalf*(cutCos (cutHalf*cutPi)+cutCos (cutHalf*cutPi)) := by
      rw [mul_add,cutHalf_mul_add_self]
    _ = _ := by rw [hzero,mul_zero]

/-- Sine is nonnegative on the exact closed half-turn. -/
theorem cutSin_nonnegative_closedHalfTurn (em : ∀ P : Prop, P ∨ ¬P)
    {t : C} (ht : 0 ≤ t) (ht' : t ≤ cutPi) : 0 ≤ cutSin t := by
  rcases em (t = 0) with hz | hn
  · rw [hz,cutSin_zero]
  rcases em (cutPi-t = 0) with hz | hn'
  · rw [← sub_eq_zero.mp hz,cutSin_cutPi]
  exact (cutSin_positive_before_cutPi
    (sphereScalar_positive_of_nonzero_of_em em ht hn)
    (sphereScalar_positive_of_nonzero_of_em em (sub_nonneg.mpr ht') hn')).nonneg

/-- A positive difference between angles gives a positive reversed cosine gap. -/
theorem cutCos_positiveGap_closedHalfTurn (em : ∀ P : Prop, P ∨ ¬P)
    {a b : C} (ha : 0 ≤ a) (hb : b ≤ cutPi)
    (hab : HasPositiveLowerBound (b-a)) :
    HasPositiveLowerBound (cutCos a-cutCos b) := by
  let m := cutHalf*a+cutHalf*b
  let r := cutHalf*(b-a)
  have hmr : m-r = a := calc
    _ = cutHalf*a+cutHalf*a := by dsimp [m,r]; ring
    _ = _ := cutHalf_mul_add_self _
  have hpr : m+r = b := calc
    _ = cutHalf*b+cutHalf*b := by dsimp [m,r]; ring
    _ = _ := cutHalf_mul_add_self _
  have hr := hasPositiveLowerBound_mul angular_half_positive hab
  have hrm : r ≤ m := sub_nonneg.mp (hmr.symm ▸ ha)
  have hm := hr.mono hrm
  have hrpi : r ≤ cutPi-m := by
    apply le_sub_iff_add_le.mpr
    rw [_root_.add_comm,hpr]
    exact hb
  have hmpi : m ≤ cutPi-r := le_sub_iff_add_le.mpr (hpr.trans_le hb)
  have hsm := cutSin_positive_before_cutPi hm (hr.mono hrpi)
  have hsr := cutSin_positive_before_cutPi hr (hm.mono hmpi)
  have hprod := hasPositiveLowerBound_mul hsm hsr
  have hid : cutCos a-cutCos b =
      cutSin m*cutSin r+cutSin m*cutSin r := by
    rw [← hmr,← hpr,sub_eq_add_neg m r,cutCos_add m (-r),cutCos_neg,cutSin_neg,cutCos_add m r]
    ring
  rw [hid]
  exact hprod.mono (le_add_of_nonneg_right hprod.nonneg)

/-- Cosine reverses the order on the closed half-turn. -/
theorem cutCos_antitone_closedHalfTurn (em : ∀ P : Prop, P ∨ ¬P)
    {a b : C} (ha : 0 ≤ a) (hb : b ≤ cutPi) (hab : a ≤ b) :
    cutCos b ≤ cutCos a := by
  rcases em (b-a = 0) with hz | hn
  · rw [sub_eq_zero.mp hz]
  exact sub_nonneg.mp (cutCos_positiveGap_closedHalfTurn em ha hb
    (sphereScalar_positive_of_nonzero_of_em em (sub_nonneg.mpr hab) hn)).nonneg

/-- The cosine comparison is equivalent to the reversed angle comparison. -/
theorem cutCos_order_closedHalfTurn (em : ∀ P : Prop, P ∨ ¬P)
    {a b : C} (ha : 0 ≤ a) (ha' : a ≤ cutPi)
    (hb : 0 ≤ b) (hb' : b ≤ cutPi) :
    a ≤ b ↔ cutCos b ≤ cutCos a := by
  constructor
  · exact cutCos_antitone_closedHalfTurn em ha hb'
  · intro hcos
    rcases cut_le_total_of_em em a b with h | h
    · exact h
    rcases em (a-b = 0) with hz | hn
    · exact (sub_eq_zero.mp hz).le
    have hp := cutCos_positiveGap_closedHalfTurn em hb ha'
      (sphereScalar_positive_of_nonzero_of_em em (sub_nonneg.mpr h) hn)
    exact (angular_positive_not_le_zero hp (sub_nonpos.mpr hcos)).elim

/-- Cosine is injective on the closed half-turn, including both endpoints. -/
theorem cutCos_injective_closedHalfTurn (em : ∀ P : Prop, P ∨ ¬P)
    {a b : C} (ha : 0 ≤ a) (ha' : a ≤ cutPi)
    (hb : 0 ≤ b) (hb' : b ≤ cutPi) (h : cutCos a = cutCos b) : a = b :=
  BracketedReal.le_antisymm
    ((cutCos_order_closedHalfTurn em ha ha' hb hb').mpr h.ge)
    ((cutCos_order_closedHalfTurn em hb hb' ha ha').mpr h.le)

/-- Every value in the closed cosine range has a half-turn angle. -/
theorem exists_cutCos_closedHalfTurn (em : ∀ P : Prop, P ∨ ¬P)
    (u : C) (hu : cutAbs u ≤ 1) :
    ∃ a : C, 0 ≤ a ∧ a ≤ cutPi ∧ cutCos a = u := by
  exact exists_cutCos_closedHalfTurn_of_intermediateValue em u hu

/-- Unique half-turn cosine preimage, the specification used by the distance. -/
theorem existsUnique_cutCos_closedHalfTurn (em : ∀ P : Prop, P ∨ ¬P)
    (u : C) (hu : cutAbs u ≤ 1) :
    ∃! a : C, 0 ≤ a ∧ a ≤ cutPi ∧ cutCos a = u := by
  obtain ⟨a,ha,ha',hc⟩ := exists_cutCos_closedHalfTurn em u hu
  refine ⟨a,⟨ha,ha',hc⟩,?_⟩
  rintro b ⟨hb,hb',hbc⟩
  exact cutCos_injective_closedHalfTurn em hb hb' ha ha' (hbc.trans hc.symm)

/-- The inverse cosine is realized directly as a unique cut. -/
def cutClosedAcos (em : ∀ P : Prop, P ∨ ¬P) (u : C) (hu : cutAbs u ≤ 1) : C :=
  cutOfUniqueValue (fun a => 0 ≤ a ∧ a ≤ cutPi ∧ cutCos a = u)
    (existsUnique_cutCos_closedHalfTurn em u hu)

theorem cutClosedAcos_spec (em : ∀ P : Prop, P ∨ ¬P) (u : C) (hu : cutAbs u ≤ 1) :
    0 ≤ cutClosedAcos em u hu ∧ cutClosedAcos em u hu ≤ cutPi ∧
      cutCos (cutClosedAcos em u hu) = u := by
  obtain ⟨a,ha,ha',hc⟩ := exists_cutCos_closedHalfTurn em u hu
  have he : cutClosedAcos em u hu = a := cutOfUniqueValue_eq _ _ ⟨ha,ha',hc⟩
  rw [he]
  exact ⟨ha,ha',hc⟩

theorem cutClosedAcos_eq (em : ∀ P : Prop, P ∨ ¬P)
    (u : C) (hu : cutAbs u ≤ 1) {a : C}
    (ha : 0 ≤ a) (ha' : a ≤ cutPi) (hc : cutCos a = u) :
    cutClosedAcos em u hu = a :=
  cutOfUniqueValue_eq _ _ ⟨ha,ha',hc⟩

end PhiMeans.ChoiceFree.CutEuclidean
