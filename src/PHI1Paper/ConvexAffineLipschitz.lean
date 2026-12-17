module

public import PHI1Paper.LossLocalLipschitz
public import PHI1Paper.AdmissibleLoss
public import PHI1ACFree.CompactMinimum

@[expose] public section

/-! # A convex nonnegative loss bounded above by an affine function is Lipschitz -/
namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal PHI1ACFree.CompactAnalysis
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

theorem affine_one_positive : HasPositiveLowerBound (1 : C) :=
  ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one

theorem affine_abs_nonnegative {x : C} (hx : 0 ≤ x) : cutAbs x=x := by
  rw [cutAbs,posPart_of_nonneg hx,posPart_of_nonpos (neg_nonpos.mpr hx),_root_.add_zero]

theorem convex_secant_le_of_affine_bound {φ : C → C} (hφ : AdmissibleLoss φ)
    {L B : C} (hL : 0 ≤ L) (hBound : ∀ t, 0 ≤ t → φ t ≤ L*t+B)
    {s t : C} (hs : 0 ≤ s) (hGap : HasPositiveLowerBound (t-s)) :
    cutSecantSlope φ s t hGap ≤ L := by
  let S := cutSecantSlope φ s t hGap
  apply sub_nonpos.mp
  apply cut_le_zero_of_not_hasPositiveLowerBound
  intro hS
  have ht : 0 ≤ t := hs.trans (sub_nonneg.mp hGap.nonneg)
  let A := posPart (B+S*s)
  let u := t+1+cutRatio (A+1) (S-L) hS
  have hA1 : HasPositiveLowerBound (A+1) :=
    affine_one_positive.mono (le_add_of_nonneg_left (posPart_nonneg _))
  have hRatio : 0 ≤ cutRatio (A+1) (S-L) hS := (cutRatio_positive hA1 hS).nonneg
  have htu : t ≤ u := (le_add_of_nonneg_right affine_one_positive.nonneg).trans
    (le_add_of_nonneg_right hRatio)
  have hu : 0 ≤ u := ht.trans htu
  have hWide : HasPositiveLowerBound (u-s) := hGap.mono (sub_le_sub_right htu s)
  have hSec := hφ.convex.hasMonotoneCutSecants.right s t u hs htu hGap hWide
  have H := mul_le_mul_of_nonneg_right hSec hWide.nonneg
  rw [cutSecantSlope_mul] at H
  have hUpper : S*(u-s) ≤ L*u+B := H.trans
    ((sub_le_self (φ u) (hφ.nonnegative s hs)).trans (hBound u hu))
  have hUpper' : (S-L)*u ≤ A := by
    have H' := BracketedReal.add_le_add hUpper (le_rfl : S*s-L*u ≤ S*s-L*u)
    exact (show (S-L)*u = S*(u-s)+(S*s-L*u) by ring).trans_le
      ((H'.trans_eq (by ring)).trans (le_posPart (B+S*s)))
  have hLower : A+1 ≤ (S-L)*u := by
    calc
      A+1 ≤ (S-L)*(t+1)+(A+1) := le_add_of_nonneg_left
        (mul_nonneg hS.nonneg (_root_.add_nonneg ht affine_one_positive.nonneg))
      _ = (S-L)*(t+1)+cutRatio (A+1) (S-L) hS*(S-L) := by rw [cutRatio_mul_cancel]
      _ = (S-L)*u := by dsimp [u]; ring
  have hOne : (1 : C) ≤ 0 := by
    have H' := sub_le_sub_right (hLower.trans hUpper') A
    exact (show 1=(A+1)-A by ring).trans_le (H'.trans_eq (sub_self A))
  exact (not_le_of_gt ConstructiveRational.zero_lt_fraction_one) (ofBase_le_iff.mp hOne)

theorem convex_increment_le_of_affine_bound (em : ∀ P : Prop, P ∨ ¬ P)
    {φ : C → C} (hφ : AdmissibleLoss φ) {L B : C} (hL : 0 ≤ L)
    (hBound : ∀ t, 0 ≤ t → φ t ≤ L*t+B)
    {s t : C} (hs : 0 ≤ s) (hst : s ≤ t) : φ t-φ s ≤ L*(t-s) := by
  rcases em (HasPositiveLowerBound (t-s)) with hGap | hGap
  · have H := mul_le_mul_of_nonneg_right (convex_secant_le_of_affine_bound hφ hL hBound hs hGap)
      hGap.nonneg
    rwa [cutSecantSlope_mul] at H
  · have hEq : t=s := BracketedReal.le_antisymm
      (sub_nonpos.mp (cut_le_zero_of_not_hasPositiveLowerBound hGap)) hst
    rw [hEq,sub_self,sub_self,mul_zero]

/-- The conclusion uses the same slope L as the affine upper bound;
its intercept imposes no extra Lipschitz loss. -/
theorem convex_globalLipschitz_of_affine_bound (em : ∀ P : Prop, P ∨ ¬ P)
    {φ : C → C} (hφ : AdmissibleLoss φ) {L B : C} (hL : 0 ≤ L)
    (hBound : ∀ t, 0 ≤ t → φ t ≤ L*t+B) :
    ∀ s t : C, 0 ≤ s → 0 ≤ t →
      cutDistanceData.dist (φ s) (φ t) ≤ L*cutDistanceData.dist s t := by
  have hOrdered (s t : C) (hs : 0 ≤ s) (hst : s ≤ t) :
      cutDistanceData.dist (φ s) (φ t) ≤ L*cutDistanceData.dist s t := by
    rw [cutDistanceData.symmetric (φ s) (φ t),cutDistanceData.symmetric s t]
    change cutAbs (φ t-φ s) ≤ L*cutAbs (t-s)
    rw [affine_abs_nonnegative (sub_nonneg.mpr (hφ.monotone em s t hs hst)),
      affine_abs_nonnegative (sub_nonneg.mpr hst)]
    exact convex_increment_le_of_affine_bound em hφ hL hBound hs hst
  intro s t hs ht
  rcases cut_le_total_of_em em s t with hst | hts
  · exact hOrdered s t hs hst
  · rw [cutDistanceData.symmetric (φ s) (φ t),cutDistanceData.symmetric s t]
    exact hOrdered t s ht hts

end PhiMeans.ChoiceFree.PHI1
