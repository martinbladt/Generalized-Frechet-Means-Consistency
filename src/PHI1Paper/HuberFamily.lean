module

public import PHI1Paper.IncrementMoments
public import PHI1Paper.CutIntervalCompactness

@[expose] public section

/-! # The compact Huber loss family, with no moment requirement

Admissibility, continuity in the parameter, compactness of the entire
parameter family, and the actual centred moment condition are all proved
for the explicit Huber formula. No regularity of that family is supplied.
-/
namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

private theorem abs_nonnegative {t : C} (ht : 0 ≤ t) : cutAbs t = t := by
  rw [cutAbs,posPart_of_nonneg ht,posPart_of_nonpos (neg_nonpos.mpr ht),_root_.add_zero]

private theorem square_nonnegative (em : ∀ P : Prop, P ∨ ¬ P) (t : C) : 0 ≤ t*t := by
  rcases cut_le_total_of_em em 0 t with ht | ht
  · exact mul_nonneg ht ht
  · exact (mul_nonneg (neg_nonneg.mpr ht) (neg_nonneg.mpr ht)).trans_eq (by ring)

def huberSlope (κ t : C) : C := κ-posPart (κ-t)

theorem huberSlope_below {κ t : C} (h : t ≤ κ) : huberSlope κ t = t := by
  rw [huberSlope,posPart_of_nonneg (sub_nonneg.mpr h)]
  abel

theorem huberSlope_above {κ t : C} (h : κ ≤ t) : huberSlope κ t = κ := by
  rw [huberSlope,posPart_of_nonpos (sub_nonpos.mpr h),sub_zero]

/-- Every Huber value is above the line with the actual clipped slope at x. -/
theorem huberLoss_support (em : ∀ P : Prop, P ∨ ¬ P) (κ x y : C) :
    huberLoss κ x+huberSlope κ x*(y-x) ≤ huberLoss κ y := by
  rcases cut_le_total_of_em em x κ with hx | hx
  · rw [huberLoss_quadratic hx,huberSlope_below hx]
    rcases cut_le_total_of_em em y κ with hy | hy
    · rw [huberLoss_quadratic hy]
      apply sub_nonneg.mp
      have H := mul_nonneg cutHalf_nonnegative (square_nonnegative em (y-x))
      calc
        0 ≤ cutHalf*((y-x)*(y-x)) := H
        _ = cutHalf*(y*y)-(cutHalf*(x*x)+x*(y-x)) := by
          calc
            _ = cutHalf*(y*y)-(cutHalf*(x*x)+x*(y-x))+
                (1-(cutHalf+cutHalf))*(x*y-x*x) := by ring
            _ = _ := by rw [cutHalf_add_self,sub_self,zero_mul,_root_.add_zero]
    · rw [huberLoss_linear hy]
      apply sub_nonneg.mp
      have H := _root_.add_nonneg
        (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))
        (mul_nonneg cutHalf_nonnegative (square_nonnegative em (κ-x)))
      calc
        0 ≤ (κ-x)*(y-κ)+cutHalf*((κ-x)*(κ-x)) := H
        _ = κ*y-cutHalf*(κ*κ)-(cutHalf*(x*x)+x*(y-x)) := by
          calc
            _ = κ*y-cutHalf*(κ*κ)-(cutHalf*(x*x)+x*(y-x))+
                ((cutHalf+cutHalf)-1)*(κ*κ-κ*x+x*x) := by ring
            _ = _ := by rw [cutHalf_add_self,sub_self,zero_mul,_root_.add_zero]
  · rw [huberLoss_linear hx,huberSlope_above hx]
    rcases cut_le_total_of_em em y κ with hy | hy
    · rw [huberLoss_quadratic hy]
      apply sub_nonneg.mp
      have H := mul_nonneg cutHalf_nonnegative (square_nonnegative em (κ-y))
      calc
        0 ≤ cutHalf*((κ-y)*(κ-y)) := H
        _ = cutHalf*(y*y)-(κ*x-cutHalf*(κ*κ)+κ*(y-x)) := by
          calc
            _ = cutHalf*(y*y)-(κ*x-cutHalf*(κ*κ)+κ*(y-x))+
                (1-(cutHalf+cutHalf))*(κ*y) := by ring
            _ = _ := by rw [cutHalf_add_self,sub_self,zero_mul,_root_.add_zero]
    · rw [huberLoss_linear hy]
      exact le_of_eq (by ring)

theorem huberLoss_convex (em : ∀ P : Prop, P ∨ ¬ P) (κ : C) :
    HasNonnegativeCutChordConvexity (huberLoss κ) := by
  intro a b t _ _ ht ht1
  let x := (1-t)*a+t*b
  have hA := mul_le_mul_of_nonneg_left (huberLoss_support em κ x a) (sub_nonneg.mpr ht1)
  have hB := mul_le_mul_of_nonneg_left (huberLoss_support em κ x b) ht
  exact (show huberLoss κ x =
    (1-t)*(huberLoss κ x+huberSlope κ x*(a-x))+
    t*(huberLoss κ x+huberSlope κ x*(b-x)) by dsimp [x]; ring).trans_le
    (BracketedReal.add_le_add hA hB)

theorem huberSlope_positive (em : ∀ P : Prop, P ∨ ¬ P) {κ t : C}
    (hκ : HasPositiveLowerBound κ) (ht : HasPositiveLowerBound t) :
    HasPositiveLowerBound (huberSlope κ t) := by
  rcases cut_le_total_of_em em t κ with h | h
  · rw [huberSlope_below h]
    exact ht
  · rw [huberSlope_above h]
    exact hκ

/-- Every positive Huber parameter gives an actual admissible loss. -/
theorem huberLoss_admissible (em : ∀ P : Prop, P ∨ ¬ P) (κ : C)
    (hκ : HasPositiveLowerBound κ) : AdmissibleLoss (huberLoss κ) where
  convex := huberLoss_convex em κ
  zero := by rw [huberLoss_quadratic hκ.nonneg,mul_zero,mul_zero]
  nonnegative := by
    intro t ht
    have H := huberLoss_increment_nonnegative hκ.nonneg (le_rfl : (0 : C) ≤ 0) ht
    rwa [_root_.zero_add,huberLoss_quadratic hκ.nonneg,mul_zero,mul_zero,sub_zero] at H
  strictlyIncreasing := by
    intro a b ha hab
    let δ := cutHalf*(b-a)
    have hδ : HasPositiveLowerBound δ :=
      hasPositiveLowerBound_mul (ofBase_hasPositiveLowerBound (natReciprocal_pos 1)) hab
    let m := a+δ
    have hm : HasPositiveLowerBound m := hδ.mono (le_add_of_nonneg_left ha)
    have hd : b-m = δ := by
      have H := cutHalf_mul_add_self (b-a)
      change δ+δ = b-a at H
      calc
        _ = (b-a)-δ := by dsimp [m]; ring
        _ = δ := by rw [← H,add_sub_cancel_right]
    have hMon : huberLoss κ a ≤ huberLoss κ m := by
      exact sub_nonneg.mp (huberLoss_increment_nonnegative hκ.nonneg ha hδ.nonneg)
    have H := huberLoss_support em κ m b
    rw [hd] at H
    have hg : HasPositiveLowerBound (huberSlope κ m*δ) :=
      hasPositiveLowerBound_mul (huberSlope_positive em hκ hm) hδ
    apply hg.mono
    have H' := BracketedReal.add_le_add
      ((BracketedReal.add_le_add hMon le_rfl).trans H)
      (le_rfl : -huberLoss κ a ≤ -huberLoss κ a)
    exact (show huberSlope κ m*δ = (huberLoss κ a+huberSlope κ m*δ)+(-huberLoss κ a) by ring).trans_le
      (H'.trans_eq (by ring))

/-- Parameter increments are nonnegative and have slope bounded by the loss argument. -/
theorem huber_parameter_increment (em : ∀ P : Prop, P ∨ ¬ P)
    {κ ℓ t : C} (hκ : 0 ≤ κ) (hκℓ : κ ≤ ℓ) (ht : 0 ≤ t) :
    0 ≤ huberLoss ℓ t-huberLoss κ t ∧
      huberLoss ℓ t-huberLoss κ t ≤ t*(ℓ-κ) := by
  rcases cut_le_total_of_em em t κ with htk | hkt
  · rw [huberLoss_quadratic htk,huberLoss_quadratic (htk.trans hκℓ),sub_self]
    exact ⟨le_rfl,mul_nonneg ht (sub_nonneg.mpr hκℓ)⟩
  · rcases cut_le_total_of_em em t ℓ with htl | hlt
    · rw [huberLoss_quadratic htl,huberLoss_linear hkt]
      constructor
      · have H := mul_nonneg cutHalf_nonnegative (square_nonnegative em (t-κ))
        calc
          0 ≤ cutHalf*((t-κ)*(t-κ)) := H
          _ = cutHalf*(t*t)-(κ*t-cutHalf*(κ*κ)) := by
            calc
              _ = cutHalf*(t*t)-(κ*t-cutHalf*(κ*κ))+
                (1-(cutHalf+cutHalf))*(κ*t) := by ring
              _ = _ := by rw [cutHalf_add_self,sub_self,zero_mul,_root_.add_zero]
      · apply sub_nonneg.mp
        have H := _root_.add_nonneg (mul_nonneg ht (sub_nonneg.mpr htl))
          (mul_nonneg (mul_nonneg cutHalf_nonnegative (sub_nonneg.mpr hkt)) (_root_.add_nonneg ht hκ))
        calc
          0 ≤ t*(ℓ-t)+cutHalf*(t-κ)*(t+κ) := H
          _ = t*(ℓ-κ)-(cutHalf*(t*t)-(κ*t-cutHalf*(κ*κ))) := by
            calc
              _ = t*(ℓ-κ)-(cutHalf*(t*t)-(κ*t-cutHalf*(κ*κ)))+
                ((cutHalf+cutHalf)-1)*(t*t) := by ring
              _ = _ := by rw [cutHalf_add_self,sub_self,zero_mul,_root_.add_zero]
    · rw [huberLoss_linear hlt,huberLoss_linear hkt]
      constructor
      · have H := _root_.add_nonneg
          (mul_nonneg (sub_nonneg.mpr hκℓ) (sub_nonneg.mpr hlt))
          (mul_nonneg cutHalf_nonnegative (square_nonnegative em (ℓ-κ)))
        calc
          0 ≤ (ℓ-κ)*(t-ℓ)+cutHalf*((ℓ-κ)*(ℓ-κ)) := H
          _ = (ℓ*t-cutHalf*(ℓ*ℓ))-(κ*t-cutHalf*(κ*κ)) := by
            calc
              _ = (ℓ*t-cutHalf*(ℓ*ℓ))-(κ*t-cutHalf*(κ*κ))+
                ((cutHalf+cutHalf)-1)*(ℓ*ℓ-ℓ*κ) := by ring
              _ = _ := by rw [cutHalf_add_self,sub_self,zero_mul,_root_.add_zero]
      · have H := mul_nonneg (mul_nonneg cutHalf_nonnegative (sub_nonneg.mpr hκℓ))
          (_root_.add_nonneg (hκ.trans hκℓ) hκ)
        calc
          _ = t*(ℓ-κ)-cutHalf*(ℓ-κ)*(ℓ+κ) := by ring
          _ ≤ _ := sub_le_self _ H

/-- Exact Lipschitz dependence on the parameter, uniformly on bounded loss windows. -/
theorem huber_parameter_dist_le (em : ∀ P : Prop, P ∨ ¬ P)
    {κ ℓ t : C} (hκ : 0 ≤ κ) (hℓ : 0 ≤ ℓ) (ht : 0 ≤ t) :
    cutDistanceData.dist (huberLoss κ t) (huberLoss ℓ t) ≤
      t*cutDistanceData.dist κ ℓ := by
  rcases cut_le_total_of_em em κ ℓ with h | h
  · obtain ⟨h0,h1⟩ := huber_parameter_increment em hκ h ht
    rw [cutDistanceData.symmetric (huberLoss κ t) (huberLoss ℓ t),cutDistanceData.symmetric κ ℓ]
    change cutAbs (huberLoss ℓ t-huberLoss κ t) ≤ t*cutAbs (ℓ-κ)
    rw [abs_nonnegative h0,abs_nonnegative (sub_nonneg.mpr h)]
    exact h1
  · obtain ⟨h0,h1⟩ := huber_parameter_increment em hℓ h ht
    change cutAbs (huberLoss κ t-huberLoss ℓ t) ≤ t*cutAbs (κ-ℓ)
    rw [abs_nonnegative h0,abs_nonnegative (sub_nonneg.mpr h)]
    exact h1

def huberFamily (lo hi : C) : Set (C → C) :=
  {φ | ∃ κ, lo ≤ κ ∧ κ ≤ hi ∧ φ = huberLoss κ}

theorem huberFamily_nonempty {lo hi : C} (h : lo ≤ hi) : (huberFamily lo hi).Nonempty :=
  ⟨huberLoss lo,lo,le_rfl,h,rfl⟩

theorem huberFamily_admissible (em : ∀ P : Prop, P ∨ ¬ P) {lo hi : C}
    (hlo : HasPositiveLowerBound lo) : ∀ φ ∈ huberFamily lo hi, AdmissibleLoss φ := by
  rintro φ ⟨κ,hκ,_,rfl⟩
  exact huberLoss_admissible em κ (hlo.mono hκ)

/-- The complete Huber parameter interval is compact in the exact loss-window topology. -/
theorem huberFamily_compact (em : ∀ P : Prop, P ∨ ¬ P) {lo hi : C}
    (hlo : 0 ≤ lo) (hInterval : lo ≤ hi) : HasLossOpenSubcovers.{u} (huberFamily lo hi) := by
  intro I U hOpen hCover
  let V (i : I) : Set C := {κ | huberLoss κ ∈ U i}
  have hV : ∀ i, IsCutOpenIn cutDistanceData (Icc lo hi) (V i) := by
    intro i κ hκ hU
    obtain ⟨B,hB,r,hr,hNear⟩ := hOpen i (huberLoss κ) ⟨κ,hκ.1,hκ.2,rfl⟩ hU
    obtain ⟨δ,hδ,hScale⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance B hr
    refine ⟨δ,hδ,fun ℓ hℓ hdist => hNear (huberLoss ℓ) ⟨ℓ,hℓ.1,hℓ.2,rfl⟩ ?_⟩
    intro t ht htB
    have H := huber_parameter_dist_le em (hlo.trans hℓ.1) (hlo.trans hκ.1) ht
    have hd : cutDistanceData.dist ℓ κ ≤ q δ := (cutDistanceData.symmetric _ _).trans_le hdist
    exact H.trans
      (((mul_le_mul_of_nonneg_right htB (cutDistanceData.nonnegative ℓ κ)).trans
        (mul_le_mul_of_nonneg_left hd hB)).trans
        ((mul_le_mul_of_nonneg_right (le_cutAbs B) (ofBase_le_iff.mpr hδ.le)).trans hScale))
  have hVCover : ∀ κ ∈ Icc lo hi, ∃ i, κ ∈ V i := by
    intro κ hκ
    exact hCover (huberLoss κ) ⟨κ,hκ.1,hκ.2,rfl⟩
  obtain ⟨L,hL⟩ := hasFiniteCutOpenSubcovers_cutIcc25 em hInterval I V hV hVCover
  refine ⟨L,?_⟩
  rintro φ ⟨κ,hκlo,hκhi,rfl⟩
  exact hL κ ⟨hκlo,hκhi⟩

/-- The generic centred envelope is exactly the explicit parameter supremum. -/
theorem huberFamily_centeredEnvelope_eq (em : ∀ P : Prop, P ∨ ¬ P)
    (lo hi : C) (hlo : HasPositiveLowerBound lo) (hInterval : lo ≤ hi)
    (R r : C) (hR : 0 ≤ R) (hr : 0 ≤ r) :
    centeredEnvelope em (huberFamily lo hi) (huberFamily_nonempty hInterval)
      (huberFamily_admissible em hlo) (huberFamily_compact.{u} em hlo.nonneg hInterval) R r hR hr =
      huberIncrementEnvelope em lo hi hInterval R r hR := by
  apply BracketedReal.le_antisymm
  · apply (centeredEnvelope_spec em (huberFamily lo hi) (huberFamily_nonempty hInterval)
      (huberFamily_admissible em hlo) (huberFamily_compact.{u} em hlo.nonneg hInterval) R r hR hr).2
    rintro φ ⟨κ,hκlo,hκhi,rfl⟩
    exact (huberIncrementEnvelope_spec em lo hi hInterval R r hR).1 ⟨κ,hκlo,hκhi,rfl⟩
  · apply (huberIncrementEnvelope_spec em lo hi hInterval R r hR).2
    rintro v ⟨κ,hκlo,hκhi,rfl⟩
    exact (centeredEnvelope_spec em (huberFamily lo hi) (huberFamily_nonempty hInterval)
      (huberFamily_admissible em hlo) (huberFamily_compact.{u} em hlo.nonneg hInterval) R r hR hr).1
      (huberLoss κ) ⟨κ,hκlo,hκhi,rfl⟩

variable {X : Type u} [MeasurableSpace X]

/-- The actual centred theorem applies to every positive compact Huber
parameter interval without any population moment assumption. -/
theorem huberFamily_hasCenteredMoment (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (d : DistanceData C X) (z : X)
    (lo hi : C) (hlo : HasPositiveLowerBound lo) (hInterval : lo ≤ hi) :
    HasCenteredMoment em μ d (huberFamily lo hi) (huberFamily_nonempty hInterval)
      (huberFamily_admissible em hlo) (huberFamily_compact.{u} em hlo.nonneg hInterval) z := by
  intro R hR
  have he : (fun y => centeredEnvelope em (huberFamily lo hi) (huberFamily_nonempty hInterval)
      (huberFamily_admissible em hlo) (huberFamily_compact.{u} em hlo.nonneg hInterval)
      R (d.dist z y) hR.nonneg (d.nonnegative z y)) =
      (fun y => huberIncrementEnvelope em lo hi hInterval R (d.dist z y) hR.nonneg) := by
    funext y
    exact huberFamily_centeredEnvelope_eq em lo hi hlo hInterval R (d.dist z y) hR.nonneg (d.nonnegative z y)
  rw [he]
  exact huberIncrementEnvelope_finite em μ d z lo hi hInterval R hR.nonneg

end PhiMeans.ChoiceFree.PHI1
