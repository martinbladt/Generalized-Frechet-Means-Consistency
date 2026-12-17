module

public import PHI1Paper.CenteredRadial
public import PHI1Paper.PowerTangent

@[expose] public section

/-! # Concrete increment bounds used after the centred theorem

All scalar functions below are actual native cut functions. The Huber
definition uses the canonical positive part, so neither branch decisions
nor a numerical presentation of the argument are supplied.
-/
namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral CutEuclidean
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

private theorem square_nonnegative (a : C) : 0 ≤ a*a := by
  apply BracketedReal.le_of_not_not_le
  intro hn
  apply cut_le_total_not_not 0 a
  intro h
  rcases h with ha | ha
  · exact hn (mul_nonneg ha ha)
  · have H := mul_nonneg (neg_nonneg.mpr ha) (neg_nonneg.mpr ha)
    exact hn (H.trans_eq (by ring))

/-- Linear loss on the nonnegative ray. -/
def linearLoss (t : C) : C := t

/-- Squared loss on the nonnegative ray. -/
def squaredLoss (t : C) : C := t*t

theorem linearLoss_admissible : AdmissibleLoss linearLoss where
  convex := fun _ _ _ _ _ _ _ => le_rfl
  zero := rfl
  nonnegative := fun _ h => h
  strictlyIncreasing := fun _ _ _ h => h

theorem squaredLoss_admissible : AdmissibleLoss squaredLoss where
  convex := by
    intro a b t _ _ ht ht1
    have H := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht1))
      (square_nonnegative (a-b))
    change ((1-t)*a+t*b)*((1-t)*a+t*b) ≤ (1-t)*(a*a)+t*(b*b)
    exact (le_add_of_nonneg_right H).trans_eq (by ring)
  zero := by simp only [squaredLoss,zero_mul]
  nonnegative := fun t _ => square_nonnegative t
  strictlyIncreasing := by
    intro a b ha hba
    have hb : HasPositiveLowerBound b := hba.mono (sub_le_self b ha)
    have hs : HasPositiveLowerBound (b+a) := hb.mono (le_add_of_nonneg_right ha)
    exact (show (b-a)*(b+a) = squaredLoss b-squaredLoss a by unfold squaredLoss; ring) ▸
      hasPositiveLowerBound_mul hba hs

theorem linearLoss_increment (r R : C) : linearLoss (r+R)-linearLoss r = R := by
  unfold linearLoss
  abel

theorem squaredLoss_increment (r R : C) :
    squaredLoss (r+R)-squaredLoss r = (R+R)*r+R*R := by
  unfold squaredLoss
  ring

/-- The exact piecewise Huber loss is encoded by a polynomial and positive part. -/
def huberLoss (κ t : C) : C :=
  κ*t-cutHalf*(κ*κ)+cutHalf*(posPart (κ-t)*posPart (κ-t))

theorem huberLoss_quadratic {κ t : C} (ht : t ≤ κ) :
    huberLoss κ t = cutHalf*(t*t) := by
  rw [huberLoss,posPart_of_nonneg (sub_nonneg.mpr ht)]
  calc
    _ = cutHalf*(t*t)+(κ*t-(cutHalf+cutHalf)*(κ*t)) := by ring
    _ = _ := by rw [cutHalf_add_self,one_mul,sub_self,_root_.add_zero]

theorem huberLoss_linear {κ t : C} (ht : κ ≤ t) :
    huberLoss κ t = κ*t-cutHalf*(κ*κ) := by
  rw [huberLoss,posPart_of_nonpos (sub_nonpos.mpr ht),mul_zero,mul_zero,_root_.add_zero]

/-- Every Huber increment is bounded by the parameter times the increment length. -/
theorem huberLoss_increment_le {κ r R : C} (hR : 0 ≤ R) :
    huberLoss κ (r+R)-huberLoss κ r ≤ κ*R := by
  apply BracketedReal.le_of_not_not_le
  intro hn
  apply cut_le_total_not_not r κ
  intro h
  rcases h with hrκ | hκr
  · apply cut_le_total_not_not (r+R) κ
    intro h'
    rcases h' with hEnd | hEnd
    · rw [huberLoss_quadratic hEnd,huberLoss_quadratic hrκ] at hn
      have H := mul_le_mul_of_nonneg_left (BracketedReal.add_le_add hrκ hEnd)
        (mul_nonneg cutHalf_nonnegative hR)
      apply hn
      calc
        _ = cutHalf*R*(r+(r+R)) := by ring
        _ ≤ cutHalf*R*(κ+κ) := H
        _ = (cutHalf+cutHalf)*(κ*R) := by ring
        _ = κ*R := by rw [cutHalf_add_self,one_mul]
    · rw [huberLoss_linear hEnd,huberLoss_quadratic hrκ] at hn
      have H := mul_nonneg cutHalf_nonnegative (square_nonnegative (κ-r))
      apply hn
      calc
        _ = κ*R-cutHalf*((κ-r)*(κ-r))+(κ*r-(cutHalf+cutHalf)*(κ*r)) := by ring
        _ = κ*R-cutHalf*((κ-r)*(κ-r)) := by
          rw [cutHalf_add_self,one_mul,sub_self,_root_.add_zero]
        _ ≤ κ*R := sub_le_self _ H
  · rw [huberLoss_linear (hκr.trans (le_add_of_nonneg_right hR)),huberLoss_linear hκr] at hn
    exact hn (le_of_eq (by ring))

theorem huberLoss_increment_nonnegative {κ r R : C}
    (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hR : 0 ≤ R) :
    0 ≤ huberLoss κ (r+R)-huberLoss κ r := by
  apply BracketedReal.le_of_not_not_le
  intro hn
  apply cut_le_total_not_not r κ
  intro h
  rcases h with hrκ | hκr
  · apply cut_le_total_not_not (r+R) κ
    intro h'
    rcases h' with hEnd | hEnd
    · rw [huberLoss_quadratic hEnd,huberLoss_quadratic hrκ] at hn
      exact hn ((mul_nonneg (mul_nonneg cutHalf_nonnegative hR)
        (_root_.add_nonneg hr (_root_.add_nonneg hr hR))).trans_eq (by ring))
    · rw [huberLoss_linear hEnd,huberLoss_quadratic hrκ] at hn
      have H := _root_.add_nonneg
        (mul_nonneg (mul_nonneg cutHalf_nonnegative (sub_nonneg.mpr hrκ)) (_root_.add_nonneg hκ hr))
        (mul_nonneg hκ (sub_nonneg.mpr hEnd))
      apply hn
      calc
        0 ≤ cutHalf*(κ-r)*(κ+r)+κ*(r+R-κ) := H
        _ = κ*(r+R)-cutHalf*(κ*κ)-cutHalf*(r*r)+
            ((cutHalf+cutHalf)*(κ*κ)-κ*κ) := by ring
        _ = _ := by rw [cutHalf_add_self,one_mul,sub_self,_root_.add_zero]
  · rw [huberLoss_linear (hκr.trans (le_add_of_nonneg_right hR)),huberLoss_linear hκr] at hn
    exact hn ((mul_nonneg hκ hR).trans_eq (by ring))

/-- Exact Huber-family increment supremum, defined directly from the parameter interval. -/
def huberIncrementEnvelope (em : ∀ P : Prop, P ∨ ¬ P)
    (lo hi : C) (hInterval : lo ≤ hi) (R r : C) (hR : 0 ≤ R) : C :=
  cutSupOfBoundedEM em
    (fun v => ∃ κ, lo ≤ κ ∧ κ ≤ hi ∧ v = huberLoss κ (r+R)-huberLoss κ r)
    (by exact ⟨_,lo,le_rfl,hInterval,rfl⟩)
    (by refine ⟨hi*R,?_⟩; rintro v ⟨κ,_,hκ,rfl⟩
        exact (huberLoss_increment_le hR).trans (mul_le_mul_of_nonneg_right hκ hR))

theorem huberIncrementEnvelope_spec (em : ∀ P : Prop, P ∨ ¬ P)
    (lo hi : C) (hInterval : lo ≤ hi) (R r : C) (hR : 0 ≤ R) :
    IsLUB {v | ∃ κ, lo ≤ κ ∧ κ ≤ hi ∧ v = huberLoss κ (r+R)-huberLoss κ r}
      (huberIncrementEnvelope em lo hi hInterval R r hR) := by
  exact cutSupOfBoundedEM_spec em _ _ _

theorem huberIncrementEnvelope_le (em : ∀ P : Prop, P ∨ ¬ P)
    (lo hi : C) (hInterval : lo ≤ hi) (R r : C) (hR : 0 ≤ R) :
    huberIncrementEnvelope em lo hi hInterval R r hR ≤ hi*R := by
  apply (huberIncrementEnvelope_spec em lo hi hInterval R r hR).2
  rintro v ⟨κ,_,hκ,rfl⟩
  exact (huberLoss_increment_le hR).trans (mul_le_mul_of_nonneg_right hκ hR)

/-- The supporting-line theorem gives the mean-value upper increment estimate
for every real exponent at least one, including an initial radius zero. -/
theorem powerLoss_increment_le {p r R : C} (hp : 1 ≤ p) (hr : 0 ≤ r)
    (hR : HasPositiveLowerBound R) :
    cutNonnegativePower p hp (r+R)-cutNonnegativePower p hp r ≤
      p*(cutPower ⟨r+R,hR.mono (le_add_of_nonneg_left hr)⟩ (p-1)).1*R := by
  let b : PositiveCut := ⟨r+R,hR.mono (le_add_of_nonneg_left hr)⟩
  have H := cutNonnegativePower_tangent_le p hp b hr
  rw [← cutNonnegativePower_eq_of_positive p hp b] at H
  have H' := BracketedReal.add_le_add H
    (le_rfl : p*(cutPower b (p-1)).1*R-cutNonnegativePower p hp r ≤
      p*(cutPower b (p-1)).1*R-cutNonnegativePower p hp r)
  exact (show cutNonnegativePower p hp (r+R)-cutNonnegativePower p hp r =
      (cutNonnegativePower p hp b.1+p*(cutPower b (p-1)).1*(r-b.1))+
        (p*(cutPower b (p-1)).1*R-cutNonnegativePower p hp r) by dsimp [b]; ring).trans_le
    (H'.trans_eq (by ring))

/-- Uniform comparison in a bounded nonnegative exponent interval.
The constant one covers positive bases below one. -/
theorem cutPower_le_one_add_of_exponent_bounds (b : PositiveCut) {s S : C}
    (hs : 0 ≤ s) (hsS : s ≤ S) :
    (cutPower b s).1 ≤ 1+(cutPower b S).1 := by
  let e := cutExponentialTaylor
  apply BracketedReal.le_of_not_not_le
  intro hn
  apply cut_le_total_not_not b.1 1
  intro h
  rcases h with hb | hb
  · have hl : e.equiv.symm b ≤ 0 := by
      have H := e.monotone_log (hb.trans_eq e.exp_zero.symm)
      exact H.trans_eq (e.equiv.symm_apply_apply 0)
    have hmul : s*e.equiv.symm b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs hl
    have hpow : (cutPower b s).1 ≤ 1 :=
      (e.monotone_exp hmul).trans_eq e.exp_zero
    exact hn (hpow.trans (le_add_of_nonneg_right (cutPower b S).2.nonneg))
  · have hl : 0 ≤ e.equiv.symm b := by
      have H := e.monotone_log (e.exp_zero.trans_le hb)
      exact (e.equiv.symm_apply_apply 0).symm.trans_le H
    have hpow : (cutPower b s).1 ≤ (cutPower b S).1 :=
      e.monotone_exp (mul_le_mul_of_nonneg_right hsS hl)
    exact hn (hpow.trans (le_add_of_nonneg_left
      (ofBase_le_iff.mpr ConstructiveRational.zero_lt_fraction_one.le)))

/-- The manuscript power-family estimate for all real p in [1,P]. -/
theorem powerFamily_increment_le {p P r R : C} (hp : 1 ≤ p) (hpP : p ≤ P)
    (hr : 0 ≤ r) (hR : HasPositiveLowerBound R) :
    cutNonnegativePower p hp (r+R)-cutNonnegativePower p hp r ≤
      R*P*(1+(cutPower ⟨r+R,hR.mono (le_add_of_nonneg_left hr)⟩ (P-1)).1) := by
  let b : PositiveCut := ⟨r+R,hR.mono (le_add_of_nonneg_left hr)⟩
  have hP : 0 ≤ P := (ofBase_le_iff.mpr ConstructiveRational.zero_lt_fraction_one.le).trans (hp.trans hpP)
  have hs := cutPower_le_one_add_of_exponent_bounds b (sub_nonneg.mpr hp)
    (sub_le_sub_right hpP 1)
  have H := (mul_le_mul_of_nonneg_right hpP (cutPower b (p-1)).2.nonneg).trans
    (mul_le_mul_of_nonneg_left hs hP)
  exact (powerLoss_increment_le hp hr hR).trans
    ((mul_le_mul_of_nonneg_right H hR.nonneg).trans_eq (by ring))

end PhiMeans.ChoiceFree.PHI1
