module
public import PHI1Paper.RampLoss
@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral
open PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational

private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2500) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2500) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2500) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2500) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H

namespace Annuli
open Spread
open PHI1Paper.CutUniqueValue
open PHI1ACFree
set_option maxHeartbeats 2000000
variable (em : ∀ P : Prop, P ∨ ¬P)
variable {X : Type} {d : DistanceData C X}
open Hausdorff PHI1Paper.Specialize

open LengthConverse
variable {p : X} {T : Set X}


variable {a : ℕ → C} {φ : C → C}

theorem admissible (h : Spaced a) : AdmissibleLoss (ramp em h) := by
  constructor
  · intro x y t px py pt lt
    obtain ⟨i,u⟩ := h.above em x
    obtain ⟨j,v⟩ := h.above em y
    obtain ⟨k,w⟩ := h.above em ((1-t)*x+t*y)
    let n := i+j+k
    rw [ramp_at em h (w.trans (h.mon (show k≤n by unfold n;omega))),
      ramp_at em h (u.trans (h.mon (show i≤n by unfold n;omega))),
      ramp_at em h (v.trans (h.mon (show j≤n by unfold n;omega)))]
    exact (admissible_stage h n).convex _ _ _ px py pt lt
  · exact ramp_at em h (h.nonneg 0)
  · intro x px
    obtain ⟨i,u⟩ := h.above em x
    rw [ramp_at em h u]
    exact (admissible_stage h i).nonnegative _ px
  intro x y px d
  obtain ⟨i,u⟩ := h.above em y
  rw [ramp_at em h u,ramp_at em h ((sub_nonneg.mp d.nonneg).trans u)]
  exact (admissible_stage h i).strictlyIncreasing _ _ px d

theorem spike (h : Spaced a) (n : ℕ) :
    numeral (n+1)*(1+ramp em h (a n)) ≤ ramp em h (a n+1) := by
  rw [ramp_at em h (_root_.le_refl (a n)),ramp_at em h (h.gap n),stage]
  dsimp only
  rw [show a n+1-a n=1 by ring]
  have z := admissible_stage h n
  exact (le_mul_of_one_le_right (slope_pos h n z) (le_posPart 1)).trans
    (le_add_of_nonneg_left (z.nonnegative _ (BracketedReal.add_nonneg (h.nonneg n) one)))

theorem unbounded (h : Spaced a) : ¬FiniteGrowthLoss (ramp em h) := by
  rintro ⟨b,G,p,q⟩
  obtain ⟨n,k,_⟩ := ceiling em (one.trans p)
  apply (not_le_of_gt k)
  apply le_of_cut_mul_le_mul_right (cutScaleBalance_onePositive.mono
    (le_add_of_nonneg_right (b.nonnegative _ (h.nonneg n))))
  have v := q (a n) (h.nonneg n)
  rw [show ramp em h 1=1 from ramp_at em h h.start,_root_.add_comm (ramp em h (a n))] at v
  have t : numeral n≤numeral (n+1) := (next n).symm ▸ le_add_of_nonneg_right one
  exact (cut_mul_le_mul_right t (BracketedReal.add_nonneg one
    (b.nonnegative _ (h.nonneg n)))).trans ((spike em h n).trans v)

theorem doubled {x y R : C} (u : x≤y+R) (v : R+R≤x) : x≤y+y := by
  apply le_of_add_le_add_left (a:=R+R)
  calc
    _ ≤ x+x := BracketedReal.add_le_add v le_rfl
    _ ≤ y+R+(y+R) := BracketedReal.add_le_add u u
    _ = _ := by ring

include em in
theorem stage_double (h : Spaced a) {x y R : C} (u : x≤y+R) (v : R+R≤x)
    (b : ∀ i, a i≤x → a i+(R+R)≤x) (n : ℕ) :
    stage a n x≤stage a n y+stage a n y := by
  induction n with
  | zero => exact doubled u v
  | succ n ih =>
    have w : posPart (x-a n)≤posPart (y-a n)+posPart (y-a n) := by
      rcases cut_le_total_of_em em x (a n) with t|t
      · rw [inactive t]
        exact BracketedReal.add_nonneg (posPart_nonneg _) (posPart_nonneg _)
      have s : x-a n≤y-a n+R := (sub_le_sub u (_root_.le_refl (a n))).trans_eq (by ring)
      exact (posPart_le_iff.mpr ⟨(doubled s (le_sub_iff_add_le.mpr
        ((_root_.add_comm _ _).trans_le (b n t)))).trans (BracketedReal.add_le_add
        (le_posPart _) (le_posPart _)),BracketedReal.add_nonneg (posPart_nonneg _) (posPart_nonneg _)⟩)
    rw [stage]
    apply (BracketedReal.add_le_add ih (mul_le_mul_of_nonneg_left w
      (slope_pos h n (admissible_stage h n)))).trans_eq
    ring

theorem ramp_double (h : Spaced a) {x y R : C} (u : x≤y+R) (v : R+R≤x)
    (b : ∀ i, a i≤x → a i+(R+R)≤x) :
    ramp em h x≤ramp em h y+ramp em h y := by
  obtain ⟨i,g⟩ := h.above em x
  obtain ⟨j,k⟩ := h.above em y
  rw [ramp_at em h (g.trans (h.mon (Nat.le_add_right i j))),
      ramp_at em h (k.trans (h.mon (Nat.le_add_left j i)))]
  exact stage_double em h u v b _

end Annuli

end PhiMeans.ChoiceFree.PHI1
