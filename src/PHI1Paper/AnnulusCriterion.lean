module
public import PHI1Paper.RampTransfer
public import PHI1Paper.BadAnnuli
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

theorem indices {i j : ℕ} (u : i≤j) : numeral i≤numeral j := by
  induction u with
  | refl => exact le_rfl
  | step t ih =>
    rw [next]
    exact ih.trans (le_add_of_nonneg_right one)

include em in
theorem sufficient (proper : BallCompact d) (length : Intrinsic d)
    (test : Test d) : Converse d := by
  letI : MeasurableSpace X := cutBorelSpace d
  intro φ hφ transfer
  rcases em (FiniteGrowthLoss φ) with ok|no
  · exact ok
  let t := points em hφ no
  let a := fun i => t i+1
  have ha : Spaced a := gaps em hφ no
  obtain ⟨p,ν,W,pw,hit⟩ := test a ha
  obtain ⟨s,hs,l⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge (1+W)
  let r : C := ofBase s
  let D := (r+r)+(r+r)
  have f : 0≤r := ofBase_le_iff.mpr hs.le
  have g : 0≤D := BracketedReal.add_nonneg (BracketedReal.add_nonneg f f) (BracketedReal.add_nonneg f f)
  obtain ⟨L,cover⟩ := proper p D g X (fun y => cutRationalOpenBall d y s)
    (fun y => isCutOpenIn_cutRationalOpenBall d _ y s)
    (fun y _ => ⟨y,0,hs,le_of_eq ((d.eq_zero_iff y y).mpr rfl)⟩)
  let F (y x : X) := φ (d.dist y x)
  have nn (y x : X) := hφ.nonnegative _ (d.nonnegative y x)
  let T := cutMeasureSupport d ν
  have each (y : X) : ∃ K : C, 0 ≤ K ∧ ∀ x ∈ T, F p x ≤ K * (1 + F y x) := by
    have hy : F y y = 0 := by unfold F; rw [(d.eq_zero_iff _ _).mpr rfl,hφ.zero]
    exact domination em (support_charges em d ν) (loss_scalar em d p hφ) (loss_scalar em d y hφ)
      (nn p) (nn y) y hy (fun μ hm hg => transfer μ hm ⟨y,hg⟩ p)
  obtain ⟨K,hK,hL⟩ := aggregate L (fun y x => 1+F y x) T (F p)
    (fun y x => BracketedReal.add_nonneg one (nn y x)) each
  obtain ⟨N,k,_⟩ := ceiling em (BracketedReal.add_nonneg g hK)
  obtain ⟨n,b,x,m,u,v⟩ := hit N
  have w := k.trans_le (indices b)
  have far : D≤d.dist p x := (((le_add_of_nonneg_right hK).trans w.le).trans (ha.large n)).trans u
  obtain ⟨z,e,j⟩ := LengthConverse.split em length p x D g far s hs
  obtain ⟨y,my,δ,pr,lt⟩ := cover z e.le
  have yz : d.dist y z≤r := lt.trans (ofBase_le_iff.mpr pr.le)
  have close : d.dist y x ≤ t n := by
    apply (d.triangle y z x).trans
    apply (BracketedReal.add_le_add yz le_rfl).trans
    apply le_of_add_le_add_left (a:=r+(r+r))
    calc
      _ = D+d.dist z x := by unfold D;ring
      _ ≤ d.dist p x+r := j
      _ ≤ t n+1+W+r := BracketedReal.add_le_add v le_rfl
      _ = t n+(1+W)+r := by ring
      _ ≤ t n+r+r := BracketedReal.add_le_add (BracketedReal.add_le_add le_rfl l) le_rfl
      _ ≤ t n+r+r+r := le_add_of_nonneg_right f
      _ = _ := by ring
  obtain ⟨nt,large⟩ := points_spec em hφ no n
  apply False.elim
  apply (not_le_of_gt ((le_add_of_nonneg_left g).trans_lt w))
  apply le_of_cut_mul_le_mul_right (cutScaleBalance_onePositive.mono
    (le_add_of_nonneg_right (hφ.nonnegative (t n) nt)))
  exact ((large.trans (hφ.monotone em _ _ (ha.nonneg n) u)).trans (hL y my x m)).trans
    (cut_mul_le_mul_left (BracketedReal.add_le_add le_rfl (hφ.monotone em _ _
      (d.nonnegative y x) close)) hK)

include em in
/-- The universal finiteness converse on proper intrinsic metric spaces
is equivalent to a condition involving only sequences of annuli and
supports of finite Borel measures. No choices of points in annuli occur. -/
theorem criterion (proper : BallCompact d) (length : Intrinsic d) :
    Converse d ↔ Test d :=
  ⟨necessary em proper,sufficient em proper length⟩

end Annuli

end PhiMeans.ChoiceFree.PHI1
