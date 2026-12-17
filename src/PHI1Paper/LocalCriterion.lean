module
public import PHI1Paper.AnnulusCriterion
public import PHI1Paper.LocalTransfer
public import PHI1Paper.EssentialDomination
public import PHI1Paper.ShrinkingSteps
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
include em in
theorem local_sufficient (length : Intrinsic d)
    (test : LocalTest d) : Converse d := by
  letI : MeasurableSpace X := cutBorelSpace d
  intro φ hφ transfer
  rcases em (FiniteGrowthLoss φ) with ok|no
  · exact ok
  let t := sites em hφ no
  let a := fun i => t i+step i
  have ha : Spaced a := spaced_sites em hφ no
  obtain ⟨p,s,hs,⟨U,hu,ball⟩,ν,hit⟩ := test a ha
  let r : C := ofBase s
  let D := (r+r)+(r+r)
  have f : 0≤r := ofBase_le_iff.mpr hs.le
  have g : 0≤D := BracketedReal.add_nonneg (BracketedReal.add_nonneg f f) (BracketedReal.add_nonneg f f)
  obtain ⟨L,cover⟩ := hu X (fun y => cutRationalOpenBall d y s)
    (fun y => isCutOpenIn_cutRationalOpenBall d U y s)
    (fun y _ => ⟨y,0,hs,le_of_eq ((d.eq_zero_iff y y).mpr rfl)⟩)
  let F (y x : X) := φ (d.dist y x)
  have nn (y x : X) := hφ.nonnegative _ (d.nonnegative y x)
  have each (y : X) : ∃ E : Set X, ∃ m : MeasurableSet E, ν.value E m=0 ∧ BoundOn Eᶜ (F p) (F y) := by
    have hy : F y y = 0 := by unfold F; rw [(d.eq_zero_iff _ _).mpr rfl,hφ.zero]
    exact essential em (F p) (F y) (nn p) (nn y) y hy
      (fun μ hm hg => transfer μ hm ⟨y,hg⟩ p) ν (fun i j => cutBorelSpace_open_measurable d _
        (exceptional_open em (loss_scalar em d p hφ) (loss_scalar em d y hφ) i (numeral j)))
  obtain ⟨E,me,null,K,hK,hL⟩ := outside em ν L F (F p) nn each
  obtain ⟨N,k,_⟩ := ceiling em (BracketedReal.add_nonneg g hK)
  obtain ⟨M,small⟩ := exists_mul_natReciprocal_lt (1:Q) hs
  obtain ⟨n,b,x,m,u,v⟩ := hit E me null (N+M)
  have w := k.trans_le (indices ((Nat.le_add_right N M).trans b))
  have l : step n≤r := ofBase_le_iff.mpr (by
    simpa only [one_mul] using (small n ((Nat.le_add_left M N).trans b)).le)
  have far : D≤d.dist p x := (((le_add_of_nonneg_right hK).trans w.le).trans (ha.large n)).trans u
  obtain ⟨z,e,j⟩ := LengthConverse.split em length p x D g far s hs
  obtain ⟨y,my,δ,pr,lt⟩ := cover z (ball z e.le)
  have yz : d.dist y z≤r := lt.trans (ofBase_le_iff.mpr pr.le)
  have close : d.dist y x ≤ t n := by
    apply (d.triangle y z x).trans
    apply (BracketedReal.add_le_add yz le_rfl).trans
    apply le_of_add_le_add_left (a:=r+(r+r))
    calc
      _ = D+d.dist z x := by unfold D;ring
      _ ≤ d.dist p x+r := j
      _ ≤ t n+step n+r+r := BracketedReal.add_le_add v le_rfl
      _ ≤ t n+r+r+r := BracketedReal.add_le_add
        (BracketedReal.add_le_add (BracketedReal.add_le_add le_rfl l) le_rfl) le_rfl
      _ = _ := by ring
  obtain ⟨nt,large⟩ := site_spec em hφ no n
  apply False.elim
  apply (not_le_of_gt ((le_add_of_nonneg_left g).trans_lt w))
  apply le_of_cut_mul_le_mul_right (cutScaleBalance_onePositive.mono
    (le_add_of_nonneg_right (hφ.nonnegative (t n) (one.trans nt))))
  exact ((large.trans (hφ.monotone em _ _ (ha.nonneg n) u)).trans (hL y my x m)).trans
    (cut_mul_le_mul_left (BracketedReal.add_le_add le_rfl (hφ.monotone em _ _
      (d.nonnegative y x) close)) hK)


include em in
/-- No completeness, properness, supplied ray, measure or basis is
required for the equivalence. The measure quantifier is inside the test. -/
theorem local_criterion (length : Intrinsic d) (loc : ∀ x, CompactAt d x) :
    Converse d ↔ LocalTest d :=
  ⟨local_necessary em length loc,local_sufficient em length⟩

include em in
theorem failure (length : Intrinsic d) (loc : ∀ x, CompactAt d x) :
    ¬Converse d ↔ ∃ a : ℕ → C, Spaced a ∧ ¬LocalHits d a := by
  constructor
  · intro no
    rcases em (∃ a : ℕ → C, Spaced a ∧ ¬LocalHits d a) with t|t
    · exact t
    apply False.elim
    apply no
    apply local_sufficient em length
    intro a h
    rcases em (LocalHits d a) with u|u
    · exact u
    exact (t ⟨a,h,u⟩).elim
  rintro ⟨a,h,n⟩ c
  exact n (local_necessary em length loc c a h)

end Annuli

end PhiMeans.ChoiceFree.PHI1
