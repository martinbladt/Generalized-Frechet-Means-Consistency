module
public import PHI1Paper.RampGrowth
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

/-- Along an unbounded set of indices, one finite Borel measure has
support in the prescribed closed annuli about a single centre. -/
def Hits (d : DistanceData C X) (a : ℕ → C) : Prop :=
  letI : MeasurableSpace X := cutBorelSpace d
  ∃ p : X, ∃ ν : CutMeasure X, ∃ R : C, 0≤R ∧
  ∀ N : ℕ, ∃ n, N≤n ∧ ∃ x ∈ cutMeasureSupport d ν, a n≤d.dist p x ∧ d.dist p x≤a n+R

def Test (d : DistanceData C X) : Prop := ∀ a, Spaced a → Hits d a

def Transfer (d : DistanceData C X) (φ : C → C) : Prop :=
  letI : MeasurableSpace X := cutBorelSpace d
  ∀ μ : CutMeasure X, μ.total = 1 → FiniteSomewhere μ d φ → ∀ x, FiniteAt μ d φ x

def Converse (d : DistanceData C X) : Prop :=
  ∀ φ, AdmissibleLoss φ → Transfer d φ → FiniteGrowthLoss φ

include em in
theorem tail_avoid (no : ¬ Hits d a) (p : X) {R : C} (u : 0≤R) :
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ μ : CutMeasure X, ∃ N : ℕ, ∀ n, N≤n →
      ∀ x ∈ cutMeasureSupport d μ, a n≤d.dist p x → a n+R≤d.dist p x := by
  letI : MeasurableSpace X := cutBorelSpace d
  intro μ
  rcases em (∃ N : ℕ, ∀ n, N≤n →
      ∀ x ∈ cutMeasureSupport d μ, a n≤d.dist p x → a n+R≤d.dist p x) with t|t
  · exact t
  apply False.elim
  apply no
  refine ⟨p,μ,R,u,fun N => ?_⟩
  rcases em (∃ n, N≤n ∧ ∃ x ∈ cutMeasureSupport d μ, a n≤d.dist p x ∧ d.dist p x≤a n+R) with v|v
  · exact v
  apply False.elim
  apply t
  refine ⟨N,fun n i x l e => ?_⟩
  rcases cut_le_total_of_em em (a n+R) (d.dist p x) with w|w
  · exact w
  exact (v ⟨n,i,x,l,e,w⟩).elim

theorem transfer_counterloss (proper : BallCompact d) (h : Spaced a) (no : ¬ Hits d a) :
    Transfer d (ramp em h) := by
  letI : MeasurableSpace X := cutBorelSpace d
  rintro μ _ ⟨y,hy⟩ p
  let R := d.dist p y
  have r : 0≤R := d.nonnegative p y
  have rr := BracketedReal.add_nonneg r r
  obtain ⟨N,t⟩ := tail_avoid em no p rr μ
  let f (z : X) := ramp em h (d.dist y z)
  have b := admissible em h
  have nf (z) : 0≤f z := b.nonnegative _ (d.nonnegative y z)
  have pt : HasPositiveLowerBound (2:C) := cutScaleBalance_onePositive.mono
    ((le_add_of_nonneg_right one).trans_eq (by ring))
  have fin : HasFiniteValue μ (fun z => 2*f z) :=
    hasFiniteValue_of_affine_domination μ nf pt (le_rfl : (0:C)≤0) hy
      (fun z => le_add_of_nonneg_right le_rfl)
  obtain ⟨B,hB⟩ := fin
  have borel := cutBorelSpace_open_measurable d
  have compact : ∀ k, HasFiniteCutOpenSubcovers.{0,0} d (cutIntegerClosedBall d p k) :=
    fun k => proper p _ (ofBase_le_iff.mpr (by rw [Nat.cast_succ];exact add_nonneg (constructiveRational_natCast_nonnegative _) ConstructiveRational.zero_lt_fraction_one.le))
  have null := cutMeasureSupport_compl_null_of_proper d μ em borel p compact
  let D := a N+(R+R)
  have e := b.nonnegative D (BracketedReal.add_nonneg (h.nonneg N) rr)
  refine ⟨_,support_affine_minorant_bound em μ (measurableSet_cutMeasureSupport d μ borel)
    null (fun z => mul_nonneg two (nf z)) e hB ?_⟩
  intro z hz
  rcases cut_le_total_of_em em (d.dist p z) D with v|v
  · exact (b.monotone em _ _ (d.nonnegative _ _) v).trans (le_add_of_nonneg_left (mul_nonneg two (nf z)))
  apply BracketedReal.le_trans _ (le_add_of_nonneg_right e)
  rw [two_mul]
  apply ramp_double em h ((d.triangle p y z).trans_eq (_root_.add_comm _ _))
    ((le_add_of_nonneg_left (h.nonneg N)).trans v)
  intro n g
  rcases Nat.le_total n N with l|l
  · exact (BracketedReal.add_le_add (h.mon l) le_rfl).trans v
  exact t n l z hz g

include em in
theorem necessary (proper : BallCompact d) (c : Converse d) : Test d := by
  intro a h
  rcases em (Hits d a) with ok|no
  · exact ok
  exact (unbounded em h (c _ (admissible em h) (transfer_counterloss em proper h no))).elim

end Annuli

end PhiMeans.ChoiceFree.PHI1
