module
public import PHI1Paper.LocalCriterion
public import PHI1Paper.TangentClosed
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

def band (d : DistanceData C X) (p : X) (r w : C) : Set X :=
  {x | r≤d.dist p x ∧ d.dist p x≤r+w}

include em in
theorem borel (d : DistanceData C X) (p : X) (r w : C) :
    letI : MeasurableSpace X := cutBorelSpace d
    MeasurableSet (band d p r w) := by
  letI : MeasurableSpace X := cutBorelSpace d
  apply near_measurable em d (cutBorelSpace_open_measurable d)
  intro x cont
  constructor
  · apply close_le em CutAtomCompletion.one_positive
    intro q hq
    obtain ⟨y,h,g⟩ := cont q hq
    rw [one_mul]
    exact h.1.trans ((d.triangle p x y).trans (BracketedReal.add_le_add le_rfl g))
  apply close_le em CutAtomCompletion.one_positive
  intro q hq
  obtain ⟨y,h,g⟩ := cont q hq
  rw [one_mul]
  exact (d.triangle p y x).trans (BracketedReal.add_le_add h.2 ((d.symmetric _ _).trans_le g))

def Charged (d : DistanceData C X) (a : ℕ → C) : Prop :=
  letI : MeasurableSpace X := cutBorelSpace d
  ∃ p : X, ∃ s : Q, 0<s ∧ Room d p (ofBase s) ∧ ∃ ν : CutMeasure X,
    ∀ N : ℕ, ∃ n, N≤n ∧ ∃ m : MeasurableSet (band d p (a n) (ofBase s)),
    0 < ν.value _ m

include em in
theorem charged : LocalHits d a ↔ Charged d a := by
  letI : MeasurableSpace X := cutBorelSpace d
  constructor
  · rintro ⟨p,s,hs,k,ν,u⟩
    refine ⟨p,s,hs,k,ν,fun N => ?_⟩
    let B n := band d p (a n) (ofBase s)
    have m n : MeasurableSet (B n) := borel em d p _ _
    rcases em (∃ n, N≤n ∧ 0<ν.value _ (m n)) with ok|no
    · obtain ⟨n,l,g⟩ := ok
      exact ⟨n,l,m n,g⟩
    have z (i : ℕ) : ν.value _ (m (N+i))=0 := by
      rcases em (ν.value _ (m (N+i))=0) with e|e
      · exact e
      exact (no ⟨N+i,Nat.le_add_right _ _,lt_of_le_of_ne (ν.nonnegative _ _) (Ne.symm e)⟩).elim
    have null := MeasureUniqueness.value_iUnion_zero_of_em em ν
      (fun i => B (N+i)) (fun i => m (N+i)) z
    obtain ⟨n,w,x,h,t⟩ := u _ _ null N
    exact (h (Set.mem_iUnion.mpr ⟨n-N,by rw [Nat.add_sub_of_le w];exact t⟩)).elim
  rintro ⟨p,s,hs,k,ν,u⟩
  refine ⟨p,s,hs,k,ν,fun E e null N => ?_⟩
  obtain ⟨n,w,m,b⟩ := u N
  refine ⟨n,w,?_⟩
  rcases em (∃ x ∉ E, x∈band d p (a n) (ofBase s)) with ok|no
  · exact ok
  apply False.elim
  apply not_le_of_gt b
  apply _root_.le_trans _ null.le
  apply CutMeasure.value_le_subset_of_em em ν m e
  intro x h
  rcases em (x∈E) with g|g
  · exact g
  exact (no ⟨x,g,h⟩).elim

include em in
/-- The annular mass characterization of the finiteness converse. -/
theorem mass_criterion (length : Intrinsic d) (loc : ∀ x, CompactAt d x) :
    Converse d ↔ ∀ a, Spaced a → Charged d a := by
  rw [local_criterion em length loc]
  exact ⟨fun h a ha => (charged em).mp (h a ha),fun h a ha => (charged em).mpr (h a ha)⟩

end Annuli

end PhiMeans.ChoiceFree.PHI1
