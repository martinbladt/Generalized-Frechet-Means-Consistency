module
public import PHI1Paper.RampTransfer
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

/-- The compact set in Room contains the ball of radius four times the
width. One measure must see the annuli even after removing a null set. -/
def LocalHits (d : DistanceData C X) (a : ℕ → C) : Prop :=
  letI : MeasurableSpace X := cutBorelSpace d
  ∃ p : X, ∃ s : Q, 0<s ∧ Room d p (ofBase s) ∧ ∃ ν : CutMeasure X,
    ∀ E : Set X, ∀ e : MeasurableSet E, ν.value E e=0 →
    ∀ N : ℕ, ∃ n, N≤n ∧ ∃ x ∉ E, a n≤d.dist p x ∧ d.dist p x≤a n+ofBase s

def LocalTest (d : DistanceData C X) : Prop := ∀ a, Spaced a → LocalHits d a

include em in
theorem avoid (no : ¬LocalHits d a) {s : Q} (hs : 0<s) (room : Room d p (ofBase s)) :
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ μ : CutMeasure X, ∃ E : Set X, ∃ e : MeasurableSet E, μ.value E e=0 ∧
    ∃ N : ℕ, ∀ n, N≤n → ∀ x ∉ E, a n≤d.dist p x → a n+ofBase s≤d.dist p x := by
  letI : MeasurableSpace X := cutBorelSpace d
  intro μ
  rcases em (∃ E : Set X, ∃ e : MeasurableSet E, μ.value E e=0 ∧
    ∃ N : ℕ, ∀ n, N≤n → ∀ x ∉ E, a n≤d.dist p x → a n+ofBase s≤d.dist p x) with t|t
  · exact t
  apply False.elim
  apply no
  refine ⟨p,s,hs,room,μ,fun E e null N => ?_⟩
  rcases em (∃ n, N≤n ∧ ∃ x ∉ E, a n≤d.dist p x ∧ d.dist p x≤a n+ofBase s) with v|v
  · exact v
  apply False.elim
  apply t
  refine ⟨E,e,null,N,fun n i x l g => ?_⟩
  rcases cut_le_total_of_em em (a n+ofBase s) (d.dist p x) with w|w
  · exact w
  exact (v ⟨n,i,x,l,g,w⟩).elim

theorem nearby (h : Spaced a) (no : ¬LocalHits d a) {s : Q} (hs : 0<s)
    (room : Room d p (ofBase s)) (y : X) (narrow : d.dist p y+d.dist p y≤ofBase s) :
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ μ : CutMeasure X, FiniteAt μ d (ramp em h) y → FiniteAt μ d (ramp em h) p := by
  letI : MeasurableSpace X := cutBorelSpace d
  intro μ hy
  obtain ⟨E,e,null,N,t⟩ := avoid em no hs room μ
  let R := d.dist p y
  have r : 0≤R := d.nonnegative p y
  have rr := BracketedReal.add_nonneg r r
  
  let f (z : X) := ramp em h (d.dist y z)
  have b := admissible em h
  have nf (z) : 0≤f z := b.nonnegative _ (d.nonnegative y z)
  have pt : HasPositiveLowerBound (2:C) := cutScaleBalance_onePositive.mono
    ((le_add_of_nonneg_right one).trans_eq (by ring))
  have fin : HasFiniteValue μ (fun z => 2*f z) :=
    hasFiniteValue_of_affine_domination μ nf pt (le_rfl : (0:C)≤0) hy
      (fun z => le_add_of_nonneg_right le_rfl)
  obtain ⟨B,hB⟩ := fin
  have null' : μ.value Eᶜᶜ e.compl.compl=0 := by
    have eq : Eᶜᶜ=E := by
      ext z
      constructor
      · intro w
        rcases em (z∈E) with g|g
        · exact g
        exact (w g).elim
      exact fun g u => u g
    exact (μ.value_congr eq e.compl.compl e).trans null
  let D := a N+(R+R)
  have nB := b.nonnegative D (BracketedReal.add_nonneg (h.nonneg N) rr)
  refine ⟨_,support_affine_minorant_bound em μ e.compl
    null' (fun z => mul_nonneg two (nf z)) nB hB ?_⟩
  intro z hz
  rcases cut_le_total_of_em em (d.dist p z) D with v|v
  · exact (b.monotone em _ _ (d.nonnegative _ _) v).trans (le_add_of_nonneg_left (mul_nonneg two (nf z)))
  apply BracketedReal.le_trans _ (le_add_of_nonneg_right nB)
  rw [two_mul]
  apply ramp_double em h ((d.triangle p y z).trans_eq (_root_.add_comm _ _))
    ((le_add_of_nonneg_left (h.nonneg N)).trans v)
  intro n g
  rcases Nat.le_total n N with l|l
  · exact (BracketedReal.add_le_add (h.mon l) le_rfl).trans v
  exact (BracketedReal.add_le_add le_rfl narrow).trans (t n l z hz g)


theorem room_near (loc : CompactAt d p) :
    ∃ r s : Q, 0<r ∧ 0<s ∧ ofBase r+ofBase r≤ofBase s ∧
      ∀ y, d.dist p y≤ofBase r → Room d y (ofBase s) := by
  obtain ⟨K,k,u,pu,j⟩ := loc
  obtain ⟨v,pv,g⟩ := UniformSimpleApproximation.exists_rational_half pu
  obtain ⟨w,pw,t⟩ := UniformSimpleApproximation.exists_rational_half pv
  obtain ⟨s,ps,b⟩ := UniformSimpleApproximation.exists_rational_half pw
  obtain ⟨r,pr,f⟩ := UniformSimpleApproximation.exists_rational_half ps
  have nr : (0:C)≤ofBase r := ofBase_le_iff.mpr pr.le
  have ns : (0:C)≤ofBase s := ofBase_le_iff.mpr ps.le
  have nw : (0:C)≤ofBase w := ofBase_le_iff.mpr pw.le
  have rs : (ofBase r:C)≤ofBase s := (le_add_of_nonneg_right nr).trans_eq
    ((ofBase_add _ _).symm.trans (congrArg ofBase f))
  have sw : (ofBase s:C)≤ofBase w := (le_add_of_nonneg_right ns).trans_eq
    ((ofBase_add _ _).symm.trans (congrArg ofBase b))
  have wv : (ofBase w:C)≤ofBase v := (le_add_of_nonneg_right nw).trans_eq
    ((ofBase_add _ _).symm.trans (congrArg ofBase t))
  refine ⟨r,s,pr,ps,?_,fun y l => ⟨K,k,fun x z => j x ?_⟩⟩
  · rw [←ofBase_add,f]
  rw [←ofBase_add,b,←ofBase_add,t] at z
  rw [←g,ofBase_add]
  exact (d.triangle p y x).trans (BracketedReal.add_le_add (l.trans ((rs.trans sw).trans wv)) z)

end Annuli

end PhiMeans.ChoiceFree.PHI1
