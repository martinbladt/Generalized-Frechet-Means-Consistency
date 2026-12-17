module
public import PHI1Paper.SpreadTests
public import PHI1Paper.MetricIntervals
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

namespace Spread
open PHI1Paper.CutUniqueValue
open PHI1ACFree
set_option maxHeartbeats 2000000
variable (em : ∀ P : Prop, P ∨ ¬P)
variable {X : Type} {d : DistanceData C X}
open Hausdorff PHI1Paper.Specialize

def numeral (k : ℕ) : C := ofBase (k : Q)

theorem numeral_nonneg (k : ℕ) : 0≤numeral k :=
  ofBase_le_iff.mpr (constructiveRational_natCast_nonnegative k)

include em in
theorem ceiling {x : C} (p : 0≤x) :
    ∃ k, x<numeral k ∧ numeral k≤1+x := by
  obtain ⟨r,_,h⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge x
  obtain ⟨n,hn⟩ := Archimedean.arch (r+1) (by decide : (0 : Q) < 1)
  have f : r+1≤(n : Q) := by simpa only [nsmul_one] using hn
  have g : ofBase r<numeral n := by
    have a := (lt_add_of_pos_right r ConstructiveRational.zero_lt_fraction_one).trans_le f
    exact lt_of_le_of_ne (ofBase_le_iff.mpr a.le) (fun u => (not_le_of_gt a) (ofBase_le_iff.mp u.ge))
  obtain ⟨k,⟨u,v⟩,_⟩ := existsUnique_leastHit em (fun i => x<numeral i) ⟨n,h.trans_lt g⟩
  refine ⟨k,u,?_⟩
  cases k with
  | zero =>
    have e : numeral 0=0 := by unfold numeral;rw [Nat.cast_zero];rfl
    exact (not_le_of_gt u (e.trans_le p)).elim
  | succ k =>
    have l : numeral k≤x := by
      rcases cut_le_total_of_em em (numeral k) x with t|t
      · exact t
      rcases em (x=numeral k) with a|a
      · exact a.ge
      exact (v k (Nat.lt_succ_self k) (lt_of_le_of_ne t a)).elim
    have z : numeral (k+1)=1+numeral k := by
      unfold numeral;rw [Nat.cast_succ,ofBase_add,_root_.add_comm];rfl
    exact z.trans_le (BracketedReal.add_le_add le_rfl l)

def exceptional (f g : X → C) (n : ℕ) (B : C) :=
  {x | g x<B ∧ factor n*(1+B)<f x}

include em in
theorem exceptional_open {f g : X → C} (a : Scalar d f) (b : Scalar d g) (n : ℕ) (B : C) :
    IsCutOpenIn d univ (exceptional f g n B) := by
  intro x _ v
  have p := ((fixed (localAt x d.dist) B).sub (b x)).pos em (sub_pos.mpr v.1)
  have q := ((a x).sub (fixed _ (factor n*(1+B)))).pos em (sub_pos.mpr v.2)
  obtain ⟨r,u,t⟩ := (localAt x d.dist).both p q
  exact ⟨r,u,fun y _ h => ⟨sub_pos.mp (t y h).1,sub_pos.mp (t y h).2⟩⟩

def BoundOn (T : Set X) (f g : X → C) :=
  ∃ K : C, 0≤K ∧ ∀ x∈T, f x≤K*(1+g x)

include em in
theorem exceptional_sequence (T : Set X) (f g : X → C) (hg : ∀ x, 0≤g x)
    (no : ¬BoundOn T f g) : ∃ B : ℕ → C, (∀ n, 0≤B n) ∧
    ∀ n, ∃ x∈T, x∈exceptional f g n (B n) := by
  let P (n k : ℕ) := ∃ x∈T, x∈exceptional f g n (numeral k)
  have ok (n) : ∃ k, P n k := by
    rcases em (∃ k, P n k) with a|a
    · exact a
    apply False.elim
    apply no
    have nn := factor_nonneg n
    refine ⟨factor n+factor n,BracketedReal.add_nonneg nn nn,?_⟩
    intro x h
    obtain ⟨k,u,v⟩ := ceiling em (hg x)
    have t : f x≤factor n*(1+numeral k) := by
      rcases cut_le_total_of_em em (f x) (factor n*(1+numeral k)) with b|b
      · exact b
      rcases em (factor n*(1+numeral k)=f x) with e|e
      · exact e.ge
      exact (a ⟨k,x,h,u,lt_of_le_of_ne b e⟩).elim
    apply t.trans
    rw [add_mul,←mul_add (factor n)]
    exact cut_mul_le_mul_left (BracketedReal.add_le_add (le_add_of_nonneg_right (hg x)) v) nn
  let P₀ (n k : ℕ) := P n k ∧ ∀ j<k, ¬P n j
  have hit (n) : ∃! k, P₀ n k := existsUnique_leastHit em _ (ok n)
  let B (n) := imageValue (P₀ n) (hit n) numeral
  have t (n) : 0≤B n ∧ ∃ x∈T, x∈exceptional f g n (B n) := by
    obtain ⟨k,r,_⟩ := hit n
    rw [show B n=numeral k from imageValue_eq _ _ _ _ r]
    exact ⟨numeral_nonneg k,r.1⟩
  exact ⟨B,fun n => (t n).1,fun n => (t n).2⟩

/-- Only the possibility of charging a prescribed sequence of open sets
meeting T is used. It is not necessary to select a point in any of them. -/
def Charges (d : DistanceData C X) (T : Set X) :=
  letI : MeasurableSpace X := cutBorelSpace d
  ∀ E : ℕ → Set X, ∀ e : ∀ n, IsCutOpenIn d univ (E n),
    (∀ n, ∃ x∈T, x∈E n) → ∃ ν : CutMeasure X, ∀ n,
      HasPositiveLowerBound (ν.value (E n) (cutBorelSpace_open_measurable d _ (e n)))

include em in
theorem domination {T : Set X} (charge : Charges d T)
    {f g : X → C} (a : Scalar d f) (b : Scalar d g) (hf : ∀ x, 0≤f x) (hg : ∀ x, 0≤g x)
    (o : X) (ho : g o=0) :
    letI : MeasurableSpace X := cutBorelSpace d
    (∀ μ : CutMeasure X, μ.total=1 → HasFiniteValue μ g → HasFiniteValue μ f) →
    BoundOn T f g := by
  letI : MeasurableSpace X := cutBorelSpace d
  intro trans
  rcases em (BoundOn T f g) with ok|no
  · exact ok
  obtain ⟨B,l,r⟩ := exceptional_sequence em T f g hg no
  let E := fun n => exceptional f g n (B n)
  have e (n) : IsCutOpenIn d univ (E n) := exceptional_open em a b n (B n)
  obtain ⟨ν,p⟩ := charge _ e r
  exact (event_test em f g hf o ho trans ν E _ p B l
    (fun _ _ h => h.1.le) (fun _ _ h => h.2.le)).elim

end Spread

end PhiMeans.ChoiceFree.PHI1
