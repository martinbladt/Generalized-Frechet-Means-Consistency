module
public import PHI1Paper.GlobalOuterNull
public import PHI1Paper.Native.ChoiceFreeCutMeasureFiniteGluing
@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1.Hausdorff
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

open PHI1ACFree PHI1Paper.Specialize
set_option maxHeartbeats 1300000
variable (em : ∀ P : Prop, P ∨ ¬P)
variable {X : Type} {d : DistanceData C X} {a b x y z w : X}

open CutEuclidean PHI1Paper.FiniteCoordinateCompactness
variable {n : ℕ} {p : X} {f : Tangent n → X}


open SquareIndexing Lee.Constructive.CountableCoding
open PHI1Paper.CutUniqueValue
variable {q : X} {c s t L : C}

def AtMost (v : Option C) (b : C) := ∃ a : C, v=some a ∧ 0≤a ∧ a≤b

theorem AtMost.increase {v : Option C} {a b : C} (h : AtMost v a) (l : a≤b) :
    AtMost v b := by
  obtain ⟨x,e,p,k⟩ := h
  exact ⟨x,e,p,k.trans l⟩

include em in
theorem atMost_zero {v : Option C} (h : ∀ b : C, 0<b → AtMost v b) :
    v=some 0 := by
  obtain ⟨x,r,p,_⟩ := h 1 CutAtomCompletion.one_positive
  rw [r]
  apply congrArg some
  apply BracketedReal.le_antisymm _ p
  apply close_le em CutAtomCompletion.one_positive
  intro t pt
  obtain ⟨y,e,_,k⟩ := h _ (positive_gap pt)
  rw [r] at e
  rw [_root_.one_mul,_root_.zero_add,Option.some.inj e]
  exact k

variable [MeasurableSpace X]

/-- Basic inequalities for a Borel volume, permitting infinite mass.
Only finite covering bounds and closure of null sets under countable
unions are required. No identification with a metric measure is used. -/
structure BorelBounds (X : Type) [MeasurableSpace X] where
  mass : ∀ E : Set X, MeasurableSet E → Option C
  empty : mass ∅ MeasurableSet.empty=some 0
  two : ∀ {E F G : Set X} (m : MeasurableSet E) (u : MeasurableSet F) (v : MeasurableSet G),
    E ⊆ F ∪ G → ∀ {a b : C}, AtMost (mass F u) a → AtMost (mass G v) b → AtMost (mass E m) (a+b)
  null : ∀ (A : ℕ → Set X) (m : ∀ i, MeasurableSet (A i)),
    (∀ i, mass (A i) (m i)=some 0) →
    mass (⋃ i, A i) (MeasurableSpace.measurableSet_iUnion _ A m)=some 0

def fromFinite (em : ∀ P : Prop, P ∨ ¬P) (μ : CutMeasure X) : BorelBounds X where
  mass E h := some (μ.value E h)
  empty := congrArg some μ.value_empty
  two := by
    intro E F G m u v sub a b h k
    obtain ⟨x,e,_,l⟩ := h
    obtain ⟨y,g,_,r⟩ := k
    refine ⟨μ.value E m,rfl,μ.nonnegative _ _,?_⟩
    exact (CutMeasure.value_le_subset_of_em em μ m (measurableSet_union u v) sub).trans
      ((CutMeasure.value_union_le_of_em em μ u v).trans (BracketedReal.add_le_add
        ((Option.some.inj e).trans_le l) ((Option.some.inj g).trans_le r)))
  null := by
    intro A m h
    apply congrArg some
    exact MeasureUniqueness.value_iUnion_zero_of_em em μ A m (fun i => Option.some.inj (h i))

variable (V : BorelBounds X)
def BallControl (d : DistanceData C X) (V : BorelBounds X) (n : ℕ) (x : X) (r : Q) (L : C) :=
  ∀ y, d.dist x y≤ofBase r → ∀ t : Q, 0≤t → t≤r →
    ∀ h : MeasurableSet {z | d.dist y z≤ofBase t},
      AtMost (V.mass _ h) (L*ofBase t^n)

/-- Constants and chart neighborhoods may vary with the point. -/
def LocalBallGrowth (d : DistanceData C X) (V : BorelBounds X) (n : ℕ) :=
  ∀ x, ∃ (r : Q) (L : C), 0<r ∧ 0<L ∧ BallControl d V n x r L

theorem compact_ball_growth (g : LocalBallGrowth d V n) {K : Set X}
    (compact : HasFiniteCutOpenSubcovers.{0,0} d K) :
    ∃ (δ : Q) (L : C), 0<δ ∧ 0<L ∧ ∀ x∈K, ∀ t : Q, 0≤t → t≤δ →
      ∀ h : MeasurableSet {z | d.dist x z≤ofBase t}, AtMost (V.mass _ h) (L*ofBase t^n) := by
  let J := {a : X × Q × C // 0<a.2.1 ∧ 0<a.2.2 ∧ BallControl d V n a.1 a.2.1 a.2.2}
  let U := fun i : J => cutRationalOpenBall d i.val.1 i.val.2.1
  have cover : ∀ x ∈ K, ∃ i : J, x ∈ U i := by
    intro x _
    obtain ⟨r,L,p,s,w⟩ := g x
    exact ⟨⟨(x,r,L),p,s,w⟩,0,p,((d.eq_zero_iff x x).mpr rfl).le⟩
  obtain ⟨l,hl⟩ := compact J U (fun i => isCutOpenIn_cutRationalOpenBall _ _ _ _) cover
  obtain ⟨δ,p,c⟩ := exists_positive_rational_lowerBound_of_list (fun i : J => i.val.2.1)
    (fun i => i.property.1) l
  obtain ⟨L,w,k⟩ := finite_upper (fun i : J => i.val.2.2) (fun i => i.property.2.1) l
  refine ⟨δ,L,p,w,?_⟩
  intro x hx t pt le h
  obtain ⟨i,hi,s,a,b⟩ := hl x hx
  have lo : d.dist i.val.1 x ≤ ofBase i.val.2.1 := b.trans (ofBase_le_iff.mpr a.le)
  exact (i.property.2.2 x lo t pt (le.trans (c i hi)) h).increase
    (mul_le_mul_of_nonneg_right (k i hi) (power_bound (ofBase_le_iff.mpr pt) le_rfl n).1)

end PhiMeans.ChoiceFree.PHI1.Hausdorff
