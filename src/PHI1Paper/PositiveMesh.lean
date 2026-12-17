module
public import PHI1Paper.MetricSegments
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




namespace Mass
variable {c : C} {wgt : X → C}

/-- The canonical thickening of a cover element uses no choice of centre. -/
def thicken (d : DistanceData C X) (S : Set X) (s : Q) : Set X :=
  {z | ∃ x ∈ S, z ∈ cutRationalOpenBall d x s}

theorem thicken_open (d : DistanceData C X) (S : Set X) (s : Q) :
    IsCutOpenIn d univ (thicken d S s) := by
  rintro z _ ⟨x,g,w⟩
  obtain ⟨r,k,l⟩ := isCutOpenIn_cutRationalOpenBall d univ x s z trivial w
  exact ⟨r,k,fun y a b => ⟨x,g,l y a b⟩⟩

section
variable [MeasurableSpace X] {μ : CutMeasure X}
include em in
theorem cover_null (borel : CutBorelMeasurable d)
    {s : Q} (hs : 0<s) (null : ∀ S : Set X, ∀ e : MeasurableSet S,
      ∀ x, (∀ y∈S, d.dist x y≤ofBase s+ofBase s) → μ.value S e=0)
    {E : Set X} (e : MeasurableSet E) {b : C} (cover : Budget d n c E (ofBase s) b) :
    μ.value E e=0 := by
  obtain ⟨U,r,_,cells,sc,diam,_⟩ := cover
  let A (i) := thicken d (U i) s
  have m (i) : MeasurableSet (A i) := borel _ (thicken_open d _ s)
  have z (i) : μ.value _ (m i)=0 := by
    rcases em (∃ x, x∈U i) with ⟨x,h⟩|none
    · apply null _ _ x
      rintro y ⟨v,u,q,t,l⟩
      exact (d.triangle _ v _).trans (BracketedReal.add_le_add
        ((diam _ x h v u).trans (sc i).2) (l.trans (ofBase_le_iff.mpr t.le)))
    have eq : A i=∅ := Set.eq_empty_of_forall_notMem
      (fun _ g => g.elim (fun x u => none ⟨x,u.1⟩))
    exact (μ.value_congr eq _ _).trans μ.value_empty
  have all := MeasureUniqueness.value_iUnion_zero_of_em em μ A m z
  apply BracketedReal.le_antisymm _ (μ.nonnegative _ _)
  apply _root_.le_trans _ all.le
  apply CutMeasure.value_le_subset_of_em em μ e
  intro x h
  obtain ⟨i,_,u⟩ := cells x h
  exact Set.mem_iUnion.mpr ⟨i,x,u,0,hs,((d.eq_zero_iff _ _).mpr rfl).le⟩

include em in
/-- Each positive-height piece of a finite density has covers at every
positive mesh. Otherwise arbitrarily large finite masses are admissible. -/
theorem finite_piece (law : ExtendedDensity μ (Lower d n c) wgt)
    {S : Set X} (m : MeasurableSet S) {a δ : C} (pa : 0<a) (lb : ∀ x∈S, a≤wgt x)
    (pd : 0<δ) : ∃ b, Budget d n c S δ b := by
  rcases em (∃ b, Budget d n c S δ b) with ok|no
  · exact ok
  have rich (r : Q) : Lower d n c S r :=
    ⟨δ,ofBase r+1,pd,lt_add_of_pos_right _ CutAtomCompletion.one_positive,fun h => no ⟨_,h⟩⟩
  let B := μ.value S m+1
  have g : μ.value S m<B := lt_add_of_pos_right _ CutAtomCompletion.one_positive
  obtain ⟨v,u,t⟩ := divide_pos em pa ((μ.nonnegative S m).trans_lt g)
  have l := law.upper m (.add m (fun _ h => h) ⟨u.le,fun r _ => rich r⟩ pa.le lb (.zero _))
  rw [_root_.add_zero,t] at l
  exact (not_le_of_gt g l).elim

include em in
theorem positive_patch (borel : CutBorelMeasurable d)
    (law : ExtendedDensity μ (Lower d n c) wgt) (mass : HasPositiveLowerBound μ.total)
    {s : Q} (hs : 0<s) : ∃ S : Set X, ∃ e : MeasurableSet S,
      ∃ x, (∀ y∈S, d.dist x y≤ofBase s+ofBase s) ∧ μ.value S e≠0 := by
  rcases em (∃ S : Set X, ∃ e : MeasurableSet S,
      ∃ x, (∀ y∈S, d.dist x y≤ofBase s+ofBase s) ∧ μ.value S e≠0) with ok|no
  · exact ok
  have null (S : Set X) (e : MeasurableSet S) (x) (l : ∀ y∈S, d.dist x y≤ofBase s+ofBase s) :
      μ.value S e=0 := by
    rcases em (μ.value S e=0) with t|t
    · exact t
    exact (no ⟨S,e,x,l,t⟩).elim
  have z : μ.total≤0 := by
    apply law.le measurableSet_univ
    intro l w
    generalize h : (Set.univ : Set X)=E at w
    clear h
    induction w with
    | zero => exact le_rfl
    | @add E S a b l m _ f t g _ ih =>
      have ab : a*b≤0 := by
        rcases em (a=0) with rfl|u
        · rw [zero_mul]
        obtain ⟨r,q⟩ := finite_piece em law m (lt_of_le_of_ne t (Ne.symm u)) g (positive_gap hs)
        have eq := cover_null em borel hs null m q
        have upper := law.upper m (.add m (fun _ h => h) f t g (.zero _))
        rwa [eq,_root_.add_zero] at upper
      exact (BracketedReal.add_le_add ab ih).trans_eq (_root_.add_zero _)
  obtain ⟨q,h,l⟩ := mass
  exact (not_le_of_gt h (show q<0 from z _ l).le).elim
end

end Mass
end PhiMeans.ChoiceFree.PHI1.Hausdorff
