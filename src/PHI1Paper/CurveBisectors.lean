module
public import PHI1Paper.GaussCharts
public import PHI1Paper.GlobalOuterNull
public import PHI1Paper.GridTheorems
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



variable {A : (C → X) → C → Prop}

/-- A radial curve may be recentered in another Gauss chart on
each short parameter interval. The tangent coordinate of the new
endpoint is specified only by its length. -/
def Recenter (A : (C → X) → C → Prop) (n : ℕ) (x y : X) (l : C) :=
  ∃ (F : Tangent n → X), ∃ g R, GaussBall A x F g R ∧
    F (g y)=y ∧ norm (g y)=l ∧ l≤R

theorem Recenter.exact (r : Routes A) (s : SeparatedRoutes A) {l : C}
    (m : Recenter A n x y l) : (pathMetric em r s).dist x y=l := by
  obtain ⟨F,g,R,h,e,t,u⟩ := m
  have b := h.ray (t.trans_le u)
  rw [e,t] at b
  exact (h.realized em r s (y:=y) ⟨l,b,u⟩).2.1.symm.trans t

/-- Continuation of the same radial curves for all nonnegative times,
and a length bound for images of short chords at arbitrary vectors. -/
structure CompleteChart (A : (C → X) → C → Prop) (p : X) (f : Tangent n → X) : Prop where
  localChart : ∃ g R, GaussBall A p f g R
  shift : ∀ v, ∀ t : C, 0≤t → Locally cutDistanceData
    (fun s u _ => 0≤s → s≤u → Recenter A n (f (s • v)) (f (u • v)) ((u-s)*norm v)) t
  chords : ∀ v, Locally (euclid n)
    (fun x y L => ∃ l, Trip A (f x) (f y) l ∧ l≤L*(euclid n).dist x y) v

def CompleteCharts (A : (C → X) → C → Prop) (n : ℕ) :=
  ∀ p : X, ∃ f : Tangent n → X, CompleteChart A p f

theorem CompleteCharts.charts (a : CompleteCharts A n) : GaussCharts A n := by
  intro p
  obtain ⟨f,h⟩ := a p
  exact ⟨f,h.localChart⟩

theorem CompleteCharts.atlas (r : Routes A) (s : SeparatedRoutes A) (a : CompleteCharts A n) :
    NormalAtlas (pathMetric em r s) n := by
  intro p
  obtain ⟨f,h⟩ := a p
  obtain ⟨g,R,u⟩ := h.localChart
  obtain ⟨T,k⟩ := u.normal em r s
  refine ⟨f,⟨u.base,⟨T,k.positive,k.lift⟩,?_,?_⟩,k.upper.estimate em⟩
  · intro v t ht
    obtain ⟨δ,L,b,c,m⟩ := h.shift v t ht
    exact ⟨δ,L,b,c,fun w z w' z' i j => (m w z w' z' i j).exact em r s⟩
  · intro v
    obtain ⟨δ,L,b,c,m⟩ := h.chords v
    refine ⟨δ,L,b,c,?_⟩
    intro w z w' z'
    obtain ⟨l,t,le⟩ := m w z w' z'
    exact ((r.glb em _ _).2 _ t).trans le

def extendedPathMetric (r : Routes A) (a : CompleteCharts A n) : DistanceData C X :=
  pathMetric em r (a.charts.separated em)

theorem path_bisector_outer {q : X} {c : C} (r : Routes A) (a : CompleteCharts A n)
    (ne : p≠q) (hc : 0≤c) :
    let d := extendedPathMetric em r a
    letI : MeasurableSpace X := cutBorelSpace d
    MeasurableSet (bisector d p q) ∧
      (∀ δ b : C, 0<δ → 0<b → Budget d n c (bisector d p q) δ b) ∧
      ¬Lower d n c (bisector d p q) 0 :=
  bisector_outer_zero em (a.atlas em r _) (path_intrinsic em r _) ne hc

theorem path_bisector {q : X} {c : C} (r : Routes A) (a : CompleteCharts A n)
    (ne : p≠q) (hc : 0≤c) :
    let d := extendedPathMetric em r a
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ H : Supplied d n c, MeasurableSet (bisector d p q) ∧ H.mass (bisector d p q)=some 0 :=
  by
  letI : MeasurableSpace X := cutBorelSpace (extendedPathMetric em r a)
  exact fun H => grid_bisector em (a.atlas em r _) (path_intrinsic em r _)
    (cutBorelSpace_open_measurable _) hc H ne


end PhiMeans.ChoiceFree.PHI1.Hausdorff
