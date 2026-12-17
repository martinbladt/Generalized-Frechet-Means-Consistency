module
public import PHI1Paper.PathMetric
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



variable {A : (C → X) → C → Prop} {g : X → Tangent n} {R : C}

/-- Local length comparisons in coordinates. No metric, choice of charts
or total inverse on the whole space is included in these hypotheses.
The value of g off the short-trip neighborhood is immaterial. -/
structure GaussBall (A : (C → X) → C → Prop) (p : X) (f : Tangent n → X)
    (g : X → Tangent n) (R : C) : Prop where
  positive : 0<R
  base : f 0=p
  lower : ∀ y l, Trip A p y l → l≤R → f (g y)=y ∧ norm (g y)≤l
  radial : ∀ u, norm u≤R → ∀ t : C, 0≤t → t≤1 →
    Trip A (f (t • u)) (f u) ((1-t)*norm u)
  chords : ∀ ε : C, 0<ε → ∃ s : C, 0<s ∧ ∀ u, norm u≤s → ∀ v, norm v≤s →
    ∃ l, Trip A (f u) (f v) l ∧ l≤(1+ε)*(euclid n).dist u v

def GaussCharts (A : (C → X) → C → Prop) (n : ℕ) :=
  ∀ p : X, ∃ (f : Tangent n → X), ∃ g R, GaussBall A p f g R

def Nearby (A : (C → X) → C → Prop) (x y : X) (r : C) :=
  ∃ l, Trip A x y l ∧ l≤r

include em in
theorem GaussCharts.separated (a : GaussCharts A n) : SeparatedRoutes A := by
  intro x y ne
  obtain ⟨f,g,R,h⟩ := a x
  rcases em (Nearby A x y R) with ⟨l,t,b⟩|u
  · obtain ⟨e,q⟩ := h.lower y l t b
    have pos : 0<norm (g y) := lt_of_le_of_ne (norm_nonnegative _) (by
      intro z
      rw [(norm_eq_zero_iff _).mp z.symm,h.base] at e
      exact ne e)
    refine ⟨_,pos,?_⟩
    intro m k
    rcases cut_le_total_of_em em m R with s|s
    · exact (h.lower _ _ k s).2
    exact (q.trans b).trans s
  refine ⟨_,h.positive,?_⟩
  intro m k
  rcases cut_le_total_of_em em m R with s|s
  · exact (u ⟨m,k,s⟩).elim
  exact s

theorem GaussBall.ray (h : GaussBall A p f g R) {v : Tangent n} (u : norm v≤R) :
    Trip A p (f v) (norm v) := by
  have t := h.radial v u 0 le_rfl CutAtomCompletion.one_positive.le
  rwa [zeroScale,h.base,sub_zero,one_mul] at t

theorem GaussBall.realized (r : Routes A) (s : SeparatedRoutes A)
    (h : GaussBall A p f g R) (u : Nearby A p y R) :
    f (g y)=y ∧ norm (g y)=(pathMetric em r s).dist p y ∧
    Trip A p y ((pathMetric em r s).dist p y) := by
  obtain ⟨l,t,b⟩ := u
  obtain ⟨e,q⟩ := h.lower _ _ t b
  have v := h.ray (q.trans b)
  rw [e] at v
  have eq : norm (g y)=(pathMetric em r s).dist p y := by
    refine BracketedReal.le_antisymm ((r.glb em p y).1 _ ?_) ((r.glb em p y).2 _ v)
    intro m k
    rcases cut_le_total_of_em em m R with w|w
    · exact (h.lower _ _ k w).2
    exact (q.trans b).trans w
  exact ⟨e,eq,eq ▸ v⟩

theorem near_of_lt (r : Routes A) (s : SeparatedRoutes A)
    (u : (pathMetric em r s).dist x y<R) : Nearby A x y R := by
  obtain ⟨l,t,b⟩ := r.near em x y (sub_pos.mpr u)
  change l≤(pathMetric em r s).dist x y+(R-(pathMetric em r s).dist x y) at b
  exact ⟨l,t,b.trans_eq (by ring)⟩

theorem GaussBall.normal (r : Routes A) (s : SeparatedRoutes A)
    (h : GaussBall A p f g R) :
    ∃ T : C, NormalBall (pathMetric em r s) p f T := by
  let T := cutHalf*R
  have pos : 0<T := CutScalars.product_positive em _ _
    (positive_gap (natReciprocal_pos 1)) h.positive
  have lt : T<R := (lt_add_of_pos_right T pos).trans_eq (cutHalf_mul_add_self R)
  refine ⟨T,pos,?_,?_,?_⟩
  · intro y b
    obtain ⟨e,l,_⟩ := h.realized em r s (near_of_lt em r s (b.trans_lt lt))
    exact ⟨_,e,l⟩
  · intro v b t pt le
    exact (r.glb em _ _).2 _ (h.radial v (b.trans lt.le) t pt le)
  · intro ε pe
    obtain ⟨a,pa,u⟩ := h.chords ε pe
    refine ⟨a,pa,?_⟩
    intro x h1 y h2
    obtain ⟨l,k,m⟩ := u x h1 y h2
    exact ((r.glb em _ _).2 _ k).trans m

theorem GaussCharts.normal (r : Routes A) (a : GaussCharts A n) :
    NormalNeighborhoods (pathMetric em r (a.separated em)) n := by
  intro p
  obtain ⟨f,g,R,h⟩ := a p
  exact ⟨f,h.normal em r _⟩


end PhiMeans.ChoiceFree.PHI1.Hausdorff
