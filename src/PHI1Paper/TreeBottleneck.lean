module
public import PHI1Paper.TreeIntrinsic
@[expose] public section

namespace PHI1Paper.Tripod
open PhiMeans.ChoiceFree PHI1ACFree MaskAlgebra ClusterHeights
open ProperTreeCoordinates TreeRayPoints TreeRayCoordinateBridge NormalizedCompletion SourceCentering
open TreeSourceCompactness SourceMetric SourceConeMetric SourceEuclidean FiniteCutContinuity FiniteCoordinateCompactness
open PHI1ACFree.CompactAnalysis
open BracketedReal (cutDistanceData)
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 2300000
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
private local instance : IsOrderedRing C := CutScalars.orderedRing
private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
variable (em : ∀ P : Prop, P ∨ ¬P)
variable {n : ℕ} {S : Set (Matrix C n)} {x y z : Matrix C n} {l m : C}

def Straddles (x y : C) := (x≤0 ∧ 0≤y) ∨ (y≤0 ∧ 0≤x)

include em in
theorem scalar_cross {f : C → C} (q : ScalarModulus cutDistanceData f)
    (a : f 0≤0) (b : 0≤f 1) : ∃ t, 0≤t ∧ t≤1 ∧ f t=0 := by
  apply cutScalar_intermediateValue_of_localModulus em f _ _ _ CutAtomCompletion.one_positive.le a b
  intro t _ _ ε p
  obtain ⟨δ,h,v⟩ := q ε p
  exact ⟨δ,h,fun u _ _ k => v t trivial u trivial k⟩

include em in
theorem scalar_zero {f : C → C} (q : ScalarModulus cutDistanceData f)
    (a : Straddles (f 0) (f 1)) : ∃ t, 0≤t ∧ t≤1 ∧ f t=0 := by
  rcases a with h|h
  · exact scalar_cross em q h.1 h.2
  obtain ⟨t,u,v,w⟩ := scalar_cross em (scalar_neg q) (neg_nonpos.mpr h.2) (neg_nonneg.mpr h.1)
  exact ⟨t,u,v,neg_eq_zero.mp w⟩

def gate (a b c : Fin n) (x : Matrix C n) := (x a b-x a c) ⊔ (x a b-x b c)
def tie (a b c : Fin n) (x : Matrix C n) := x a b=x a c ∧ x a b=x b c
include em in
theorem gate_tie (a b c : Fin n) (p : Ultra x) (t : gate a b c x=0) : tie a b c x := by
  have q := sup_le_iff.mp t.le
  have u := sub_nonpos.mp q.1
  have v := sub_nonpos.mp q.2
  rcases NativeClusterCoefficients.total em (x a b-x a c) (x a b-x b c) with w|w
  · rw [gate,sup_eq_right.mpr w] at t
    have r := sub_eq_zero.mp t
    have z := p.2.2.2 a c b
    rw [p.2.1 c b,←r] at z
    exact ⟨le_antisymm u (z.elim id id),r⟩
  rw [gate,sup_eq_left.mpr w] at t
  have r := sub_eq_zero.mp t
  have z := p.2.2.2 b c a
  rw [p.2.1 b a,p.2.1 c a,←r] at z
  exact ⟨r,le_antisymm v (z.elim id id)⟩

include em in
theorem split_sign (a b c : C) (h : Straddles a c) :
    Straddles a b ∨ Straddles b c := by
  rcases NativeClusterCoefficients.total em b 0 with q|q <;> rcases h with t|t
  · exact .inr (.inl ⟨q,t.2⟩)
  · exact .inl (.inr ⟨q,t.2⟩)
  · exact .inl (.inl ⟨t.1,q⟩)
  exact .inr (.inr ⟨t.1,q⟩)

include em in
theorem bottleneck (a b c : Fin n) (sub : S ⊆ cone n) (w : Walk S x y l)
    (h : Straddles (gate a b c x) (gate a b c y)) :
    ∃ z ∈ S, tie a b c z ∧ distance x z+distance z y≤l := by
  induction w with
  | leg f v q s k =>
    have u : ScalarModulus cutDistanceData (fun t => gate a b c (f t)) :=
      scalar_sup (scalar_sub (q a b) (q a c)) (scalar_sub (q a b) (q b c))
    obtain ⟨t,r,d,e⟩ := scalar_zero em u h
    refine ⟨f t,s t r d,gate_tie em a b c (sub (s t r d)) e,?_⟩
    exact (add_le_add (k 0 t le_rfl r d) (k t 1 r d le_rfl)).trans_eq (by ring)
  | back w ih =>
    obtain ⟨t,p,j,k⟩ := ih (Or.symm h)
    obtain ⟨f,g,_⟩ := walk_bound sub w
    refine ⟨t,p,j,?_⟩
    rw [chord_sym (sub g) (sub p),chord_sym (sub p) (sub f),add_comm]
    exact k
  | @join x y z u v w w' ih ih' =>
    obtain ⟨f,g,k⟩ := walk_bound sub w
    obtain ⟨_,i,k'⟩ := walk_bound sub w'
    rcases split_sign em _ (gate a b c y) _ h with r|r
    · obtain ⟨t,p,j,d⟩ := ih r
      refine ⟨t,p,j,?_⟩
      exact (add_le_add_right (chord_tri (sub p) (sub g) (sub i)) _).trans
        ((add_assoc _ _ _).ge.trans (add_le_add d k'))
    obtain ⟨t,p,j,d⟩ := ih' r
    refine ⟨t,p,j,?_⟩
    exact (add_le_add_left (chord_tri (sub f) (sub g) (sub p)) _).trans
      ((add_assoc _ _ _).le.trans (add_le_add k d))

end PHI1Paper.Tripod
