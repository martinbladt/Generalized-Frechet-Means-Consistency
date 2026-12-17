module
public import PHI1Paper.NormalAtlas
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


/-- Exact splitting at all sufficiently short radii. The radius may
depend on the first point, independently of the final destination. -/
def LocalSplitting (d : DistanceData C X) : Prop :=
  ∀ p, ∃ R : C, 0<R ∧ ∀ y r, 0≤r → r≤R → r≤d.dist p y →
    ∃ z, d.dist p z=r ∧ Between d p z y

include em in
theorem NormalData.compact_image (h : NormalData d p f) (R : C) (hr : 0≤R) :
    HasFiniteCutOpenSubcovers.{0,0} d (f '' {u | (euclid n).dist 0 u ≤ R}) := by
  refine PHI1Paper.FiniteCoordinateCompactness.HasFiniteCutOpenSubcovers.image
    (tangent_compact em n 0 R hr) f ?_
  obtain ⟨L,pl,b⟩ := h.lip em R hr
  intro ε pε
  obtain ⟨t,pt,k⟩ := divide_pos em pl (positive_gap pε)
  obtain ⟨δ,pδ,l⟩ := CutScalars.positive_lower_of_pos em pt
  refine ⟨δ,pδ,?_⟩
  intro u hu v hv e
  have a : ∀ w, (euclid n).dist 0 w≤R → norm w≤R := by
    intro w
    rw [(euclid n).symmetric,rad_eq]
    exact fun g => g
  exact ((b u (a _ hu) v (a _ hv)).trans (mul_le_mul_of_nonneg_left
    (e.trans (ofBase_le_of_lower l)) pl.le)).trans_eq k

include em in
theorem NormalData.compact_ball (h : NormalData d p f) (R : C) (hr : 0≤R)
    (lift : ∀ x, d.dist p x≤R → ∃ v, f v=x ∧ norm v=d.dist p x) :
    HasFiniteCutOpenSubcovers.{0,0} d {x | d.dist p x≤R} := by
  have eq : {x | d.dist p x≤R} = f '' {u | (euclid n).dist 0 u ≤ R} := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      obtain ⟨v,a,b⟩ := lift x hx
      exact ⟨v,by change (euclid n).dist 0 v≤R; rw [(euclid n).symmetric,rad_eq,b];exact hx,a⟩
    · rintro ⟨v,a,rfl⟩
      change (euclid n).dist 0 v≤R at a
      rw [(euclid n).symmetric,rad_eq] at a
      exact (h.short em v).trans a
  rw [eq]
  exact h.compact_image em R hr

include em in
theorem local_splitting (a : NormalAtlas d n) (length : LengthConverse.Intrinsic d) :
    LocalSplitting d := by
  intro p
  obtain ⟨f,h,_⟩ := a p
  obtain ⟨R,pR,k⟩ := h.chart
  refine ⟨R,pR,?_⟩
  intro y r hr rR hy
  have compact := h.compact_ball em r hr (fun v hv => k v (hv.trans rR))
  obtain ⟨v,e,_⟩ := LengthConverse.split em length p y r hr hy 1
    ConstructiveRational.zero_lt_fraction_one
  obtain ⟨x,_,b,g⟩ := minimize em compact
    ((distance_scalar d p).closed em (Scalar.const d r)) (scalar_distance d y) ⟨v,e.le,e⟩
  refine ⟨x,b,BracketedReal.le_antisymm (d.triangle _ _ _) ?_⟩
  apply close_le em CutAtomCompletion.one_positive
  intro ε t
  obtain ⟨z,j,w⟩ := LengthConverse.split em length p y r hr hy ε t
  rw [_root_.one_mul]
  exact (BracketedReal.add_le_add b.le (g z j.le j)).trans w

end PhiMeans.ChoiceFree.PHI1.Hausdorff
