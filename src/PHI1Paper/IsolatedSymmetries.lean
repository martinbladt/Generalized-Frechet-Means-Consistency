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

variable {n : ℕ} {p q : X} {c : C}

/-- Uniqueness inside a small convex neighborhood. -/
def LocalMidpoints (d : DistanceData C X) : Prop :=
  ∀ z, ∃ r : C, 0<r ∧ ∀ x y, d.dist z x≤r → d.dist z y≤r → ∀ u v,
    Between d x u y → d.dist u x=d.dist u y →
    Between d x v y → d.dist v x=d.dist v y → u=v

/-- Symmetric-space condition using isolated fixed points of isometric involutions. -/
def IsolatedSymmetries (d : DistanceData C X) : Prop :=
  ∀ z, ∃ (R : X ≃ X) (r : C), (∀ a b, d.dist (R a) (R b)=d.dist a b) ∧
    (∀ x, R (R x)=x) ∧ R z=z ∧ 0<r ∧ ∀ x, d.dist z x≤r → R x=x → x=z

include em in
theorem reflection_of_isolated (div : Divisible d) (con : LocalMidpoints d)
    (sy : IsolatedSymmetries d) : LocalReflections d := by
  intro z
  obtain ⟨R,r,i,j,a,b,g⟩ := sy z
  obtain ⟨s,t,h⟩ := con z
  have two : 0<(1:C)+1 := add_pos CutAtomCompletion.one_positive CutAtomCompletion.one_positive
  obtain ⟨u,pu,eu⟩ := divide_pos em two b
  obtain ⟨δ,pδ,ds,du,_⟩ := smaller em t pu pu
  refine ⟨R,δ,i,a,pδ,?_⟩
  intro x l
  have k := i z x
  rw [a] at k
  rcases em (x=R x) with e|e
  · have m : u+u=r := by simpa only [add_mul,one_mul] using eu
    have y := g x ((l.trans du).trans ((le_add_of_nonneg_right pu.le).trans m.le)) e.symm
    rw [←e,y]
    unfold Between
    rw [(d.eq_zero_iff _ _).mpr rfl,_root_.zero_add]
  obtain ⟨w,wx,ww,_⟩ := midpoint em div x (R x) e
  have rw' : Between d x (R w) (R x) := by
    have v := i (R x) w
    rw [j] at v
    unfold Between
    rw [v,i,d.symmetric (R x) w,_root_.add_comm,d.symmetric w x]
    exact wx
  have rw'' : d.dist (R w) x=d.dist (R w) (R x) := by
    have y := i w (R x)
    rw [j] at y
    rw [y,i,ww]
  have fixed := h x (R x) (l.trans ds) (k.trans_le (l.trans ds)) (R w) w rw' rw'' wx ww
  have le : d.dist x w≤d.dist z x := by
    have v := d.triangle x z (R x)
    rw [show d.dist x (R x)=_ from wx,←ww,d.symmetric w x,k,d.symmetric x z] at v
    rcases cut_le_total_of_em em (d.dist x w) (d.dist z x) with l'|l'
    · exact l'
    exact le_of_add_le_add_right ((BracketedReal.add_le_add le_rfl l').trans v)
  have wle : d.dist z w≤r := by
    refine (d.triangle z x w).trans ((BracketedReal.add_le_add (l.trans du)
      (le.trans (l.trans du))).trans_eq ?_)
    simpa only [add_mul,one_mul] using eu
  exact g w wle fixed ▸ wx

include em in
theorem atlas_bisector [MeasurableSpace X] [MeasurableSpace (Tangent n)]
    (proper : BallCompact d) (length : LengthConverse.Intrinsic d)
    (a : NormalAtlas d n) (borel : CutBorelMeasurable d)
    (tBorel : CutBorelMeasurable (euclid n)) (H : Supplied d n c)
    (V : Volume (euclid n) 0 n c) (ne : p≠q) :
    MeasurableSet (bisector d p q) ∧ H.mass (bisector d p q)=some 0 := by
  obtain ⟨_,h,_⟩ := a p
  exact global_bisector em proper length (opposites_of_atlas em a) h borel tBorel H V ne

include em in
theorem atlas_windows [MeasurableSpace X] [MeasurableSpace (Tangent n)]
    (proper : BallCompact d) (length : LengthConverse.Intrinsic d)
    (a : NormalAtlas d n) (tBorel : CutBorelMeasurable (euclid n))
    (V : Volume (euclid n) 0 n c) (H : Supplied d n c) (z : X) : FiniteWindows H z := by
  obtain ⟨_,h,_⟩ := a z
  exact finite_from_tangent em H tBorel V (h.radial em (opposites_of_atlas em a) proper length)

include em in
theorem atlas_symm [MeasurableSpace (Tangent n)] (z : X)
    (proper : BallCompact d) (length : LengthConverse.Intrinsic d)
    (a : NormalAtlas d n) (con : LocalMidpoints d) (sy : IsolatedSymmetries d)
    (tBorel : CutBorelMeasurable (euclid n)) (V : Volume (euclid n) 0 n c) :
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ (H : Supplied d n c) (μ : CutMeasure X) (ρ φ : C → C),
    HasPositiveLowerBound μ.total →
    (∀ t, 0≤t → 0≤ρ t) → (∀ t, 0≤t → 0≤φ t) →
    StrictAntiOn ρ (metricDistanceInterval d) → StrictMonoOn φ (Ici 0) →
    HasCoherentWindowDensity μ (H.volume em (atlas_windows em proper length a tBorel V H z)).windows
      (fun x => ρ (d.dist z x)) →
    (∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) →
    radialMinimizers μ d φ = {z} := by
  obtain ⟨_,h,_⟩ := a z
  exact symm_supplied em proper length (opposites_of_atlas em a) h
    (reflection_of_isolated em (divide_chord em proper length) con sy) tBorel V

end PhiMeans.ChoiceFree.PHI1.Hausdorff

