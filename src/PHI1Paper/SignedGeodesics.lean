module
public import PHI1Paper.GermExchange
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


namespace Germ
open CountableCharts Track Rinow LengthConverse
variable {U : ℕ → Set X} {p q : X} {F G : C → X → Prop} {s t : C}

/-- The positive half uses F. The negative half uses G in reverse. -/
def signed (F G : C → X → Prop) (s : C) (x : X) :=
  (0≤s ∧ F s x) ∨ (s≤0 ∧ G (-s) x)

theorem plus (h : Arm d p x F) (k : Arm d p y G) (a : 0≤s)
    (b : signed F G s z) : F s z := by
  rcases b with b|⟨c,u⟩
  · exact b.2
  have t := BracketedReal.le_antisymm c a
  subst s
  rw [neg_zero] at u
  obtain ⟨w,v,_⟩ := h.unique _ le_rfl (d.nonnegative _ _)
  exact (h.zero v).symm.trans (k.zero u) ▸ v

theorem minus (h : Arm d p x F) (k : Arm d p y G) (a : s≤0)
    (b : signed F G s z) : G (-s) z := by
  rcases b with ⟨c,u⟩|b
  · have t := BracketedReal.le_antisymm a c
    subst s
    rw [neg_zero]
    obtain ⟨w,v,_⟩ := k.unique _ le_rfl (d.nonnegative _ _)
    exact (k.zero v).symm.trans (h.zero u) ▸ v
  exact b.2

include em in
theorem single (h : Arm d p x F) (k : Arm d p y G)
    (a : -d.dist p y≤s) (b : s≤d.dist p x) : ∃! z, signed F G s z := by
  rcases cut_le_total_of_em em 0 s with u|u
  · obtain ⟨w,v,m⟩ := h.unique _ u b
    exact ⟨w,.inl ⟨u,v⟩,fun _ e => m _ (plus h k u e)⟩
  obtain ⟨w,v,m⟩ := k.unique _ (neg_nonneg.mpr u) (by simpa only [neg_neg] using neg_le_neg a)
  exact ⟨w,.inr ⟨u,v⟩,fun _ e => m _ (minus h k u e)⟩

include em in
theorem distance (l : Between d x p y) (h : Arm d p x F) (k : Arm d p y G)
    (u : signed F G s z) (v : signed F G t w) (r : s≤t) : d.dist z w=t-s := by
  rcases cut_le_total_of_em em 0 s with a|a
  · exact h.speed r (plus h k a u) (plus h k (a.trans r) v)
  rcases cut_le_total_of_em em t 0 with b|b
  · rw [d.symmetric z w,k.speed (neg_le_neg r) (minus h k b v) (minus h k a u)]
    ring
  rw [d.symmetric z w,cross l h k (plus h k b v) (minus h k a u),sub_eq_add_neg]

/-- Metric definition on a short centred parameter interval. -/
def Unit (d : DistanceData C X) (γ : C → X) (r : C) :=
  ∀ s t : C, -r≤s → s≤t → t≤r → d.dist (γ s) (γ t)=t-s

/-- Only one positive time is required, allowed to depend on the geodesic. -/
def OneMatch (d : DistanceData C X) :=
  ∀ p, ∃ R : X ≃ X, (∀ a b, d.dist (R a) (R b)=d.dist a b) ∧ R p=p ∧
    ∀ γ r, 0<r → Unit d γ r → γ 0=p → ∃ t, 0<t ∧ t≤r ∧ R (γ t)=γ (-t)

/-- A global isometry at each point reverses germs of geodesics.
No uniformity of the time intervals or compatibility of the isometries. -/
def GeodesicSymmetries (d : DistanceData C X) :=
  ∀ p, ∃ R : X ≃ X, (∀ a b, d.dist (R a) (R b)=d.dist a b) ∧
    ∀ γ r, 0<r → Unit d γ r → γ 0=p →
      ∃ δ, 0<δ ∧ ∀ t, 0≤t → t≤δ → t≤r → R (γ t)=γ (-t)

include em in
theorem to_symmetric (spec : HasDescriptions X) (sy : OneMatch d) : Symmetric d := by
  intro p
  obtain ⟨R,i,f,j⟩ := sy p
  refine ⟨R,i,f,?_⟩
  intro x y l a b F G h k
  obtain ⟨r,pr,u,v,_⟩ := smaller em a b b
  obtain ⟨γ,m⟩ := actual em spec (signed F G) p
  have m' (s : C) (e : -r≤s) (q : s≤r) :=
    m s (single em h k ((neg_le_neg v).trans e) (q.trans u))
  have o : -r≤0 := neg_nonpos.mpr pr.le
  have z : γ 0=p := (h.zero (plus h k le_rfl (m' 0 o pr.le))).symm
  obtain ⟨t,pt,lt,g⟩ := j γ r pr
    (fun s t d1 d2 d3 => distance em l h k (m' s d1 (d2.trans d3)) (m' t (d1.trans d2) d3) d2) z
  have w := minus h k (neg_nonpos.mpr pt.le)
    (m' (-t) (neg_le_neg lt) ((neg_nonpos.mpr pt.le).trans pr.le))
  rw [neg_neg] at w
  exact ⟨t,pt,γ t,γ (-t),plus h k pt.le (m' t (o.trans pt.le) lt),w,g⟩

end Germ

end PhiMeans.ChoiceFree.PHI1.Hausdorff
