module
public import PHI1Paper.SignedGeodesics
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

include em in
theorem one_match (sy : GeodesicSymmetries d) : OneMatch d := by
  intro p
  obtain ⟨R,i,h⟩ := sy p
  rcases em (∃ γ r, 0<r ∧ Unit d γ r ∧ γ 0=p) with ok|no
  · obtain ⟨γ,r,a,b,c⟩ := ok
    obtain ⟨_,u,f⟩ := h γ r a b c
    have fix := f 0 le_rfl u.le a.le
    rw [neg_zero,c] at fix
    refine ⟨R,i,fix,?_⟩
    intro η s l e g
    obtain ⟨δ,w,t⟩ := h η s l e g
    obtain ⟨v,pv,y,z,_⟩ := smaller em w l l
    exact ⟨v,pv,z,t _ pv.le y z⟩
  exact ⟨Equiv.refl _,fun _ _ => rfl,rfl,fun γ r a b c => (no ⟨γ,r,a,b,c⟩).elim⟩

/-- Symmetry on germs expressed entirely by functional graphs. -/
def GraphSymmetries (d : DistanceData C X) :=
  ∀ p, ∃ R : X ≃ X, (∀ a b, d.dist (R a) (R b)=d.dist a b) ∧ R p=p ∧
    ∀ (G : C → X → Prop) (r : C), 0<r →
      (∀ t, -r≤t → t≤r → ∃! x, G t x) → G 0 p →
      (∀ s t, -r≤s → s≤t → t≤r → ∀ u v, G s u → G t v → d.dist u v=t-s) →
        ∃ δ, 0<δ ∧ ∀ t, 0≤t → t≤δ → t≤r → ∀ x, G t x → G (-t) (R x)

include em in
theorem of_graph_symmetries (sy : GraphSymmetries d) : Symmetric d := by
  intro p
  obtain ⟨R,i,f,j⟩ := sy p
  refine ⟨R,i,f,?_⟩
  intro x y l a b F G h k
  obtain ⟨r,pr,u,v,_⟩ := smaller em a b b
  have t (s : C) (e : -r≤s) (q : s≤r) :=
    single em h k ((neg_le_neg v).trans e) (q.trans u)
  have o : -r≤0 := neg_nonpos.mpr pr.le
  obtain ⟨w,z,_⟩ := t 0 o pr.le
  have m : p=w := h.zero (plus h k le_rfl z)
  have p0 : signed F G 0 p := m.symm ▸ z
  obtain ⟨δ,pδ,e⟩ := j (signed F G) r pr t p0
    (fun _ _ _ a _ _ _ c g => distance em l h k c g a)
  obtain ⟨s,ps,sδ,sr,_⟩ := smaller em pδ pr pr
  obtain ⟨a,b,_⟩ := t s (o.trans ps.le) sr
  have q := minus h k (neg_nonpos.mpr ps.le) (e s ps.le sδ sr a b)
  rw [neg_neg] at q
  exact ⟨s,ps,a,R a,plus h k ps.le b,q,rfl⟩

include em in
theorem symmetric_graphs (l : Intrinsic d) (basis : Basis d U) (loc : ∀ x, CompactAt d x)
    (comp : CompleteGraphs d) (sy : GraphSymmetries d) (p : X) (n : ℕ) (c : C) :
    CenterConclusion d p n c :=
  centre em l basis loc comp (of_graph_symmetries em sy) p n c

include em in
theorem geodesic_mean (l : Intrinsic d) (basis : Basis d U) (loc : ∀ x, CompactAt d x)
    (comp : Complete d) (spec : HasDescriptions X) (sy : GeodesicSymmetries d)
    (p : X) (n : ℕ) (c : C) : CenterConclusion d p n c :=
  centre em l basis loc (to_graphs comp spec) (to_symmetric em spec (one_match em sy)) p n c

include em in
theorem symm (l : Intrinsic d) (basis : Basis d U) (loc : ∀ x, CompactAt d x)
    (comp : Complete d) (spec : HasDescriptions X) (sy : GeodesicSymmetries d)
    (p : X) (n : ℕ) (c : C) :
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ (H : Supplied d n c) (μ : CutMeasure X) (ρ φ : C → C),
    HasPositiveLowerBound μ.total →
    (∀ t, 0≤t → 0≤ρ t) → (∀ t, 0≤t → 0≤φ t) →
    StrictAntiOn ρ (range (d.dist p)) → StrictMonoOn φ (Ici 0) →
    ExtendedDensity μ (fun S => below (H.mass S)) (fun x => ρ (d.dist p x)) →
    (∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) →
    radialMinimizers μ d φ = {p} :=
  (geodesic_mean em l basis loc comp spec sy p n c).supplied

end Germ

end PhiMeans.ChoiceFree.PHI1.Hausdorff
