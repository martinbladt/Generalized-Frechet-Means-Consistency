module
public import PHI1Paper.AtlasLee
public import PHI1Paper.AtlasArc
public import PHI1Paper.CanonicalRay
public import PHI1Paper.SetPopulation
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




namespace CoordinateAtlas
open Energy CutEuclidean Track LocalFlow LengthConverse
set_option maxHeartbeats 4900000
set_option maxRecDepth 8200
variable {n : ℕ} {p q : X} {r s t u h l k δ σ τ ε : C}
local notation "E" => Tangent n

open Lee.Topology.ChoiceFree Lee.Topology.ChoiceFree.OpenAtlas
open Rinow CountableCharts
variable {ι : Type u} (M : Presentation ι X n)

theorem Presentation.generated (W : Set X) : Generated M.opens W ↔ M.opens W := by
  refine ⟨?_,fun h _ i => ⟨W,h,i,fun _ k => k⟩⟩
  intro h i
  change IsCutOpenIn (euclid n) univ (M.atlas.param i ⁻¹' W)
  intro x _ hx
  obtain ⟨V,v,j,k⟩ := h _ hx
  have o : IsCutOpenIn (euclid n) univ (M.atlas.param i ⁻¹' V) := v i
  obtain ⟨r,p,w⟩ := o x trivial j
  exact ⟨r,p,fun y t z => k (w y t z)⟩

theorem Presentation.numbered (b : @EnumeratedBasis X M.topology) :
    Numbered M.opens (@EnumeratedBasis.sets X M.topology b) :=
  ⟨fun i => (M.generated _).mpr (@EnumeratedBasis.isOpen X M.topology b i),@EnumeratedBasis.exists_subset X M.topology b⟩

/-- The involutions and their differentials are stated in the input
atlas. There is no hypothesis on the induced distance or the law. -/
def Presentation.Reflections :=
  ∀ p, ∃ S : X → X, S p=p ∧ (∀ x, S (S x)=x) ∧
    (∀ U, M.opens U → M.opens (S ⁻¹' U)) ∧ M.Preserving S ∧
    ∃ i, M.Ortho i ∧ M.atlas.param i 0=p ∧
      ∀ ε : C, 0<ε → ∃ δ : C, 0<δ ∧
      ∀ v (hv : S (M.atlas.param i v) ∈ M.atlas.source i), norm v≤δ →
        norm (M.atlas.coordinate i ⟨S (M.atlas.param i v),hv⟩+v)≤ε*norm v

include em in
theorem Presentation.symmetries (s : M.Reflections) : Symmetries M.frames M.opens := by
  intro p
  obtain ⟨S,k,u,o,h,i,m,e,t⟩ := s p
  refine ⟨S,k,⟨u,o,?_⟩,?_⟩
  · rintro _ ⟨a,g,_,_,rfl⟩ _ ⟨b,z,_,q,rfl⟩
    exact M.change em h o a b g q
  obtain ⟨g,j⟩ := M.readout em i
  refine ⟨_,⟨i,g,m,j,rfl⟩,e,?_⟩
  intro ε pε
  obtain ⟨δ,pδ,w⟩ := t ε pε
  have l := o _ (isOpen_source M.atlas (fun _ => model n) M.compatible i)
  have c : IsCutOpenIn (euclid n) univ (M.atlas.param i ⁻¹' (S ⁻¹' M.atlas.source i)) := l i
  have a : S (M.atlas.param i 0) ∈ M.atlas.source i := by
    rw [e,k,←e]
    exact M.atlas.param_mem_source i 0
  obtain ⟨r,pr,b⟩ := c 0 trivial a
  obtain ⟨z,pz,zd,zr,_⟩ := smaller em pδ (positive_gap pr) pδ
  refine ⟨z,pz,?_⟩
  intro v _ hv
  have i₀ : (euclid n).dist 0 v=norm v := by rw [(euclid n).symmetric,rad_eq]
  have i₁ : S (M.atlas.param i v) ∈ M.atlas.source i :=
    b v trivial (i₀.trans_le (hv.trans zr))
  change norm (g (S (M.atlas.param i v))+v)≤ε*norm v
  rw [j _ i₁]
  exact w v i₁ (hv.trans zd)

variable {Y : Type} {Z : Set (Set Y)}

/-- Connected Hausdorff manifold on a supplied set. The connectedness
condition refers directly to the Lee topology. -/
structure Manifold (ι : Type u) {Y : Type} (Z : Set (Set Y)) (n : ℕ) where
  charts : Presentation ι (↥Z) n
  separated : charts.Separated
  compatible : charts.Preserving id
  connected : ∀ W, charts.opens W → charts.opens Wᶜ → ∀ x∈W, ∀ y, y∈W

variable (A : Manifold ι Z n)

theorem Manifold.connect : Energy.Connected A.charts.opens :=
  fun W i j => A.connected W ((A.charts.generated W).mp i) ((A.charts.generated Wᶜ).mp j)

include em in
theorem Manifold.data : MetricCharts A.charts.frames A.charts.opens :=
  A.charts.build em A.separated A.compatible

def Manifold.distData : DistanceData C (↥Z) :=
  distance em (A.data em) (subtype_descriptions (set_descriptions Y) Z) A.connect

theorem Manifold.distance_law :
    DarbouxDistance (A.distData em) A.charts.frames ∧
    (∀ W, IsCutOpenIn (A.distData em) univ W ↔ A.charts.opens W) :=
  ⟨by_integrals em (A.data em) (subtype_descriptions (set_descriptions Y) Z) A.connect,
    fun W => ((distance_spec em (A.data em) (subtype_descriptions (set_descriptions Y) Z) A.connect).2 W).trans
      (A.charts.generated W)⟩

theorem Manifold.intrinsic : Intrinsic (A.distData em) := by
  have m := A.data em
  have s := m.surface em
  have a := s.routes em (m.operations em (subtype_descriptions (set_descriptions Y) Z)) A.connect
  exact path_intrinsic em a (s.separated em a)

theorem Manifold.basis (B : @EnumeratedBasis _ A.charts.topology) :
    Basis (A.distData em) (@EnumeratedBasis.sets _ A.charts.topology B) := by
  have m := A.data em
  have s := m.surface em
  have a := s.routes em (m.operations em (subtype_descriptions (set_descriptions Y) Z)) A.connect
  exact basis_of_numbered em a s (A.charts.numbered B)

theorem Manifold.rays (B : @EnumeratedBasis _ A.charts.topology) (comp : Complete (A.distData em)) :
    let d := A.distData em
    BallCompact d ∧ Joined d ∧ ∀ x, (∀ R, ∃ y, R≤d.dist x y) →
      ∃ γ : C → ↥Z, γ 0=x ∧ ∀ s t : C, 0≤s → s≤t → d.dist (γ s) (γ t)=t-s := by
  have m := A.data em
  have s := m.surface em
  have a := s.routes em (m.operations em (subtype_descriptions (set_descriptions Y) Z)) A.connect
  have g := from_curves em a (s.separated em a) s.metric
  exact hopf_rinow em (A.intrinsic em) (A.basis em B) (Energy.local_compact em g)
    comp (subtype_descriptions (set_descriptions Y) Z)

theorem Manifold.converse (B : @EnumeratedBasis _ A.charts.topology)
    (comp : Complete (A.distData em)) (p : ↥Z)
    (hu : ∀ R, ∃ y, R≤(A.distData em).dist p y) (φ : C → C) (hφ : AdmissibleLoss φ) :
    let d := A.distData em
    letI : MeasurableSpace (↥Z) := cutBorelSpace d
    (∀ μ : CutMeasure (↥Z), μ.total=1 → FiniteSomewhere μ d φ →
      ∀ x, FiniteAt μ d φ x) → FiniteGrowthLoss φ :=
  ray_growth em (A.rays em B comp).1 (A.intrinsic em) (A.basis em B) hu
    (subtype_descriptions (set_descriptions Y) Z) φ hφ

/-- PHI1 bisectors, in chart dimension n, for the derived length
distance and every supplied normalized Hausdorff measure. -/
theorem Manifold.bisector_null (B : @EnumeratedBasis _ A.charts.topology)
    (comp : Complete (A.distData em)) {p q : ↥Z} (ne : p≠q) {c : C} (hc : 0≤c) :
    let d := A.distData em
    letI : MeasurableSpace (↥Z) := cutBorelSpace d
    (∀ δ t : C, 0<δ → 0<t → Budget d n c (bisector d p q) δ t) ∧
    ∀ H : Supplied d n c, MeasurableSet (bisector d p q) ∧ H.mass (bisector d p q)=some 0 :=
  bisectors em (A.data em) (subtype_descriptions (set_descriptions Y) Z) A.connect (A.charts.numbered B) comp ne hc

theorem Manifold.exchanges (s : A.charts.Reflections) :
    let d := A.distData em
    BallCompact d ∧ ∀ p y, y≠p → Nonempty (CutMetricSwap d p y) :=
  (A.charts.symmetries em s).exchanges em (A.data em) (subtype_descriptions (set_descriptions Y) Z) A.connect

/-- PHI1 uniqueness. No countable basis or completeness assumption
is used in this theorem. -/
theorem Manifold.symmetric_mean (s : A.charts.Reflections) (p : ↥Z) (c : C) :
    let d := A.distData em
    letI : MeasurableSpace (↥Z) := cutBorelSpace d
    ∀ (H : Supplied d n c) (μ : CutMeasure (↥Z)) (ρ φ : C → C),
    HasPositiveLowerBound μ.total →
    (∀ t, 0≤t → 0≤ρ t) → (∀ t, 0≤t → 0≤φ t) →
    StrictAntiOn ρ (range (d.dist p)) → StrictMonoOn φ (Ici 0) →
    ExtendedDensity μ (fun S => below (H.mass S)) (fun x => ρ (d.dist p x)) →
    (∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) →
    radialMinimizers μ d φ = {p} :=
  ((A.charts.symmetries em s).centre em (A.data em) (subtype_descriptions (set_descriptions Y) Z)
    A.connect p c).supplied

end CoordinateAtlas
end PhiMeans.ChoiceFree.PHI1.Hausdorff
