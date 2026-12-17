module
public import PHI1Paper.GateTopology
public import PHI1Paper.GateCarrier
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




namespace AtlasConstruction
open CoordinateAtlas Energy CutEuclidean Track LocalFlow LengthConverse
set_option maxHeartbeats 4900000
set_option maxRecDepth 8200
variable {n : ℕ} {p q : X} {r s t u h l k δ σ τ ε : C}
local notation "E" => Tangent n

variable {F B : LocalChart X n} {O : Set X → Prop}
  {S : X → X} {x₀ y₀ : Tangent n} {T U : Tangent n ≃ₗ[C] Tangent n} {R r₁ : C}

variable {J : Set (LocalChart X n)} {v z : Tangent n}

variable {u₀ v₀ : C → Tangent n} {G : Tangent n → Tangent n → Tangent n → C}
  {N : Tangent n → Tangent n → C} {γ : C → X}

open Lee.Topology.ChoiceFree Rinow CountableCharts
variable [tX : TopologicalSpace X]

variable {Y : Type} {Z : Set (Set Y)} [τ₀ : TopologicalSpace (↥Z)]
  {J₀ : Set (LocalChart (↥Z) n)} (a : Riemannian J₀)

/-- The distance is constructed directly from the atlas. -/
def Riemannian.canonical (a : Riemannian J₀) :=
  a.metric em (subtype_descriptions (set_descriptions Y) Z)

theorem Riemannian.path_distance (a : Riemannian J₀) :
    let d := a.canonical em
    ByArcs d J₀ ∧ (∀ D, ByArcs D J₀ → D=d) ∧
    (∀ x y ε, 0<ε → ∃ l, Length J₀ x y l ∧ l≤d.dist x y+ε) ∧
    Intrinsic d ∧ Energy.Atlas d n ∧ ∀ W, IsCutOpenIn d univ W ↔ IsOpen W := by
  have sp := subtype_descriptions (set_descriptions Y) Z
  have h := (a.metric_spec em sp).1
  exact ⟨h,fun _ k => k.unique h,fun x y _ p => (a.atlas em).approximate em sp a.connect x y p,
    a.geometry em sp h⟩

theorem Riemannian.compatible {K : Set (LocalChart (↥Z) n)} (a : Riemannian J₀) (b : Riemannian K)
    (u : ∀ F∈J₀, ∀ B∈K, Preserves id F B ∧ Preserves id B F) :
    a.canonical em=b.canonical em :=
  a.same_distance em b (subtype_descriptions (set_descriptions Y) Z) u
    (a.path_distance em).1 (b.path_distance em).1

theorem Riemannian.rays [SecondCountableTopology (↥Z)]
    (a : Riemannian J₀) (comp : Complete (a.canonical em)) :
    let d := a.canonical em
    BallCompact d ∧ Joined d ∧ ∀ x, (∀ R, ∃ y, R≤d.dist x y) →
      ∃ γ : C → ↥Z, γ 0=x ∧ ∀ s t : C, 0≤s → s≤t → d.dist (γ s) (γ t)=t-s := by
  have sp := subtype_descriptions (set_descriptions Y) Z
  obtain ⟨_,base⟩ := a.countable em sp (a.path_distance em).1
  obtain ⟨l,g,_⟩ := a.geometry em sp (a.path_distance em).1
  exact hopf_rinow em l base (Energy.local_compact em g) comp sp

theorem Riemannian.converse [SecondCountableTopology (↥Z)]
    (a : Riemannian J₀) (comp : Complete (a.canonical em)) (p : ↥Z)
    (hu : ∀ R, ∃ y, R≤(a.canonical em).dist p y) (φ : C → C) (hφ : AdmissibleLoss φ) :
    let d := a.canonical em
    letI : MeasurableSpace (↥Z) := cutBorelSpace d
    (∀ μ : CutMeasure (↥Z), μ.total=1 → FiniteSomewhere μ d φ →
      ∀ x, FiniteAt μ d φ x) → FiniteGrowthLoss φ := by
  have sp := subtype_descriptions (set_descriptions Y) Z
  obtain ⟨_,base⟩ := a.countable em sp (a.path_distance em).1
  exact ray_growth em (a.rays em comp).1 (a.path_distance em).2.2.2.1 base hu sp φ hφ

/-- PHI1, bisector. Second countability is the topological predicate.
The first conclusion has no volume parameter. -/
theorem Riemannian.bisector_null [SecondCountableTopology (↥Z)]
    (a : Riemannian J₀) (comp : Complete (a.canonical em)) {p q : ↥Z} (ne : p≠q)
    {c : C} (hc : 0≤c) :
    let d := a.canonical em
    letI : MeasurableSpace (↥Z) := cutBorelSpace d
    (∀ δ t : C, 0<δ → 0<t → Budget d n c (bisector d p q) δ t) ∧
    ∀ H : Supplied d n c, MeasurableSet (bisector d p q) ∧ H.mass (bisector d p q)=some 0 := by
  obtain ⟨_,u⟩ := numbered (X := ↥Z)
  exact bisectors em ((a.atlas em).normal em) (subtype_descriptions (set_descriptions Y) Z)
    a.connect u comp ne hc

theorem Riemannian.exchanges (a : Riemannian J₀) (r : Reflections J₀ IsOpen) :
    let d := a.canonical em
    BallCompact d ∧ ∀ p y, y≠p → Nonempty (CutMetricSwap d p y) :=
  (r.transport em (a.atlas em)).exchanges em ((a.atlas em).normal em)
    (subtype_descriptions (set_descriptions Y) Z) a.connect

/-- PHI1, symmetric space. The proof uses no second countability or
completeness and no convexity, growth, or continuity of the loss. -/
theorem Riemannian.symmetric_mean (a : Riemannian J₀) (r : Reflections J₀ IsOpen)
    (p : ↥Z) (c : C) :
    let d := a.canonical em
    letI : MeasurableSpace (↥Z) := cutBorelSpace d
    ∀ (H : Supplied d n c) (μ : CutMeasure (↥Z)) (ρ φ : C → C),
    HasPositiveLowerBound μ.total →
    (∀ t, 0≤t → 0≤ρ t) → (∀ t, 0≤t → 0≤φ t) →
    StrictAntiOn ρ (range (d.dist p)) → StrictMonoOn φ (Ici 0) →
    ExtendedDensity μ (fun S => below (H.mass S)) (fun x => ρ (d.dist p x)) →
    (∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) →
    radialMinimizers μ d φ = {p} :=
  (Mass.center em p ((a.exchanges em r).2 p) n c).supplied

end AtlasConstruction
end PhiMeans.ChoiceFree.PHI1.Hausdorff
