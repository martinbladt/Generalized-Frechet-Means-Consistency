module
public import PHI1Paper.MetricSymmetry
public import PHI1Paper.ProperSupportCore

@[expose] public section
namespace PhiMeans.ChoiceFree.PHI1.Hausdorff
open PHI1ACFree.CompactAnalysis
open Set BracketedReal ExtendedCutIntegral
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2500) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2500) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H
universe u
variable {X : Type u}

variable (d : DistanceData C X) (n : ℕ) (c : C)

/-- Countable covers with diameter majorants. Inactive entries cost zero
even in dimension zero. The normalization c is fixed across events. -/
def Budget (E : Set X) (δ b : C) : Prop :=
  ∃ (U : ℕ → Set X) (r : ℕ → C) (enabled : ℕ → Bool),
    (∀ x ∈ E, ∃ i, enabled i=true ∧ x ∈ U i) ∧
    (∀ i, 0 ≤ r i ∧ r i ≤ δ) ∧
    (∀ i, ∀ x ∈ U i, ∀ y ∈ U i, d.dist x y ≤ r i) ∧
    ∀ k : ℕ, partialSum (fun i => if enabled i then c * (r i)^n else 0) k ≤ b

/-- Rational lower section of the supremum over meshes of the infimal
cover costs. Its use does not require an infimizing sequence. -/
def Lower (E : Set X) (a : Q) : Prop :=
  ∃ δ b : C, 0<δ ∧ ofBase a < b ∧ ¬ Budget d n c E δ b

theorem pull (T : X → X) (iso : ∀ x y, d.dist (T x) (T y)=d.dist x y)
    {E : Set X} {δ b : C} (h : Budget d n c E δ b) : Budget d n c (T ⁻¹' E) δ b := by
  obtain ⟨U,r,active,cover,scale,diam,cost⟩ := h
  refine ⟨fun i => T ⁻¹' U i,r,active,fun x hx => cover (T x) hx,scale,?_,cost⟩
  intro i x hx y hy
  rw [←iso]
  exact diam i (T x) hx (T y) hy

theorem lower_preserved (T : X ≃ X) (iso : ∀ x y, d.dist (T x) (T y)=d.dist x y)
    (E : Set X) (a : Q) : Lower d n c (T ⁻¹' E) a ↔ Lower d n c E a := by
  constructor
  · rintro ⟨δ,b,s,t,h⟩
    exact ⟨δ,b,s,t,fun g => h (pull d n c T iso g)⟩
  · rintro ⟨δ,b,s,t,h⟩
    refine ⟨δ,b,s,t,fun g => h ?_⟩
    have inv (x y : X) : d.dist (T.symm x) (T.symm y)=d.dist x y := by
      rw [←iso (T.symm x) (T.symm y),T.apply_symm_apply,T.apply_symm_apply]
    have e : T.symm ⁻¹' (T ⁻¹' E) = E := by
      apply Set.ext
      intro x
      change T (T.symm x) ∈ E ↔ x ∈ E
      rw [T.apply_symm_apply]
    exact e ▸ pull d n c T.symm inv g

variable [MeasurableSpace X] (p : X)
/-- Local finiteness and the supplied countably additive Hausdorff volume,
expressed on bounded Borel restrictions. No covariance or coherence field. -/
structure Volume (d : DistanceData C X) (p : X) (n : ℕ) (c : C) where
  restrict : ∀ E ∈ cutMetricWindowSets d p, CutMeasure X
  spec : ∀ K hK E hE a, ((restrict K hK).value E hE).lower a ↔ Lower d n c (E ∩ K) a

variable {d n c p}
theorem ext_lower {x y : C} (e : ∀ a, x.lower a ↔ y.lower a) : x=y :=
  BracketedReal.le_antisymm (fun a => (e a).mp) (fun a => (e a).mpr)

def Volume.windows (V : Volume d p n c) : CutCoherentWindowMeasures X where
  admitted := cutMetricWindowSets d p
  measurable _ h := h.1
  empty_mem := cutMetricWindowSets_empty d p
  union_mem _ _ := cutMetricWindowSets_union d p
  measure := V.restrict
  coherent := by
    intro K L hK hL sub E hE hEK
    have eq : E ∩ K ∩ L = E ∩ K := by
      exact Set.ext fun x => ⟨fun h => h.1,fun h => ⟨h,sub h.2⟩⟩
    apply ext_lower
    intro a
    rw [V.spec,V.spec,eq]

theorem measure_ext {μ ν : CutMeasure X} (h : ∀ E hE, μ.value E hE=ν.value E hE) : μ=ν := by
  cases μ
  cases ν
  have he := funext (fun E => funext (h E))
  cases he
  rfl

theorem Volume.covariant (V : Volume d p n c) (T : X ≃ X) (m : Measurable T)
    (iso : ∀ x y, d.dist (T x) (T y)=d.dist x y) :
    V.windows.Covariant T m (V.windows.metric_preimage_admitted d p rfl T m iso) := by
  intro K hK
  apply measure_ext
  intro E hE
  apply ext_lower
  intro a
  change ((V.restrict (T ⁻¹' K) _).value (T ⁻¹' E) (m hE)).lower a ↔
    ((V.restrict K hK).value E hE).lower a
  rw [V.spec,V.spec]
  exact lower_preserved d n c T iso (E ∩ K) a

end PhiMeans.ChoiceFree.PHI1.Hausdorff
