module

public import PHI1Paper.FiniteIntegralCore
public import PHI1Paper.BorelDistanceTools

@[expose] public section

namespace PhiMeans.ChoiceFree
open Set BracketedReal
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q := BracketedReal.orderedRingOfStrictLinearOrder
variable {X : Type*} [MeasurableSpace X]

/-- Finite restrictions supplied as data, with coherence under restriction.
The equality is on all measurable events. In a classical locally finite
measure this is the canonical family of restrictions, not a selected family. -/
structure CutCoherentWindowMeasures (X : Type*) [MeasurableSpace X] where
  admitted : Set (Set X)
  measurable : ∀ K ∈ admitted, MeasurableSet K
  empty_mem : (∅ : Set X) ∈ admitted
  union_mem : ∀ K L, K ∈ admitted → L ∈ admitted → K ∪ L ∈ admitted
  measure : ∀ K ∈ admitted, CutMeasure X
  coherent : ∀ K L, ∀ hK : K ∈ admitted, ∀ hL : L ∈ admitted,
    K ⊆ L → ∀ E, ∀ hE : MeasurableSet E, ∀ hEK : MeasurableSet (E ∩ K),
    (measure K hK).value E hE = (measure L hL).value (E ∩ K) hEK

namespace CutCoherentWindowMeasures
variable (M : CutCoherentWindowMeasures X)

/-- Covariance of the supplied finite restrictions under pullback. -/
def Covariant (T : X → X) (hT : Measurable T)
    (hW : ∀ K ∈ M.admitted, T ⁻¹' K ∈ M.admitted) : Prop :=
  ∀ K (hK : K ∈ M.admitted), (M.measure (T ⁻¹' K) (hW K hK)).map T hT = M.measure K hK

end CutCoherentWindowMeasures

/-- All measurable sets bounded about a fixed base point. -/
def cutMetricWindowSets (d : DistanceData C X) (base : X) : Set (Set X) :=
  {K | MeasurableSet K ∧ ∃ B : C, 0 ≤ B ∧ ∀ x ∈ K, d.dist x base ≤ B}

theorem cutMetricWindowSets_boundedFrom (d : DistanceData C X) (base : X)
    {K : Set X} (hK : K ∈ cutMetricWindowSets d base) (z : X) :
    ∃ B : C, 0 ≤ B ∧ ∀ x ∈ K, d.dist x z ≤ B := by
  obtain ⟨_,B,hB,hBound⟩ := hK
  exact ⟨B+d.dist base z,BracketedReal.add_nonneg hB (d.nonnegative _ _),
    fun x hx => (d.triangle x base z).trans (BracketedReal.add_le_add (hBound x hx) le_rfl)⟩

theorem cutMetricWindowSets_empty (d : DistanceData C X) (base : X) :
    (∅ : Set X) ∈ cutMetricWindowSets d base :=
  ⟨MeasurableSet.empty,0,le_rfl,fun _ hx => hx.elim⟩

theorem cutMetricWindowSets_union (d : DistanceData C X) (base : X)
    {K L : Set X} (hK : K ∈ cutMetricWindowSets d base) (hL : L ∈ cutMetricWindowSets d base) :
    K ∪ L ∈ cutMetricWindowSets d base := by
  obtain ⟨hKm,A,hA,hAb⟩ := hK
  obtain ⟨hLm,B,hB,hBb⟩ := hL
  refine ⟨measurableSet_union hKm hLm,A+B,BracketedReal.add_nonneg hA hB,?_⟩
  intro x hx
  rcases hx with hx | hx
  · exact (hAb x hx).trans (le_add_of_nonneg_right hB)
  · exact (hBb x hx).trans (le_add_of_nonneg_left hA)

theorem cutMetricWindowSets_closedBall (d : DistanceData C X) (base p : X)
    (hBall : HasMeasurableCutSublevels (fun x => d.dist x p))
    (r : Q) (hr : 0 ≤ r) : {x | d.dist x p ≤ q r} ∈ cutMetricWindowSets d base :=
  ⟨hBall r,q r+d.dist p base,BracketedReal.add_nonneg (ofBase_le_iff.mpr hr) (d.nonnegative _ _),
    fun x hx => (d.triangle x p base).trans (BracketedReal.add_le_add hx le_rfl)⟩

theorem cutMetricWindowSets_preimage (d : DistanceData C X) (base : X)
    (T : X → X) (hT : Measurable T) (hIso : ∀ x y, d.dist (T x) (T y) = d.dist x y)
    {K : Set X} (hK : K ∈ cutMetricWindowSets d base) : T ⁻¹' K ∈ cutMetricWindowSets d base := by
  obtain ⟨hKm,B,hB,hBound⟩ := hK
  refine ⟨hT hKm,B+d.dist base (T base),BracketedReal.add_nonneg hB (d.nonnegative _ _),?_⟩
  intro x hx
  rw [← hIso x base]
  exact (d.triangle (T x) base (T base)).trans (BracketedReal.add_le_add (hBound (T x) hx) le_rfl)

namespace CutCoherentWindowMeasures
variable (M : CutCoherentWindowMeasures X)

theorem metric_closedBall_admitted (d : DistanceData C X) (base p : X)
    (hAdmitted : M.admitted = cutMetricWindowSets d base)
    (hBall : HasMeasurableCutSublevels (fun x => d.dist x p)) (r : Q) (hr : 0 < r) :
    {x | d.dist x p ≤ q r} ∈ M.admitted := by
  rw [hAdmitted]
  exact cutMetricWindowSets_closedBall d base p hBall r hr.le

theorem metric_preimage_admitted (d : DistanceData C X) (base : X)
    (hAdmitted : M.admitted = cutMetricWindowSets d base)
    (T : X → X) (hT : Measurable T) (hIso : ∀ x y, d.dist (T x) (T y) = d.dist x y) :
    ∀ K ∈ M.admitted, T ⁻¹' K ∈ M.admitted := by
  intro K hK
  rw [hAdmitted] at hK ⊢
  exact cutMetricWindowSets_preimage d base T hT hIso hK

end CutCoherentWindowMeasures
end PhiMeans.ChoiceFree
