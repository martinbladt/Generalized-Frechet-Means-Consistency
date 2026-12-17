module

public import PHI1Paper.MeasureExhaustion
public import PHI1ACFree.CompactArgminCompactness

@[expose] public section

namespace PhiMeans.ChoiceFree
open Set BracketedReal PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
variable {X : Type u} [MeasurableSpace X]
local notation "C" => CutReal
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

private theorem cutStable (em : ∀ P : Prop, P ∨ ¬ P) {P : Prop} (h : ¬¬ P) : P :=
  (em P).elim (fun h => h) (fun hn => (h hn).elim)

private theorem null_union (μ : CutMeasure X) (em : ∀ P : Prop, P ∨ ¬ P)
    {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (e : μ.value E hE = 0) (f : μ.value F hF = 0) :
    μ.value (E ∪ F) (measurableSet_union hE hF) = 0 := by
  have hD := measurableSet_diff_of_stable hE hF (fun _ => cutStable em)
  have hz : μ.value (F \ E) hD = 0 :=
    BracketedReal.le_antisymm
      ((μ.value_le_of_subset hD hF (fun _ h => h.1)
        (fun x _ => em (x ∈ F \ E)) (fun _ => cutStable em)).trans_eq f)
      (μ.nonnegative _ _)
  have he : E ∪ (F \ E) = E ∪ F := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      exact hx.elim Or.inl (fun h => Or.inr h.1)
    · intro hx
      rcases hx with h | h
      · exact Or.inl h
      · rcases em (x ∈ E) with hE' | hE'
        · exact Or.inl hE'
        · exact Or.inr ⟨h,hE'⟩
  calc
    μ.value (E ∪ F) (measurableSet_union hE hF) =
        μ.value (E ∪ (F \ E)) (measurableSet_union hE hD) := μ.value_congr he.symm _ _
    _ = μ.value E hE + μ.value (F \ E) hD :=
        μ.value_union_of_disjoint hE hD (fun _ hx hy => hy.2 hx)
    _ = 0 := by rw [e,hz,_root_.zero_add]

private def listRegion {I : Type*} (U : I → Set X) : List I → Set X
  | [] => ∅
  | i :: l => U i ∪ listRegion U l

private theorem listRegion_measurable {I : Type*} (U : I → Set X)
    (hU : ∀ i, MeasurableSet (U i)) : ∀ l, MeasurableSet (listRegion U l)
  | [] => MeasurableSet.empty
  | i :: l => measurableSet_union (hU i) (listRegion_measurable U hU l)

private theorem listRegion_null {I : Type*} (μ : CutMeasure X)
    (em : ∀ P : Prop, P ∨ ¬ P) (U : I → Set X) (hU : ∀ i, MeasurableSet (U i))
    (hZ : ∀ i, μ.value (U i) (hU i) = 0) : ∀ l,
    μ.value (listRegion U l) (listRegion_measurable U hU l) = 0
  | [] => μ.value_empty
  | i :: l => null_union μ em (hU i) (listRegion_measurable U hU l) (hZ i)
      (listRegion_null μ em U hU hZ l)

private theorem mem_listRegion {I : Type*} (U : I → Set X) (x : X) (i : I) :
    ∀ l, i ∈ l → x ∈ U i → x ∈ listRegion U l := by
  intro l
  induction l with
  | nil => exact fun h => (List.not_mem_nil h).elim
  | cons j l ih =>
    intro h hx
    rcases List.mem_cons.mp h with e | h
    · exact Or.inl (e ▸ hx)
    · exact Or.inr (ih h hx)

/-- A measurable compact set covered by open null patches is null. The
index type contains all certified patches, so no neighborhood selector is used. -/
theorem cutCompact_null_of_openNullCover (d : DistanceData C X)
    (μ : CutMeasure X) (em : ∀ P : Prop, P ∨ ¬ P) {K : Set X}
    (hK : MeasurableSet K) (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K)
    {I : Type u} (U : I → Set X) (hU : ∀ i, MeasurableSet (U i))
    (hOpen : ∀ i, IsCutOpenIn d K (U i)) (hZ : ∀ i, μ.value (U i) (hU i) = 0)
    (hCover : ∀ x ∈ K, ∃ i, x ∈ U i) : μ.value K hK = 0 := by
  obtain ⟨l,hl⟩ := hCompact I U hOpen hCover
  have hsub : K ⊆ listRegion U l := by
    intro x hx
    obtain ⟨i,hi,hxU⟩ := hl x hx
    exact mem_listRegion U x i l hi hxU
  exact BracketedReal.le_antisymm
    ((μ.value_le_of_subset hK (listRegion_measurable U hU l) hsub
      (fun x _ => em (x ∈ K)) (fun _ => cutStable em)).trans_eq
        (listRegion_null μ em U hU hZ l)) (μ.nonnegative _ _)

/-- Canonically exhausted sets are null if every exhaustion term is null.
This uses the previously checked continuity-from-below proof. -/
theorem cutNull_of_increasingExhaustion (μ : CutMeasure X)
    (em : ∀ P : Prop, P ∨ ¬ P) {E : Set X} (hE : MeasurableSet E)
    (K : ℕ → Set X) (hK : ∀ n, MeasurableSet (K n))
    (hMono : ∀ ⦃i j : ℕ⦄, i ≤ j → K i ⊆ K j)
    (hExhaust : (⋃ n, K n) = E) (hZ : ∀ n, μ.value (K n) (hK n) = 0) :
    μ.value E hE = 0 := by
  have hL := μ.isLUB_value_iUnion_of_monotone_of_excludedMiddle em K hK hMono
  have hUpper : μ.value (⋃ n, K n) (MeasurableSpace.measurableSet_iUnion _ K hK) ≤ 0 := by
    apply hL.2
    rintro _ ⟨n,rfl⟩
    exact (hZ n).le
  exact BracketedReal.le_antisymm
    ((μ.value_congr hExhaust.symm _ _).trans_le hUpper) (μ.nonnegative _ _)

end PhiMeans.ChoiceFree
