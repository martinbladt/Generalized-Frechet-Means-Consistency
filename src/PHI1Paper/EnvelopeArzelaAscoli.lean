module

public import PHI1Paper.LossCatalogCompactness
public import PHI1Paper.Native.ChoiceFreeRadialLossCatalog
public import PHI1Paper.LossLocalLipschitz

@[expose] public section

/-! # Relative compactness of arbitrary envelope-dominated convex losses

The compact-open closure is the actual rational-window closure. Its finite
open-subcover theorem follows from the explicit cone-profile catalog and
canonical bad-cover refinement, without countable choice or a selected
sequence of original loss functions. Flat and zero limits are retained.
-/

namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe v
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
local notation "F" => (C → C)
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

/-- Strict uniform-window balls are genuinely open in the window topology.
The strictness is expressed using a smaller rational bound, so no supremum
of the function's values is part of this definition. -/
theorem lossWindowBall_open (A : Set F) (f : F) (R : C) (hR : 0 ≤ R) (r : Q) :
    IsLossWindowOpenIn A {g | ∃ s < r, LossWindowClose g f R s} := by
  intro g hg hgBall
  obtain ⟨s,hs,hNear⟩ := hgBall
  have hBall : g ∈ {g | ∃ s < r, ObjectiveCloseOn (Set.Icc 0 R) g f s} :=
    ⟨s,hs,fun t ht => hNear t ht.1 ht.2⟩
  obtain ⟨δ,hδ,hδBall⟩ := objectiveUniformBall_open (Set.Icc 0 R) A f r g hg hBall
  refine ⟨R,hR,δ,hδ,fun h hh hClose => ?_⟩
  obtain ⟨τ,hτ,hτClose⟩ := hδBall h hh (fun t ht => hClose t ht.1 ht.2)
  exact ⟨τ,hτ,fun t ht htR => hτClose t ⟨ht,htR⟩⟩

/-- The uniform approximation definition is exactly neighborhood closure
for the actual loss-window topology. -/
theorem mem_lossWindowClosure_iff_neighborhoods (Ψ : Set F) (f : F) :
    f ∈ LossWindowClosure Ψ ↔
      ∀ U : Set F, IsLossWindowOpenIn Set.univ U → f ∈ U → ∃ φ ∈ Ψ, φ ∈ U := by
  constructor
  · intro hf U hOpen hU
    obtain ⟨R,hR,ε,hε,hBall⟩ := hOpen f (Set.mem_univ f) hU
    obtain ⟨φ,hφ,hNear⟩ := hf R hR ε hε
    exact ⟨φ,hφ,hBall φ (Set.mem_univ φ) hNear⟩
  · intro h R hR ε hε
    obtain ⟨δ,hδ,hδε⟩ := exists_between hε
    let U : Set F := {g | ∃ s < ε, LossWindowClose g f R s}
    have hSelf : f ∈ U := ⟨δ,hδε,fun t _ _ => by
      rw [(cutDistanceData.eq_zero_iff (f t) (f t)).mpr rfl]
      exact ofBase_le_iff.mpr hδ.le⟩
    obtain ⟨φ,hφ,s,hs,hNear⟩ := h U (lossWindowBall_open Set.univ f R hR ε) hSelf
    exact ⟨φ,hφ,fun t ht htR => (hNear t ht htR).trans (ofBase_le_iff.mpr hs.le)⟩

theorem dominated_convex_relatively_compact (em : ∀ P : Prop, P ∨ ¬P)
    (Ψ : Set F) (ψ : F)
    (hψ : ∀ s t, 0 ≤ s → s ≤ t → ψ s ≤ ψ t)
    (hConv : ∀ φ ∈ Ψ, HasNonnegativeCutChordConvexity φ)
    (hNonneg : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hMono : ∀ φ ∈ Ψ, ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t) :
    HasLossOpenSubcovers.{v} (LossWindowClosure Ψ) :=
  hasLossOpenSubcovers_lossWindowClosure_of_catalog em Ψ cutRationalConeCatalog
    (hasFiniteCutLossNets_of_convex_envelope Ψ (fun φ => φ) hψ hConv hNonneg hMono hDom)

theorem admissible_envelope_relatively_compact (em : ∀ P : Prop, P ∨ ¬P)
    (Ψ : Set F) (ψ : F) (hψ : AdmissibleLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ)
    (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t) :
    HasLossOpenSubcovers.{v} (LossWindowClosure Ψ) :=
  dominated_convex_relatively_compact em Ψ ψ (hψ.monotone em)
    (fun φ hφ => (hΨ φ hφ).convex)
    (fun φ hφ => (hΨ φ hφ).nonnegative)
    (fun φ hφ => (hΨ φ hφ).monotone em) hDom

theorem lossWindowClosure_upper_bound (Ψ : Set F) (g : F)
    (hBound : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ g t)
    {f : F} (hf : f ∈ LossWindowClosure Ψ) (t : C) (ht : 0 ≤ t) : f t ≤ g t := by
  apply le_of_forall_le_add_ofBase
  intro ε hε
  obtain ⟨φ,hφ,hNear⟩ := hf t ht ε hε
  have H := ((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mp
    (hNear t ht le_rfl)).2
  exact H.trans (BracketedReal.add_le_add (hBound φ hφ t ht) le_rfl)

theorem lossWindowClosure_lower_bound (Ψ : Set F) (g : F)
    (hBound : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → g t ≤ φ t)
    {f : F} (hf : f ∈ LossWindowClosure Ψ) (t : C) (ht : 0 ≤ t) : g t ≤ f t := by
  apply le_of_forall_le_add_ofBase
  intro ε hε
  obtain ⟨φ,hφ,hNear⟩ := hf t ht ε hε
  exact (hBound φ hφ t ht).trans
    (((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mp (hNear t ht le_rfl)).1)

theorem lossWindowClosure_zero (Ψ : Set F) (hZero : ∀ φ ∈ Ψ, φ 0=0)
    {f : F} (hf : f ∈ LossWindowClosure Ψ) : f 0=0 := by
  apply BracketedReal.le_antisymm
  · apply le_of_forall_le_add_ofBase
    intro ε hε
    obtain ⟨φ,hφ,hNear⟩ := hf 0 le_rfl ε hε
    have H := ((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mp
      (hNear 0 le_rfl le_rfl)).2
    simpa only [hZero φ hφ] using H
  · apply le_of_forall_le_add_ofBase
    intro ε hε
    obtain ⟨φ,hφ,hNear⟩ := hf 0 le_rfl ε hε
    have H := ((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mp
      (hNear 0 le_rfl le_rfl)).1
    simpa only [hZero φ hφ] using H

theorem lossWindowClosure_monotone (Ψ : Set F)
    (hMono : ∀ φ ∈ Ψ, ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    {f : F} (hf : f ∈ LossWindowClosure Ψ) {s t : C}
    (hs : 0 ≤ s) (hst : s ≤ t) : f s ≤ f t := by
  apply le_of_forall_le_add_ofBase
  intro ε hε
  obtain ⟨δ,hδ,hδδ⟩ := UniformSimpleApproximation.exists_rational_half hε
  obtain ⟨φ,hφ,hNear⟩ := hf t (hs.trans hst) δ hδ
  have hS := ((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hδ.le)).mp (hNear s hs hst)).2
  have hT := ((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hδ.le)).mp
    (hNear t (hs.trans hst) le_rfl)).1
  calc
    f s ≤ φ s+q δ := hS
    _ ≤ φ t+q δ := BracketedReal.add_le_add (hMono φ hφ s t hs hst) le_rfl
    _ ≤ (f t+q δ)+q δ := BracketedReal.add_le_add hT le_rfl
    _ = f t+q ε := by rw [BracketedReal.add_assoc,← ofBase_add,hδδ]

theorem lossWindowClosure_convex (Ψ : Set F)
    (hConv : ∀ φ ∈ Ψ, HasNonnegativeCutChordConvexity φ)
    {f : F} (hf : f ∈ LossWindowClosure Ψ) : HasNonnegativeCutChordConvexity f := by
  intro x y a hx hy ha ha1
  let z := (1-a)*x+a*y
  have hz0 : 0 ≤ z := BracketedReal.add_nonneg
    (mul_nonneg (sub_nonneg.mpr ha1) hx) (mul_nonneg ha hy)
  have hz : z ≤ x+y := by
    apply BracketedReal.add_le_add
    · exact (mul_le_mul_of_nonneg_right (sub_le_self 1 ha) hx).trans_eq (one_mul x)
    · exact (mul_le_mul_of_nonneg_right ha1 hy).trans_eq (one_mul y)
  apply le_of_forall_le_add_ofBase
  intro ε hε
  obtain ⟨δ,hδ,hδδ⟩ := UniformSimpleApproximation.exists_rational_half hε
  obtain ⟨φ,hφ,hNear⟩ := hf (x+y) (BracketedReal.add_nonneg hx hy) δ hδ
  have hZ := ((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hδ.le)).mp (hNear z hz0 hz)).2
  have hX := ((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hδ.le)).mp
    (hNear x hx (le_add_of_nonneg_right hy))).1
  have hY := ((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hδ.le)).mp
    (hNear y hy (le_add_of_nonneg_left hx))).1
  calc
    f z ≤ φ z+q δ := hZ
    _ ≤ ((1-a)*φ x+a*φ y)+q δ :=
      BracketedReal.add_le_add (hConv φ hφ x y a hx hy ha ha1) le_rfl
    _ ≤ ((1-a)*(f x+q δ)+a*(f y+q δ))+q δ :=
      BracketedReal.add_le_add
        (BracketedReal.add_le_add (mul_le_mul_of_nonneg_left hX (sub_nonneg.mpr ha1))
          (mul_le_mul_of_nonneg_left hY ha)) le_rfl
    _ = (1-a)*f x+a*f y+q ε := by
      rw [← hδδ,ofBase_add]
      ring

theorem lossWindowClosure_subset_closedEnvelope (Ψ : Set F) (ψ : F)
    (hΨ : Ψ ⊆ ClosedConvexEnvelopeClass ψ) :
    LossWindowClosure Ψ ⊆ ClosedConvexEnvelopeClass ψ := by
  intro f hf
  exact ⟨lossWindowClosure_zero Ψ (fun φ hφ => (hΨ hφ).1) hf,
    lossWindowClosure_convex Ψ (fun φ hφ => (hΨ hφ).2.1) hf,
    lossWindowClosure_lower_bound Ψ (fun _ => 0) (fun φ hφ => (hΨ hφ).2.2.1) hf,
    fun s t hs hst => lossWindowClosure_monotone Ψ (fun φ hφ => (hΨ hφ).2.2.2.1) hf hs hst,
    lossWindowClosure_upper_bound Ψ ψ (fun φ hφ => (hΨ hφ).2.2.2.2) hf⟩

theorem closedConvexEnvelopeClass_closed (ψ : F) :
    LossWindowClosure (ClosedConvexEnvelopeClass ψ)=ClosedConvexEnvelopeClass ψ :=
  Set.Subset.antisymm (lossWindowClosure_subset_closedEnvelope _ ψ (fun _ h => h))
    (subset_lossWindowClosure _)

theorem closedConvexEnvelopeClass_compact (em : ∀ P : Prop, P ∨ ¬P)
    (ψ : F) (hψ : ∀ s t, 0 ≤ s → s ≤ t → ψ s ≤ ψ t) :
    HasLossOpenSubcovers.{v} (ClosedConvexEnvelopeClass ψ) := by
  rw [← closedConvexEnvelopeClass_closed ψ]
  exact dominated_convex_relatively_compact em (ClosedConvexEnvelopeClass ψ) ψ hψ
    (fun _ h => h.2.1) (fun _ h => h.2.2.1) (fun _ h => h.2.2.2.1)
    (fun _ h => h.2.2.2.2)

theorem cutContinuousOn_nonnegative_of_localLipschitz (f : F)
    (hLip : HasCutNonnegativeLocalLipschitz f) :
    CutContinuousOn cutDistanceData (Set.Ici 0) f := by
  apply (continuousOn_iff_pointwiseScalarModulus cutDistanceData).mpr
  intro x hx ε hε
  have hone : (0 : C) ≤ 1 := ofBase_le_iff.mpr ConstructiveRational.zero_lt_fraction_one.le
  have hxR : x ≤ x+1 := le_add_of_nonneg_right hone
  obtain ⟨K,hK,hBound⟩ := hLip (x+1) ((show 0 ≤ x from hx).trans hxR)
  obtain ⟨δ,hδ,hTol⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance K hε
  refine ⟨min δ 1,lt_min hδ ConstructiveRational.zero_lt_fraction_one,fun y hy hNear => ?_⟩
  have hNear1 : cutDistanceData.dist x y ≤ 1 :=
    hNear.trans (ofBase_le_iff.mpr (min_le_right δ 1))
  have hY : y ≤ x+1 := ((cutDistanceData_dist_le_iff hone).mp hNear1).2
  have hNearδ : cutDistanceData.dist x y ≤ q δ :=
    hNear.trans (ofBase_le_iff.mpr (min_le_left δ 1))
  exact (hBound x y hx hxR hy hY).trans
    ((mul_le_mul_of_nonneg_left hNearδ hK).trans
      ((mul_le_mul_of_nonneg_right (le_cutAbs K) (ofBase_le_iff.mpr hδ.le)).trans hTol))

/-- Relative compactness and every limit property for the full dominated
convex class; zero at the origin is not required for this version. -/
theorem dominated_convex_arzela_ascoli (em : ∀ P : Prop, P ∨ ¬P)
    (Ψ : Set F) (ψ : F)
    (hψ : ∀ s t, 0 ≤ s → s ≤ t → ψ s ≤ ψ t)
    (hConv : ∀ φ ∈ Ψ, HasNonnegativeCutChordConvexity φ)
    (hNonneg : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hMono : ∀ φ ∈ Ψ, ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t) :
    HasLossOpenSubcovers.{v} (LossWindowClosure Ψ) ∧
      ∀ f ∈ LossWindowClosure Ψ,
        HasNonnegativeCutChordConvexity f ∧
        (∀ t, 0 ≤ t → 0 ≤ f t) ∧
        (∀ s t, 0 ≤ s → s ≤ t → f s ≤ f t) ∧
        (∀ t, 0 ≤ t → f t ≤ ψ t) ∧
        CutContinuousOn cutDistanceData (Set.Ici 0) f := by
  refine ⟨dominated_convex_relatively_compact em Ψ ψ hψ hConv hNonneg hMono hDom,?_⟩
  intro f hf
  have hc := lossWindowClosure_convex Ψ hConv hf
  have hn := lossWindowClosure_lower_bound Ψ (fun _ => 0) hNonneg hf
  have hm : ∀ s t, 0 ≤ s → s ≤ t → f s ≤ f t :=
    fun _ _ hs hst => lossWindowClosure_monotone Ψ hMono hf hs hst
  exact ⟨hc,hn,hm,lossWindowClosure_upper_bound Ψ ψ hDom hf,
    cutContinuousOn_nonnegative_of_localLipschitz f
      (hasCutNonnegativeLocalLipschitz_of_convex hc hn hm)⟩

theorem closedConvexEnvelopeClass_continuous (ψ : F) {f : F}
    (hf : f ∈ ClosedConvexEnvelopeClass ψ) :
    CutContinuousOn cutDistanceData (Set.Ici 0) f :=
  cutContinuousOn_nonnegative_of_localLipschitz f
    (hasCutNonnegativeLocalLipschitz_of_convex hf.2.1 hf.2.2.1 hf.2.2.2.1)

theorem admissible_envelope_closure_properties (em : ∀ P : Prop, P ∨ ¬P)
    (Ψ : Set F) (ψ : F) (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ)
    (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t) :
    ∀ f ∈ LossWindowClosure Ψ, f ∈ ClosedConvexEnvelopeClass ψ ∧
      CutContinuousOn cutDistanceData (Set.Ici 0) f := by
  intro f hf
  have H := lossWindowClosure_subset_closedEnvelope Ψ ψ
    (fun φ hφ => ⟨(hΨ φ hφ).zero,(hΨ φ hφ).convex,(hΨ φ hφ).nonnegative,
      (hΨ φ hφ).monotone em,hDom φ hφ⟩) hf
  exact ⟨H,closedConvexEnvelopeClass_continuous ψ H⟩

/-- Complete article endpoint: arbitrary envelope-dominated admissible
families have compact closure in the actual compact-open window topology,
and every closure member is an actual continuous convex nonnegative loss
profile. Strict increase need not survive taking the closure. -/
theorem admissible_envelope_arzela_ascoli (em : ∀ P : Prop, P ∨ ¬P)
    (Ψ : Set F) (ψ : F) (hψ : AdmissibleLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ)
    (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t) :
    HasLossOpenSubcovers.{v} (LossWindowClosure Ψ) ∧
      Ψ ⊆ LossWindowClosure Ψ ∧
      ∀ f ∈ LossWindowClosure Ψ, f ∈ ClosedConvexEnvelopeClass ψ ∧
        CutContinuousOn cutDistanceData (Set.Ici 0) f :=
  ⟨admissible_envelope_relatively_compact em Ψ ψ hψ hΨ hDom,
    subset_lossWindowClosure Ψ,admissible_envelope_closure_properties em Ψ ψ hΨ hDom⟩

end PhiMeans.ChoiceFree.PHI1
