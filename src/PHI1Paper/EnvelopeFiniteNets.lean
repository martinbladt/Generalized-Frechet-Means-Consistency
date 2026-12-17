module

public import PHI1Paper.FiniteCoordinateCompactness
public import PHI1Paper.ArticleSamplingCore
public import PHI1Paper.LossFamilyTopology

@[expose] public section

/-! # Arbitrary envelope-dominated convex families have finite window nets

At each accuracy, only a finite list of representatives is extracted.
No countable sequence of nets or representatives is selected.
-/
namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal PHI1ACFree.CompactAnalysis
open PHI1Paper.FiniteCoordinateCompactness
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

/-- Every subset of a compact metric set has a finite net with centers in
that subset. Representative selection is by induction on one finite list. -/
theorem compact_image_finite_internal_net (em : ∀ P : Prop, P ∨ ¬P)
    {X Λ : Type} (d : DistanceData C X) (K : Set X)
    (hK : HasFiniteCutOpenSubcovers.{0,0} d K) (A : Set Λ) (f : Λ → X)
    (hImage : ∀ a ∈ A, f a ∈ K) {ε : Q} (hε : 0 < ε) :
    ∃ L : List Λ, (∀ a ∈ L, a ∈ A) ∧
      ∀ a ∈ A, ∃ b ∈ L, d.dist (f a) (f b) ≤ q ε := by
  obtain ⟨r,hr,hrr⟩ := UniformSimpleApproximation.exists_rational_half hε
  obtain ⟨nodes,hNodes⟩ := compact_exists_finite_net d hK hr
  have representatives (l : List K) :
      ∃ reps : List Λ, (∀ b ∈ reps, b ∈ A) ∧
        ∀ p ∈ l, ∀ a ∈ A, d.dist (f a) p.1 ≤ q r →
          ∃ b ∈ reps, d.dist (f a) (f b) ≤ q ε := by
    induction l with
    | nil => exact ⟨[],fun _ h => (List.not_mem_nil h).elim,fun _ h => (List.not_mem_nil h).elim⟩
    | cons p l ih =>
      obtain ⟨reps,hReps,hCover⟩ := ih
      rcases em (∃ b ∈ A, d.dist (f b) p.1 ≤ q r) with hYes | hNo
      · obtain ⟨b,hb,hNear⟩ := hYes
        refine ⟨b::reps,?_,?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact hb
          · exact hReps c hc
        · intro z hz a ha hDist
          rcases List.mem_cons.mp hz with rfl | hz
          · refine ⟨b,List.mem_cons_self,?_⟩
            exact ((d.triangle (f a) z.1 (f b)).trans
              (BracketedReal.add_le_add hDist ((d.symmetric z.1 (f b)).trans_le hNear))).trans_eq
                (by rw [← ofBase_add,hrr])
          · obtain ⟨c,hc,hClose⟩ := hCover z hz a ha hDist
            exact ⟨c,List.mem_cons_of_mem _ hc,hClose⟩
      · refine ⟨reps,hReps,fun z hz a ha hDist => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact (hNo ⟨a,ha,hDist⟩).elim
        · exact hCover z hz a ha hDist
  obtain ⟨reps,hReps,hCover⟩ := representatives nodes
  refine ⟨reps,hReps,fun a ha => ?_⟩
  obtain ⟨p,hp,hNear⟩ := hNodes (f a) (hImage a ha)
  exact hCover p hp a ha hNear

/-- A common convex envelope gives a uniform Lipschitz bound on each
bounded window for the entire arbitrary family. Strict increase is unused. -/
theorem dominated_convex_window_lipschitz (em : ∀ P : Prop, P ∨ ¬P)
    (Ψ : Set (C → C)) (ψ : C → C)
    (hψ : ∀ s t, 0 ≤ s → s ≤ t → ψ s ≤ ψ t)
    (hConv : ∀ φ ∈ Ψ, HasNonnegativeCutChordConvexity φ)
    (hNonneg : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hMono : ∀ φ ∈ Ψ, ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (R : C) {φ : C → C} (hφ : φ ∈ Ψ) {s t : C}
    (hs : s ∈ Icc 0 R) (ht : t ∈ Icc 0 R) :
    cutDistanceData.dist (φ s) (φ t) ≤ ψ (R+1)*cutDistanceData.dist s t :=
  cutAbs_loss_sub_le_of_convex_domination (hConv φ hφ) (hNonneg φ hφ)
    (hMono φ hφ) hψ (hDom φ hφ) ht.1 hs.1 ht.2 hs.2

/-- Finite compact-open nets for every envelope-dominated monotone convex
family, with centers belonging to the actual family. The family need not
be closed, compact, strictly increasing, or parametrized. -/
theorem dominated_convex_finite_window_net (em : ∀ P : Prop, P ∨ ¬P)
    (Ψ : Set (C → C)) (ψ : C → C)
    (hψ₀ : ∀ t, 0 ≤ t → 0 ≤ ψ t)
    (hψ : ∀ s t, 0 ≤ s → s ≤ t → ψ s ≤ ψ t)
    (hConv : ∀ φ ∈ Ψ, HasNonnegativeCutChordConvexity φ)
    (hNonneg : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hMono : ∀ φ ∈ Ψ, ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (R : C) (hR : 0 ≤ R) (ε : Q) (hε : 0 < ε) :
    ∃ L : List (C → C), (∀ θ ∈ L, θ ∈ Ψ) ∧
      ∀ φ ∈ Ψ, ∃ θ ∈ L, LossWindowClose φ θ R ε := by
  obtain ⟨η,hη,hηη⟩ := UniformSimpleApproximation.exists_rational_half hε
  obtain ⟨κ,hκ,hκκ⟩ := UniformSimpleApproximation.exists_rational_half hη
  let M := ψ (R+1)
  have hM : 0 ≤ M := hψ₀ _ (BracketedReal.add_nonneg hR
    (ofBase_le_iff.mpr ConstructiveRational.zero_lt_fraction_one.le))
  obtain ⟨δ,hδ,hSmall⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance M hκ
  obtain ⟨nodes,hNodes⟩ := compact_exists_finite_net cutDistanceData
    (hasFiniteCutOpenSubcovers_cutIcc25 em hR) hδ
  let evaluate (φ : C → C) : CutEuclidean.Point Q nodes.length :=
    fun i => φ (nodes.get i).1
  let B : Set (CutEuclidean.Point Q nodes.length) :=
    cutClosedBox25 (fun _ => 0) (fun _ => ψ R)
  have hB : HasFiniteCutOpenSubcovers.{0,0} CutEuclidean.distanceData B :=
    hasFiniteCutOpenSubcovers_cutClosedBox25 em nodes.length (fun _ => 0) (fun _ => ψ R)
      (fun _ => hψ₀ R hR)
  have hEval (φ : C → C) (hφ : φ ∈ Ψ) : evaluate φ ∈ B := by
    intro i
    exact ⟨hNonneg φ hφ _ (nodes.get i).2.1,
      (hDom φ hφ _ (nodes.get i).2.1).trans (hψ _ R (nodes.get i).2.1 (nodes.get i).2.2)⟩
  obtain ⟨reps,hReps,hNet⟩ := compact_image_finite_internal_net em
    CutEuclidean.distanceData B hB Ψ evaluate hEval hη
  have hChange (φ : C → C) (hφ : φ ∈ Ψ) {s t : C}
      (hs : s ∈ Icc 0 R) (ht : t ∈ Icc 0 R)
      (hNear : cutDistanceData.dist s t ≤ q δ) :
      cutDistanceData.dist (φ s) (φ t) ≤ q κ :=
    (dominated_convex_window_lipschitz em Ψ ψ hψ hConv hNonneg hMono hDom R hφ hs ht).trans
      ((mul_le_mul_of_nonneg_left hNear hM).trans
        ((mul_le_mul_of_nonneg_right (le_cutAbs M) (ofBase_le_iff.mpr hδ.le)).trans hSmall))
  refine ⟨reps,hReps,fun φ hφ => ?_⟩
  obtain ⟨θ,hθ,hNear⟩ := hNet φ hφ
  refine ⟨θ,hθ,fun t ht0 htR => ?_⟩
  obtain ⟨p,hp,hTp⟩ := hNodes t ⟨ht0,htR⟩
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hp
  have hAt : cutDistanceData.dist (φ p.1) (θ p.1) ≤ q η := by
    have H := (cutAbs_coordinate_le_norm (evaluate φ-evaluate θ) i).trans hNear
    change cutAbs (φ (nodes.get i).1-θ (nodes.get i).1) ≤ q η at H
    rwa [hi] at H
  have H := (cutDistanceData.triangle (φ t) (φ p.1) (θ t)).trans
    (BracketedReal.add_le_add (hChange φ hφ ⟨ht0,htR⟩ p.2 hTp)
      ((cutDistanceData.triangle (φ p.1) (θ p.1) (θ t)).trans
        (BracketedReal.add_le_add hAt
          (hChange θ (hReps θ hθ) p.2 ⟨ht0,htR⟩ ((cutDistanceData.symmetric p.1 t).trans_le hTp)))))
  have hTotal : κ+(η+κ)=ε := by
    calc
      _ = (κ+κ)+η := by ring
      _ = ε := by rw [hκκ,hηη]
  exact H.trans_eq (by rw [← ofBase_add,← ofBase_add,hTotal])

/-- Article specialization for an arbitrary admissible family under one
admissible envelope. No compactness premise is used. -/
theorem admissible_envelope_finite_window_net (em : ∀ P : Prop, P ∨ ¬P)
    (Ψ : Set (C → C)) (ψ : C → C) (hψ : AdmissibleLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ)
    (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (R : C) (hR : 0 ≤ R) (ε : Q) (hε : 0 < ε) :
    ∃ L : List (C → C), (∀ θ ∈ L, θ ∈ Ψ) ∧
      ∀ φ ∈ Ψ, ∃ θ ∈ L, LossWindowClose φ θ R ε :=
  dominated_convex_finite_window_net em Ψ ψ hψ.nonnegative (hψ.monotone em)
    (fun φ hφ => (hΨ φ hφ).convex) (fun φ hφ => (hΨ φ hφ).nonnegative)
    (fun φ hφ => (hΨ φ hφ).monotone em) hDom R hR ε hε

end PhiMeans.ChoiceFree.PHI1
