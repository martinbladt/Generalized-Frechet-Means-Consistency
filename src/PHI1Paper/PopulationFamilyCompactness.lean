module

public import PHI1Paper.UniformRadial
public import PHI1Paper.LossFamilySeparation

@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u w
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

variable {X : Type u}

/-- The image of a compact loss family under the finite population map
is compact in the uniform topology on K; each member has its own derived
uniform scalar modulus. This is the native restriction-space `contt`. -/
theorem contt [MeasurableSpace X] (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1)
    (d : DistanceData C X) (hBorel : BorelCompatible d)
    (Ψ : Set (C → C)) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, FiniteGrowthLoss φ) (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) (hΨCompact : HasLossOpenSubcovers.{w} Ψ)
    {K : Set X} (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) :
    let hFin := family_finiteAt em μ d Ψ ψ hψ hSome hDom
    let F (φ : Ψ) := finiteObjective em μ d φ.val (hΨ φ.val φ.property).admissible (hFin φ)
    HasObjectiveUniformSubcovers.{u,w} K (Set.range F) ∧
      ∀ f ∈ Set.range F, CutUniformScalarModulus d K f := by
  let hFin := family_finiteAt em μ d Ψ ψ hψ hSome hDom
  let F (φ : Ψ) := finiteObjective em μ d φ.val (hΨ φ.val φ.property).admissible (hFin φ)
  have hMod := population_loss_window_modulus em μ hProb d hBorel Ψ ψ hψ
    (fun φ hφ => (hΨ φ hφ).admissible) hDom hSome hCompact
  constructor
  · intro I U hOpen hCover
    let V (i : I) : Set (C → C) := {φ | ∃ hφ : φ ∈ Ψ, F ⟨φ,hφ⟩ ∈ U i}
    have hVOpen (i : I) : IsLossWindowOpenIn Ψ (V i) := by
      intro φ hφ hV
      obtain ⟨_,hU⟩ := hV
      obtain ⟨η,hη,hBall⟩ := hOpen i (F ⟨φ,hφ⟩) ⟨⟨φ,hφ⟩,rfl⟩ hU
      obtain ⟨B,hB,r,hr,hW⟩ := hMod η hη
      refine ⟨B,hB,r,hr,fun θ hθ hClose => ⟨hθ,?_⟩⟩
      exact hBall (F ⟨θ,hθ⟩) ⟨⟨θ,hθ⟩,rfl⟩ (hW ⟨θ,hθ⟩ ⟨φ,hφ⟩ hClose)
    have hVCover : ∀ φ ∈ Ψ, ∃ i, φ ∈ V i := by
      intro φ hφ
      obtain ⟨i,hi⟩ := hCover (F ⟨φ,hφ⟩) ⟨⟨φ,hφ⟩,rfl⟩
      exact ⟨i,hφ,hi⟩
    obtain ⟨L,hL⟩ := hΨCompact I V hVOpen hVCover
    refine ⟨L,fun f hf => ?_⟩
    obtain ⟨φ,rfl⟩ := hf
    obtain ⟨i,hi,_,hU⟩ := hL φ.val φ.property
    exact ⟨i,hi,hU⟩
  · intro f hf
    obtain ⟨φ,rfl⟩ := hf
    obtain ⟨z,_⟩ := hSome
    obtain ⟨R,hR⟩ := compact_exists_integer_bound d hCompact z
    have hφ := hΨ φ.val φ.property
    obtain ⟨G,hG,hStep⟩ := hφ.growth
    exact finiteRadialObjective_uniformScalarModulus_of_bounded em μ d φ.val
      hφ.admissible.convex hφ.admissible.nonnegative (hφ.admissible.monotone em)
      hG hStep (hFin φ) z R hR

end PhiMeans.ChoiceFree.PHI1
