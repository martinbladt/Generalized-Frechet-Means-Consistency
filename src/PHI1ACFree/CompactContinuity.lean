module

public import PHI1ACFree.CompactMinimum

@[expose] public section

namespace PHI1ACFree.CompactAnalysis
open PhiMeans.ChoiceFree
open Set BracketedReal
set_option autoImplicit false
universe u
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
private local instance : IsOrderedRing C := CutScalars.orderedRing
variable {X : Type u}

/-- Actual topological continuity of the restriction to the native metric
subspace. This definition uses the open-preimage `Continuous` structure. -/
def CutContinuousOn (d : DistanceData C X) (K : Set X) (F : X → C) : Prop :=
  @Continuous K C (cutDistanceTopology (cutSubtypeDistanceData d K))
    (cutDistanceTopology cutDistanceData) (fun x => F x.val)

/-- Continuity of the restriction means exactly that preimages of open
sets are relatively open in K. -/
theorem cutContinuousOn_iff_relativeOpen
    (d : DistanceData C X) {K : Set X} {F : X → C} :
    CutContinuousOn d K F ↔
      ∀ U : Set C, @IsOpen C (cutDistanceTopology cutDistanceData) U →
        IsCutOpenIn d K (F ⁻¹' U) := by
  let : TopologicalSpace K := cutDistanceTopology (cutSubtypeDistanceData d K)
  let : TopologicalSpace C := cutDistanceTopology cutDistanceData
  constructor
  · intro h U hU x hx hFx
    obtain ⟨r,hr,hBall⟩ := h.isOpen_preimage U hU (⟨x,hx⟩ : K) hFx
    exact ⟨r,hr,fun y hy hxy => hBall ⟨y,hy⟩ hxy⟩
  · intro h
    refine ⟨?_⟩
    intro U hU x hx
    obtain ⟨r,hr,hBall⟩ := h U hU x.val x.property hx
    exact ⟨r,hr,fun y hxy => hBall y.val y.property hxy⟩

/-- Restricting a globally continuous map gives actual continuity on
the native metric subspace, without using filter-based continuity. -/
theorem continuous_cutContinuousOn
    (d : DistanceData C X) {K : Set X} {F : X → C}
    (hCont : @Continuous X C (cutDistanceTopology d)
      (cutDistanceTopology cutDistanceData) F) : CutContinuousOn d K F := by
  let : TopologicalSpace X := cutDistanceTopology d
  let : TopologicalSpace C := cutDistanceTopology cutDistanceData
  apply (cutContinuousOn_iff_relativeOpen d).mpr
  intro U hU x _ hx
  obtain ⟨r,hr,hBall⟩ := hCont.isOpen_preimage U hU x hx
  exact ⟨r,hr,fun y _ hxy => hBall y hxy⟩

/-- Actual topological continuity is exactly the pointwise rational
closed-neighbourhood condition in the native metric topology. -/
theorem continuousOn_iff_pointwiseScalarModulus
    (d : DistanceData C X) {K : Set X} {F : X → C} :
    CutContinuousOn d K F ↔
      ∀ x ∈ K, ∀ ε : Q, 0 < ε → ∃ r : Q, 0 < r ∧
        ∀ y ∈ K, d.dist x y ≤ q r → cutDistanceData.dist (F x) (F y) ≤ q ε := by
  constructor
  · intro h x hx ε hε
    obtain ⟨r,hr,hBall⟩ := (cutContinuousOn_iff_relativeOpen d).mp h
      (cutOpenBall cutDistanceData (F x) ε)
      (isOpen_cutOpenBall cutDistanceData (F x) ε) x hx
      (mem_cutOpenBall_self cutDistanceData (F x) hε)
    refine ⟨r,hr,fun y hy hxy => ?_⟩
    obtain ⟨s,hs,hDist⟩ := hBall y hy hxy
    exact hDist.trans (ofBase_le_iff.mpr hs.le)
  · intro h
    apply (cutContinuousOn_iff_relativeOpen d).mpr
    intro U hU x hx hFx
    obtain ⟨ε,hε,hImageBall⟩ := hU (F x) hFx
    obtain ⟨r,hr,hBall⟩ := h x hx ε hε
    exact ⟨r,hr,fun y hy hxy => hImageBall (F y) (hBall y hy hxy)⟩

private structure CutContinuityPatch (d : DistanceData C X)
    (K : Set X) (F : X → C) (ε : Q) where
  center : X
  radius : Q
  center_mem : center ∈ K
  radius_pos : 0 < radius
  controls : ∀ y ∈ K, d.dist center y ≤ q (radius+radius) →
    cutDistanceData.dist (F center) (F y) ≤ q ε

/-- The finite-cover Heine--Cantor argument, with all local neighbourhood
witnesses retained in the cover index type. It also covers empty K. -/
theorem pointwiseScalarModulus_uniform
    (d : DistanceData C X) {K : Set X} {F : X → C}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K)
    (hLocal : ∀ x ∈ K, ∀ ε : Q, 0 < ε → ∃ r : Q, 0 < r ∧
      ∀ y ∈ K, d.dist x y ≤ q r → cutDistanceData.dist (F x) (F y) ≤ q ε) :
    CutUniformScalarModulus d K F := by
  intro ε hε
  obtain ⟨η,hη,hηη⟩ := exists_rational_half hε
  let I := CutContinuityPatch d K F η
  have hCover : ∀ x ∈ K, ∃ i : I, x ∈ cutRationalOpenBall d i.center i.radius := by
    intro x hx
    obtain ⟨r,hr,hVariation⟩ := hLocal x hx η hη
    obtain ⟨s,hs,hss⟩ := exists_rational_half hr
    let i : I := ⟨x,s,hx,hs,fun y hy hxy => hVariation y hy (by rwa [hss] at hxy)⟩
    refine ⟨i,0,hs,?_⟩
    change d.dist x x ≤ q 0
    rw [(d.eq_zero_iff x x).mpr rfl]
    exact le_rfl
  obtain ⟨L,hL⟩ := hCompact I
    (fun i => cutRationalOpenBall d i.center i.radius)
    (fun i => isCutOpenIn_cutRationalOpenBall d K i.center i.radius) hCover
  obtain ⟨δ,hδ,hLower⟩ := exists_positive_rational_lowerBound_of_list
    (fun i : I => i.radius) (fun i => i.radius_pos) L
  refine ⟨δ,hδ,fun x hx y hy hxy => ?_⟩
  obtain ⟨i,hi,s,hs,hNear⟩ := hL x hx
  have hCenterX : d.dist i.center x ≤ q i.radius :=
    hNear.trans (ofBase_le_iff.mpr hs.le)
  have hCenterY : d.dist i.center y ≤ q (i.radius+i.radius) := by
    rw [ofBase_add]
    exact (d.triangle i.center x y).trans
      (BracketedReal.add_le_add hCenterX (hxy.trans (ofBase_le_iff.mpr (hLower i hi))))
  have hFx := i.controls x hx (hCenterX.trans
    (ofBase_le_iff.mpr (le_add_of_nonneg_right i.radius_pos.le)))
  have hFy := i.controls y hy hCenterY
  have hDist : cutDistanceData.dist (F x) (F y) ≤ q ε := by
    have H := (cutDistanceData.triangle (F x) (F i.center) (F y)).trans
      (BracketedReal.add_le_add ((cutDistanceData.symmetric _ _).trans_le hFx) hFy)
    exact H.trans_eq (by rw [← ofBase_add,hηη])
  exact ((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mp hDist).1

/-- Every topologically continuous scalar objective on a compact native
metric set has a uniform scalar modulus. No excluded middle is needed. -/
theorem continuousOn_uniformScalarModulus
    (d : DistanceData C X) {K : Set X} {F : X → C}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K)
    (hCont : CutContinuousOn d K F) : CutUniformScalarModulus d K F :=
  pointwiseScalarModulus_uniform d hCompact
    ((continuousOn_iff_pointwiseScalarModulus d).mp hCont)

/-- A globally continuous objective has a uniform scalar modulus on
each compact subset. This uses exactly global topological continuity. -/
theorem continuous_uniformScalarModulus
    (d : DistanceData C X) {K : Set X} {F : X → C}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K)
    (hCont : @Continuous X C (cutDistanceTopology d)
      (cutDistanceTopology cutDistanceData) F) : CutUniformScalarModulus d K F :=
  continuousOn_uniformScalarModulus d hCompact (continuous_cutContinuousOn d hCont)

/-- Actual continuous functions attain minima on nonempty compact sets,
with propositional excluded middle supplied explicitly. -/
theorem continuousOn_exists_min (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {K : Set X} {F : X → C}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) (hNonempty : K.Nonempty)
    (hCont : CutContinuousOn d K F) : ∃ m, IsCutMinOn F K m :=
  exists_isCutMinOn_of_compact_of_em d hCompact hNonempty
    (continuousOn_uniformScalarModulus d hCompact hCont) em

end PHI1ACFree.CompactAnalysis
