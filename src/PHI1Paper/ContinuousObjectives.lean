module

public import PHI1ACFree.CompactContinuity
public import PHI1Paper.ObjectiveTopology
public import PHI1Paper.HausdorffDistance

@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u w
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)

private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

variable {X : Type u}

/-- Compactness passes to the explicit metric subspace by pulling back
every cover with all its original indices. No representative is selected. -/
theorem continuousObjective_compact_subtype (d : DistanceData C X) {K : Set X}
    (hK : HasFiniteCutOpenSubcovers.{u,w} d K) :
    HasFiniteCutOpenSubcovers.{u,w} (cutSubtypeDistanceData d K) (univ : Set K) := by
  intro I U hOpen hfull
  let V (i : I) : Set X := {x | ∃ hx : x ∈ K, (⟨x,hx⟩ : K) ∈ U i}
  have ho (i : I) : IsCutOpenIn d K (V i) := by
    intro x hx hV
    obtain ⟨_,h⟩ := hV
    obtain ⟨r,hr,hloc⟩ := hOpen i (⟨x,hx⟩ : K) trivial h
    exact ⟨r,hr,fun y hy hxy => ⟨hy,hloc ⟨y,hy⟩ trivial hxy⟩⟩
  have hf (x : X) (hx : x ∈ K) : ∃ i, x ∈ V i := by
    obtain ⟨i,hi⟩ := hfull ⟨x,hx⟩ trivial
    exact ⟨i,hx,hi⟩
  obtain ⟨seeds,hseeds⟩ := hK I V ho hf
  refine ⟨seeds,fun p _ => ?_⟩
  obtain ⟨i,hi,⟨_,h⟩⟩ := hseeds p.val p.property
  exact ⟨i,hi,h⟩

/-- The actual continuous functions on the native metric subspace K. -/
def continuousObjectiveFunctions (d : DistanceData C X) (K : Set X) : Set (K → C) :=
  {F | @Continuous K C (cutDistanceTopology (PHI1ACFree.CompactAnalysis.cutSubtypeDistanceData d K))
    (cutDistanceTopology cutDistanceData) F}

/-- The native C(K) carrier, as a subtype carrying actual continuity. -/
abbrev ContinuousObjective (d : DistanceData C X) (K : Set X) : Type u :=
  continuousObjectiveFunctions d K

private theorem finite_cut_upper_bound {I : Type*} (f : I → C) (L : List I) :
    ∃ M : C, ∀ i ∈ L, f i ≤ M := by
  induction L with
  | nil => exact ⟨0,fun _ h => (List.not_mem_nil h).elim⟩
  | cons i L ih =>
    obtain ⟨M,hM⟩ := ih
    refine ⟨f i ⊔ M,fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact le_sup_left
    · exact (hM j hj).trans le_sup_right

/-- A pair of continuous functions has bounded pointwise distance.
Only one finite net is extracted, at the fixed variation accuracy one. -/
theorem continuousObjective_distance_bounded
    (d : DistanceData C X) {K : Set X}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K)
    (F G : ContinuousObjective d K) :
    ∃ M : C, ∀ x : K, cutDistanceData.dist (F.val x) (G.val x) ≤ M := by
  let dk := PHI1ACFree.CompactAnalysis.cutSubtypeDistanceData d K
  have hKC : HasFiniteCutOpenSubcovers.{u,u} dk (univ : Set K) :=
    continuousObjective_compact_subtype d hCompact
  have hOne : (0 : Q) < 1 := ConstructiveRational.zero_lt_fraction_one
  obtain ⟨r,hr,hF⟩ := continuous_uniformScalarModulus dk hKC F.property 1 hOne
  obtain ⟨s,hs,hG⟩ := continuous_uniformScalarModulus dk hKC G.property 1 hOne
  obtain ⟨L,hL⟩ := compact_exists_finite_net d hCompact (lt_min hr hs)
  obtain ⟨M,hM⟩ := finite_cut_upper_bound
    (fun x : K => cutDistanceData.dist (F.val x) (G.val x)) L
  refine ⟨1+(M+1),fun x => ?_⟩
  obtain ⟨t,ht,hNear⟩ := hL x.val x.property
  have hFx : cutDistanceData.dist (F.val x) (F.val t) ≤ 1 :=
    compact_modulus_dist hOne.le hF (mem_univ x) (mem_univ t)
      (hNear.trans (ofBase_le_iff.mpr (min_le_left r s)))
  have hGx : cutDistanceData.dist (G.val t) (G.val x) ≤ 1 :=
    compact_modulus_dist hOne.le hG (mem_univ t) (mem_univ x)
      ((dk.symmetric t x).trans_le (hNear.trans (ofBase_le_iff.mpr (min_le_right r s))))
  calc
    cutDistanceData.dist (F.val x) (G.val x)
        ≤ cutDistanceData.dist (F.val x) (F.val t)+cutDistanceData.dist (F.val t) (G.val x) :=
      cutDistanceData.triangle _ _ _
    _ ≤ cutDistanceData.dist (F.val x) (F.val t)+
        (cutDistanceData.dist (F.val t) (G.val t)+cutDistanceData.dist (G.val t) (G.val x)) :=
      BracketedReal.add_le_add le_rfl (cutDistanceData.triangle _ _ _)
    _ ≤ 1+(M+1) := BracketedReal.add_le_add hFx (BracketedReal.add_le_add (hM t ht) hGx)

theorem continuousObjective_distances_nonempty
    (d : DistanceData C X) {K : Set X} (hNonempty : K.Nonempty)
    (F G : ContinuousObjective d K) :
    (Set.range (fun x : K => cutDistanceData.dist (F.val x) (G.val x))).Nonempty := by
  obtain ⟨x,hx⟩ := hNonempty
  exact ⟨_,⟨⟨x,hx⟩,rfl⟩⟩

theorem continuousObjective_distances_bounded
    (d : DistanceData C X) {K : Set X}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K)
    (F G : ContinuousObjective d K) :
    ∃ M : C, ∀ t ∈ Set.range (fun x : K => cutDistanceData.dist (F.val x) (G.val x)), t ≤ M := by
  obtain ⟨M,hM⟩ := continuousObjective_distance_bounded d hCompact F G
  refine ⟨M,fun t ht => ?_⟩
  obtain ⟨x,rfl⟩ := ht
  exact hM x

/-- The actual supremum of all pointwise distances on nonempty compact K. -/
def continuousObjectiveDistance (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {K : Set X}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) (hNonempty : K.Nonempty)
    (F G : ContinuousObjective d K) : C :=
  cutSupOfBoundedEM em
    (fun t => t ∈ Set.range (fun x : K => cutDistanceData.dist (F.val x) (G.val x)))
    (continuousObjective_distances_nonempty d hNonempty F G)
    (continuousObjective_distances_bounded d hCompact F G)

theorem continuousObjectiveDistance_isLUB (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {K : Set X}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) (hNonempty : K.Nonempty)
    (F G : ContinuousObjective d K) :
    IsLUB (Set.range (fun x : K => cutDistanceData.dist (F.val x) (G.val x)))
      (continuousObjectiveDistance em d hCompact hNonempty F G) := by
  have H := cutSupOfBoundedEM_spec em
    (fun t => t ∈ Set.range (fun x : K => cutDistanceData.dist (F.val x) (G.val x)))
    (continuousObjective_distances_nonempty d hNonempty F G)
    (continuousObjective_distances_bounded d hCompact F G)
  exact ⟨fun t ht => H.1 t ht,fun t ht => H.2 t (fun s hs => ht hs)⟩

theorem continuousObjectiveDistance_point_le (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {K : Set X}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) (hNonempty : K.Nonempty)
    (F G : ContinuousObjective d K) (x : K) :
    cutDistanceData.dist (F.val x) (G.val x) ≤ continuousObjectiveDistance em d hCompact hNonempty F G :=
  (continuousObjectiveDistance_isLUB em d hCompact hNonempty F G).1 ⟨x,rfl⟩

theorem continuousObjectiveDistance_le_iff (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {K : Set X}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) (hNonempty : K.Nonempty)
    (F G : ContinuousObjective d K) (M : C) :
    continuousObjectiveDistance em d hCompact hNonempty F G ≤ M ↔
      ∀ x : K, cutDistanceData.dist (F.val x) (G.val x) ≤ M := by
  constructor
  · intro h x
    exact (continuousObjectiveDistance_point_le em d hCompact hNonempty F G x).trans h
  · intro h
    apply (continuousObjectiveDistance_isLUB em d hCompact hNonempty F G).2
    intro t ht
    obtain ⟨x,rfl⟩ := ht
    exact h x

theorem continuousObjectiveDistance_nonnegative (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {K : Set X}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) (hNonempty : K.Nonempty)
    (F G : ContinuousObjective d K) :
    0 ≤ continuousObjectiveDistance em d hCompact hNonempty F G := by
  obtain ⟨x,hx⟩ := hNonempty
  exact (cutDistanceData.nonnegative _ _).trans
    (continuousObjectiveDistance_point_le em d hCompact ⟨x,hx⟩ F G ⟨x,hx⟩)

theorem continuousObjectiveDistance_eq_zero_iff (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {K : Set X}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) (hNonempty : K.Nonempty)
    (F G : ContinuousObjective d K) :
    continuousObjectiveDistance em d hCompact hNonempty F G = 0 ↔ F = G := by
  constructor
  · intro h
    apply Subtype.ext
    funext x
    apply (cutDistanceData.eq_zero_iff _ _).mp
    exact BracketedReal.le_antisymm
      ((continuousObjectiveDistance_point_le em d hCompact hNonempty F G x).trans_eq h)
      (cutDistanceData.nonnegative _ _)
  · intro h
    subst G
    apply BracketedReal.le_antisymm
    · apply (continuousObjectiveDistance_le_iff em d hCompact hNonempty F F 0).mpr
      intro x
      rw [(cutDistanceData.eq_zero_iff _ _).mpr rfl]
    · exact continuousObjectiveDistance_nonnegative em d hCompact hNonempty F F

theorem continuousObjectiveDistance_symmetric (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {K : Set X}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) (hNonempty : K.Nonempty)
    (F G : ContinuousObjective d K) :
    continuousObjectiveDistance em d hCompact hNonempty F G =
      continuousObjectiveDistance em d hCompact hNonempty G F := by
  apply BracketedReal.le_antisymm
  · apply (continuousObjectiveDistance_le_iff em d hCompact hNonempty F G _).mpr
    intro x
    exact (cutDistanceData.symmetric _ _).trans_le
      (continuousObjectiveDistance_point_le em d hCompact hNonempty G F x)
  · apply (continuousObjectiveDistance_le_iff em d hCompact hNonempty G F _).mpr
    intro x
    exact (cutDistanceData.symmetric _ _).trans_le
      (continuousObjectiveDistance_point_le em d hCompact hNonempty F G x)

theorem continuousObjectiveDistance_triangle (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {K : Set X}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) (hNonempty : K.Nonempty)
    (F G H : ContinuousObjective d K) :
    continuousObjectiveDistance em d hCompact hNonempty F H ≤
      continuousObjectiveDistance em d hCompact hNonempty F G+
      continuousObjectiveDistance em d hCompact hNonempty G H := by
  apply (continuousObjectiveDistance_le_iff em d hCompact hNonempty F H _).mpr
  intro x
  exact (cutDistanceData.triangle (F.val x) (G.val x) (H.val x)).trans
    (BracketedReal.add_le_add (continuousObjectiveDistance_point_le em d hCompact hNonempty F G x)
      (continuousObjectiveDistance_point_le em d hCompact hNonempty G H x))

/-- The native uniform metric on actual continuous functions K→CutReal. -/
def continuousObjectiveDistanceData (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {K : Set X}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) (hNonempty : K.Nonempty) :
    DistanceData C (ContinuousObjective d K) where
  dist := continuousObjectiveDistance em d hCompact hNonempty
  nonnegative := continuousObjectiveDistance_nonnegative em d hCompact hNonempty
  eq_zero_iff := continuousObjectiveDistance_eq_zero_iff em d hCompact hNonempty
  symmetric := continuousObjectiveDistance_symmetric em d hCompact hNonempty
  triangle := continuousObjectiveDistance_triangle em d hCompact hNonempty

/-- Closed balls in the actual metric are exactly uniform pointwise
comparison windows, with the same radius. -/
theorem continuousObjectiveDistance_le_iff_closeOn (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {K : Set X}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) (hNonempty : K.Nonempty)
    (F G : ContinuousObjective d K) (r : Q) :
    continuousObjectiveDistance em d hCompact hNonempty F G ≤ q r ↔
      ObjectiveCloseOn (univ : Set K) G.val F.val r := by
  rw [continuousObjectiveDistance_le_iff]
  constructor
  · intro h x _
    exact (cutDistanceData.symmetric _ _).trans_le (h x)
  · intro h x
    exact (cutDistanceData.symmetric _ _).trans_le (h x trivial)

/-- The actual supremum metric has exactly the declared uniform topology. -/
theorem isOpen_continuousObjectiveDistance_iff (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {K : Set X}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) (hNonempty : K.Nonempty)
    (U : Set (ContinuousObjective d K)) :
    @IsOpen (ContinuousObjective d K)
      (cutDistanceTopology (continuousObjectiveDistanceData em d hCompact hNonempty)) U ↔
    @IsOpen (ContinuousObjective d K)
      (objectiveUniformTopology (univ : Set K) (continuousObjectiveFunctions d K)) U := by
  constructor
  · intro h F hF
    obtain ⟨r,hr,hBall⟩ := h F hF
    exact ⟨r,hr,fun G hG => hBall G
      ((continuousObjectiveDistance_le_iff_closeOn em d hCompact hNonempty F G r).mpr hG)⟩
  · intro h F hF
    obtain ⟨r,hr,hBall⟩ := h F hF
    exact ⟨r,hr,fun G hG => hBall G
      ((continuousObjectiveDistance_le_iff_closeOn em d hCompact hNonempty F G r).mp hG)⟩

private theorem topologicalSpace_eq_of_isOpen_iff {Y : Type*}
    (t₁ t₂ : TopologicalSpace Y) (h : ∀ U, t₁.IsOpen U ↔ t₂.IsOpen U) : t₁ = t₂ := by
  cases t₁ with
  | mk o₁ h₁ hi₁ hs₁ =>
    cases t₂ with
    | mk o₂ h₂ hi₂ hs₂ =>
      have ho : o₁ = o₂ := funext (fun U => propext (h U))
      cases ho
      rfl

theorem continuousObjectiveDistanceTopology_eq (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {K : Set X}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) (hNonempty : K.Nonempty) :
    cutDistanceTopology (continuousObjectiveDistanceData em d hCompact hNonempty) =
      objectiveUniformTopology (univ : Set K) (continuousObjectiveFunctions d K) :=
  topologicalSpace_eq_of_isOpen_iff _ _
    (isOpen_continuousObjectiveDistance_iff em d hCompact hNonempty)

/-- The zero function as an actual continuous objective. -/
def continuousObjectiveZero (d : DistanceData C X) (K : Set X) : ContinuousObjective d K := by
  let : TopologicalSpace K := cutDistanceTopology (PHI1ACFree.CompactAnalysis.cutSubtypeDistanceData d K)
  let : TopologicalSpace C := cutDistanceTopology cutDistanceData
  exact ⟨fun _ => 0,⟨fun _ _ _ hx =>
    ⟨1,ConstructiveRational.zero_lt_fraction_one,fun _ _ => hx⟩⟩⟩

/-- The actual uniform norm, defined by distance to the zero function. -/
def continuousObjectiveNorm (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {K : Set X}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) (hNonempty : K.Nonempty)
    (F : ContinuousObjective d K) : C :=
  continuousObjectiveDistance em d hCompact hNonempty F (continuousObjectiveZero d K)

/-- The norm is precisely the least upper bound of all pointwise
absolute values, rather than a supplied bound on those values. -/
theorem continuousObjectiveNorm_isLUB (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {K : Set X}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) (hNonempty : K.Nonempty)
    (F : ContinuousObjective d K) :
    IsLUB (Set.range (fun x : K => cutAbs (F.val x)))
      (continuousObjectiveNorm em d hCompact hNonempty F) := by
  have H := continuousObjectiveDistance_isLUB em d hCompact hNonempty F (continuousObjectiveZero d K)
  change IsLUB (Set.range (fun x : K => cutAbs (F.val x-0)))
    (continuousObjectiveNorm em d hCompact hNonempty F) at H
  simpa only [sub_zero] using H

/-- Compactness of a family in actual C(K), equipped with the supremum
metric, is exactly uniform finite-open-subcover compactness of its
underlying functions. No representative selection occurs. -/
theorem hasFiniteCutOpenSubcovers_continuousObjectives_iff
    (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X) {K : Set X}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) (hNonempty : K.Nonempty)
    (A : Set (ContinuousObjective d K)) :
    HasFiniteCutOpenSubcovers.{u,w} (continuousObjectiveDistanceData em d hCompact hNonempty) A ↔
      HasObjectiveUniformSubcovers.{u,w} (univ : Set K) (Subtype.val '' A) := by
  constructor
  · intro h I U hOpen hCover
    let V (i : I) : Set (ContinuousObjective d K) := {F | F.val ∈ U i}
    have hVOpen (i : I) :
        IsCutOpenIn (continuousObjectiveDistanceData em d hCompact hNonempty) A (V i) := by
      intro F hF hFU
      obtain ⟨r,hr,hBall⟩ := hOpen i F.val ⟨F,hF,rfl⟩ hFU
      exact ⟨r,hr,fun G hG hClose => hBall G.val ⟨G,hG,rfl⟩
        ((continuousObjectiveDistance_le_iff_closeOn em d hCompact hNonempty F G r).mp hClose)⟩
    obtain ⟨L,hL⟩ := h I V hVOpen (fun F hF => hCover F.val ⟨F,hF,rfl⟩)
    refine ⟨L,fun f hf => ?_⟩
    obtain ⟨F,hF,rfl⟩ := hf
    exact hL F hF
  · intro h I U hOpen hCover
    let V (i : I) : Set (K → C) :=
      {f | ∃ F ∈ A, F.val = f ∧ F ∈ U i}
    have hVOpen (i : I) : IsObjectiveUniformOpenIn univ (Subtype.val '' A) (V i) := by
      intro f _ hV
      obtain ⟨F,hF,rfl,hFU⟩ := hV
      obtain ⟨r,hr,hBall⟩ := hOpen i F hF hFU
      refine ⟨r,hr,fun g hg hClose => ?_⟩
      obtain ⟨G,hG,rfl⟩ := hg
      exact ⟨G,hG,rfl,hBall G hG
        ((continuousObjectiveDistance_le_iff_closeOn em d hCompact hNonempty F G r).mpr hClose)⟩
    have hVCover : ∀ f ∈ Subtype.val '' A, ∃ i, f ∈ V i := by
      intro f hf
      obtain ⟨F,hF,rfl⟩ := hf
      obtain ⟨i,hi⟩ := hCover F hF
      exact ⟨i,F,hF,rfl,hi⟩
    obtain ⟨L,hL⟩ := h I V hVOpen hVCover
    refine ⟨L,fun F hF => ?_⟩
    obtain ⟨i,hi,G,_,hEq,hGU⟩ := hL F.val ⟨F,hF,rfl⟩
    have hGF : G = F := Subtype.ext hEq
    exact ⟨i,hi,hGF ▸ hGU⟩

/-- A derived uniform scalar modulus supplies actual restricted
continuity. This connects earlier analytic modulus proofs with C(K). -/
theorem uniformScalarModulus_cutContinuousOn
    (d : DistanceData C X) {K : Set X} {F : X → C}
    (hMod : CutUniformScalarModulus d K F) : CutContinuousOn d K F := by
  apply (continuousOn_iff_pointwiseScalarModulus d).mpr
  intro x hx ε hε
  obtain ⟨r,hr,hVariation⟩ := hMod ε hε
  exact ⟨r,hr,fun y hy hxy => compact_modulus_dist hε.le hVariation hx hy hxy⟩

/-- The actual continuous restrictions arising from an ambient family. -/
def continuousObjectiveRestrictions (d : DistanceData C X) (K : Set X)
    (A : Set (X → C)) : Set (ContinuousObjective d K) :=
  {F | F.val ∈ objectiveRestrictions K A}

theorem continuousObjectiveRestrictions_underlying
    (d : DistanceData C X) (K : Set X) (A : Set (X → C))
    (hCont : ∀ F ∈ A, CutContinuousOn d K F) :
    Subtype.val '' continuousObjectiveRestrictions d K A = objectiveRestrictions K A := by
  apply Set.ext
  intro f
  constructor
  · intro hf
    obtain ⟨F,hF,rfl⟩ := hf
    exact hF
  · intro hf
    obtain ⟨F,hF,rfl⟩ := hf
    exact ⟨⟨(fun x : K => F x.val),hCont F hF⟩,⟨F,hF,rfl⟩,rfl⟩

/-- Ambient restriction-family compactness is exactly compactness of
the corresponding family in the constructed supremum metric on C(K). -/
theorem hasFiniteCutOpenSubcovers_continuousObjectiveRestrictions_iff
    (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X) {K : Set X}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) (hNonempty : K.Nonempty)
    (A : Set (X → C)) (hCont : ∀ F ∈ A, CutContinuousOn d K F) :
    HasFiniteCutOpenSubcovers.{u,w} (continuousObjectiveDistanceData em d hCompact hNonempty)
      (continuousObjectiveRestrictions d K A) ↔ HasObjectiveUniformSubcovers.{u,w} K A := by
  rw [hasFiniteCutOpenSubcovers_continuousObjectives_iff,
    continuousObjectiveRestrictions_underlying d K A hCont]
  exact hasObjectiveUniformSubcovers_restrictions_iff K A

end PhiMeans.ChoiceFree.PHI1
