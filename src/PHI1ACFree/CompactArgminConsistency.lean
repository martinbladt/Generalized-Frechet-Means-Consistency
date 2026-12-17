module

public import PHI1ACFree.CompactContinuity
public import PHI1ACFree.Native.ChoiceFreeUniformConvergence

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

/-- Approximate minimizers are quantified as a set; no selector is supplied. -/
def IsCutApproximateMinOn (f : X → C) (K : Set X) (x : X) (error : C) : Prop :=
  x ∈ K ∧ ∀ y ∈ K, f x ≤ f y + error

private structure CutArgminPatch (d : DistanceData C X) (K : Set X)
    (F : X → C) (m : X) (ε : Q) where
  center : X
  radius : Q
  gap : Q
  center_mem : center ∈ K
  radius_pos : 0 < radius
  gap_pos : 0 < gap
  controls : ∀ y ∈ K, d.dist center y ≤ q radius →
    (∃ z ∈ cutArgminSet F K, d.dist y z ≤ q ε) ∨ F m+q gap ≤ F y

/-- Compactness gives a common objective gap or actual proximity to
some member of the whole argmin set. Local certificates are all included
in the cover index type before the finite subcover is extracted. -/
theorem cutArgmin_uniform_near_or_gap_of_compact_of_em
    (d : DistanceData C X) {K : Set X} {F : X → C}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K)
    (hMod : CutUniformScalarModulus d K F) (em : ∀ P : Prop, P ∨ ¬ P)
    {m : X} (hm : IsCutMinOn F K m) {ε : Q} (hε : 0 < ε) :
    ∃ δ : Q, 0 < δ ∧ ∀ x ∈ K,
      (∃ z ∈ cutArgminSet F K, d.dist x z ≤ q ε) ∨ F m+q δ ≤ F x := by
  let I := CutArgminPatch d K F m ε
  have hLocal (x : X) (hx : x ∈ K) : ∃ i : I, i.center = x := by
    rcases em (IsCutMinOn F K x) with hMin | hNotMin
    · refine ⟨⟨x,ε,1,hx,hε,(by decide : (0 : Q) < 1),?_⟩,rfl⟩
      intro y _ hdist
      exact Or.inl ⟨x,hMin,(d.symmetric y x).trans_le hdist⟩
    · have hNotLe : ¬ F x ≤ F m := by
        intro h
        exact hNotMin ⟨hx,fun y hy => h.trans (hm.2 y hy)⟩
      obtain ⟨s,hs,hGap⟩ := exists_positive_cut_gap_of_not_le_of_em em hNotLe
      obtain ⟨t,ht,htt⟩ := exists_rational_half hs
      obtain ⟨r,hr,hVariation⟩ := hMod t ht
      refine ⟨⟨x,r,t,hx,hr,ht,?_⟩,rfl⟩
      intro y hy hdist
      apply Or.inr
      apply cut_halfGap_transfer (b := F x)
      · rw [htt]
        exact hGap
      · exact hVariation x hx y hy hdist
  obtain ⟨seeds,hCover⟩ := hCompact I
    (fun i => cutRationalOpenBall d i.center i.radius)
    (fun i => isCutOpenIn_cutRationalOpenBall d K i.center i.radius) (fun x hx => by
      obtain ⟨i,hi⟩ := hLocal x hx
      refine ⟨i,0,i.radius_pos,?_⟩
      change d.dist i.center x ≤ q 0
      rw [hi,(d.eq_zero_iff x x).mpr rfl]
      exact le_rfl)
  obtain ⟨δ,hδ,hLower⟩ := exists_positive_rational_lowerBound_of_list
    (fun i : I => i.gap) (fun i => i.gap_pos) seeds
  refine ⟨δ,hδ,fun x hx => ?_⟩
  obtain ⟨i,hi,s,hs,hNear⟩ := hCover x hx
  rcases i.controls x hx (hNear.trans (ofBase_le_iff.mpr hs.le)) with hNear | hGap
  · exact Or.inl hNear
  · exact Or.inr ((BracketedReal.add_le_add (BracketedReal.le_refl (F m))
      (ofBase_le_iff.mpr (hLower i hi))).trans hGap)

/-- The population objective has a positive uniform rational gap at
every prescribed positive distance from all its minimizers. The value
comparison is valid for every minimizer, without choosing one globally. -/
theorem cutArgmin_uniform_separation_of_compact_of_em
    (d : DistanceData C X) {K : Set X} {F : X → C}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) (hNonempty : K.Nonempty)
    (hMod : CutUniformScalarModulus d K F) (em : ∀ P : Prop, P ∨ ¬ P) :
    ∀ ε : Q, 0 < ε → ∃ δ : Q, 0 < δ ∧
      ∀ m ∈ cutArgminSet F K, ∀ x ∈ K,
        (∀ z ∈ cutArgminSet F K, q ε ≤ d.dist x z) → F m+q δ ≤ F x := by
  obtain ⟨m₀,hm₀⟩ := exists_isCutMinOn_of_compact_of_em d hCompact hNonempty hMod em
  intro ε hε
  obtain ⟨r,hr,hrε⟩ := exists_between hε
  obtain ⟨δ,hδ,hCases⟩ := cutArgmin_uniform_near_or_gap_of_compact_of_em
    d hCompact hMod em hm₀ hr
  refine ⟨δ,hδ,fun m hm x hx hFar => ?_⟩
  rcases hCases x hx with ⟨z,hz,hClose⟩ | hGap
  · exact False.elim ((not_le_of_gt hrε)
      (ofBase_le_iff.mp ((hFar z hz).trans hClose)))
  · have hValue : F m = F m₀ := IsCutMinOn.value_eq hm hm₀
    exact (congrArg (fun t : C => t+q δ) hValue).trans_le hGap

/-- A compactly derived gap controls every approximate empirical
minimizer. A supplied population minimum is enough for this intermediate
form; the next theorem derives its existence from compactness. -/
theorem cutApproximateMinOn_eventually_near_argmin_of_min_of_em
    (d : DistanceData C X) {K : Set X} {F : X → C}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K)
    (hMod : CutUniformScalarModulus d K F) (em : ∀ P : Prop, P ∨ ¬ P)
    {m : X} (hm : IsCutMinOn F K m) {G : ℕ → X → C}
    (hu : CutUniformConvergenceOn K G F) {err : ℕ → C}
    (he : ∀ η : Q, 0 < η → ∃ N : ℕ, ∀ n ≥ N, err n ≤ q η) :
    ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x : X,
      IsCutApproximateMinOn (G n) K x (err n) →
        ∃ z ∈ cutArgminSet F K, d.dist x z ≤ q ε := by
  intro ε hε
  obtain ⟨δ,hδ,hCases⟩ := cutArgmin_uniform_near_or_gap_of_compact_of_em
    d hCompact hMod em hm hε
  obtain ⟨s,hs,hss⟩ := exists_rational_half hδ
  obtain ⟨η,hη,hηη⟩ := exists_rational_half hs
  have hηs : η < s := by
    rw [← hηη]
    exact _root_.lt_add_of_pos_right _ hη
  have hBudget : η+η+η < δ := calc
    _ = s+η := by rw [hηη]
    _ < s+s := by simpa only [_root_.add_comm] using _root_.add_lt_add_left hηs s
    _ = δ := hss
  obtain ⟨N,hN⟩ := hu η hη
  obtain ⟨M,hM⟩ := he η hη
  refine ⟨max N M,fun n hn x hx => ?_⟩
  have hη₀ : (0 : C) ≤ q η := ofBase_le_iff.mpr hη.le
  have hNx := (cutDistanceData_dist_le_iff hη₀).mp
    (hN n ((le_max_left _ _).trans hn) x hx.1)
  have hNm := (cutDistanceData_dist_le_iff hη₀).mp
    (hN n ((le_max_left _ _).trans hn) m hm.1)
  have hClose : F x ≤ F m+q (η+η+η) := calc
    _ ≤ G n x+q η := hNx.2
    _ ≤ (G n m+err n)+q η :=
      BracketedReal.add_le_add (hx.2 m hm.1) le_rfl
    _ ≤ ((F m+q η)+q η)+q η :=
      BracketedReal.add_le_add (BracketedReal.add_le_add hNm.1
        (hM n ((le_max_right _ _).trans hn))) le_rfl
    _ = _ := by rw [ofBase_add,ofBase_add]; abel
  rcases hCases x hx.1 with hNear | hGap
  · exact hNear
  · exact False.elim ((not_le_of_gt hBudget)
      (ofBase_le_iff.mp (cut_le_of_add_left_le (hGap.trans hClose))))

/-- Uniform objective convergence on a nonempty compact candidate set
implies set-valued argmin consistency. The population argmin set and its
separation are derived, and every approximate minimizer is covered. -/
theorem cutApproximateMinOn_eventually_near_argmin_of_compact_of_em
    (d : DistanceData C X) {K : Set X} {F : X → C}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) (hNonempty : K.Nonempty)
    (hMod : CutUniformScalarModulus d K F) (em : ∀ P : Prop, P ∨ ¬ P)
    {G : ℕ → X → C} (hu : CutUniformConvergenceOn K G F) {err : ℕ → C}
    (he : ∀ η : Q, 0 < η → ∃ N : ℕ, ∀ n ≥ N, err n ≤ q η) :
    ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x : X,
      IsCutApproximateMinOn (G n) K x (err n) →
        ∃ z ∈ cutArgminSet F K, d.dist x z ≤ q ε := by
  obtain ⟨m,hm⟩ := exists_isCutMinOn_of_compact_of_em d hCompact hNonempty hMod em
  exact cutApproximateMinOn_eventually_near_argmin_of_min_of_em d hCompact hMod em hm hu he

/-- In particular, all exact empirical minimizers approach the whole
population argmin set. Neither family is required to have a chosen selector. -/
theorem cutMinOn_eventually_near_argmin_of_compact_of_em
    (d : DistanceData C X) {K : Set X} {F : X → C}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) (hNonempty : K.Nonempty)
    (hMod : CutUniformScalarModulus d K F) (em : ∀ P : Prop, P ∨ ¬ P)
    {G : ℕ → X → C} (hu : CutUniformConvergenceOn K G F) :
    ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x : X,
      IsCutMinOn (G n) K x → ∃ z ∈ cutArgminSet F K, d.dist x z ≤ q ε := by
  have hError : ∀ η : Q, 0 < η → ∃ N : ℕ, ∀ n ≥ N, (0 : C) ≤ q η :=
    fun η hη => ⟨0,fun _ _ => ofBase_le_iff.mpr hη.le⟩
  intro ε hε
  obtain ⟨N,hN⟩ := cutApproximateMinOn_eventually_near_argmin_of_compact_of_em
    d hCompact hNonempty hMod em hu (err := fun _ => 0) hError ε hε
  refine ⟨N,fun n hn x hx => hN n hn x ⟨hx.1,fun y hy => ?_⟩⟩
  simpa only [_root_.add_zero] using hx.2 y hy

/-- Continuity of each empirical objective supplies its nonempty argmin
set pointwise in the sample index, without choosing a sequence of minima. -/
theorem cutArgminSet_pointwise_nonempty_of_compact_of_em
    (d : DistanceData C X) {K : Set X}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) (hNonempty : K.Nonempty)
    (em : ∀ P : Prop, P ∨ ¬ P) {G : ℕ → X → C}
    (hMod : ∀ n, CutUniformScalarModulus d K (G n)) :
    ∀ n, (cutArgminSet (G n) K).Nonempty :=
  fun n => cutArgminSet_nonempty_of_compact_of_em d hCompact hNonempty (hMod n) em

/-- An existing almost-sure uniform-convergence event is also an event
of set-valued approximate-argmin convergence. No new exceptional-set
union, measurability of a selector, or choice of minimizers is needed. -/
theorem cutApproximateMinOn_almostSure_near_argmin_of_compact_of_em
    {Ω : Type*} [MeasurableSpace Ω] (ν : CutMeasure Ω)
    (d : DistanceData C X) {K : Set X} {F : X → C}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) (hNonempty : K.Nonempty)
    (hMod : CutUniformScalarModulus d K F) (em : ∀ P : Prop, P ∨ ¬ P)
    {G : Ω → ℕ → X → C}
    (hu : ∃ (bad : Set Ω) (hbad : MeasurableSet bad), ν.value bad hbad = 0 ∧
      ∀ ω ∉ bad, CutUniformConvergenceOn K (G ω) F)
    {err : ℕ → C}
    (he : ∀ η : Q, 0 < η → ∃ N : ℕ, ∀ n ≥ N, err n ≤ q η) :
    ∃ (bad : Set Ω) (hbad : MeasurableSet bad), ν.value bad hbad = 0 ∧ ∀ ω ∉ bad,
      ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x : X,
        IsCutApproximateMinOn (G ω n) K x (err n) →
          ∃ z ∈ cutArgminSet F K, d.dist x z ≤ q ε := by
  obtain ⟨bad,hbad,hNull,hUniform⟩ := hu
  exact ⟨bad,hbad,hNull,fun ω hω =>
    cutApproximateMinOn_eventually_near_argmin_of_compact_of_em
      d hCompact hNonempty hMod em (hUniform ω hω) he⟩

end PHI1ACFree.CompactAnalysis
