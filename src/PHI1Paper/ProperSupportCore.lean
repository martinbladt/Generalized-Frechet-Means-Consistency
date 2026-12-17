module

public import PHI1Paper.CompactNullSupport
public import PHI1Paper.BorelDistanceTools

@[expose] public section

namespace PhiMeans.ChoiceFree

open Set BracketedReal PHI1ACFree.CompactAnalysis

set_option autoImplicit false

universe u
variable {X : Type u}

local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)

private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

private theorem stable (em : ∀ P : Prop, P ∨ ¬ P) {P : Prop} (h : ¬¬P) : P :=
  (em P).elim (fun h => h) (fun hn => (h hn).elim)

private theorem compl_compl_em (em : ∀ P : Prop, P ∨ ¬ P) (S : Set X) : Sᶜᶜ = S :=
  Set.ext (fun _ => ⟨stable em, fun hx hn => hn hx⟩)

private theorem open_restrict {d : DistanceData C X} {K L U : Set X}
    (h : IsCutOpenIn d K U) (hLK : L ⊆ K) : IsCutOpenIn d L U := by
  intro x hx hxU
  obtain ⟨r, hr, hloc⟩ := h x (hLK hx) hxU
  exact ⟨r, hr, fun y hy hxy => hloc y (hLK hy) hxy⟩

variable [MeasurableSpace X]

private theorem measurable_of_open_compl (d : DistanceData C X)
    (em : ∀ P : Prop, P ∨ ¬ P) (hBorel : CutBorelMeasurable d)
    (S : Set X) (h : IsCutOpenIn d univ Sᶜ) : MeasurableSet S := by
  have hh := (hBorel Sᶜ h).compl
  rw [compl_compl_em em S] at hh
  exact hh

/-- All open measurable null neighborhoods, collected as one predicate. -/
def cutNullOpenRegion (d : DistanceData C X) (μ : CutMeasure X) : Set X :=
  {x | ∃ (U : Set X) (hU : MeasurableSet U), IsCutOpenIn d univ U ∧
    μ.value U hU = 0 ∧ x ∈ U}

/-- A point is supported precisely when no open measurable null set
contains it. -/
def cutMeasureSupport (d : DistanceData C X) (μ : CutMeasure X) : Set X :=
  (cutNullOpenRegion d μ)ᶜ

theorem isCutOpenIn_cutNullOpenRegion (d : DistanceData C X) (μ : CutMeasure X) :
    IsCutOpenIn d univ (cutNullOpenRegion d μ) := by
  intro x _ hx
  obtain ⟨U, hU, ho, hz, hxU⟩ := hx
  obtain ⟨r, hr, hloc⟩ := ho x trivial hxU
  exact ⟨r, hr, fun y _ hxy => ⟨U, hU, ho, hz, hloc y trivial hxy⟩⟩

theorem isCutOpenIn_compl_cutMeasureSupport (d : DistanceData C X)
    (μ : CutMeasure X) (em : ∀ P : Prop, P ∨ ¬ P) :
    IsCutOpenIn d univ (cutMeasureSupport d μ)ᶜ := by
  rw [cutMeasureSupport, compl_compl_em em]
  exact isCutOpenIn_cutNullOpenRegion d μ

theorem measurableSet_cutMeasureSupport (d : DistanceData C X) (μ : CutMeasure X)
    (hBorel : CutBorelMeasurable d) : MeasurableSet (cutMeasureSupport d μ) :=
  (hBorel _ (isCutOpenIn_cutNullOpenRegion d μ)).compl

/-- Every measurable open neighborhood of a supported point has a
strictly positive mass, with a rational lower witness. -/
theorem cutMeasureSupport_open_mass_positive (d : DistanceData C X)
    (μ : CutMeasure X) (em : ∀ P : Prop, P ∨ ¬ P) {x : X}
    (hx : x ∈ cutMeasureSupport d μ) {U : Set X}
    (hU : MeasurableSet U) (ho : IsCutOpenIn d univ U) (hxU : x ∈ U) :
    HasPositiveLowerBound (μ.value U hU) := by
  apply stable em
  intro hn
  have hz : μ.value U hU = 0 := BracketedReal.le_antisymm
    (cut_le_zero_of_not_hasPositiveLowerBound hn) (μ.nonnegative U hU)
  exact hx ⟨U, hU, ho, hz, hxU⟩

/-- In the Borel setting the definition agrees with positive mass of
every positive-radius open ball. This is the usual metric support. -/
theorem mem_cutMeasureSupport_iff_openBall_mass_positive (d : DistanceData C X)
    (μ : CutMeasure X) (em : ∀ P : Prop, P ∨ ¬ P)
    (hBorel : CutBorelMeasurable d) (x : X) :
    x ∈ cutMeasureSupport d μ ↔ ∀ r : Q, 0 < r →
      HasPositiveLowerBound (μ.value (cutRationalOpenBall d x r)
        (hBorel _ (isCutOpenIn_cutRationalOpenBall d univ x r))) := by
  constructor
  · intro hx r hr
    apply cutMeasureSupport_open_mass_positive d μ em hx _
      (isCutOpenIn_cutRationalOpenBall d univ x r)
    refine ⟨0, hr, ?_⟩
    rw [(d.eq_zero_iff x x).mpr rfl]
    exact le_rfl
  · intro h hx
    obtain ⟨U, hU, ho, hz, hxU⟩ := hx
    obtain ⟨r, hr, hloc⟩ := ho x trivial hxU
    have hsub : cutRationalOpenBall d x r ⊆ U := by
      intro y hy
      obtain ⟨s, hs, hxy⟩ := hy
      exact hloc y trivial (hxy.trans (ofBase_le_iff.mpr hs.le))
    have hm := μ.value_le_of_subset
      (hBorel _ (isCutOpenIn_cutRationalOpenBall d univ x r)) hU hsub
      (fun y _ => em (y ∈ cutRationalOpenBall d x r)) (fun _ => stable em)
    obtain ⟨s, hs, hmass⟩ := h r hr
    have hzero : q s ≤ (0 : C) := (ofBase_le_of_lower hmass).trans (hm.trans_eq hz)
    exact (not_le_of_gt hs) (ofBase_le_iff.mp hzero)

/-- Every measurable compact subset of the exterior of the support is null.
The compact cover is indexed by all certified null neighborhoods. -/
theorem cutMeasureSupport_compact_exterior_null (d : DistanceData C X)
    (μ : CutMeasure X) (em : ∀ P : Prop, P ∨ ¬ P) {K : Set X}
    (hK : MeasurableSet K) (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K)
    (hOutside : K ⊆ (cutMeasureSupport d μ)ᶜ) : μ.value K hK = 0 := by
  let I := {U : Set X // ∃ hU : MeasurableSet U,
    IsCutOpenIn d univ U ∧ μ.value U hU = 0}
  have hM (i : I) : MeasurableSet i.1 := by obtain ⟨h, _⟩ := i.2; exact h
  have hO (i : I) : IsCutOpenIn d K i.1 := by
    obtain ⟨_, ho, _⟩ := i.2
    exact open_restrict ho (fun _ _ => trivial)
  have hZ (i : I) : μ.value i.1 (hM i) = 0 := by
    obtain ⟨_, _, hz⟩ := i.2
    exact hz
  apply cutCompact_null_of_openNullCover d μ em hK hCompact
    (fun i : I => i.1) hM hO hZ
  intro x hx
  have hxN : x ∈ cutNullOpenRegion d μ := stable em (hOutside hx)
  obtain ⟨U, hU, ho, hz, hxU⟩ := hxN
  exact ⟨⟨U, hU, ho, hz⟩, hxU⟩

/-- The closed set of points outside every radius-r ball centered on S. -/
def cutFarFromSet (d : DistanceData C X) (S : Set X) (r : Q) : Set X :=
  {x | ∀ y ∈ S, x ∉ cutRationalOpenBall d y r}

theorem isCutOpenIn_compl_cutFarFromSet (d : DistanceData C X)
    (em : ∀ P : Prop, P ∨ ¬ P) (S : Set X) (r : Q) :
    IsCutOpenIn d univ (cutFarFromSet d S r)ᶜ := by
  intro x _ hx
  have hex : ∃ y ∈ S, x ∈ cutRationalOpenBall d y r := by
    apply stable em
    intro hn
    apply hx
    exact fun y hy hxy => hn ⟨y, hy, hxy⟩
  obtain ⟨y, hy, hxy⟩ := hex
  obtain ⟨s, hs, hloc⟩ := isCutOpenIn_cutRationalOpenBall d univ y r x trivial hxy
  exact ⟨s, hs, fun z _ hxz hfar => hfar y hy (hloc z trivial hxz)⟩

private theorem reciprocal_antitone {m n : ℕ} (h : m ≤ n) :
    natReciprocal n ≤ natReciprocal m := by
  have hcast : ((m+1 : ℕ) : Q) ≤ ((n+1 : ℕ) : Q) := by
    induction h with
    | refl => exact le_rfl
    | @step k _ ih =>
      have hnext : ((k+1 : ℕ) : Q) ≤ ((k+1 : ℕ) : Q)+1 :=
        le_add_of_nonneg_right (by decide : (0 : Q) ≤ 1)
      exact ih.trans (by simpa only [Nat.cast_succ] using hnext)
  have hp := mul_le_mul_of_nonneg_left hcast (natReciprocal_pos n).le
  rw [natReciprocal_mul_cast] at hp
  have hh := mul_le_mul_of_nonneg_right hp (natReciprocal_pos m).le
  rwa [mul_assoc, mul_comm (((m+1 : ℕ) : Q)) (natReciprocal m),
    natReciprocal_mul_cast, mul_one, one_mul] at hh

/-- Canonical closed bounded pieces of the exterior of the support. -/
def cutSupportExteriorCore (d : DistanceData C X) (μ : CutMeasure X)
    (z : X) (n : ℕ) : Set X :=
  cutIntegerClosedBall d z n ∩ cutFarFromSet d (cutMeasureSupport d μ) (natReciprocal n)

theorem cutSupportExteriorCore_monotone (d : DistanceData C X) (μ : CutMeasure X)
    (z : X) : ∀ ⦃i j : ℕ⦄, i ≤ j →
    cutSupportExteriorCore d μ z i ⊆ cutSupportExteriorCore d μ z j := by
  intro i j hij x hx
  refine ⟨cutIntegerClosedBall_monotone d z hij hx.1, fun y hy hxy => ?_⟩
  obtain ⟨s, hs, hdist⟩ := hxy
  exact hx.2 y hy ⟨s, hs.trans_le (reciprocal_antitone hij), hdist⟩

theorem cutSupportExteriorCore_subset_compl_support (d : DistanceData C X)
    (μ : CutMeasure X) (z : X) (n : ℕ) :
    cutSupportExteriorCore d μ z n ⊆ (cutMeasureSupport d μ)ᶜ := by
  intro x hx hxS
  apply hx.2 x hxS
  refine ⟨0, natReciprocal_pos n, ?_⟩
  rw [(d.eq_zero_iff x x).mpr rfl]
  exact le_rfl

theorem iUnion_cutSupportExteriorCore (d : DistanceData C X) (μ : CutMeasure X)
    (em : ∀ P : Prop, P ∨ ¬ P) (z : X) :
    (⋃ n, cutSupportExteriorCore d μ z n) = (cutMeasureSupport d μ)ᶜ := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact cutSupportExteriorCore_subset_compl_support d μ z n hn
  · intro hx
    have hxN : x ∈ cutNullOpenRegion d μ := stable em hx
    obtain ⟨U, hU, ho, hz, hxU⟩ := hxN
    obtain ⟨r, hr, hloc⟩ := ho x trivial hxU
    obtain ⟨N, hN⟩ := exists_mul_natReciprocal_lt 1 hr
    have hxBalls : x ∈ ⋃ n, cutIntegerClosedBall d z n := by
      rw [iUnion_cutIntegerClosedBall d z]
      exact trivial
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hxBalls
    let n := max N k
    refine Set.mem_iUnion.mpr ⟨n,
      cutIntegerClosedBall_monotone d z (le_max_right N k) hk, ?_⟩
    intro y hy hxy
    obtain ⟨s, hs, hdist⟩ := hxy
    have hnr : natReciprocal n < r := by
      simpa only [one_mul] using hN n (le_max_left N k)
    have hyU : y ∈ U := hloc y trivial
      ((d.symmetric _ _).trans_le (hdist.trans (ofBase_le_iff.mpr (hs.trans hnr).le)))
    exact hy ⟨U, hU, ho, hz, hyU⟩

/-- The support of a supplied Borel finite cut-valued measure has full
mass whenever the canonical integer balls are compact. -/
theorem cutMeasureSupport_compl_null_of_proper (d : DistanceData C X)
    (μ : CutMeasure X) (em : ∀ P : Prop, P ∨ ¬ P)
    (hBorel : CutBorelMeasurable d) (z : X)
    (hProper : ∀ n, HasFiniteCutOpenSubcovers.{u,u} d (cutIntegerClosedBall d z n)) :
    μ.value (cutMeasureSupport d μ)ᶜ (measurableSet_cutMeasureSupport d μ hBorel).compl = 0 := by
  let K := cutSupportExteriorCore d μ z
  have hFar (n : ℕ) : IsCutOpenIn d univ
      (cutFarFromSet d (cutMeasureSupport d μ) (natReciprocal n))ᶜ :=
    isCutOpenIn_compl_cutFarFromSet d em _ _
  have hMeas (n : ℕ) : MeasurableSet (K n) := by
    exact FiniteMeasurablePartition.measurableSet_inter_of_stable
      (measurableSet_cutIntegerClosedBall_of_borel d em hBorel z n)
      (measurable_of_open_compl d em hBorel _ (hFar n))
      (fun _ => stable em) (fun _ => stable em)
  have hCompact (n : ℕ) : HasFiniteCutOpenSubcovers.{u,u} d (K n) := by
    apply (hProper n).closed_subset_of_em (S := K n) em (fun _ hx => hx.1)
    intro x hx hn
    have hxFar : x ∈ (cutFarFromSet d (cutMeasureSupport d μ) (natReciprocal n))ᶜ :=
      fun h => hn ⟨hx, h⟩
    obtain ⟨r, hr, hloc⟩ := hFar n x trivial hxFar
    exact ⟨r, hr, fun y _ hxy hy => hloc y trivial hxy hy.2⟩
  apply cutNull_of_increasingExhaustion μ em _ K hMeas
    (cutSupportExteriorCore_monotone d μ z) (iUnion_cutSupportExteriorCore d μ em z)
  intro n
  exact cutMeasureSupport_compact_exterior_null d μ em (hMeas n) (hCompact n)
    (cutSupportExteriorCore_subset_compl_support d μ z n)

/-- The mass of the support equals the total mass. -/
theorem cutMeasureSupport_mass_eq_total_of_proper (d : DistanceData C X)
    (μ : CutMeasure X) (em : ∀ P : Prop, P ∨ ¬ P)
    (hBorel : CutBorelMeasurable d) (z : X)
    (hProper : ∀ n, HasFiniteCutOpenSubcovers.{u,u} d (cutIntegerClosedBall d z n)) :
    μ.value (cutMeasureSupport d μ) (measurableSet_cutMeasureSupport d μ hBorel) = μ.total := by
  have h := μ.value_add_compl (measurableSet_cutMeasureSupport d μ hBorel)
    (fun x => em (x ∈ cutMeasureSupport d μ))
  rw [cutMeasureSupport_compl_null_of_proper d μ em hBorel z hProper, _root_.add_zero] at h
  exact h

/-- A measure of positive total mass has nonempty support under the same
properness hypotheses. A single supplied base point suffices. -/
theorem cutMeasureSupport_nonempty_of_proper (d : DistanceData C X)
    (μ : CutMeasure X) (em : ∀ P : Prop, P ∨ ¬ P)
    (hBorel : CutBorelMeasurable d) (z : X)
    (hProper : ∀ n, HasFiniteCutOpenSubcovers.{u,u} d (cutIntegerClosedBall d z n))
    (hTotal : HasPositiveLowerBound μ.total) : (cutMeasureSupport d μ).Nonempty := by
  apply stable em
  intro hn
  have hEmpty : cutMeasureSupport d μ = ∅ := by
    apply Set.ext
    intro x
    exact ⟨fun hx => (hn ⟨x, hx⟩).elim, fun hx => hx.elim⟩
  have hZero : μ.total = 0 :=
    (cutMeasureSupport_mass_eq_total_of_proper d μ em hBorel z hProper).symm.trans
      ((μ.value_congr hEmpty _ _).trans μ.value_empty)
  obtain ⟨r, hr, hLower⟩ := hTotal
  have hle : q r ≤ (0 : C) := (ofBase_le_of_lower hLower).trans_eq hZero
  exact (not_le_of_gt hr) (ofBase_le_iff.mp hle)

end PhiMeans.ChoiceFree
