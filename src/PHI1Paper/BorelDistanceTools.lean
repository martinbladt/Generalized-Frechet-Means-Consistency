module

public import PHI1Paper.LossElementary
public import PHI1ACFree.CompactMinimum
public import PHI1ACFree.Native.ChoiceFreeCutExtendedEquivariance
public import PHI1Paper.Native.ChoiceFreeCutMeasureLimitsOfEM

@[expose] public section

namespace PhiMeans.ChoiceFree
open Set BracketedReal PHI1ACFree.CompactAnalysis
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2000) : IsOrderedRing Q := BracketedReal.orderedRingOfStrictLinearOrder
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
variable {X : Type*}

/-- Explicit excluded middle supplies a positive rational witness for a
nonnegative nonzero cut. This is a logical assertion in `Prop`; it does
not construct a numerical approximation function. -/
theorem hasPositiveLowerBound_of_nonzero_of_em
    (em : ∀ P : Prop, P ∨ ¬ P) {z : C} (hz : 0 ≤ z) (hne : z ≠ 0) :
    HasPositiveLowerBound z := by
  rcases em (HasPositiveLowerBound z) with hpos | hnot
  · exact hpos
  · exact (hne (BracketedReal.le_antisymm
      (cut_le_zero_of_not_hasPositiveLowerBound hnot) hz)).elim

/-- Rational closed balls are closed for the native cut-distance topology. -/
theorem isCutOpenIn_compl_closedBall_of_em (d : DistanceData C X)
    (em : ∀ P : Prop, P ∨ ¬ P) (z : X) (r : Q) :
    IsCutOpenIn d univ {x | d.dist z x ≤ q r}ᶜ := by
  intro x _ hx
  obtain ⟨s, hs, hgap⟩ := exists_positive_cut_gap_of_not_le_of_em em hx
  obtain ⟨t, ht, htt⟩ := UniformSimpleApproximation.exists_rational_half hs
  refine ⟨t, ht, fun y _ hxy hy => ?_⟩
  have hxy' : d.dist y x ≤ q t := (d.symmetric _ _).trans_le hxy
  have hvar : d.dist z x ≤ d.dist z y + q t :=
    (d.triangle _ _ _).trans (BracketedReal.add_le_add le_rfl hxy')
  have hg : q r + q (t+t) ≤ d.dist z x := by rw [htt]; exact hgap
  exact cut_positive_gap_irrefl ht ((cut_halfGap_transfer hg hvar).trans hy)

variable [MeasurableSpace X]

/-- Borel measurability stated without importing a choice-dependent metric
or order structure for the completed scalar field. -/
def CutBorelMeasurable (d : DistanceData C X) : Prop :=
  ∀ U : Set X, IsCutOpenIn d univ U → MeasurableSet U

private theorem measurable_of_open_compl (d : DistanceData C X)
    (em : ∀ P : Prop, P ∨ ¬ P) (hBorel : CutBorelMeasurable d)
    (S : Set X) (h : IsCutOpenIn d univ Sᶜ) : MeasurableSet S := by
  have hh := (hBorel Sᶜ h).compl
  have hEq : Sᶜᶜ = S := Set.ext (fun x =>
    ⟨fun h => (em (x ∈ S)).elim id (fun hn => (h hn).elim),fun h hn => hn h⟩)
  rw [hEq] at hh
  exact hh

/-- Every rational closed ball is measurable in a cut-Borel measurable
space. The zero-radius case will supply measurable singletons. -/
theorem measurableSet_cutClosedBall_of_borel (d : DistanceData C X)
    (em : ∀ P : Prop, P ∨ ¬ P) (hBorel : CutBorelMeasurable d)
    (z : X) (r : Q) : MeasurableSet {x | d.dist z x ≤ q r} :=
  measurable_of_open_compl d em hBorel _
    (isCutOpenIn_compl_closedBall_of_em d em z r)

/-- In particular, integer closed balls are Borel measurable. -/
theorem measurableSet_cutIntegerClosedBall_of_borel (d : DistanceData C X)
    (em : ∀ P : Prop, P ∨ ¬ P) (hBorel : CutBorelMeasurable d)
    (z : X) (n : ℕ) : MeasurableSet (cutIntegerClosedBall d z n) :=
  measurable_of_open_compl d em hBorel _
    (isCutOpenIn_compl_closedBall_of_em d em z ((n+1 : ℕ) : Q))

theorem constructiveRational_natCast_nonnegative (n : ℕ) : (0 : Q) ≤ (n : Q) := by
  induction n with
  | zero => rw [Nat.cast_zero]
  | succ n ih =>
      rw [Nat.cast_succ]
      exact add_nonneg ih ConstructiveRational.zero_lt_fraction_one.le

theorem metricWindows_rational_natCast_mono : Monotone (fun n : ℕ => (n : Q)) := by
  intro m n h
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    apply ih.trans
    change (k : Q) ≤ (k.succ : Q)
    rw [Nat.cast_succ]
    exact le_add_of_nonneg_right (by decide : (0 : Q) ≤ 1)

/-- Canonical integer balls form an increasing sequence. -/
theorem cutIntegerClosedBall_monotone (d : DistanceData C X) (z : X) :
    ∀ ⦃i j : ℕ⦄, i ≤ j → cutIntegerClosedBall d z i ⊆ cutIntegerClosedBall d z j := by
  intro i j hij x hx
  exact hx.trans (ofBase_le_iff.mpr (metricWindows_rational_natCast_mono (Nat.succ_le_succ hij)))

/-- Located cut distances are bounded above by a rational, and then by
an integer. Consequently the fixed integer balls exhaust the space. -/
theorem iUnion_cutIntegerClosedBall (d : DistanceData C X) (z : X) :
    (⋃ n, cutIntegerClosedBall d z n) = univ := by
  apply Set.ext
  intro x
  constructor
  · exact fun _ => trivial
  · intro _
    obtain ⟨_, b, _, hb, _⟩ := (d.dist z x).bracket (by decide : (0 : Q) < 1)
    obtain ⟨n, hn⟩ := Archimedean.arch b (by decide : (0 : Q) < 1)
    have hbn : b ≤ (n : Q) := by simpa only [nsmul_one] using hn
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    exact (le_ofBase_of_not_lower hb).trans (ofBase_le_iff.mpr
      (hbn.trans (metricWindows_rational_natCast_mono (Nat.le_succ n))))

/-- Every native metric-open set is one of the generators of its Borel
sigma algebra. This needs no countable basis. -/
theorem cutBorelSpace_open_measurable (d : DistanceData C X) :
    letI : MeasurableSpace X := cutBorelSpace d
    CutBorelMeasurable d := by
  letI : MeasurableSpace X := cutBorelSpace d
  intro U hU
  apply MeasurableSpace.GenerateMeasurable.basic
  intro x hx
  obtain ⟨r, hr, hloc⟩ := hU x trivial hx
  exact ⟨r, hr, fun y hy => hloc y trivial hy⟩

end PhiMeans.ChoiceFree
