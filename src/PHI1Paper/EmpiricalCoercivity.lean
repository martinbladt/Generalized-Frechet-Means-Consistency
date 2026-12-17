module

public import PHI1Paper.CenteredScalar
public import PHI1Paper.EmpiricalCost
public import PHI1Paper.Native.ChoiceFreeCutLocatedPositiveSeries
public import PHI1Paper.CompactLocalization

@[expose] public section
namespace PhiMeans.ChoiceFree
open Set BracketedReal PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2000) : IsOrderedRing Q := BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q := ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
variable {X : Type u}

/-- A finite sample prefix is bounded at a supplied anchor by one
positive rational radius. Only finitely many existential bounds are
eliminated; no radius function indexed by all prefixes is selected. -/
theorem exists_cutFiniteSampleRadius (d : DistanceData C X)
    (anchor : X) (sample : ℕ → X) (n : ℕ) :
    ∃ R : Q, 0 < R ∧ ∀ i, i < n → d.dist anchor (sample i) ≤ q R := by
  induction n with
  | zero =>
    exact ⟨1, by decide, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n ih =>
    obtain ⟨R, hR, hBound⟩ := ih
    obtain ⟨S, hS, hSample⟩ :=
      UniformSimpleApproximation.exists_pos_ofBase_ge (d.dist anchor (sample n))
    refine ⟨R + S, add_pos hR hS, fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact (hBound i h).trans (ofBase_le_iff.mpr (le_add_of_nonneg_right hS.le))
    · exact hSample.trans (ofBase_le_iff.mpr (le_add_of_nonneg_left hR.le))

private theorem partialSum_le_of_prefix (f g : ℕ → C) :
    ∀ n, (∀ i, i < n → f i ≤ g i) → partialSum f n ≤ partialSum g n := by
  intro n
  induction n with
  | zero => exact fun _ => le_rfl
  | succ n ih =>
    intro h
    exact BracketedReal.add_le_add
      (ih (fun i hi => h i (hi.trans (Nat.lt_succ_self n)))) (h n (Nat.lt_succ_self n))

private theorem cutAverage_le_of_prefix {f g : ℕ → C} (n : ℕ)
    (h : ∀ i, i < n → f i ≤ g i) : cutAverage f n ≤ cutAverage g n := by
  cases n with
  | zero => simp only [cutAverage, partialSum, zero_mul, BracketedReal.le_refl]
  | succ n =>
    change partialSum f (n + 1) * q (natReciprocal n) ≤
      partialSum g (n + 1) * q (natReciprocal n)
    exact mul_le_mul_of_nonneg_right (partialSum_le_of_prefix f g (n + 1) h)
      (ofBase_le_iff.mpr (natReciprocal_pos n).le)

private theorem cutAverage_add_constant (g : ℕ → C) (c : C) {n : ℕ} (hn : 0 < n) :
    cutAverage (fun i => g i + c) n = cutAverage g n + c := by
  have hAdd : cutAverage (fun i => g i + c) n =
      cutAverage g n + cutAverage (fun _ => c) n := by
    simp only [cutAverage, partialSum_add_pointwise, add_mul]
  exact hAdd.trans (congrArg (fun t : C => cutAverage g n + t) (cutAverage_const_of_pos c hn))

private theorem empirical_distanceToPoint_contracts
    (d : DistanceData C X) (x y z : X) :
    cutDistanceData.dist (d.dist x z) (d.dist y z) ≤ d.dist x y := by
  apply (cutDistanceData_dist_le_iff (d.nonnegative x y)).mpr
  constructor
  · exact (d.triangle x y z).trans_eq (_root_.add_comm _ _)
  · have h := d.triangle y x z
    rw [d.symmetric y x] at h
    exact h.trans_eq (_root_.add_comm _ _)

/-- On every bounded ball, a finite empirical radial objective has a
uniform scalar modulus. Its common loss bound comes from the finitely
many sample distances, not a numerical presentation of the samples. -/
theorem cutEmpiricalRadialCost_modulus_on_ball_of_convex_of_em
    (d : DistanceData C X) {φ : C → C}
    (hConvex : HasNonnegativeCutChordConvexity φ) (hZero : φ 0 = 0)
    (hNonnegative : ∀ t, 0 ≤ t → 0 ≤ φ t) (em : ∀ P : Prop, P ∨ ¬ P)
    (sample : ℕ → X) {n : ℕ} (hn : 0 < n) (anchor : X) {B : Q} (hB : 0 < B) :
    CutUniformScalarModulus d {x | d.dist x anchor ≤ q B}
      (cutEmpiricalRadialCost d φ sample n) := by
  obtain ⟨R, hR, hSamples⟩ := exists_cutFiniteSampleRadius d anchor sample n
  have hMon := cutLoss_monotone_of_convex_zero_of_em hConvex hZero hNonnegative em
  let M : C := q B + q R
  let L : C := φ (M + 1)
  have hM : 0 ≤ M := BracketedReal.add_nonneg
    (ofBase_le_iff.mpr hB.le) (ofBase_le_iff.mpr hR.le)
  have hL : 0 ≤ L := hNonnegative _
    (BracketedReal.add_nonneg hM (ofBase_le_iff.mpr (by decide : (0 : Q) ≤ 1)))
  intro ε hε
  obtain ⟨δ, hδ, hScale⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance L hε
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  have hδ₀ : (0 : C) ≤ q δ := ofBase_le_iff.mpr hδ.le
  have hε₀ : (0 : C) ≤ q ε := ofBase_le_iff.mpr hε.le
  have hPoint (i : ℕ) (hi : i < n) :
      φ (d.dist x (sample i)) ≤ φ (d.dist y (sample i)) + q ε := by
    have hxBound : d.dist x (sample i) ≤ M :=
      (d.triangle x anchor (sample i)).trans (BracketedReal.add_le_add hx (hSamples i hi))
    have hyBound : d.dist y (sample i) ≤ M :=
      (d.triangle y anchor (sample i)).trans (BracketedReal.add_le_add hy (hSamples i hi))
    have hLip := cutAbs_loss_sub_le_of_convex_domination hConvex hNonnegative hMon hMon
      (fun _ _ => le_rfl) (d.nonnegative y (sample i)) (d.nonnegative x (sample i)) hyBound hxBound
    have hDist : cutDistanceData.dist (φ (d.dist x (sample i)))
        (φ (d.dist y (sample i))) ≤ q ε :=
      hLip.trans ((mul_le_mul_of_nonneg_left
        ((empirical_distanceToPoint_contracts d x y (sample i)).trans hxy) hL).trans
          ((mul_le_mul_of_nonneg_right (le_cutAbs L) hδ₀).trans hScale))
    exact ((cutDistanceData_dist_le_iff hε₀).mp hDist).1
  have hAverage := cutAverage_le_of_prefix n hPoint
  exact hAverage.trans_eq (cutAverage_add_constant (fun i => φ (d.dist y (sample i))) (q ε) hn)

/-- Every sublevel of a nonempty finite radial average is bounded.
The radius follows from the existing linear radial-growth estimate,
applied to each sample index and then averaged over the finite prefix. -/
theorem cutEmpiricalRadialCost_sublevel_bounded_of_finite_sample
    (d : DistanceData C X) {φ : C → C}
    (hConvex : HasNonnegativeCutChordConvexity φ) (hZero : φ 0 = 0)
    (hPositive : HasPositiveLowerBound (φ 1))
    (sample : ℕ → X) {n : ℕ} (hn : 0 < n) (anchor : X) (M : C) :
    ∃ B : Q, 0 < B ∧ ∀ x,
      cutEmpiricalRadialCost d φ sample n x ≤ M → d.dist x anchor ≤ q B := by
  obtain ⟨R, hR, hSamples⟩ := exists_cutFiniteSampleRadius d anchor sample n
  let S := cutRadialSublevelRadius (φ 1) hPositive (q R) M
  obtain ⟨B, hB, hSB⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge S
  refine ⟨B, hB, fun x hx => ?_⟩
  have hBound : d.dist x anchor ≤ S := by
    apply le_cutRadialSublevelRadius hPositive hx
    intro T hTR hTx
    have hPoint (i : ℕ) (hi : i < n) :
        (T - q R) * φ 1 ≤ φ (d.dist x (sample i)) := by
      have h := cutRadialLoss_inlier_le_of_far_center d hConvex hZero
        hPositive.nonneg (le_rfl : φ 1 ≤ φ 1)
        (I := {y | d.dist anchor y ≤ q R}) (fun _ hy => hy) hTR hTx (hSamples i hi)
      exact (_root_.mul_comm _ _).trans_le h
    have hAverage := cutAverage_le_of_prefix n hPoint
    rw [cutAverage_const_of_pos _ hn] at hAverage
    exact hAverage
  exact hBound.trans hSB


end PhiMeans.ChoiceFree
