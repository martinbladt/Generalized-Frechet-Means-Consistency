module

public import PHI1Paper.CenteredRadial
public import PHI1Paper.EmpiricalCoercivity
public import PHI1Paper.UniformLocalization

@[expose] public section

/-! # Compact empirical minimizer sets for admissible loss families

At each nonempty finite prefix, admissibility alone gives continuity and
coercivity. No finite-growth hypothesis or population moment is required.
For a compact family, one radius bounds all empirical minimizers at that
prefix. All bounds and minimizers remain existential in propositions.
-/
namespace PhiMeans.ChoiceFree.PHI1

open Set BracketedReal PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

private theorem nat_nonneg (n : ℕ) : (0 : Q) ≤ (n : Q) := by
  induction n with
  | zero => rw [Nat.cast_zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    exact _root_.add_nonneg ih ConstructiveRational.zero_lt_fraction_one.le

private theorem cast_succ_pos (n : ℕ) : (0 : Q) < ((n+1 : ℕ) : Q) := by
  rw [Nat.cast_succ]
  exact add_pos_of_nonneg_of_pos (nat_nonneg n) ConstructiveRational.zero_lt_fraction_one

private theorem exists_nat_ball_bound (a : C) : ∃ n : ℕ, a ≤ q ((n+1 : ℕ) : Q) := by
  obtain ⟨b, _, hab⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge a
  obtain ⟨n, hn⟩ := Archimedean.arch b ConstructiveRational.zero_lt_fraction_one
  change b ≤ n • (1 : Q) at hn
  refine ⟨n, hab.trans (ofBase_le_iff.mpr ?_)⟩
  calc
    b ≤ (n : Q) := by simpa only [nsmul_one] using hn
    _ ≤ ((n+1 : ℕ) : Q) := by
      rw [Nat.cast_succ]
      exact le_add_of_nonneg_right ConstructiveRational.zero_lt_fraction_one.le

/-- The order bound need hold only for the actual finite prefix. -/
theorem empiricalAverage_le_of_prefix {f g : ℕ → C} (n : ℕ)
    (h : ∀ i, i < n → f i ≤ g i) : cutAverage f n ≤ cutAverage g n := by
  have hSum : ∀ k, (∀ i, i < k → f i ≤ g i) → partialSum f k ≤ partialSum g k := by
    intro k
    induction k with
    | zero => exact fun _ => le_rfl
    | succ k ih =>
      intro hk
      exact BracketedReal.add_le_add
        (ih (fun i hi => hk i (hi.trans (Nat.lt_succ_self k)))) (hk k (Nat.lt_succ_self k))
  cases n with
  | zero => simp only [cutAverage, partialSum, zero_mul, BracketedReal.le_refl]
  | succ n =>
    exact mul_le_mul_of_nonneg_right (hSum (n+1) h)
      (ofBase_le_iff.mpr (natReciprocal_pos n).le)

variable {X : Type u}

/-- Finite-sample continuity on the same integer balls used by native
properness. This is independent of growth and measurability assumptions. -/
theorem empirical_modulus_on_integerBall (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (φ : C → C) (hφ : AdmissibleLoss φ)
    (sample : ℕ → X) {n : ℕ} (hn : 0 < n) (z : X) (R : ℕ) :
    CutUniformScalarModulus d (cutIntegerClosedBall d z R)
      (cutEmpiricalRadialCost d φ sample n) := by
  have H := cutEmpiricalRadialCost_modulus_on_ball_of_convex_of_em d
    hφ.convex hφ.zero hφ.nonnegative em sample hn z (cast_succ_pos R)
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := H ε hε
  refine ⟨δ,hδ,fun x hx y hy hxy => h x ?_ y ?_ hxy⟩
  · change d.dist x z ≤ q ((R+1 : ℕ) : Q)
    rw [d.symmetric x z]
    exact hx
  · change d.dist y z ≤ q ((R+1 : ℕ) : Q)
    rw [d.symmetric y z]
    exact hy

/-- Every positive empirical prefix has a nonempty compact global argmin
set for an arbitrary admissible loss, without a finite-growth condition. -/
theorem empirical_argmin_nonempty_compact_of_admissible
    (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X) (hProper : ProperMetric d)
    (φ : C → C) (hφ : AdmissibleLoss φ) (sample : ℕ → X)
    {n : ℕ} (hn : 0 < n) :
    (cutArgminSet (cutEmpiricalRadialCost d φ sample n) univ).Nonempty ∧
      HasFiniteCutOpenSubcovers.{u,u} d (cutArgminSet (cutEmpiricalRadialCost d φ sample n) univ) := by
  let z := sample 0
  let F := cutEmpiricalRadialCost d φ sample n
  obtain ⟨B,hB,hTrap⟩ := cutEmpiricalRadialCost_sublevel_bounded_of_finite_sample d
    hφ.convex hφ.zero hφ.positiveAtOne sample hn z (F z)
  obtain ⟨R,hR⟩ := exists_nat_ball_bound (q B)
  have hTrap' (x : X) (hx : F x ≤ F z) : x ∈ cutIntegerClosedBall d z R := by
    change d.dist z x ≤ q ((R+1 : ℕ) : Q)
    rw [d.symmetric z x]
    exact (hTrap x hx).trans hR
  exact cutArgminSet_univ_nonempty_compact_of_sublevelTrap_of_em d (hProper z R)
    (empirical_modulus_on_integerBall em d φ hφ sample hn z R) em z (hTrap' z le_rfl) hTrap'

/-- The empirical midpoint inequality needs no integration or measurable
structure: average the deterministic convex midpoint inequality. -/
theorem empirical_midpoint_of_admissible (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (φ : C → C) (hφ : AdmissibleLoss φ)
    (sample : ℕ → X) {n : ℕ} (hn : 0 < n) (x z : X) :
    φ (cutPopulationHalf (d.dist x z)) + φ (cutPopulationHalf (d.dist x z)) ≤
      cutEmpiricalRadialCost d φ sample n x + cutEmpiricalRadialCost d φ sample n z := by
  have hPoint (i : ℕ) := cutLoss_midpoint_triangle_bound hφ.convex (hφ.monotone em)
    (d.nonnegative x z) (d.nonnegative x (sample i)) (d.nonnegative z (sample i))
    ((d.triangle x (sample i) z).trans_eq (by rw [d.symmetric (sample i) z]))
  have hAvg := cutAverage_mono hPoint n
  rw [cutAverage_const_of_pos _ hn] at hAvg
  simpa only [cutEmpiricalRadialCost, cutAverage, partialSum_add_pointwise, add_mul] using hAvg

/-- At each positive sample size there is one finite integer ball containing
all empirical minimizers of the compact admissible family. No population
moment, finite-growth hypothesis, or choice of minimizers is assumed. -/
theorem compactFamily_empirical_argmin_bounded (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (Ψ : Set (C → C)) (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ)
    (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X) (sample : ℕ → X)
    {n : ℕ} (hn : 0 < n) :
    ∃ R : ℕ, ∀ φ : Ψ, ∀ x ∈ cutArgminSet (cutEmpiricalRadialCost d φ.val sample n) univ,
      x ∈ cutIntegerClosedBall d z R := by
  obtain ⟨B,hB,hSamples⟩ := exists_cutFiniteSampleRadius d z sample n
  obtain ⟨D,hD,hEval⟩ := compactLoss_evaluation_bound Ψ hCompact (q B) (ofBase_le_iff.mpr hB.le)
  obtain ⟨a,ha,haΨ⟩ := lossCompact_nondegenerate Ψ hΨ hCompact
  have hAnchor (φ : Ψ) : cutEmpiricalRadialCost d φ.val sample n z ≤ D := by
    have H := empiricalAverage_le_of_prefix n (fun i hi =>
      ((hΨ φ.val φ.property).monotone em _ _ (d.nonnegative z (sample i)) (hSamples i hi)).trans (hEval φ))
    rw [cutAverage_const_of_pos D hn] at H
    exact H
  let r := 1+cutRatio D a ha
  obtain ⟨R,hR⟩ := exists_nat_ball_bound (r+r)
  refine ⟨R,fun φ x hx => ?_⟩
  have H := common_radius_of_midpoint em (hΨ φ.val φ.property) ha (haΨ φ.val φ.property) hD
    (d.nonnegative x z) (empirical_midpoint_of_admissible em d φ.val (hΨ φ.val φ.property) sample hn x z)
    ((hx.2 z trivial).trans (hAnchor φ)) (hAnchor φ)
  change d.dist z x ≤ q ((R+1 : ℕ) : Q)
  rw [d.symmetric z x]
  exact H.trans hR

end PhiMeans.ChoiceFree.PHI1
