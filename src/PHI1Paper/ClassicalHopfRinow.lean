module

public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.UniformSpace.Cauchy

@[expose] public section

/-! # Hopf–Rinow–Cohn-Vossen without a countable base (classical)

This module is classical: it is built on Mathlib's real numbers and uses the axiom of choice
freely. It is independent of the choice-free development.

A *length space* is a metric space in which any two points are joined, for every `ε > 0`, by a
continuous path of length at most `dist x y + ε`, the length being Mathlib's `eVariationOn`.
We prove that a complete, locally compact length space has compact closed balls
(`properSpace_of_length`), without any countability assumption. Mathlib then gives a countable
base, which is Remark `rem:countable-base` of the paper: the countable-base hypothesis of
Lemma `lemFinite` is redundant under the axiom of choice.
-/

namespace PHI1Paper.ClassicalHopfRinow

open Metric Set Topology

variable {X : Type*} [MetricSpace X]

/-- A length space: for every `ε > 0` two points are joined by a continuous path whose length
(total variation on `[0,1]`) is at most the distance plus `ε`. -/
def IsLengthSpace (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∀ ε : ℝ, 0 < ε → ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
    eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (dist x y + ε)

/-- On a short path from `x` to `y` there is a point at distance exactly `δ` from `y` that is
nearly on a shortest path: its distance from `x` is at most `dist x y - δ + η`. -/
theorem exists_shortcut (hX : IsLengthSpace X) (x y : X) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ dist x y) {η : ℝ} (hη : 0 < η) :
    ∃ z, dist z y = δ ∧ dist x z ≤ dist x y - δ + η := by
  obtain ⟨γ, hc, h0, h1, hv⟩ := hX x y η hη
  have hf : ContinuousOn (fun t => dist (γ t) y) (Icc 0 1) := continuous_dist.comp_continuousOn (hc.prodMk continuousOn_const)
  have hmem : δ ∈ Icc ((fun t => dist (γ t) y) 1) ((fun t => dist (γ t) y) 0) := by
    simp only [h0, h1, dist_self]
    exact ⟨hδ0, hδ⟩
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hf hmem
  have hft' : dist (γ t) y = δ := hft
  refine ⟨γ t, hft', ?_⟩
  set u : ℕ → ℝ := fun i => if i = 0 then (0 : ℝ) else if i = 1 then t else 1 with hu
  have hmono : Monotone u := by
    intro i j hij
    simp only [hu]
    split_ifs <;> first | (exfalso; omega) | linarith [ht.1, ht.2]
  have hus : ∀ i : ℕ, u i ∈ Icc (0 : ℝ) 1 := by
    intro i
    simp only [hu]
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ht
    · exact ⟨zero_le_one, le_rfl⟩
  have key : edist (γ (u 1)) (γ (u 0)) + edist (γ (u 2)) (γ (u 1)) ≤
      eVariationOn γ (Icc 0 1) := by
    have h := eVariationOn.sum_le (f := γ) (n := 2) hmono hus
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    exact h
  have u0 : u 0 = 0 := by simp [hu]
  have u1 : u 1 = t := by simp [hu]
  have u2 : u 2 = 1 := by simp [hu]
  rw [u0, u1, u2, h0, h1] at key
  have key2 : ENNReal.ofReal (dist (γ t) x) + ENNReal.ofReal (dist y (γ t)) ≤
      ENNReal.ofReal (dist x y + η) := by
    refine le_trans ?_ hv
    simpa only [edist_dist] using key
  rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg dist_nonneg hη.le)] at key2
  have e1 : dist x (γ t) = dist (γ t) x := dist_comm _ _
  have e2 : dist y (γ t) = dist (γ t) y := dist_comm _ _
  linarith

/-- Closed balls in a complete, locally compact length space are compact. -/
theorem isCompact_closedBall_of_length [CompleteSpace X] [LocallyCompactSpace X]
    (hX : IsLengthSpace X) (x : X) (r : ℝ) : IsCompact (closedBall x r) := by
  let S : Set ℝ := {r | IsCompact (closedBall x r)}
  have hdown : ∀ s t : ℝ, s ≤ t → t ∈ S → s ∈ S := fun s t hst ht =>
    IsCompact.of_isClosed_subset ht isClosed_closedBall (closedBall_subset_closedBall hst)
  by_contra hr
  have hrS : r ∉ S := hr
  have hbdd : BddAbove S := ⟨r, fun s hs => by
    by_contra hlt
    exact hrS (hdown r s (not_le.mp hlt).le hs)⟩
  obtain ⟨r0, hr0, hr0c⟩ := exists_isCompact_closedBall x
  have hne : S.Nonempty := ⟨r0, hr0c⟩
  set R := sSup S with hR
  have hR0 : 0 < R := lt_of_lt_of_le hr0 (le_csSup hbdd hr0c)
  have hbelow : ∀ s, s < R → s ∈ S := by
    intro s hs
    obtain ⟨t, htS, hst⟩ := exists_lt_of_lt_csSup hne hs
    exact hdown s t hst.le htS
  -- the ball of radius `R` is compact
  have hK : IsCompact (closedBall x R) := by
    refine TotallyBounded.isCompact_of_isComplete ?_ isClosed_closedBall.isComplete
    refine Metric.totallyBounded_iff.2 fun ε hε => ?_
    set e := ε / 2 with he
    have he0 : 0 < e := half_pos hε
    set s := max (R - e / 2) 0 with hs
    have hsR : s < R := max_lt (by linarith) hR0
    have hs0 : 0 ≤ s := le_max_right _ _
    obtain ⟨t, htfin, hcov⟩ := Metric.totallyBounded_iff.1 (hbelow s hsR).totallyBounded e he0
    refine ⟨t, htfin, fun y hy => ?_⟩
    have hyD : dist x y ≤ R := by rw [dist_comm]; exact mem_closedBall.1 hy
    have : ∃ z ∈ closedBall x s, dist y z ≤ e := by
      by_cases hD : dist x y ≤ e
      · refine ⟨x, mem_closedBall_self hs0, ?_⟩
        rw [dist_comm]; exact hD
      · have hD := not_le.mp hD
        obtain ⟨z, hz1, hz2⟩ := exists_shortcut hX x y he0.le hD.le (half_pos he0)
        refine ⟨z, ?_, ?_⟩
        · rw [mem_closedBall, dist_comm]
          calc dist x z ≤ dist x y - e + e / 2 := hz2
            _ ≤ R - e / 2 := by linarith
            _ ≤ s := le_max_left _ _
        · rw [dist_comm]; exact hz1.le
    obtain ⟨z, hz, hyz⟩ := this
    obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.1 (hcov hz)
    refine Set.mem_iUnion₂.2 ⟨w, hw, ?_⟩
    rw [mem_ball] at hzw ⊢
    calc dist y w ≤ dist y z + dist z w := dist_triangle _ _ _
      _ < e + e := add_lt_add_of_le_of_lt hyz hzw
      _ = ε := by rw [he]; ring
  -- and so is a slightly larger ball
  obtain ⟨δ0, hδ0, hcth⟩ := hK.exists_isCompact_cthickening
  have hbig : IsCompact (closedBall x (R + δ0 / 2)) := by
    refine IsCompact.of_isClosed_subset hcth isClosed_closedBall fun y hy => ?_
    have hyD : dist x y ≤ R + δ0 / 2 := by rw [dist_comm]; exact mem_closedBall.1 hy
    by_cases hD : dist x y ≤ R
    · exact self_subset_cthickening _ (by rw [mem_closedBall, dist_comm]; exact hD)
    · have hD := not_le.mp hD
      set η := min (δ0 / 4) R with hη
      have hη0 : 0 < η := lt_min (by linarith) hR0
      have hηR : η ≤ R := min_le_right _ _
      have hηδ : η ≤ δ0 / 4 := min_le_left _ _
      obtain ⟨z, hz1, hz2⟩ := exists_shortcut hX x y (δ := dist x y - R + η)
        (by linarith) (by linarith) hη0
      refine mem_cthickening_of_dist_le y z δ0 _ ?_ ?_
      · rw [mem_closedBall, dist_comm]
        linarith
      · rw [dist_comm, hz1]
        linarith
  have hmem : R + δ0 / 2 ∈ S := hbig
  have := le_csSup hbdd hmem
  linarith

/-- **Hopf–Rinow–Cohn-Vossen.** A complete, locally compact length space is proper (it has the
Heine–Borel property). No countability assumption is needed. -/
theorem properSpace_of_length [CompleteSpace X] [LocallyCompactSpace X]
    (hX : IsLengthSpace X) : ProperSpace X :=
  ⟨fun x r => isCompact_closedBall_of_length hX x r⟩

/-- **Remark `rem:countable-base`.** A complete, locally compact length space has the
Heine–Borel property and a countable base, so it is separable. The countable-base hypothesis of
Lemma `lemFinite` is therefore redundant. -/
theorem countable_base_of_length [CompleteSpace X] [LocallyCompactSpace X]
    (hX : IsLengthSpace X) :
    ProperSpace X ∧ SecondCountableTopology X ∧ TopologicalSpace.SeparableSpace X := by
  haveI := properSpace_of_length hX
  exact ⟨inferInstance, inferInstance, inferInstance⟩

end PHI1Paper.ClassicalHopfRinow
