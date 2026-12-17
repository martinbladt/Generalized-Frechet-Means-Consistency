module

public import PHI1Paper.BridgeMeasure
public import PHI1Paper.Population
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

@[expose] public section

/-! # Metric spaces, compactness and the loss class over Mathlib's reals

A Mathlib metric space gives distance data valued in the cut reals.  Its cut topology is the
metric topology, the finite-subcover property of the core is compactness, and the properness of
the core is `ProperSpace`.  The class `Φ_ex` of the paper, stated for functions `ℝ → ℝ`, gives
the admissible losses with finite growth of the core.
-/

universe u

namespace PHI1Paper.Bridge

open PhiMeans.ChoiceFree PhiMeans.ChoiceFree.PHI1 PHI1ACFree.CompactAnalysis MeasureTheory Set Metric
open PhiMeans.ChoiceFree.BracketedReal (ofBase HasPositiveLowerBound)

theorem qr_natCast (n : ℕ) : qr (n : ConstructiveRational) = n := by
  induction n with
  | zero => simpa using qr_zero
  | succ n ih => rw [Nat.cast_succ, qr_add, qr_one, ih]; simp

theorem toReal_sub (x y : CutReal) : toReal (x - y) = toReal x - toReal y := by
  rw [sub_eq_add_neg, toReal_add]
  have : toReal (-y) = -toReal y := by
    have h : y + -y = 0 := by rw [add_neg_cancel]
    have := congrArg toReal h
    rw [toReal_add, toReal_zero] at this
    linarith
  rw [this]; ring

theorem toReal_nonneg {x : CutReal} (h : 0 ≤ x) : 0 ≤ toReal x := by
  rw [← toReal_zero]; exact toReal_le.mpr h

theorem nonneg_of_toReal_nonneg {x : CutReal} (h : 0 ≤ toReal x) : 0 ≤ x := by
  rw [← toReal_zero] at h; exact toReal_le.mp h

theorem hasPositiveLowerBound_iff (x : CutReal) :
    HasPositiveLowerBound x ↔ 0 < toReal x := by
  constructor
  · rintro ⟨d, hd, hx⟩
    have h1 := (qr_lt_toReal_iff x d).mpr hx
    have h2 : 0 < qr d := by rw [← qr_zero]; exact qr_lt.mpr hd
    linarith
  · intro h
    obtain ⟨d, hd1, hd2⟩ := exists_qr_between h
    refine ⟨d, ?_, (qr_lt_toReal_iff x d).mp hd2⟩
    rw [← qr_zero] at hd1; exact qr_lt.mp hd1

section metric

variable (X : Type u) [MetricSpace X]

/-- The distance data valued in the cut reals of a Mathlib metric space. -/
noncomputable def cutDist : DistanceData CutReal X where
  dist x y := ofReal (dist x y)
  nonnegative x y := ofReal_nonneg dist_nonneg
  eq_zero_iff x y := by
    rw [← ofReal_zero]
    exact ⟨fun h => dist_eq_zero.mp (ofReal_injective h), fun h => by rw [dist_eq_zero.mpr h]⟩
  symmetric x y := by rw [dist_comm]
  triangle x y z := by
    rw [← ofReal_add]
    exact ofReal_le.mpr (dist_triangle x y z)

variable {X}

theorem cutDist_dist (x y : X) : (cutDist X).dist x y = ofReal (dist x y) := rfl

theorem cutDist_le_ofBase {x y : X} {r : ConstructiveRational} :
    (cutDist X).dist x y ≤ ofBase r ↔ dist x y ≤ qr r := by
  rw [cutDist_dist, ← ofReal_qr, ofReal_le]

theorem exists_pos_qr_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ConstructiveRational, 0 < r ∧ qr r < ε := by
  obtain ⟨r, h1, h2⟩ := exists_qr_between hε
  exact ⟨r, qr_lt.mp (by rwa [qr_zero]), h2⟩

theorem isOpen_cut_iff (U : Set X) :
    @IsOpen X (cutDistanceTopology (cutDist X)) U ↔ IsOpen U := by
  change (∀ x ∈ U, ∃ r > (0 : ConstructiveRational), ∀ y, (cutDist X).dist x y ≤ ofBase r → y ∈ U)
    ↔ _
  rw [Metric.isOpen_iff]
  constructor
  · intro h x hx
    obtain ⟨r, hr, hU⟩ := h x hx
    refine ⟨qr r, by rw [← qr_zero]; exact qr_lt.mpr hr, fun y hy => hU y ?_⟩
    rw [cutDist_le_ofBase, dist_comm]; exact (mem_ball.mp hy).le
  · intro h x hx
    obtain ⟨ε, hε, hU⟩ := h x hx
    obtain ⟨r, hr, hrε⟩ := exists_pos_qr_lt hε
    refine ⟨r, hr, fun y hy => hU ?_⟩
    rw [cutDist_le_ofBase, dist_comm] at hy
    exact mem_ball.mpr (lt_of_le_of_lt hy hrε)

theorem borelCompatible [MeasurableSpace X] [OpensMeasurableSpace X] :
    BorelCompatible (cutDist X) := fun U hU => ((isOpen_cut_iff U).mp hU).measurableSet

theorem hasFiniteCutOpenSubcovers_of_isCompact {K : Set X} (hK : IsCompact K) :
    HasFiniteCutOpenSubcovers.{u, u} (cutDist X) K := by
  classical
  intro I U hU hcov
  let V : I → Set X := fun i => {y | ∃ x ∈ K, x ∈ U i ∧ ∃ r : ConstructiveRational, 0 < r ∧
    dist x y < qr r ∧ ∀ z ∈ K, dist x z ≤ qr r → z ∈ U i}
  have hVopen : ∀ i, IsOpen (V i) := by
    intro i
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x, hxK, hxU, r, hr, hxy, hr'⟩
    refine Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr (by rw [dist_comm]; exact hxy) : y ∈ ball x (qr r))) ?_
    intro y' hy'
    exact ⟨x, hxK, hxU, r, hr, by rw [dist_comm]; exact mem_ball.mp hy', hr'⟩
  have hVcov : K ⊆ ⋃ i, V i := by
    intro x hx
    obtain ⟨i, hi⟩ := hcov x hx
    obtain ⟨r, hr, hr'⟩ := hU i x hx hi
    refine mem_iUnion.mpr ⟨i, x, hx, hi, r, hr, ?_, fun z hz hz' => hr' z hz (cutDist_le_ofBase.mpr hz')⟩
    rw [dist_self, ← qr_zero]; exact qr_lt.mpr hr
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V hVopen hVcov
  refine ⟨t.toList, fun x hx => ?_⟩
  obtain ⟨i, hit, hxi⟩ := mem_iUnion₂.mp (ht hx)
  obtain ⟨x0, hx0K, hx0U, r, hr, hxy, hr'⟩ := hxi
  exact ⟨i, by simpa using hit, hr' x hx hxy.le⟩

theorem isCompact_of_hasFiniteCutOpenSubcovers {K : Set X}
    (h : HasFiniteCutOpenSubcovers.{u, u} (cutDist X) K) : IsCompact K := by
  classical
  refine isCompact_of_finite_subcover fun {ι} U hU hKU => ?_
  have hcut : ∀ i, IsCutOpenIn (cutDist X) K (U i) := by
    intro i x _ hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU i) x hx
    obtain ⟨r, hr, hrε⟩ := exists_pos_qr_lt hε
    exact ⟨r, hr, fun y _ hy => hball (mem_ball.mpr (by
      rw [dist_comm]; exact lt_of_le_of_lt (cutDist_le_ofBase.mp hy) hrε))⟩
  obtain ⟨seeds, hs⟩ := h ι U hcut (fun x hx => mem_iUnion.mp (hKU hx))
  refine ⟨seeds.toFinset, fun x hx => ?_⟩
  obtain ⟨i, hi, hxi⟩ := hs x hx
  exact mem_iUnion₂.mpr ⟨i, by simpa using hi, hxi⟩

theorem properMetric [ProperSpace X] : ProperMetric (cutDist X) := by
  intro z n
  apply hasFiniteCutOpenSubcovers_of_isCompact
  have : cutIntegerClosedBall (cutDist X) z n = closedBall z ((n + 1 : ℕ) : ℝ) := by
    ext x
    simp only [cutIntegerClosedBall, mem_setOf_eq, mem_closedBall]
    rw [cutDist_le_ofBase, qr_natCast, dist_comm]
  rw [this]
  exact isCompact_closedBall z _

end metric

/-- The class `Φ_ex` of the paper for functions `ℝ → ℝ`: convex on `[0,∞)`, vanishing at `0`,
nonnegative and strictly increasing there, with finite growth characteristic. -/
structure FiniteGrowthLossR (φ : ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ (Ici 0) φ
  zero : φ 0 = 0
  nonneg : ∀ t, 0 ≤ t → 0 ≤ φ t
  strictMono : StrictMonoOn φ (Ici 0)
  growth : ∃ G : ℝ, 1 ≤ G ∧ ∀ x, 0 ≤ x → φ (x + 1) ≤ G * (φ x + φ 1)

/-- A loss on the reals as a loss on the cut reals. -/
noncomputable def cutFun (φ : ℝ → ℝ) : CutReal → CutReal := fun t => ofReal (φ (toReal t))

theorem toReal_cutFun (φ : ℝ → ℝ) (t : CutReal) : toReal (cutFun φ t) = φ (toReal t) :=
  toReal_ofReal _

theorem cutFun_ofReal (φ : ℝ → ℝ) (r : ℝ) : toReal (cutFun φ (ofReal r)) = φ r := by
  rw [toReal_cutFun, toReal_ofReal]

theorem FiniteGrowthLossR.finiteGrowthLoss {φ : ℝ → ℝ} (h : FiniteGrowthLossR φ) :
    FiniteGrowthLoss (cutFun φ) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a b t ha hb ht ht1
    apply toReal_le.mp
    have ha' := toReal_nonneg ha
    have hb' := toReal_nonneg hb
    have ht' := toReal_nonneg ht
    have ht1' : toReal t ≤ 1 := by rw [← toReal_one]; exact toReal_le.mpr ht1
    simp only [toReal_cutFun, toReal_add, toReal_mul, toReal_sub, toReal_one]
    have := h.convex.2 (show toReal a ∈ Ici (0:ℝ) from ha') (show toReal b ∈ Ici (0:ℝ) from hb')
      (show 0 ≤ 1 - toReal t by linarith) ht' (by ring)
    simpa [smul_eq_mul] using this
  · show ofReal (φ (toReal (0 : CutReal))) = 0
    rw [toReal_zero, h.zero, ofReal_zero]
  · intro t ht
    exact ofReal_nonneg (h.nonneg _ (toReal_nonneg ht))
  · intro a b ha hba
    rw [hasPositiveLowerBound_iff] at hba ⊢
    rw [toReal_sub] at hba ⊢
    rw [toReal_cutFun, toReal_cutFun]
    have ha' := toReal_nonneg ha
    have hlt : φ (toReal a) < φ (toReal b) :=
      h.strictMono (show toReal a ∈ Ici (0:ℝ) from ha') (show toReal b ∈ Ici (0:ℝ) by
        show (0:ℝ) ≤ toReal b; linarith) (by linarith)
    linarith
  · obtain ⟨G, hG1, hG⟩ := h.growth
    refine ⟨ofReal G, ?_, fun x hx => ?_⟩
    · rw [← ofReal_one]; exact ofReal_le.mpr hG1
    · apply toReal_le.mp
      simp only [toReal_cutFun, toReal_add, toReal_mul, toReal_ofReal, toReal_one]
      exact hG _ (toReal_nonneg hx)

end PHI1Paper.Bridge
