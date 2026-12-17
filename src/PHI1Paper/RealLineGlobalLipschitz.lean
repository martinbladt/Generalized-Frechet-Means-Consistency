module

public import PHI1Paper.ConvexAffineLipschitz
public import PHI1Paper.CutIntervalCompactness
public import PHI1Paper.ProperSupportCore
public import PHI1Paper.SupportIntegral
public import PHI1Paper.ArticleSamplingCore
public import PHI1Paper.LossSequenceCompact

@[expose] public section

/-! # The compactly supported real-line global-Lipschitz equivalence

The loss is arbitrary admissible. Finiteness of every objective value
is derived from compact support; no finite-growth premise is imposed.
-/
namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral PHI1ACFree.CompactAnalysis
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

theorem cutReal_proper (em : ∀ P : Prop, P ∨ ¬ P) : ProperMetric (cutDistanceData : DistanceData C C) := by
  intro a n
  let R : C := q ((n+1 : ℕ) : Q)
  have hR : 0 ≤ R := example_nat_nonnegative (n+1)
  have hSet : cutIntegerClosedBall (cutDistanceData : DistanceData C C) a n = Icc (a-R) (a+R) := by
    ext x
    constructor
    · intro hx
      have H := (cutDistanceData_dist_le_iff hR).mp hx
      exact ⟨sub_le_iff_le_add.mpr H.1,H.2⟩
    · intro hx
      exact (cutDistanceData_dist_le_iff hR).mpr ⟨sub_le_iff_le_add.mp hx.1,hx.2⟩
  rw [hSet]
  exact hasFiniteCutOpenSubcovers_cutIcc25 em
    ((sub_le_self a hR).trans (le_add_of_nonneg_right hR))

def GloballyCutLipschitz (F : C → C) : Prop :=
  ∃ L : C, 0 ≤ L ∧ ∀ x y, cutDistanceData.dist (F x) (F y) ≤ L*cutDistanceData.dist x y

def NonnegativeGloballyCutLipschitz (φ : C → C) : Prop :=
  ∃ L : C, 0 ≤ L ∧ ∀ s t, 0 ≤ s → 0 ≤ t →
    cutDistanceData.dist (φ s) (φ t) ≤ L*cutDistanceData.dist s t

variable {X : Type*} [MeasurableSpace X]

/-- Global Lipschitz continuity of the loss passes to every finite
probability objective on any metric space, with the same constant. -/
theorem finiteObjective_globalLipschitz_of_loss
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (hProb : μ.total=1)
    (d : DistanceData C X) (φ : C → C) (hφ : AdmissibleLoss φ)
    (hFin : ∀ x, FiniteAt μ d φ x) {L : C} (hL : 0 ≤ L)
    (hLip : ∀ s t, 0 ≤ s → 0 ≤ t →
      cutDistanceData.dist (φ s) (φ t) ≤ L*cutDistanceData.dist s t) :
    ∀ x y, cutDistanceData.dist (finiteObjective em μ d φ hφ hFin x)
      (finiteObjective em μ d φ hφ hFin y) ≤ L*d.dist x y := by
  let F := finiteObjective em μ d φ hφ hFin
  have hIneq (x y : X) : F x ≤ F y+L*d.dist x y := by
    have hDom (z : X) : φ (d.dist x z) ≤ 1*φ (d.dist y z)+L*d.dist x y := by
      have hRad : cutDistanceData.dist (d.dist x z) (d.dist y z) ≤ d.dist x y :=
        (cutDistanceData_dist_le_iff (d.nonnegative x y)).mpr
          ⟨(d.triangle x y z).trans_eq (_root_.add_comm _ _),by
            have H := d.triangle y x z
            rw [d.symmetric y x] at H
            exact H.trans_eq (_root_.add_comm _ _)⟩
      have H := (hLip _ _ (d.nonnegative x z) (d.nonnegative y z)).trans
        (mul_le_mul_of_nonneg_left hRad hL)
      rw [one_mul]
      exact ((cutDistanceData_dist_le_iff (mul_nonneg hL (d.nonnegative x y))).mp H).1
    have H := finiteValue_le_affine em μ (fun z => hφ.nonnegative _ (d.nonnegative y z))
      (fun z => hφ.nonnegative _ (d.nonnegative x z)) (hFin y) (hFin x)
      affine_one_positive (mul_nonneg hL (d.nonnegative x y)) hDom
    simpa only [F,finiteObjective,finiteRadialObjective,hProb,mul_one,one_mul] using H
  intro x y
  apply (cutDistanceData_dist_le_iff (mul_nonneg hL (d.nonnegative x y))).mpr
  exact ⟨hIneq x y,by simpa only [d.symmetric y x] using hIneq y x⟩

section RealLine
variable [MeasurableSpace C]

theorem realLine_borel_measurable (hBorel : BorelCompatible (cutDistanceData : DistanceData C C)) :
    CutBorelMeasurable (cutDistanceData : DistanceData C C) :=
  fun U hU => hBorel U (fun x hx => by
    obtain ⟨r,hr,hBall⟩ := hU x trivial hx
    exact ⟨r,hr,fun y hy => hBall y trivial hy⟩)

/-- Compact support gives actual finite lower integrals for every centre
and every admissible loss, without a growth restriction. -/
theorem realLine_finiteAt_of_compactSupport (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure C) (hBorel : BorelCompatible (cutDistanceData : DistanceData C C))
    (hCompact : HasFiniteCutOpenSubcovers.{0,0} cutDistanceData (cutMeasureSupport cutDistanceData μ))
    (φ : C → C) (hφ : AdmissibleLoss φ) : ∀ x, FiniteAt μ cutDistanceData φ x := by
  have hB := realLine_borel_measurable hBorel
  have hK := measurableSet_cutMeasureSupport cutDistanceData μ hB
  have hNull := cutMeasureSupport_compl_null_of_proper cutDistanceData μ em hB 0 (cutReal_proper em 0)
  obtain ⟨R,hR⟩ := compact_exists_integer_bound cutDistanceData hCompact (0 : C)
  have hR0 : 0 ≤ q (R : Q) := example_nat_nonnegative R
  intro x
  apply support_hasFiniteValue_of_bound em μ hK hNull
    (hφ.nonnegative (cutDistanceData.dist x 0+q (R : Q))
      (_root_.add_nonneg (cutDistanceData.nonnegative x 0) hR0))
  intro y hy
  apply hφ.monotone em _ _ (cutDistanceData.nonnegative x y)
  exact (cutDistanceData.triangle x 0 y).trans (BracketedReal.add_le_add le_rfl (hR y hy))

theorem realLine_loss_affine_bound_of_objective_lipschitz
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure C) (hProb : μ.total=1)
    (hBorel : BorelCompatible (cutDistanceData : DistanceData C C))
    (hCompact : HasFiniteCutOpenSubcovers.{0,0} cutDistanceData (cutMeasureSupport cutDistanceData μ))
    (φ : C → C) (hφ : AdmissibleLoss φ) (hFin : ∀ x, FiniteAt μ cutDistanceData φ x)
    {L : C} (hL : 0 ≤ L)
    (hLip : ∀ x y, cutDistanceData.dist
      (finiteObjective em μ cutDistanceData φ hφ hFin x)
      (finiteObjective em μ cutDistanceData φ hφ hFin y) ≤ L*cutDistanceData.dist x y) :
    ∃ B : C, ∀ t, 0 ≤ t → φ t ≤ L*t+B := by
  have hB := realLine_borel_measurable hBorel
  let K := cutMeasureSupport cutDistanceData μ
  have hK := measurableSet_cutMeasureSupport cutDistanceData μ hB
  have hMass : μ.value K hK=1 :=
    (cutMeasureSupport_mass_eq_total_of_proper cutDistanceData μ em hB 0 (cutReal_proper em 0)).trans hProb
  obtain ⟨n,hn⟩ := compact_exists_integer_bound cutDistanceData hCompact (0 : C)
  let R : C := q (n : Q)
  have hR : 0 ≤ R := example_nat_nonnegative n
  let F := finiteObjective em μ cutDistanceData φ hφ hFin
  refine ⟨F 0+L*R,fun t ht => ?_⟩
  have hLower : φ t ≤ F (t+R) := by
    have H := finiteValue_ge_mul_mass em μ
      (fun y => hφ.nonnegative _ (cutDistanceData.nonnegative (t+R) y))
      (hFin (t+R)) K hK (hφ.nonnegative t ht) (fun y hy => ?_)
    · rw [hMass,mul_one] at H
      exact H
    · have hY : y ≤ R := by
        have H' := ((cutDistanceData_dist_le_iff hR).mp (hn y hy)).2
        simpa only [_root_.zero_add] using H'
      apply hφ.monotone em _ _ ht
      change t ≤ cutAbs ((t+R)-y)
      exact ((le_add_of_nonneg_right (sub_nonneg.mpr hY)).trans_eq (by ring)).trans (le_cutAbs _)
  have hDistance : cutDistanceData.dist (t+R) (0 : C)=t+R := by
    change cutAbs ((t+R)-0)=t+R
    rw [sub_zero,affine_abs_nonnegative (_root_.add_nonneg ht hR)]
  have H := hLip (t+R) 0
  rw [hDistance] at H
  have hUpper := ((cutDistanceData_dist_le_iff (mul_nonneg hL (_root_.add_nonneg ht hR))).mp H).1
  exact (hLower.trans hUpper).trans_eq (by dsimp [F]; ring)

/-- The literal unnumbered real-line equivalence, for arbitrary admissible
loss and an actual compactly supported Borel probability. -/
theorem realLine_finiteObjective_globalLipschitz_iff
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure C) (hProb : μ.total=1)
    (hBorel : BorelCompatible (cutDistanceData : DistanceData C C))
    (hCompact : HasFiniteCutOpenSubcovers.{0,0} cutDistanceData (cutMeasureSupport cutDistanceData μ))
    (φ : C → C) (hφ : AdmissibleLoss φ) :
    GloballyCutLipschitz (finiteObjective em μ cutDistanceData φ hφ
      (realLine_finiteAt_of_compactSupport em μ hBorel hCompact φ hφ)) ↔
      NonnegativeGloballyCutLipschitz φ := by
  let hFin := realLine_finiteAt_of_compactSupport em μ hBorel hCompact φ hφ
  constructor
  · rintro ⟨L,hL,hLip⟩
    obtain ⟨B,hBound⟩ := realLine_loss_affine_bound_of_objective_lipschitz em μ hProb hBorel
      hCompact φ hφ hFin hL hLip
    exact ⟨L,hL,convex_globalLipschitz_of_affine_bound em hφ hL hBound⟩
  · rintro ⟨L,hL,hLip⟩
    exact ⟨L,hL,finiteObjective_globalLipschitz_of_loss em μ hProb cutDistanceData φ hφ hFin hL hLip⟩

end RealLine
end PhiMeans.ChoiceFree.PHI1
