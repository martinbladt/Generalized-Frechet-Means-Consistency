module

public import PHI1ACFree.Native.ChoiceFreeUniformIntegral
@[expose] public section

/-! # Integrated absolute error for simple functions

The integrated pointwise distance is a pseudodistance. It controls the difference
between the simple integrals and is bounded by the uniform distance times total mass.
-/

namespace PhiMeans.ChoiceFree

open Set BracketedReal

variable {X : Type*} [MeasurableSpace X]

namespace CutSimpleFunction

private local instance : IsOrderedRing CutReal := FiniteMeasurablePartition.cutOrderedRing

/-- Apply any scalar function to the coefficients of a finite presentation. -/
def map (φ : CutReal → CutReal) (s : CutSimpleFunction X) : CutSimpleFunction X where
  count := s.count
  partition := s.partition
  coeff := fun i => φ (s.coeff i)
  toFun := fun x => φ (s.toFun x)
  represents := fun i x hx => congrArg φ (s.represents i x hx)
  stable_cell := s.stable_cell

/-- The simple presentation of the pointwise distance between two simple functions. -/
def pointwiseDistance (s t : CutSimpleFunction X) : CutSimpleFunction X :=
  map cutAbs (s.add (smul (-1) t))

theorem pointwiseDistance_apply (s t : CutSimpleFunction X) (x : X) :
    (pointwiseDistance s t).toFun x = cutDistanceData.dist (s.toFun x) (t.toFun x) := by
  change cutAbs (s.toFun x + (-1) * t.toFun x) = cutAbs (s.toFun x - t.toFun x)
  congr 1
  ring

/-- Integrated absolute difference of finite simple functions. -/
def l1Distance (μ : CutMeasure X) (s t : CutSimpleFunction X) : CutReal :=
  (s.pointwiseDistance t).integral μ

theorem l1Distance_nonneg (μ : CutMeasure X) (s t : CutSimpleFunction X) :
    0 ≤ l1Distance μ s t := by
  have h : (const (X := X) 0).integral μ ≤ (s.pointwiseDistance t).integral μ := by
    apply integral_mono μ
    intro x
    change 0 ≤ (pointwiseDistance s t).toFun x
    rw [pointwiseDistance_apply]
    exact cutDistanceData.nonnegative _ _
  rwa [integral_const, zero_mul] at h

theorem l1Distance_self (μ : CutMeasure X) (s : CutSimpleFunction X) : l1Distance μ s s = 0 := by
  have h : (pointwiseDistance s s).integral μ = (const 0).integral μ := by
    apply integral_congr μ
    intro x
    rw [pointwiseDistance_apply]
    exact (cutDistanceData.eq_zero_iff _ _).mpr rfl
  rwa [integral_const, zero_mul] at h

theorem l1Distance_symm (μ : CutMeasure X) (s t : CutSimpleFunction X) :
    l1Distance μ s t = l1Distance μ t s := by
  apply integral_congr μ
  intro x
  rw [pointwiseDistance_apply, pointwiseDistance_apply]
  exact cutDistanceData.symmetric _ _

theorem l1Distance_triangle (μ : CutMeasure X) (s t u : CutSimpleFunction X) :
    l1Distance μ s u ≤ l1Distance μ s t + l1Distance μ t u := by
  have h : (s.pointwiseDistance u).integral μ ≤
      ((s.pointwiseDistance t).add (t.pointwiseDistance u)).integral μ := by
    apply integral_mono μ
    intro x
    change (s.pointwiseDistance u).toFun x ≤ (s.pointwiseDistance t).toFun x + (t.pointwiseDistance u).toFun x
    rw [pointwiseDistance_apply, pointwiseDistance_apply, pointwiseDistance_apply]
    exact cutDistanceData.triangle _ _ _
  rwa [integral_add] at h

/-- The simple integral is a contraction for the integrated absolute error. -/
theorem integral_dist_le_l1Distance (μ : CutMeasure X) (s t : CutSimpleFunction X) :
    cutDistanceData.dist (s.integral μ) (t.integral μ) ≤ l1Distance μ s t := by
  apply (cutDistanceData_dist_le_iff (l1Distance_nonneg μ s t)).mpr
  constructor
  · have h : s.integral μ ≤ (t.add (s.pointwiseDistance t)).integral μ := by
      apply integral_mono μ
      intro x
      change s.toFun x ≤ t.toFun x + (s.pointwiseDistance t).toFun x
      rw [pointwiseDistance_apply]
      exact ((cutDistanceData_dist_le_iff (cutDistanceData.nonnegative _ _)).mp
        (BracketedReal.le_refl _)).1
    rwa [integral_add] at h
  · have h : t.integral μ ≤ (s.add (s.pointwiseDistance t)).integral μ := by
      apply integral_mono μ
      intro x
      change t.toFun x ≤ s.toFun x + (s.pointwiseDistance t).toFun x
      rw [pointwiseDistance_apply]
      exact ((cutDistanceData_dist_le_iff (cutDistanceData.nonnegative _ _)).mp
        (BracketedReal.le_refl _)).2
    rwa [integral_add] at h

/-- A uniform error bound also bounds the integrated absolute difference. -/
theorem l1Distance_le_mul_total (μ : CutMeasure X) (s t : CutSimpleFunction X) {r : CutReal}
    (h : ∀ x, cutDistanceData.dist (s.toFun x) (t.toFun x) ≤ r) :
    l1Distance μ s t ≤ r * μ.total := by
  have hi : (s.pointwiseDistance t).integral μ ≤ (const r).integral μ := by
    apply integral_mono μ
    intro x
    change (s.pointwiseDistance t).toFun x ≤ r
    rw [pointwiseDistance_apply]
    exact h x
  rwa [integral_const] at hi

theorem l1Distance_add_le (μ : CutMeasure X) (s t u v : CutSimpleFunction X) :
    l1Distance μ (s.add t) (u.add v) ≤ l1Distance μ s u + l1Distance μ t v := by
  have h : ((s.add t).pointwiseDistance (u.add v)).integral μ ≤
      ((s.pointwiseDistance u).add (t.pointwiseDistance v)).integral μ := by
    apply integral_mono μ
    intro x
    change ((s.add t).pointwiseDistance (u.add v)).toFun x ≤
      (s.pointwiseDistance u).toFun x + (t.pointwiseDistance v).toFun x
    rw [pointwiseDistance_apply, pointwiseDistance_apply, pointwiseDistance_apply]
    change cutAbs ((s.toFun x + t.toFun x) - (u.toFun x + v.toFun x)) ≤
      cutAbs (s.toFun x - u.toFun x) + cutAbs (t.toFun x - v.toFun x)
    rw [show (s.toFun x + t.toFun x) - (u.toFun x + v.toFun x) =
      (s.toFun x - u.toFun x) + (t.toFun x - v.toFun x) by abel]
    exact cutAbs_add_le _ _
  rwa [integral_add] at h

theorem l1Distance_smul_le (μ : CutMeasure X) (c : CutReal) (s t : CutSimpleFunction X) :
    l1Distance μ (smul c s) (smul c t) ≤ cutAbs c * l1Distance μ s t := by
  have h : ((smul c s).pointwiseDistance (smul c t)).integral μ ≤
      (smul (cutAbs c) (s.pointwiseDistance t)).integral μ := by
    apply integral_mono μ
    intro x
    change ((smul c s).pointwiseDistance (smul c t)).toFun x ≤ cutAbs c * (s.pointwiseDistance t).toFun x
    rw [pointwiseDistance_apply, pointwiseDistance_apply]
    change cutAbs (c * s.toFun x - c * t.toFun x) ≤ cutAbs c * cutAbs (s.toFun x - t.toFun x)
    rw [← mul_sub]
    exact cutAbs_mul_le _ _
  rwa [integral_smul] at h

/-- An explicitly presented simple function has a positive rational upper bound. -/
theorem exists_rational_upper_bound (s : CutSimpleFunction X) :
    ∃ B : ConstructiveRational, 0 < B ∧ ∀ x, s.toFun x ≤ ofBase B := by
  have hfinite {n : ℕ} (a : Fin n → CutReal) :
      ∃ B : ConstructiveRational, 0 < B ∧ ∀ i, a i ≤ ofBase B := by
    induction n with
    | zero => exact ⟨1, by decide, fun i => Fin.elim0 i⟩
    | succ n ih =>
      obtain ⟨B, hB, hcoef⟩ := ih (fun i => a i.succ)
      obtain ⟨b, hb, hfirst⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge (a 0)
      refine ⟨max b B, hb.trans_le (le_max_left ..), ?_⟩
      refine Fin.cases (hfirst.trans (ofBase_le_iff.mpr (le_max_left ..))) ?_
      intro i
      exact (hcoef i).trans (ofBase_le_iff.mpr (le_max_right ..))
  obtain ⟨B, hB, hcoef⟩ := hfinite s.coeff
  refine ⟨B, hB, fun x => ?_⟩
  obtain ⟨i, hi⟩ := s.partition.covers x
  exact (s.represents i x hi).trans_le (hcoef i)

private def indicatorPartition (E : Set X) (hE : MeasurableSet E)
    (decideE : ∀ x, Decidable (x ∈ E)) : FiniteMeasurablePartition X 2 where
  cell i := if i = 0 then E else Eᶜ
  measurable_cell i := by
    by_cases hi : i = 0
    · simpa only [if_pos hi] using hE
    · simpa only [if_neg hi] using hE.compl
  disjoint_cells := by
    intro i j hij x hx hy
    by_cases hi : i = 0
    · have hj : j ≠ 0 := fun h => hij (hi.trans h.symm)
      rw [if_pos hi] at hx
      rw [if_neg hj] at hy
      exact hy hx
    · by_cases hj : j = 0
      · rw [if_neg hi] at hx
        rw [if_pos hj] at hy
        exact hx hy
      · apply hij
        apply Fin.ext
        have hi' : i.val ≠ 0 := fun h => hi (Fin.ext h)
        have hj' : j.val ≠ 0 := fun h => hj (Fin.ext h)
        have hi₂ := i.isLt
        have hj₂ := j.isLt
        omega
  covers := by
    intro x
    cases decideE x with
    | isTrue hx => exact ⟨0, hx⟩
    | isFalse hx => exact ⟨1, hx⟩

/-- The simple function equal to c on a measurable event with decidable membership and 0 outside. -/
def indicator (E : Set X) (hE : MeasurableSet E) (decideE : ∀ x, Decidable (x ∈ E))
    (c : CutReal) : CutSimpleFunction X where
  count := 2
  partition := indicatorPartition E hE decideE
  coeff := fun i => if i = 0 then c else 0
  toFun := fun x => @ite CutReal (x ∈ E) (decideE x) c 0
  represents := by
    intro i x hx
    change x ∈ (if i = 0 then E else Eᶜ) at hx
    change @ite CutReal (x ∈ E) (decideE x) c 0 = (if i = 0 then c else 0)
    by_cases hi : i = 0
    · rw [if_pos hi] at hx
      rw [@if_pos _ (decideE x) hx CutReal c 0, if_pos hi]
    · rw [if_neg hi] at hx
      rw [@if_neg _ (decideE x) (show x ∉ E from hx) CutReal c 0, if_neg hi]
  stable_cell := by
    intro i x hx
    change ¬¬ (x ∈ (if i = 0 then E else Eᶜ)) at hx
    change x ∈ (if i = 0 then E else Eᶜ)
    by_cases hi : i = 0
    · rw [if_pos hi] at hx ⊢
      cases decideE x with
      | isTrue h => exact h
      | isFalse h => exact (hx h).elim
    · rw [if_neg hi] at hx ⊢
      exact fun he => hx (fun hn => hn he)

theorem indicator_apply_mem (E : Set X) (hE : MeasurableSet E)
    (decideE : ∀ x, Decidable (x ∈ E)) (c : CutReal) {x : X} (hx : x ∈ E) :
    (indicator E hE decideE c).toFun x = c := @if_pos _ (decideE x) hx CutReal c 0

theorem indicator_apply_not_mem (E : Set X) (hE : MeasurableSet E)
    (decideE : ∀ x, Decidable (x ∈ E)) (c : CutReal) {x : X} (hx : x ∉ E) :
    (indicator E hE decideE c).toFun x = 0 := @if_neg _ (decideE x) hx CutReal c 0

theorem indicator_nonneg (E : Set X) (hE : MeasurableSet E)
    (decideE : ∀ x, Decidable (x ∈ E)) {c : CutReal} (hc : 0 ≤ c) (x : X) :
    0 ≤ (indicator E hE decideE c).toFun x := by
  cases decideE x with
  | isTrue hx => rw [indicator_apply_mem _ _ _ _ hx]; exact hc
  | isFalse hx => rw [indicator_apply_not_mem _ _ _ _ hx]

theorem integral_indicator (μ : CutMeasure X) (E : Set X) (hE : MeasurableSet E)
    (decideE : ∀ x, Decidable (x ∈ E)) (c : CutReal) :
    (indicator E hE decideE c).integral μ = c * μ.value E hE := by
  change c * μ.value E hE + (0 * μ.value Eᶜ hE.compl + 0) = _
  rw [zero_mul, _root_.add_zero, _root_.add_zero]

end CutSimpleFunction

end PhiMeans.ChoiceFree
