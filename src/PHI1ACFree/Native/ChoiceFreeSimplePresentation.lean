module

public import PHI1ACFree.Native.ChoiceFreePartitionRefinement
public import PHI1ACFree.Native.ChoiceFreeSimpleIntegralBounds
@[expose] public section

/-! # Cut-valued simple functions with explicit presentations -/

namespace PhiMeans.ChoiceFree

open Set BracketedReal FiniteMeasurablePartition

variable {X : Type*} [MeasurableSpace X]

/-- A cut-valued function represented on a finite measurable partition. Stable cell
membership makes intersections available when refining two presentations. -/
structure CutSimpleFunction (X : Type*) [MeasurableSpace X] where
  count : ℕ
  partition : FiniteMeasurablePartition X count
  coeff : Fin count → CutReal
  toFun : X → CutReal
  represents : partition.Represents coeff toFun
  stable_cell : ∀ i x, ¬¬ (x ∈ partition.cell i) → x ∈ partition.cell i

namespace CutSimpleFunction

private local instance : IsOrderedRing CutReal := FiniteMeasurablePartition.cutOrderedRing

/-- The integral computed from the explicit simple presentation. -/
def integral (μ : CutMeasure X) (s : CutSimpleFunction X) : CutReal :=
  s.partition.integral μ s.coeff

/-- A constant function has the one-cell presentation. -/
def const (c : CutReal) : CutSimpleFunction X where
  count := 1
  partition := whole
  coeff := fun _ => c
  toFun := fun _ => c
  represents := fun _ _ _ => rfl
  stable_cell := fun _ _ _ => trivial

/-- A coefficientwise scalar multiple retains the original partition. -/
def smul (c : CutReal) (s : CutSimpleFunction X) : CutSimpleFunction X where
  count := s.count
  partition := s.partition
  coeff := fun i => c * s.coeff i
  toFun := fun x => c * s.toFun x
  represents := fun i x hx => congrArg (c * ·) (s.represents i x hx)
  stable_cell := s.stable_cell

theorem measurable_cross (s t : CutSimpleFunction X)
    (i : Fin s.count) (j : Fin t.count) :
    MeasurableSet (s.partition.cell i ∩ t.partition.cell j) :=
  FiniteMeasurablePartition.measurableSet_inter_of_stable
    (s.partition.measurable_cell i) (t.partition.measurable_cell j) (s.stable_cell i)
      (t.stable_cell j)

/-- The sum presentation uses the common refinement. -/
def add (s t : CutSimpleFunction X) : CutSimpleFunction X where
  count := s.count * t.count
  partition := s.partition.joint t.partition (measurable_cross s t)
  coeff := fun i =>
    s.coeff ((finProductEquiv s.count t.count).symm i).1 +
      t.coeff ((finProductEquiv s.count t.count).symm i).2
  toFun := fun x => s.toFun x + t.toFun x
  represents := fun _i x hx => congrArg₂ (· + ·) (s.represents _ x hx.1) (t.represents _ x hx.2)
  stable_cell := fun _i x hx => ⟨s.stable_cell _ x (fun hn => hx (fun h => hn h.1)),
    t.stable_cell _ x (fun hn => hx (fun h => hn h.2))⟩

theorem integral_const (μ : CutMeasure X) (c : CutReal) :
    (const (X := X) c).integral μ = c * μ.total :=
  FiniteMeasurablePartition.integral_const μ whole c

theorem integral_smul (μ : CutMeasure X) (c : CutReal) (s : CutSimpleFunction X) :
    (smul c s).integral μ = c * s.integral μ :=
  s.partition.integral_mul_left μ c s.coeff

theorem integral_add (μ : CutMeasure X) (s t : CutSimpleFunction X) :
    (add s t).integral μ = s.integral μ + t.integral μ :=
  s.partition.integral_joint_add μ t.partition (measurable_cross s t) s.coeff t.coeff
    BracketedReal.eq_of_not_not_eq

/-- Pointwise agreement makes the simple integral independent of its presentation. -/
theorem integral_congr (μ : CutMeasure X) {s t : CutSimpleFunction X}
    (h : ∀ x, s.toFun x = t.toFun x) : s.integral μ = t.integral μ :=
  FiniteMeasurablePartition.integral_eq_of_represents μ s.represents
    (fun i x hx => (h x).trans (t.represents i x hx)) (measurable_cross s t)
    BracketedReal.eq_of_not_not_eq

private theorem cut_le_of_not_not_le {x y : CutReal} (h : ¬¬ x ≤ y) : x ≤ y := by
  intro q hq
  obtain ⟨r, hqr, hr⟩ := x.rounded hq
  exact (y.located hqr).elim id (fun hn => (h (fun he => hn (he r hr))).elim)

private theorem mul_value_le_mul_value_of_cell (μ : CutMeasure X)
    {A : Set X} (hA : MeasurableSet A) {a b : CutReal}
    (h : ∀ x ∈ A, a ≤ b) : a * μ.value A hA ≤ b * μ.value A hA := by
  apply cut_le_of_not_not_le
  intro hn
  have he : A = ∅ := by
    apply Set.ext
    intro x
    exact ⟨fun hx => hn (mul_le_mul_of_nonneg_right (h x hx) (μ.nonnegative _ _)), False.elim⟩
  have hz : μ.value A hA = 0 := (μ.value_congr he _ _).trans μ.value_empty
  exact hn (by rw [hz, mul_zero, mul_zero])

/-- Pointwise order implies integral order, even when some partition cells are empty. -/
theorem integral_mono (μ : CutMeasure X) {s t : CutSimpleFunction X}
    (h : ∀ x, s.toFun x ≤ t.toFun x) : s.integral μ ≤ t.integral μ := by
  let J := s.partition.joint t.partition (measurable_cross s t)
  let a (i : Fin (s.count * t.count)) := s.coeff ((finProductEquiv s.count t.count).symm i).1
  let b (i : Fin (s.count * t.count)) := t.coeff ((finProductEquiv s.count t.count).symm i).2
  have hs : J.integral μ a = s.integral μ :=
    s.partition.integral_joint_left μ t.partition (measurable_cross s t) s.coeff
      BracketedReal.eq_of_not_not_eq
  have ht : J.integral μ b = t.integral μ :=
    s.partition.integral_joint_right μ t.partition (measurable_cross s t) t.coeff
      BracketedReal.eq_of_not_not_eq
  rw [← hs, ← ht]
  apply sumFin_le_sumFin
  intro i
  apply mul_value_le_mul_value_of_cell
  intro x hx
  exact (s.represents _ x hx.1).symm.trans_le ((h x).trans_eq (t.represents _ x hx.2))

/-- A uniform error of size r changes a simple integral by at most r times total mass. -/
theorem integral_dist_le (μ : CutMeasure X) {s t : CutSimpleFunction X} {r : CutReal}
    (hr : 0 ≤ r) (h : ∀ x, cutDistanceData.dist (s.toFun x) (t.toFun x) ≤ r) :
    cutDistanceData.dist (s.integral μ) (t.integral μ) ≤ r * μ.total := by
  apply (cutDistanceData_dist_le_iff (mul_nonneg hr (μ.nonnegative _ _))).mpr
  constructor
  · have hs : s.integral μ ≤ (add t (const r)).integral μ :=
      integral_mono μ (fun x => ((cutDistanceData_dist_le_iff hr).mp (h x)).1)
    rwa [integral_add, integral_const] at hs
  · have ht : t.integral μ ≤ (add s (const r)).integral μ :=
      integral_mono μ (fun x => ((cutDistanceData_dist_le_iff hr).mp (h x)).2)
    rwa [integral_add, integral_const] at ht

end CutSimpleFunction

end PhiMeans.ChoiceFree
