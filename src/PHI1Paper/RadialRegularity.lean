module

public import PHI1Paper.RadialFiniteBridge
public import PHI1Paper.GrowthCharacteristic

@[expose] public section

namespace PhiMeans.ChoiceFree.ExtendedCutIntegral

open Set BracketedReal
set_option autoImplicit false

local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)

private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2000) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2000) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H

variable {X : Type*} [MeasurableSpace X]

private theorem regularity_one_pos : HasPositiveLowerBound (1 : C) :=
  ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one

private theorem regularity_nat_nonneg (n : ℕ) : (0 : C) ≤ q (n : Q) := by
  apply ofBase_le_iff.mpr
  induction n with
  | zero => rw [Nat.cast_zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    exact _root_.add_nonneg ih ConstructiveRational.zero_lt_fraction_one.le

theorem finiteRadialObjective_nonnegative (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (d : DistanceData C X) (φ : C → C)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hFin : ∀ x, HasFiniteValue μ (fun y => φ (d.dist x y))) (x : X) :
    0 ≤ finiteRadialObjective em μ d φ hn hFin x :=
  finiteValue_nonnegative em μ (fun y => hn _ (d.nonnegative x y)) (hFin x)

/-- The exact one-sided unit-distance estimate, before subtracting the
anchor value. This applies to every supplied finite measure. -/
theorem finiteRadialObjective_le_affine_of_dist_le_one
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (d : DistanceData C X)
    (φ : C → C) (hc : HasNonnegativeCutChordConvexity φ)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hm : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    {G : C} (hG : 1 ≤ G)
    (hStep : ∀ t, 0 ≤ t → φ (t+1) ≤ G*(φ t+φ 1))
    (hFin : ∀ x, HasFiniteValue μ (fun y => φ (d.dist x y)))
    (p z : X) (hDist : d.dist p z ≤ 1) :
    finiteRadialObjective em μ d φ hn hFin z ≤
      (1+d.dist p z*(G-1))*finiteRadialObjective em μ d φ hn hFin p+
        (d.dist p z*G*φ 1)*μ.total := by
  have hG₀ : 0 ≤ G := regularity_one_pos.nonneg.trans hG
  have hCoeff : HasPositiveLowerBound (1+d.dist p z*(G-1)) :=
    regularity_one_pos.mono (le_add_of_nonneg_right
      (mul_nonneg (d.nonnegative p z) (sub_nonneg.mpr hG)))
  apply finiteValue_le_affine em μ (fun y => hn _ (d.nonnegative p y))
    (fun y => hn _ (d.nonnegative z y)) (hFin p) (hFin z) hCoeff
    (mul_nonneg (mul_nonneg (d.nonnegative p z) hG₀) (hn 1 regularity_one_pos.nonneg))
  intro y
  have hTriangle : d.dist z y ≤ d.dist p y+d.dist p z := by
    exact (d.triangle z p y).trans_eq (by rw [d.symmetric z p]; ring)
  calc
    φ (d.dist z y) ≤ φ (d.dist p y+d.dist p z) :=
      hm _ _ (d.nonnegative z y) hTriangle
    _ ≤ d.dist p z*(G*φ 1+(G-1)*φ (d.dist p y))+φ (d.dist p y) :=
      sub_le_iff_le_add.mp (cutLoss_increment_le_of_unitGrowth hc hStep
        (d.nonnegative p y) (d.nonnegative p z) hDist)
    _ = _ := by ring

/-- Subtracting the anchor value gives the coefficient in PHI1's local
Lipschitz estimate. -/
theorem finiteRadialObjective_sub_le_of_dist_le_one
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (d : DistanceData C X)
    (φ : C → C) (hc : HasNonnegativeCutChordConvexity φ)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hm : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    {G : C} (hG : 1 ≤ G)
    (hStep : ∀ t, 0 ≤ t → φ (t+1) ≤ G*(φ t+φ 1))
    (hFin : ∀ x, HasFiniteValue μ (fun y => φ (d.dist x y)))
    (p z : X) (hDist : d.dist p z ≤ 1) :
    finiteRadialObjective em μ d φ hn hFin z-finiteRadialObjective em μ d φ hn hFin p ≤
      d.dist p z*(G*φ 1*μ.total+(G-1)*finiteRadialObjective em μ d φ hn hFin p) := by
  exact (sub_le_sub_right
    (finiteRadialObjective_le_affine_of_dist_le_one em μ d φ hc hn hm hG hStep hFin p z hDist)
    _).trans_eq (by ring)

/-- A canonical binary minimum formed using the positive part. -/
def finiteObjectiveMin (a b : C) : C := a-posPart (a-b)

theorem finiteObjectiveMin_eq_left {a b : C} (h : a ≤ b) : finiteObjectiveMin a b = a := by
  rw [finiteObjectiveMin,posPart_of_nonpos (sub_nonpos.mpr h),sub_zero]

theorem finiteObjectiveMin_eq_right {a b : C} (h : b ≤ a) : finiteObjectiveMin a b = b := by
  rw [finiteObjectiveMin,posPart_of_nonneg (sub_nonneg.mpr h)]
  ring

/-- The precise symmetric bound with the smaller of the two objective
values. No pointwise choice of the nearer centre is made. -/
theorem finiteRadialObjective_dist_le_min
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (d : DistanceData C X)
    (φ : C → C) (hc : HasNonnegativeCutChordConvexity φ)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hm : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    {G : C} (hG : 1 ≤ G)
    (hStep : ∀ t, 0 ≤ t → φ (t+1) ≤ G*(φ t+φ 1))
    (hFin : ∀ x, HasFiniteValue μ (fun y => φ (d.dist x y)))
    (p z : X) (hDist : d.dist p z ≤ 1) :
    cutDistanceData.dist (finiteRadialObjective em μ d φ hn hFin p)
      (finiteRadialObjective em μ d φ hn hFin z) ≤
      d.dist p z*(G*φ 1*μ.total+(G-1)*finiteObjectiveMin
        (finiteRadialObjective em μ d φ hn hFin p) (finiteRadialObjective em μ d φ hn hFin z)) := by
  let F := finiteRadialObjective em μ d φ hn hFin
  have hF : ∀ x, 0 ≤ F x := finiteRadialObjective_nonnegative em μ d φ hn hFin
  have hA : 0 ≤ G*φ 1*μ.total := mul_nonneg
    (mul_nonneg (regularity_one_pos.nonneg.trans hG) (hn 1 regularity_one_pos.nonneg))
    (μ.nonnegative univ measurableSet_univ)
  have hB : 0 ≤ G-1 := sub_nonneg.mpr hG
  change cutAbs (F p-F z) ≤ d.dist p z*(G*φ 1*μ.total+(G-1)*finiteObjectiveMin (F p) (F z))
  rcases PHI1ACFree.CompactAnalysis.cut_le_total_of_em em (F p) (F z) with hpz | hzp
  · rw [finiteObjectiveMin_eq_left hpz]
    have hR := mul_nonneg (d.nonnegative p z) (_root_.add_nonneg hA (mul_nonneg hB (hF p)))
    apply (cutAbs_le_iff hR).mpr
    refine ⟨(sub_nonpos.mpr hpz).trans hR,?_⟩
    rw [neg_sub]
    exact finiteRadialObjective_sub_le_of_dist_le_one em μ d φ hc hn hm hG hStep hFin p z hDist
  · rw [finiteObjectiveMin_eq_right hzp]
    have hR := mul_nonneg (d.nonnegative p z) (_root_.add_nonneg hA (mul_nonneg hB (hF z)))
    apply (cutAbs_le_iff hR).mpr
    refine ⟨?_,?_⟩
    · have hzpDist : d.dist z p ≤ 1 := by rw [d.symmetric z p]; exact hDist
      have H := finiteRadialObjective_sub_le_of_dist_le_one em μ d φ hc hn hm hG hStep hFin z p hzpDist
      rwa [d.symmetric z p] at H
    · rw [neg_sub]
      exact (sub_nonpos.mpr hzp).trans hR

/-- A common upper bound on the objective supplies a local Lipschitz
constant on any subset. -/
theorem finiteRadialObjective_dist_le_of_upperBound
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (d : DistanceData C X)
    (φ : C → C) (hc : HasNonnegativeCutChordConvexity φ)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hm : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    {G : C} (hG : 1 ≤ G)
    (hStep : ∀ t, 0 ≤ t → φ (t+1) ≤ G*(φ t+φ 1))
    (hFin : ∀ x, HasFiniteValue μ (fun y => φ (d.dist x y)))
    {B : C} (p z : X)
    (hp : finiteRadialObjective em μ d φ hn hFin p ≤ B)
    (hz : finiteRadialObjective em μ d φ hn hFin z ≤ B)
    (hDist : d.dist p z ≤ 1) :
    cutDistanceData.dist (finiteRadialObjective em μ d φ hn hFin p)
      (finiteRadialObjective em μ d φ hn hFin z) ≤
      d.dist p z*(G*φ 1*μ.total+(G-1)*B) := by
  have hMin : finiteObjectiveMin (finiteRadialObjective em μ d φ hn hFin p)
      (finiteRadialObjective em μ d φ hn hFin z) ≤ B := by
    rcases PHI1ACFree.CompactAnalysis.cut_le_total_of_em em (finiteRadialObjective em μ d φ hn hFin p)
      (finiteRadialObjective em μ d φ hn hFin z) with h | h
    · rwa [finiteObjectiveMin_eq_left h]
    · rwa [finiteObjectiveMin_eq_right h]
  exact (finiteRadialObjective_dist_le_min em μ d φ hc hn hm hG hStep hFin p z hDist).trans
    (mul_le_mul_of_nonneg_left (BracketedReal.add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hMin (sub_nonneg.mpr hG))) (d.nonnegative p z))

/-- The explicit finite-step bound is uniform on every bounded set of
centres, using only the actual finite value at its anchor. -/
theorem finiteRadialObjective_le_growth_bound
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (d : DistanceData C X)
    (φ : C → C) (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hm : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    {G : C} (hG : 1 ≤ G)
    (hStep : ∀ t, 0 ≤ t → φ (t+1) ≤ G*(φ t+φ 1))
    (hFin : ∀ x, HasFiniteValue μ (fun y => φ (d.dist x y)))
    (p z : X) (n : ℕ) (hDist : d.dist p z ≤ q (n : Q)) :
    finiteRadialObjective em μ d φ hn hFin z ≤
      G^n*finiteRadialObjective em μ d φ hn hFin p+G^n*(q (n : Q)*φ 1)*μ.total := by
  have hPow : ∀ k : ℕ, (1 : C) ≤ G^k := by
    intro k
    induction k with
    | zero => rw [pow_zero]
    | succ k ih =>
      rw [pow_succ]
      exact ih.trans (le_mul_of_one_le_right (regularity_one_pos.nonneg.trans ih) hG)
  have ha := regularity_one_pos.mono (hPow n)
  have hb : 0 ≤ G^n*(q (n : Q)*φ 1) :=
    mul_nonneg ha.nonneg (mul_nonneg (regularity_nat_nonneg n) (hn 1 regularity_one_pos.nonneg))
  apply finiteValue_le_affine em μ (fun y => hn _ (d.nonnegative p y))
    (fun y => hn _ (d.nonnegative z y)) (hFin p) (hFin z) ha hb
  intro y
  have hd : d.dist z y ≤ d.dist p y+q (n : Q) := by
    calc
      _ ≤ d.dist z p+d.dist p y := d.triangle z p y
      _ = d.dist p y+d.dist p z := by rw [d.symmetric z p]; ring
      _ ≤ _ := BracketedReal.add_le_add le_rfl hDist
  calc
    _ ≤ φ (d.dist p y+q (n : Q)) := hm _ _ (d.nonnegative z y) hd
    _ ≤ G^n*(φ (d.dist p y)+q (n : Q)*φ 1) := by
      simpa only [mul_one] using cutLoss_natStepGrowth regularity_one_pos.nonneg hG
        (hn 1 regularity_one_pos.nonneg) hStep (d.nonnegative p y) n
    _ = _ := by ring

/-- The displayed finite Lipschitz constant on the closed half-unit ball
around an arbitrary anchor. In the probability case `μ.total = 1`, this
is exactly the coefficient in the proof of PHI1's `Lipschitz` lemma. -/
theorem finiteRadialObjective_lipschitz_halfBall
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (d : DistanceData C X)
    (φ : C → C) (hc : HasNonnegativeCutChordConvexity φ)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hm : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    {G : C} (hG : 1 ≤ G)
    (hStep : ∀ t, 0 ≤ t → φ (t+1) ≤ G*(φ t+φ 1))
    (hFin : ∀ x, HasFiniteValue μ (fun y => φ (d.dist x y)))
    (anchor p z : X)
    (hp : d.dist anchor p ≤ cutPopulationHalf 1)
    (hz : d.dist anchor z ≤ cutPopulationHalf 1) :
    cutDistanceData.dist (finiteRadialObjective em μ d φ hn hFin p)
      (finiteRadialObjective em μ d φ hn hFin z) ≤
      d.dist p z*(G*φ 1*μ.total+(G-1)*
        (G*finiteRadialObjective em μ d φ hn hFin anchor+G*φ 1*μ.total)) := by
  have hHalf : cutPopulationHalf (1 : C) ≤ 1 :=
    (le_add_of_nonneg_right (cutPopulationHalf_nonnegative regularity_one_pos.nonneg)).trans_eq
      (cutPopulationHalf_add_self 1)
  have hDist : d.dist p z ≤ 1 := by
    calc
      _ ≤ d.dist p anchor+d.dist anchor z := d.triangle p anchor z
      _ = d.dist anchor p+d.dist anchor z := by rw [d.symmetric p anchor]
      _ ≤ cutPopulationHalf 1+cutPopulationHalf 1 := BracketedReal.add_le_add hp hz
      _ = 1 := cutPopulationHalf_add_self 1
  have hValues (x : X) (hx : d.dist anchor x ≤ cutPopulationHalf 1) :
      finiteRadialObjective em μ d φ hn hFin x ≤
        G*finiteRadialObjective em μ d φ hn hFin anchor+G*φ 1*μ.total := by
    have H := finiteRadialObjective_le_growth_bound em μ d φ hn hm hG hStep hFin
      anchor x 1 (hx.trans hHalf)
    change finiteRadialObjective em μ d φ hn hFin x ≤
      G^1*finiteRadialObjective em μ d φ hn hFin anchor+G^1*((1 : C)*φ 1)*μ.total at H
    simpa only [pow_one,one_mul] using H
  exact finiteRadialObjective_dist_le_of_upperBound em μ d φ hc hn hm hG hStep hFin
    p z (hValues p hp) (hValues z hz) hDist

/-- The actual finite radial objective has a rational uniform modulus on
every bounded set; the finite open-cover attainment theorem consumes this
interface directly. -/
theorem finiteRadialObjective_uniformScalarModulus_of_bounded
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (d : DistanceData C X)
    (φ : C → C) (hc : HasNonnegativeCutChordConvexity φ)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hm : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    {G : C} (hG : 1 ≤ G)
    (hStep : ∀ t, 0 ≤ t → φ (t+1) ≤ G*(φ t+φ 1))
    (hFin : ∀ x, HasFiniteValue μ (fun y => φ (d.dist x y)))
    (anchor : X) {K : Set X} (n : ℕ)
    (hBound : ∀ x ∈ K, d.dist anchor x ≤ q (n : Q)) :
    PHI1ACFree.CompactAnalysis.CutUniformScalarModulus d K (finiteRadialObjective em μ d φ hn hFin) := by
  let F := finiteRadialObjective em μ d φ hn hFin
  let B := G^n*F anchor+G^n*(q (n : Q)*φ 1)*μ.total
  let L := G*φ 1*μ.total+(G-1)*B
  have hG₀ : 0 ≤ G := regularity_one_pos.nonneg.trans hG
  have hB : 0 ≤ B := _root_.add_nonneg
    (mul_nonneg (pow_nonneg hG₀ n) (finiteRadialObjective_nonnegative em μ d φ hn hFin anchor))
    (mul_nonneg (mul_nonneg (pow_nonneg hG₀ n)
      (mul_nonneg (regularity_nat_nonneg n) (hn 1 regularity_one_pos.nonneg)))
      (μ.nonnegative univ measurableSet_univ))
  have hL : 0 ≤ L := _root_.add_nonneg
    (mul_nonneg (mul_nonneg hG₀ (hn 1 regularity_one_pos.nonneg))
      (μ.nonnegative univ measurableSet_univ)) (mul_nonneg (sub_nonneg.mpr hG) hB)
  have hFB : ∀ x ∈ K, F x ≤ B := fun x hx =>
    finiteRadialObjective_le_growth_bound em μ d φ hn hm hG hStep hFin anchor x n (hBound x hx)
  intro ε hε
  obtain ⟨δ,hδ,hTol⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance L hε
  let r := min δ 1
  have hr : 0 < r := lt_min hδ ConstructiveRational.zero_lt_fraction_one
  refine ⟨r,hr,fun x hx y hy hxy => ?_⟩
  have hxyOne : d.dist x y ≤ 1 := hxy.trans
    (ofBase_le_iff.mpr (min_le_right δ 1))
  have hxyδ : d.dist x y ≤ q δ := hxy.trans (ofBase_le_iff.mpr (min_le_left δ 1))
  have hLip := finiteRadialObjective_dist_le_of_upperBound em μ d φ hc hn hm hG hStep hFin
    x y (hFB x hx) (hFB y hy) hxyOne
  have hSmall : d.dist x y*L ≤ q ε := by
    calc
      _ = L*d.dist x y := mul_comm _ _
      _ ≤ L*q δ := mul_le_mul_of_nonneg_left hxyδ hL
      _ ≤ cutAbs L*q δ := mul_le_mul_of_nonneg_right (le_cutAbs L) (ofBase_le_iff.mpr hδ.le)
      _ ≤ _ := hTol
  exact ((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mp (hLip.trans hSmall)).1

/-- In particular, every canonical integer closed ball has that modulus. -/
theorem finiteRadialObjective_uniformScalarModulus_integerBall
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (d : DistanceData C X)
    (φ : C → C) (hc : HasNonnegativeCutChordConvexity φ)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hm : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    {G : C} (hG : 1 ≤ G)
    (hStep : ∀ t, 0 ≤ t → φ (t+1) ≤ G*(φ t+φ 1))
    (hFin : ∀ x, HasFiniteValue μ (fun y => φ (d.dist x y))) (anchor : X) (n : ℕ) :
    PHI1ACFree.CompactAnalysis.CutUniformScalarModulus d (cutIntegerClosedBall d anchor n)
      (finiteRadialObjective em μ d φ hn hFin) :=
  finiteRadialObjective_uniformScalarModulus_of_bounded em μ d φ hc hn hm hG hStep hFin
    anchor (n+1) (fun _ hx => hx)

/-- The precise manuscript coefficient is the constructed growth
characteristic itself, with no supplied numerical upper coefficient. -/
theorem finiteRadialObjective_dist_le_characteristic
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (d : DistanceData C X)
    (φ : C → C) (hc : HasNonnegativeCutChordConvexity φ) (h0 : φ 0 = 0)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hm : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    (h1 : HasPositiveLowerBound (φ 1)) (hGrowth : HasFiniteCutStepGrowth φ 1)
    (hFin : ∀ x, HasFiniteValue μ (fun y => φ (d.dist x y)))
    (p z : X) (hDist : d.dist p z ≤ 1) :
    let γ := cutGrowthCharacteristic em φ 1 hn h1 hGrowth
    cutDistanceData.dist (finiteRadialObjective em μ d φ hn hFin p)
      (finiteRadialObjective em μ d φ hn hFin z) ≤
      d.dist p z*(γ*φ 1*μ.total+(γ-1)*finiteObjectiveMin
        (finiteRadialObjective em μ d φ hn hFin p) (finiteRadialObjective em μ d φ hn hFin z)) :=
  finiteRadialObjective_dist_le_min em μ d φ hc hn hm
    (cutGrowthCharacteristic_ge_one em h0 hn h1 hGrowth)
    (cutGrowthCharacteristic_step em hn h1 hGrowth) hFin p z hDist

/-- Finiteness of the loss growth is enough for the modulus. The
existential growth coefficient is used within this proposition only. -/
theorem finiteRadialObjective_uniformScalarModulus_of_finiteStepGrowth
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (d : DistanceData C X)
    (φ : C → C) (hc : HasNonnegativeCutChordConvexity φ)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hm : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    (hGrowth : HasFiniteCutStepGrowth φ 1)
    (hFin : ∀ x, HasFiniteValue μ (fun y => φ (d.dist x y))) (anchor : X) (n : ℕ) :
    PHI1ACFree.CompactAnalysis.CutUniformScalarModulus d (cutIntegerClosedBall d anchor n)
      (finiteRadialObjective em μ d φ hn hFin) := by
  obtain ⟨G,hG,hStep⟩ := hGrowth
  exact finiteRadialObjective_uniformScalarModulus_integerBall em μ d φ hc hn hm hG hStep hFin anchor n

/-- One finite objective value supplies global finiteness and the
uniform modulus on every canonical bounded ball. -/
theorem finiteRadialObjective_regularity_of_onepoint_finite
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (d : DistanceData C X)
    (φ : C → C) (hc : HasNonnegativeCutChordConvexity φ)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hm : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    (hGrowth : HasFiniteCutStepGrowth φ 1) (anchor : X)
    (hAnchor : HasFiniteValue μ (fun y => φ (d.dist anchor y))) :
    ∃ hFin : ∀ x, HasFiniteValue μ (fun y => φ (d.dist x y)),
      ∀ n, PHI1ACFree.CompactAnalysis.CutUniformScalarModulus d (cutIntegerClosedBall d anchor n)
        (finiteRadialObjective em μ d φ hn hFin) := by
  obtain ⟨G,hG,hStep⟩ := hGrowth
  let hFin := radial_finiteValue_everywhere_of_growth μ d φ hn hm hG hStep anchor hAnchor
  exact ⟨hFin,fun n =>
    finiteRadialObjective_uniformScalarModulus_integerBall em μ d φ hc hn hm hG hStep hFin anchor n⟩

/-- The native form of PHI1's `Lipschitz` lemma: one finite value implies
finiteness everywhere, with an actual finite Lipschitz constant on a
half-unit neighborhood of every point. Properness is not needed for this
regularity assertion. -/
theorem finiteRadialObjective_locallyLipschitz_of_onepoint_finite
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (d : DistanceData C X)
    (φ : C → C) (hc : HasNonnegativeCutChordConvexity φ)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hm : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t)
    (hGrowth : HasFiniteCutStepGrowth φ 1) (anchor : X)
    (hAnchor : HasFiniteValue μ (fun y => φ (d.dist anchor y))) :
    ∃ hFin : ∀ x, HasFiniteValue μ (fun y => φ (d.dist x y)),
      ∀ p₀, ∃ L : C, 0 ≤ L ∧ ∀ p z,
        d.dist p₀ p ≤ cutPopulationHalf 1 → d.dist p₀ z ≤ cutPopulationHalf 1 →
        cutDistanceData.dist (finiteRadialObjective em μ d φ hn hFin p)
          (finiteRadialObjective em μ d φ hn hFin z) ≤ L*d.dist p z := by
  obtain ⟨G,hG,hStep⟩ := hGrowth
  let hFin := radial_finiteValue_everywhere_of_growth μ d φ hn hm hG hStep anchor hAnchor
  refine ⟨hFin,fun p₀ => ?_⟩
  let F := finiteRadialObjective em μ d φ hn hFin
  let B := G*F p₀+G*φ 1*μ.total
  let L := G*φ 1*μ.total+(G-1)*B
  have hG₀ : 0 ≤ G := regularity_one_pos.nonneg.trans hG
  have hA : 0 ≤ G*φ 1*μ.total := mul_nonneg
    (mul_nonneg hG₀ (hn 1 regularity_one_pos.nonneg)) (μ.nonnegative univ measurableSet_univ)
  have hB : 0 ≤ B := _root_.add_nonneg
    (mul_nonneg hG₀ (finiteRadialObjective_nonnegative em μ d φ hn hFin p₀)) hA
  have hL : 0 ≤ L := _root_.add_nonneg hA (mul_nonneg (sub_nonneg.mpr hG) hB)
  refine ⟨L,hL,fun p z hp hz => ?_⟩
  exact (finiteRadialObjective_lipschitz_halfBall em μ d φ hc hn hm hG hStep hFin p₀ p z hp hz).trans_eq
    (mul_comm _ _)

/-- The native admissible-loss assumptions suffice: monotonicity is
derived from convexity, nonnegativity and the value at zero. -/
theorem finiteRadialObjective_locallyLipschitz_of_convex_zero
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (d : DistanceData C X)
    (φ : C → C) (hc : HasNonnegativeCutChordConvexity φ) (h0 : φ 0 = 0)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hGrowth : HasFiniteCutStepGrowth φ 1) (anchor : X)
    (hAnchor : HasFiniteValue μ (fun y => φ (d.dist anchor y))) :
    ∃ hFin : ∀ x, HasFiniteValue μ (fun y => φ (d.dist x y)),
      ∀ p₀, ∃ L : C, 0 ≤ L ∧ ∀ p z,
        d.dist p₀ p ≤ cutPopulationHalf 1 → d.dist p₀ z ≤ cutPopulationHalf 1 →
        cutDistanceData.dist (finiteRadialObjective em μ d φ hn hFin p)
          (finiteRadialObjective em μ d φ hn hFin z) ≤ L*d.dist p z :=
  finiteRadialObjective_locallyLipschitz_of_onepoint_finite em μ d φ hc hn
    (cutLoss_monotone_of_convex_zero_of_em hc h0 hn em) hGrowth anchor hAnchor

/-- The finite-somewhere premise is existential, as in the article. Its
witness is eliminated into this proposition, never selected as data. -/
theorem finiteRadialObjective_locallyLipschitz_of_finite_somewhere
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (d : DistanceData C X)
    (φ : C → C) (hc : HasNonnegativeCutChordConvexity φ) (h0 : φ 0 = 0)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t) (hGrowth : HasFiniteCutStepGrowth φ 1)
    (hSomewhere : ∃ anchor, HasFiniteValue μ (fun y => φ (d.dist anchor y))) :
    ∃ hFin : ∀ x, HasFiniteValue μ (fun y => φ (d.dist x y)),
      ∀ p₀, ∃ L : C, 0 ≤ L ∧ ∀ p z,
        d.dist p₀ p ≤ cutPopulationHalf 1 → d.dist p₀ z ≤ cutPopulationHalf 1 →
        cutDistanceData.dist (finiteRadialObjective em μ d φ hn hFin p)
          (finiteRadialObjective em μ d φ hn hFin z) ≤ L*d.dist p z := by
  obtain ⟨anchor,hAnchor⟩ := hSomewhere
  exact finiteRadialObjective_locallyLipschitz_of_convex_zero em μ d φ hc h0 hn hGrowth anchor hAnchor

/-- The precise probability-measure inequality printed in PHI1, with
the actual characteristic and with monotonicity derived. -/
theorem finiteRadialObjective_dist_le_characteristic_probability
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (hProb : μ.total = 1)
    (d : DistanceData C X) (φ : C → C)
    (hc : HasNonnegativeCutChordConvexity φ) (h0 : φ 0 = 0)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (h1 : HasPositiveLowerBound (φ 1)) (hGrowth : HasFiniteCutStepGrowth φ 1)
    (hFin : ∀ x, HasFiniteValue μ (fun y => φ (d.dist x y)))
    (p z : X) (hDist : d.dist p z ≤ 1) :
    let γ := cutGrowthCharacteristic em φ 1 hn h1 hGrowth
    cutDistanceData.dist (finiteRadialObjective em μ d φ hn hFin p)
      (finiteRadialObjective em μ d φ hn hFin z) ≤
      d.dist p z*(γ*φ 1+(γ-1)*finiteObjectiveMin
        (finiteRadialObjective em μ d φ hn hFin p) (finiteRadialObjective em μ d φ hn hFin z)) := by
  have H := finiteRadialObjective_dist_le_characteristic em μ d φ hc h0 hn
    (cutLoss_monotone_of_convex_zero_of_em hc h0 hn em) h1 hGrowth hFin p z hDist
  dsimp only at H ⊢
  simpa only [hProb,mul_one] using H

end PhiMeans.ChoiceFree.ExtendedCutIntegral
