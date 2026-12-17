module

public import PHI1Paper.ArticleSamplingCore

@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2000) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2000) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H

private theorem global_one_positive : HasPositiveLowerBound (1 : C) :=
  ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one

variable {X : Type u} [MeasurableSpace X]

/-- A globally bounded actual objective is globally Lipschitz. Close pairs
use the proved characteristic estimate; distant pairs use the value bound.
No geodesic between the two centers is required. -/
theorem finiteObjective_globalLipschitz_of_upperBound
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (hProb : μ.total = 1)
    (d : DistanceData C X) (φ : C → C) (hφ : FiniteGrowthLoss φ)
    (hFin : ∀ x, FiniteAt μ d φ x) {B : C} (hB : 0 ≤ B)
    (hBound : ∀ x, finiteObjective em μ d φ hφ.admissible hFin x ≤ B) :
    ∃ L : C, 0 ≤ L ∧ ∀ x y,
      cutDistanceData.dist (finiteObjective em μ d φ hφ.admissible hFin x)
        (finiteObjective em μ d φ hφ.admissible hFin y) ≤ L*d.dist x y := by
  obtain ⟨G,hG,hStep⟩ := hφ.growth
  let F := finiteObjective em μ d φ hφ.admissible hFin
  let D := G*φ 1+(G-1)*B
  have hD : 0 ≤ D := _root_.add_nonneg
    (mul_nonneg (global_one_positive.nonneg.trans hG)
      (hφ.admissible.nonnegative 1 global_one_positive.nonneg))
    (mul_nonneg (sub_nonneg.mpr hG) hB)
  refine ⟨D+B,_root_.add_nonneg hD hB,fun x y => ?_⟩
  rcases cut_le_total_of_em em (d.dist x y) 1 with hnear | hfar
  · have H := finiteRadialObjective_dist_le_of_upperBound em μ d φ
      hφ.admissible.convex hφ.admissible.nonnegative (hφ.admissible.monotone em)
      hG hStep hFin x y (hBound x) (hBound y) hnear
    rw [hProb,mul_one] at H
    change cutDistanceData.dist (F x) (F y) ≤ (D+B)*d.dist x y
    calc
      _ ≤ d.dist x y*D := H
      _ = D*d.dist x y := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (d.nonnegative x y)
  · have hx : 0 ≤ F x := finiteRadialObjective_nonnegative em μ d φ hφ.admissible.nonnegative hFin x
    have hy : 0 ≤ F y := finiteRadialObjective_nonnegative em μ d φ hφ.admissible.nonnegative hFin y
    have H : cutDistanceData.dist (F x) (F y) ≤ B :=
      (cutDistanceData_dist_le_iff hB).mpr
        ⟨(hBound x).trans (le_add_of_nonneg_left hy),
          (hBound y).trans (le_add_of_nonneg_left hx)⟩
    calc
      _ ≤ B := H
      _ ≤ B*d.dist x y := le_mul_of_one_le_right hB hfar
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD) (d.nonnegative x y)

/-- The unnumbered compact-space consequence of the article's Lipschitz
lemma, for the actual uncentered integral. A finite cover proves the
necessary objective bound from one finite value. -/
theorem finiteObjective_globalLipschitz_of_compact
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (hProb : μ.total = 1)
    (d : DistanceData C X) (hCompact : HasFiniteCutOpenSubcovers.{u,u} d univ)
    (φ : C → C) (hφ : FiniteGrowthLoss φ) (hSome : FiniteSomewhere μ d φ) :
    ∃ hFin : ∀ x, FiniteAt μ d φ x, ∃ L : C, 0 ≤ L ∧ ∀ x y,
      cutDistanceData.dist (finiteObjective em μ d φ hφ.admissible hFin x)
        (finiteObjective em μ d φ hφ.admissible hFin y) ≤ L*d.dist x y := by
  have hFin := lemFinite_forward em μ d φ hφ hSome
  obtain ⟨z,hz⟩ := hSome
  obtain ⟨n,hn⟩ := compact_exists_integer_bound d hCompact z
  obtain ⟨G,hG,hStep⟩ := hφ.growth
  let F := finiteObjective em μ d φ hφ.admissible hFin
  let B := G^n*F z+G^n*(q (n : Q)*φ 1)*μ.total
  have hBound (x : X) : F x ≤ B :=
    finiteRadialObjective_le_growth_bound em μ d φ hφ.admissible.nonnegative
      (hφ.admissible.monotone em) hG hStep hFin z x n (hn x trivial)
  have hB : 0 ≤ B := (finiteRadialObjective_nonnegative em μ d φ
    hφ.admissible.nonnegative hFin z).trans (hBound z)
  exact ⟨hFin,finiteObjective_globalLipschitz_of_upperBound em μ hProb d φ hφ hFin hB hBound⟩

/-- For a linear loss, the actual objective has the global Lipschitz
constant phi(1), on every metric space. -/
theorem finiteObjective_globalLipschitz_of_linear
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (hProb : μ.total = 1)
    (d : DistanceData C X) (φ : C → C) (hφ : AdmissibleLoss φ)
    (hLinear : ∀ t, 0 ≤ t → φ t = t*φ 1)
    (hFin : ∀ x, FiniteAt μ d φ x) (x y : X) :
    cutDistanceData.dist (finiteObjective em μ d φ hφ hFin x)
      (finiteObjective em μ d φ hφ hFin y) ≤ φ 1*d.dist x y := by
  let F := finiteObjective em μ d φ hφ hFin
  have hIneq (a b : X) : F a ≤ F b+φ 1*d.dist a b := by
    have H := finiteValue_le_affine em μ
      (fun z => hφ.nonnegative _ (d.nonnegative b z))
      (fun z => hφ.nonnegative _ (d.nonnegative a z)) (hFin b) (hFin a)
      global_one_positive (mul_nonneg hφ.positiveAtOne.nonneg (d.nonnegative a b))
      (fun z => show φ (d.dist a z) ≤ 1*φ (d.dist b z)+φ 1*d.dist a b from by
        rw [hLinear _ (d.nonnegative a z),hLinear _ (d.nonnegative b z)]
        calc
          _ ≤ (d.dist a b+d.dist b z)*φ 1 :=
            mul_le_mul_of_nonneg_right (d.triangle a b z) hφ.positiveAtOne.nonneg
          _ = _ := by ring)
    simpa only [F,finiteObjective,finiteRadialObjective,hProb,mul_one,one_mul] using H
  apply (cutDistanceData_dist_le_iff
    (mul_nonneg hφ.positiveAtOne.nonneg (d.nonnegative x y))).mpr
  refine ⟨hIneq x y,?_⟩
  simpa only [d.symmetric y x] using hIneq y x

/-- The exact gamma=1 global Lipschitz consequence, using the actual
supremum defining the characteristic, not a supplied growth coefficient. -/
theorem finiteObjective_globalLipschitz_of_characteristic_one
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (hProb : μ.total = 1)
    (d : DistanceData C X) (φ : C → C) (hφ : FiniteGrowthLoss φ)
    (hOne : growthCharacteristic em φ hφ = 1)
    (hFin : ∀ x, FiniteAt μ d φ x) (x y : X) :
    cutDistanceData.dist (finiteObjective em μ d φ hφ.admissible hFin x)
      (finiteObjective em μ d φ hφ.admissible hFin y) ≤ φ 1*d.dist x y := by
  have hLinear := (cutGrowthCharacteristic_eq_one_iff_linear em hφ.admissible.convex
    hφ.admissible.zero hφ.admissible.nonnegative hφ.admissible.positiveAtOne hφ.growth).mp hOne
  exact finiteObjective_globalLipschitz_of_linear em μ hProb d φ hφ.admissible hLinear hFin x y

end PhiMeans.ChoiceFree.PHI1
