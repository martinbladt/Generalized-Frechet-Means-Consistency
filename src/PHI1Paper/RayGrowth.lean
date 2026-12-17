module

public import PHI1Paper.LossLocalLipschitz
public import PHI1Paper.LossGrowth

@[expose] public section

namespace PhiMeans.ChoiceFree

open Set BracketedReal

set_option autoImplicit false

local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
local notation "Accuracy" => {δ : Q // 0 < δ}

private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

/-- Witnessed unbounded unit growth on rational inputs. -/
def HasCutUnboundedRationalUnitGrowth (φ : C → C) : Prop :=
  ∀ k : Q, 0 < k → ∃ t : Q, 0 ≤ t ∧
    q k * (φ 1 + φ (q t)) ≤ φ (q (t+1))


/-- A rational unit-increment bound extends to every nonnegative cut
argument by arbitrarily narrow rational bracketing from above. -/
theorem cutUnitGrowthBound_of_rationals {φ : C → C} {k : Q} (hk : 0 ≤ k)
    (hmon : ∀ a b, 0 ≤ a → a ≤ b → φ a ≤ φ b)
    (hLip : HasCutNonnegativeLocalLipschitz φ)
    (hRat : ∀ t : Q, 0 ≤ t → φ (q (t+1)) ≤ q k * (φ 1 + φ (q t))) :
    ∀ x : C, 0 ≤ x → φ (x+1) ≤ q k * (φ 1 + φ x) := by
  intro x hx
  have hOne : (0 : C) ≤ 1 := ofBase_le_iff.mpr (by decide)
  obtain ⟨K, hK, hLocal⟩ := hLip (x+1) (BracketedReal.add_nonneg hx hOne)
  have hk₀ : (0 : C) ≤ q k := ofBase_le_iff.mpr hk
  apply le_of_forall_le_add_ofBase
  intro ε hε
  obtain ⟨η, hη, hsmall⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance (q k*K) hε
  let ρ := min η 1
  have hρ : 0 < ρ := lt_min hη (by decide)
  obtain ⟨l, u, hl, hu, hlu⟩ := x.bracket hρ
  have hLower := ofBase_le_of_lower hl
  have hUpper := le_ofBase_of_not_lower hu
  have hu₀ : 0 ≤ u := ofBase_le_iff.mp (hx.trans hUpper)
  have huρ : q u ≤ x + q ρ := by
    have h : u ≤ l+ρ := calc
      _ = (u-l)+l := by ring
      _ ≤ ρ+l := _root_.add_le_add hlu.le le_rfl
      _ = _ := _root_.add_comm _ _
    exact (ofBase_le_iff.mpr h).trans ((ofBase_add _ _).trans_le
      (BracketedReal.add_le_add hLower le_rfl))
  have hu₁ : q u ≤ x+1 := huρ.trans (BracketedReal.add_le_add le_rfl (ofBase_le_iff.mpr
    (min_le_right η 1)))
  have hρ₀ : (0 : C) ≤ q ρ := ofBase_le_iff.mpr hρ.le
  have hDist : cutDistanceData.dist (q u) x ≤ q ρ :=
    (cutDistanceData_dist_le_iff hρ₀).mpr ⟨huρ, hUpper.trans (le_add_of_nonneg_right hρ₀)⟩
  have hφ := (hLocal _ _ (ofBase_le_iff.mpr hu₀) hu₁ hx (le_add_of_nonneg_right hOne)).trans
    (cut_mul_le_mul_left hDist hK)
  have hφUpper := ((cutDistanceData_dist_le_iff (mul_nonneg hK hρ₀)).mp hφ).1
  have hρBudget : (q k*K)*q ρ ≤ q ε := by
    have h := (ofBase_le_iff.mpr (min_le_left η 1) : q ρ ≤ q η)
    exact (cut_mul_le_mul_left h (mul_nonneg hk₀ hK)).trans
      ((cut_mul_le_mul_right (le_cutAbs _) (ofBase_le_iff.mpr hη.le)).trans hsmall)
  have hxUpper : x+1 ≤ q (u+1) := by
    rw [ofBase_add]
    exact BracketedReal.add_le_add hUpper le_rfl
  calc
    _ ≤ φ (q (u+1)) := hmon _ _ (BracketedReal.add_nonneg hx hOne) hxUpper
    _ ≤ q k * (φ 1 + φ (q u)) := hRat u hu₀
    _ ≤ q k * (φ 1 + (φ x + K*q ρ)) :=
      cut_mul_le_mul_left (BracketedReal.add_le_add le_rfl hφUpper) hk₀
    _ = q k * (φ 1 + φ x) + (q k*K)*q ρ := by ring
    _ ≤ _ := BracketedReal.add_le_add le_rfl hρBudget


variable {X : Type*}

/-- The rational restriction of a unit-speed metric ray. -/
def IsCutUnitRationalRay (d : DistanceData C X) (ray : {t : Q // 0 ≤ t} → X) : Prop :=
  ∀ s t, s.1 ≤ t.1 → d.dist (ray s) (ray t) = q (t.1-s.1)

/-- The nonnegative rational half-line is a unit ray in the constructive real line. -/
theorem cutRealUnitRationalRay :
    IsCutUnitRationalRay (cutDistanceData : DistanceData C C) (fun t => q t.1) := by
  intro s t hst
  have hd : (0 : C) ≤ q (t.1-s.1) := ofBase_le_iff.mpr (sub_nonneg.mpr hst)
  rw [cutDistanceData.symmetric]
  change cutAbs (q t.1-q s.1) = q (t.1-s.1)
  have he : q t.1-q s.1 = q (t.1-s.1) := by
    rw [sub_eq_add_neg, ← ofBase_neg, ← ofBase_add]
    rfl
  rw [he, cutAbs, posPart_of_nonneg hd, posPart_of_nonpos (neg_nonpos.mpr hd), BracketedReal.add_zero]


end PhiMeans.ChoiceFree
