module

public import PHI1Paper.CenteredVaryingLosses
public import PHI1Paper.LossClassAlgebra
public import PHI1Paper.IncrementExamples

@[expose] public section

/-! # Explicit convergent loss sequences and elementary example tools -/
namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal PHI1ACFree.CompactAnalysis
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

theorem example_nat_nonnegative (n : ℕ) : (0 : C) ≤ q (n : Q) := by
  apply ofBase_le_iff.mpr
  induction n with
  | zero => rw [Nat.cast_zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    exact _root_.add_nonneg ih ConstructiveRational.zero_lt_fraction_one.le

theorem example_natCast_mono : Monotone (fun n : ℕ => (n : Q)) := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step k _ ih =>
    apply ih.trans
    change (k : Q) ≤ (Nat.succ k : Q)
    rw [Nat.cast_succ]
    exact le_add_of_nonneg_right ConstructiveRational.zero_lt_fraction_one.le

theorem example_exists_nat_bound (a : C) : ∃ n : ℕ, a ≤ q (n : Q) := by
  obtain ⟨b,_,hab⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge a
  obtain ⟨n,hn⟩ := Archimedean.arch b ConstructiveRational.zero_lt_fraction_one
  change b ≤ n • (1 : Q) at hn
  exact ⟨n,hab.trans (ofBase_le_iff.mpr (by simpa only [nsmul_one] using hn))⟩

theorem example_reciprocal_le_one (n : ℕ) : natReciprocal n ≤ (1 : Q) := by
  have hOne : (1 : Q) ≤ ((n+1 : ℕ) : Q) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact le_add_of_nonneg_left (ofBase_le_iff.mp (example_nat_nonnegative n))
  have H := mul_le_mul_of_nonneg_left hOne (natReciprocal_pos n).le
  rwa [mul_one,natReciprocal_mul_cast] at H

/-- A specified convergent sequence together with its limit is compact.
Only a finite prefix is covered after one neighborhood of the limit is used. -/
theorem lossSequence_with_limit_compact (u : ℕ → C → C) (φ : C → C)
    (hConverges : LossWindowConverges u φ) :
    HasLossOpenSubcovers.{u} (insert φ (Set.range u)) := by
  intro I U hOpen hCover
  obtain ⟨i₀,hi₀⟩ := hCover φ (mem_insert φ _)
  obtain ⟨B,hB,r,hr,hNear⟩ := hOpen i₀ φ (mem_insert φ _) hi₀
  obtain ⟨N,hN⟩ := hConverges B hB r hr
  have hFinite : ∀ n : ℕ, ∃ L : List I, ∀ k, k < n → ∃ i ∈ L, u k ∈ U i := by
    intro n
    induction n with
    | zero => exact ⟨[],fun k hk => (Nat.not_lt_zero k hk).elim⟩
    | succ n ih =>
      obtain ⟨L,hL⟩ := ih
      obtain ⟨i,hi⟩ := hCover (u n) (mem_insert_of_mem _ ⟨n,rfl⟩)
      refine ⟨i::L,fun k hk => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hkn | rfl
      · obtain ⟨j,hj,hU⟩ := hL k hkn
        exact ⟨j,List.mem_cons_of_mem _ hj,hU⟩
      · exact ⟨i,List.mem_cons_self,hi⟩
  obtain ⟨L,hL⟩ := hFinite N
  refine ⟨i₀::L,?_⟩
  intro θ hθ
  rcases mem_insert_iff.mp hθ with rfl | ⟨n,rfl⟩
  · exact ⟨i₀,List.mem_cons_self,hi₀⟩
  · by_cases hn : n < N
    · obtain ⟨i,hi,hU⟩ := hL n hn
      exact ⟨i,List.mem_cons_of_mem _ hi,hU⟩
    · exact ⟨i₀,List.mem_cons_self,hNear (u n) (mem_insert_of_mem _ ⟨n,rfl⟩)
        (hN n (Nat.le_of_not_gt hn))⟩

theorem finiteGrowthLoss_of_bounded_unit_increment {φ : C → C}
    (hφ : AdmissibleLoss φ) {M : C} (hM : 0 ≤ M)
    (hInc : ∀ t, 0 ≤ t → φ (t+1)-φ t ≤ M) : FiniteGrowthLoss φ := by
  let c := cutRatio M (φ 1) hφ.positiveAtOne
  have hc : 0 ≤ c := mul_nonneg hM (reciprocalPositive_hasPositiveLowerBound hφ.positiveAtOne).nonneg
  have hcMul : c*φ 1 = M := cutRatio_mul_cancel _ _ hφ.positiveAtOne
  refine ⟨hφ,⟨1+c,le_add_of_nonneg_right hc,fun t ht => ?_⟩⟩
  have hOne : 0 ≤ φ 1 := hφ.positiveAtOne.nonneg
  calc
    φ (t+1) ≤ φ t+M := (sub_le_iff_le_add.mp (hInc t ht)).trans_eq (_root_.add_comm _ _)
    _ ≤ (φ t+M)+(φ 1+c*φ t) := le_add_of_nonneg_right
      (_root_.add_nonneg hOne (mul_nonneg hc (hφ.nonnegative t ht)))
    _ = (1+c)*(φ t+φ 1) := by rw [← hcMul]; ring

theorem linearLoss_finiteGrowthLoss : FiniteGrowthLoss linearLoss := by
  refine ⟨linearLoss_admissible,⟨1,le_rfl,fun x _ => ?_⟩⟩
  change x+1 ≤ 1*(x+1)
  rw [one_mul]

theorem example_square_nonnegative (em : ∀ P : Prop, P ∨ ¬ P) (t : C) : 0 ≤ t*t := by
  rcases cut_le_total_of_em em 0 t with h | h
  · exact mul_nonneg h h
  · exact (mul_nonneg (neg_nonneg.mpr h) (neg_nonneg.mpr h)).trans_eq (by ring)

theorem squaredLoss_finiteGrowthLoss (em : ∀ P : Prop, P ∨ ¬ P) : FiniteGrowthLoss squaredLoss := by
  have h1 : (0 : C) ≤ 1 := ofBase_le_iff.mpr ConstructiveRational.zero_lt_fraction_one.le
  refine ⟨squaredLoss_admissible,⟨1+1,le_add_of_nonneg_right h1,fun x _ => ?_⟩⟩
  change (x+1)*(x+1) ≤ (1+1)*(x*x+1*1)
  exact (le_add_of_nonneg_right (example_square_nonnegative em (x-1))).trans_eq (by ring)

end PhiMeans.ChoiceFree.PHI1
