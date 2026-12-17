module

public import PHI1Paper.Native.ChoiceFreeCutRelationalSimple
public import PHI1Paper.Native.ChoiceFreeCutThresholdApproximation
@[expose] public section

/-! # Finite-measure L¹ representations from measurable thresholds alone

Candidate source; not kernel checked. Quantized cells are defined by predicates;
pointwise membership is never decided into a data-valued `Decidable` instance.
-/
namespace PhiMeans.ChoiceFree
open Set BracketedReal FiniteMeasurablePartition

local notation "C" => CutReal
local notation "Q" => ConstructiveRational
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h

variable {X : Type*} [MeasurableSpace X]

/-- Only a measurability proposition, not a threshold-decision function. -/
def HasMeasurableCutThresholds (f : X → C) : Prop :=
  ∀ a : Q, MeasurableSet {x | ofBase a ≤ f x}

namespace HasMeasurableCutThresholds

variable {f : X → C}

private theorem natCast_nonneg (n : ℕ) : (0 : Q) ≤ n := by
  induction n with
  | zero => rw [Nat.cast_zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    exact _root_.add_nonneg ih ConstructiveRational.zero_lt_fraction_one.le

private theorem natCast_mono {n m : ℕ} (h : n ≤ m) : (n : Q) ≤ m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.cast_add]
  exact le_add_of_nonneg_right (natCast_nonneg k)

private def grid (δ : Q) (i : ℕ) : C := ofBase ((i : Q)*δ)

private theorem grid_mono {δ : Q} (hδ : 0 ≤ δ) {i j : ℕ} (hij : i ≤ j) :
    grid δ i ≤ grid δ j :=
  ofBase_le_iff.mpr (mul_le_mul_of_nonneg_right (natCast_mono hij) hδ)

private theorem grid_zero (δ : Q) : grid δ 0 = 0 := by
  simp only [grid,Nat.cast_zero,zero_mul] <;> rfl

private theorem grid_succ (δ : Q) (i : ℕ) : grid δ (i+1) = grid δ i + ofBase δ := by
  simp only [grid,Nat.cast_succ,add_mul,one_mul,ofBase_add]

private def gridCell (f : X → C) (δ : Q) (m : ℕ) (i : ℕ) : Set X :=
  {x | grid δ i ≤ f x ∧ (i = m ∨ ¬ grid δ (i+1) ≤ f x)}

private theorem gridCell_covers (em : ∀ P : Prop, P ∨ ¬ P)
    (hn : ∀ x, 0 ≤ f x) (δ : Q) (x : X) (m : ℕ) :
    ∃ i : ℕ, i ≤ m ∧ x ∈ gridCell f δ m i := by
  induction m with
  | zero => exact ⟨0,le_rfl,by
      change grid δ 0 ≤ f x ∧ (0 = 0 ∨ ¬ grid δ 1 ≤ f x)
      rw [grid_zero]
      exact ⟨hn x,Or.inl rfl⟩⟩
  | succ m ih =>
    rcases em (grid δ (m+1) ≤ f x) with hh | hh
    · exact ⟨m+1,le_rfl,hh,Or.inl rfl⟩
    · obtain ⟨i,hi,hl,hu⟩ := ih
      refine ⟨i,hi.trans (Nat.le_succ m),hl,Or.inr ?_⟩
      rcases hu with he | he
      · rw [he]
        exact hh
      · exact he

private theorem gridCell_disjoint {δ : Q} (hδ : 0 ≤ δ) {m i j : ℕ}
    (hi : i ≤ m) (hj : j ≤ m) (hij : i < j) (x : X)
    (hx : x ∈ gridCell f δ m i) (hy : x ∈ gridCell f δ m j) : False := by
  rcases hx.2 with he | he
  · have hji : j ≤ i := by rw [he]; exact hj
    exact (Nat.not_lt_of_ge hji) hij
  · exact he ((grid_mono hδ (Nat.succ_le_of_lt hij)).trans hy.1)

theorem gridCell_measurable (em : ∀ P : Prop, P ∨ ¬ P)
    (hm : HasMeasurableCutThresholds f)
    (δ : Q) (m i : ℕ) : MeasurableSet (gridCell f δ m i) := by
  let E : Set X := {x | grid δ i ≤ f x}
  let F : Set X := {x | grid δ (i+1) ≤ f x}
  have hE : MeasurableSet E := hm _
  have hF : MeasurableSet F := hm _
  by_cases h : i = m
  · have he : gridCell f δ m i = E := by
      apply Set.ext
      intro x
      exact ⟨fun hx => hx.1,fun hx => ⟨hx,Or.inl h⟩⟩
    rw [he]
    exact hE
  · have he : gridCell f δ m i = E ∩ Fᶜ := by
      apply Set.ext
      intro x
      exact ⟨fun hx => ⟨hx.1,hx.2.resolve_left h⟩,fun hx => ⟨hx.1,Or.inr hx.2⟩⟩
    rw [he]
    exact measurableSet_inter_of_stable hE hF.compl
      (fun x hh => by rcases em (x ∈ E) with hx | hx; exact hx; exact (hh hx).elim)
      (fun _ hh hx => hh (fun hn => hn hx))

/-- The lower-step partition with a saturating last cell. -/
def relationalStaircase (em : ∀ P : Prop, P ∨ ¬ P)
    (hm : HasMeasurableCutThresholds f) (hn : ∀ x, 0 ≤ f x)
    (δ : Q) (hδ : 0 ≤ δ) (m : ℕ) : CutSimpleFunction X :=
  CutSimpleFunction.ofRelationalPartition
    (n := m+1)
    { cell := fun i => gridCell f δ m i.val
      measurable_cell := fun i => gridCell_measurable em hm δ m i.val
      disjoint_cells := by
        intro i j hij x hx hy
        have hnij : i.val ≠ j.val := fun he => hij (Fin.ext he)
        rcases lt_or_gt_of_ne hnij with hh | hh
        · exact gridCell_disjoint hδ (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) hh x hx hy
        · exact gridCell_disjoint hδ (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ i.isLt) hh x hy hx
      covers := by
        intro x
        obtain ⟨i,hi,hx⟩ := gridCell_covers em hn δ x m
        exact ⟨⟨i,Nat.lt_succ_of_le hi⟩,hx⟩ }
    (fun i => grid δ i.val)
    (fun i x hh => by
      rcases em (x ∈ gridCell f δ m i.val) with hx | hx
      · exact hx
      · exact (hh hx).elim)

theorem relationalStaircase_bounds (em : ∀ P : Prop, P ∨ ¬ P)
    (hm : HasMeasurableCutThresholds f) (hn : ∀ x, 0 ≤ f x)
    (δ : Q) (hδ : 0 ≤ δ) (m : ℕ) (x : X) (hTop : f x ≤ grid δ m) :
    let s := (relationalStaircase em hm hn δ hδ m).toFun x
    s ≤ f x ∧ f x ≤ s + ofBase δ := by
  dsimp only
  let S := relationalStaircase em hm hn δ hδ m
  obtain ⟨i,hi⟩ := S.partition.covers x
  have he : S.toFun x = grid δ i.val := S.represents i x hi
  change grid δ i.val ≤ f x ∧ (i.val = m ∨ ¬ grid δ (i.val+1) ≤ f x) at hi
  change S.toFun x ≤ f x ∧ f x ≤ S.toFun x + ofBase δ
  rw [he]
  refine ⟨hi.1,?_⟩
  rcases hi.2 with ht | ht
  · rw [ht]
    exact hTop.trans (le_add_of_nonneg_right (ofBase_le_iff.mpr hδ))
  · rw [← grid_succ]
    exact FiniteMeasurablePartition.cut_le_of_not_ge ht

private theorem grid_height (n : ℕ) :
    grid (natReciprocal n) ((n+1)*(n+1)) = ofBase (((n+1 : ℕ) : Q)) := by
  rw [grid,Nat.cast_mul,mul_assoc,mul_comm _ (natReciprocal n),natReciprocal_mul_cast,mul_one]

private theorem exists_height_ge (b : C) : ∃ n : ℕ, b ≤ ofBase (((n+1 : ℕ) : Q)) := by
  obtain ⟨B,hB,hb⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge b
  obtain ⟨n,hn⟩ := Archimedean.arch B ConstructiveRational.zero_lt_fraction_one
  rw [nsmul_eq_mul] at hn
  change B ≤ (n : Q)*1 at hn
  rw [mul_one] at hn
  exact ⟨n,hb.trans (ofBase_le_iff.mpr (hn.trans (natCast_mono (Nat.le_succ n))))⟩

/-- A canonical uniform approximation to a bounded nonnegative threshold-measurable observable. -/
def uniformOfBounded (em : ∀ P : Prop, P ∨ ¬ P)
    (hm : HasMeasurableCutThresholds f) (hn : ∀ x, 0 ≤ f x)
    {B : C} (hB : ∀ x, f x ≤ B) : UniformSimpleApproximation f where
  step n := relationalStaircase em hm hn (natReciprocal n) (natReciprocal_pos n).le ((n+1)*(n+1))
  uniform := by
    intro ε hε
    obtain ⟨k,hk⟩ := exists_height_ge B
    obtain ⟨N,hN⟩ := exists_mul_natReciprocal_lt 1 hε
    refine ⟨max k N,fun n hn' x _ => ?_⟩
    have hTop : f x ≤ grid (natReciprocal n) ((n+1)*(n+1)) := by
      rw [grid_height]
      exact (hB x).trans (hk.trans (ofBase_le_iff.mpr (natCast_mono
        (Nat.succ_le_succ ((le_max_left _ _).trans hn')))))
    obtain ⟨hlo,hhi⟩ := relationalStaircase_bounds em hm hn _ (natReciprocal_pos n).le _ x hTop
    have hδ : (0 : C) ≤ ofBase (natReciprocal n) := ofBase_le_iff.mpr (natReciprocal_pos n).le
    have hd := (cutDistanceData_dist_le_iff hδ).mpr
      ⟨hlo.trans (le_add_of_nonneg_right hδ),hhi⟩
    exact hd.trans (ofBase_le_iff.mpr
      (by simpa only [one_mul] using (hN n ((le_max_right _ _).trans hn')).le))

/-- In particular the existing L¹ interface is populated, without threshold decisions. -/
def boundedL1 (em : ∀ P : Prop, P ∨ ¬ P)
    (hm : HasMeasurableCutThresholds f) (μ : CutMeasure X)
    (hn : ∀ x, 0 ≤ f x) {B : C} (hB : ∀ x, f x ≤ B) : SimpleL1Representation μ f :=
  (uniformOfBounded em hm hn hB).toSimpleL1Representation μ

end HasMeasurableCutThresholds
end PhiMeans.ChoiceFree
