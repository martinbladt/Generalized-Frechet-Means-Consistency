module

public import PHI1Paper.Native.ChoiceFreeCutRationalObservation
public import PHI1Paper.Native.ChoiceFreeRationalEnumeration
public import PHI1Paper.Native.ChoiceFreeSquareAverages
@[expose] public section

/-! # Measurable rational arithmetic for sample averages -/

open Set

namespace PhiMeans.ChoiceFree

open BracketedReal

local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
local notation "Accuracy" => {δ : Q // 0 < δ}

private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder

private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private theorem stableOfDecidable {p : Prop} (d : Decidable p) : ¬¬p → p :=
  match d with
  | isTrue hp => fun _ => hp
  | isFalse hn => fun h => (h hn).elim

/-- A rational observable has a measurable fiber at each rational value. -/
def HasMeasurableRationalFibers (f : X → Q) : Prop :=
  ∀ r : Q, MeasurableSet {x | f x = r}

namespace HasMeasurableRationalFibers

variable {f g : X → Q}

/-- Measurable lower threshold sets imply measurability of the exact rational fibers. -/
theorem of_lowerThresholds (h : ∀ r : Q, MeasurableSet {x | r ≤ f x}) :
    HasMeasurableRationalFibers f := by
  intro r
  let G (i : ℕ) : Set X :=
    if r < SquareIndexing.rationalAt i then {x | SquareIndexing.rationalAt i ≤ f x} else ∅
  have hG (i : ℕ) : MeasurableSet (G i) := by
    unfold G
    split
    · exact h _
    · exact MeasurableSet.empty
  have hlt : {x | r < f x} = ⋃ i, G i := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := SquareIndexing.rationalAt_surjective (f x)
      change r < f x at hx
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      simp only [G, hi, if_pos hx, Set.mem_setOf_eq, le_rfl]
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      by_cases hri : r < SquareIndexing.rationalAt i
      · exact hri.trans_le (by simpa only [G, if_pos hri, Set.mem_setOf_eq] using hi)
      · simp only [G, if_neg hri, Set.mem_empty_iff_false] at hi
  have he : {x | f x = r} = {x | r ≤ f x} \ {x | r < f x} := by
    apply Set.ext
    intro x
    exact ⟨fun hx => ⟨hx.ge, fun hlt => (ne_of_gt hlt) hx⟩,
      fun hx => le_antisymm (le_of_not_gt hx.2) hx.1⟩
  rw [he]
  refine measurableSet_diff_of_stable ?_ (h r) (fun x => stableOfDecidable (inferInstanceAs (Decidable (r ≤ f x))))
  rw [hlt]
  exact MeasurableSpace.measurableSet_iUnion _ _ hG

/-- Pull a decidable predicate on the rational range back to a measurable event. -/
theorem preimage (hf : HasMeasurableRationalFibers f) (p : Q → Prop) [DecidablePred p] :
    MeasurableSet {x | p (f x)} := by
  let G (i : ℕ) : Set X :=
    if p (SquareIndexing.rationalAt i) then {x | f x = SquareIndexing.rationalAt i} else ∅
  have hG (i : ℕ) : MeasurableSet (G i) := by
    unfold G
    split
    · exact hf _
    · exact MeasurableSet.empty
  have he : {x | p (f x)} = ⋃ i, G i := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := SquareIndexing.rationalAt_surjective (f x)
      change p (f x) at hx
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      simp only [G, hi, if_pos hx, Set.mem_setOf_eq]
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      by_cases hp : p (SquareIndexing.rationalAt i)
      · have hx : f x = SquareIndexing.rationalAt i := by
          simpa only [G, if_pos hp, Set.mem_setOf_eq] using hi
        change p (f x)
        exact hx.symm ▸ hp
      · simp only [G, if_neg hp, Set.mem_empty_iff_false] at hi
  rw [he]
  exact MeasurableSpace.measurableSet_iUnion _ _ hG

/-- A numerical function of one rational value has measurable fibers. -/
theorem map (hf : HasMeasurableRationalFibers f) (u : Q → Q) :
    HasMeasurableRationalFibers (fun x => u (f x)) :=
  fun r => hf.preimage (fun a => u a = r)

/-- A numerical function of two rational values has measurable fibers. -/
theorem map₂ (hf : HasMeasurableRationalFibers f) (hg : HasMeasurableRationalFibers g)
    (u : Q → Q → Q) : HasMeasurableRationalFibers (fun x => u (f x) (g x)) := by
  intro r
  let pair := SquareIndexing.productAt SquareIndexing.rationalAt SquareIndexing.rationalAt
  let G (i : ℕ) : Set X :=
    if u (pair i).1 (pair i).2 = r then {x | f x = (pair i).1} ∩ {x | g x = (pair i).2} else ∅
  have hG (i : ℕ) : MeasurableSet (G i) := by
    unfold G
    split
    · exact FiniteMeasurablePartition.measurableSet_inter_of_stable (hf _) (hg _)
        (fun x => stableOfDecidable (inferInstanceAs (Decidable (f x = (pair i).1))))
        (fun x => stableOfDecidable (inferInstanceAs (Decidable (g x = (pair i).2))))
    · exact MeasurableSet.empty
  have he : {x | u (f x) (g x) = r} = ⋃ i, G i := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := SquareIndexing.productAt_surjective
        SquareIndexing.rationalAt_surjective SquareIndexing.rationalAt_surjective (f x, g x)
      change pair i = (f x, g x) at hi
      change u (f x) (g x) = r at hx
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      simp only [G, hi, if_pos hx, mem_inter_iff, Set.mem_setOf_eq, and_self]
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      by_cases hgold : u (pair i).1 (pair i).2 = r
      · have hh : f x = (pair i).1 ∧ g x = (pair i).2 := by
          simpa only [G, if_pos hgold, mem_inter_iff, Set.mem_setOf_eq] using hi
        exact (congrArg₂ u hh.1 hh.2).trans hgold
      · simp only [G, if_neg hgold, Set.mem_empty_iff_false] at hi
  rw [he]
  exact MeasurableSpace.measurableSet_iUnion _ _ hG

/-- The sum of a finite prefix of rational observables has measurable fibers. -/
theorem partialSum (a : ℕ → X → Q) (ha : ∀ i, HasMeasurableRationalFibers (a i)) (n : ℕ) :
    HasMeasurableRationalFibers (fun x => PhiMeans.ChoiceFree.partialSum (fun i => a i x) n) := by
  induction n with
  | zero =>
    intro r
    by_cases hr : (0 : Q) = r
    · have he : {x : X | (0 : Q) = r} = univ :=
        Set.ext fun _ => ⟨fun _ => trivial, fun _ => hr⟩
      change MeasurableSet {x : X | (0 : Q) = r}
      rw [he]
      exact measurableSet_univ
    · have he : {x : X | (0 : Q) = r} = ∅ :=
        Set.ext fun _ => ⟨fun h => (hr h).elim, fun h => h.elim⟩
      change MeasurableSet {x : X | (0 : Q) = r}
      rw [he]
      exact MeasurableSet.empty
  | succ n ih => exact ih.map₂ (ha n) (· + ·)

end HasMeasurableRationalFibers

namespace CutRationalLowerPresentation

/-- Rational lower presentations pull back along a measurable observation map. -/
def pullback {f : Y → C} (P : CutRationalLowerPresentation f) {T : X → Y} (hT : Measurable T) :
    CutRationalLowerPresentation (fun ω => f (T ω)) where
  estimate δ ω := P.estimate δ (T ω)
  measurable δ a := hT (P.measurable δ a)
  nonnegative δ ω := P.nonnegative δ (T ω)
  below δ ω := P.below δ (T ω)
  above δ ω := P.above δ (T ω)

/-- A bounded observable with rational lower presentations has an integrable
representation under any finite cut measure. -/
def boundedL1 {μ : CutMeasure X} {f : X → C} (P : CutRationalLowerPresentation f)
    {B : C} (hB : ∀ x, f x ≤ B) : SimpleL1Representation μ f :=
  P.dominatedL1 ((UniformSimpleApproximation.const (X := X) B).toSimpleL1Representation μ) hB

private theorem partialSum_bounds {f : ℕ → X → C} (P : ∀ i, CutRationalLowerPresentation (f i))
    (δ : Accuracy) (x : X) (n : ℕ) :
    let a := partialSum (fun i => (P i).estimate δ x) n
    q a ≤ partialSum (fun i => f i x) n ∧
      partialSum (fun i => f i x) n ≤ q (a + (n : Q) * δ.1) := by
  induction n with
  | zero =>
    change q 0 ≤ (0 : C) ∧ (0 : C) ≤ q (0 + ((0 : ℕ) : Q) * δ.1)
    rw [Nat.cast_zero, zero_mul, _root_.zero_add]
    exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · rw [partialSum, partialSum, ofBase_add]
      exact BracketedReal.add_le_add ih.1 ((P n).below δ x)
    · rw [partialSum, partialSum]
      refine (BracketedReal.add_le_add ih.2 ((P n).above δ x)).trans_eq ?_
      rw [← ofBase_add]
      congr 1
      rw [Nat.cast_succ, add_mul, one_mul]
      ac_rfl

private theorem scale_average (n : ℕ) (hn : 0 < n) :
    fieldInverse (n : Q) * (n : Q) = 1 ∧ 0 ≤ fieldInverse (n : Q) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact ⟨natReciprocal_mul_cast m, (natReciprocal_pos m).le⟩

/-- A nonempty average of a constant sequence equals that constant. -/
theorem _root_.PhiMeans.ChoiceFree.cutAverage_const_of_pos (c : C) {n : ℕ} (hn : 0 < n) :
    cutAverage (fun _ => c) n = c := by
  have hp (m : ℕ) : partialSum (fun _ => c) m = q (m : Q) * c := by
    induction m with
    | zero => rw [partialSum, Nat.cast_zero]; exact (zero_mul c).symm
    | succ m ih =>
      rw [partialSum, ih, Nat.cast_succ, ofBase_add, add_mul]
      exact congrArg (fun z : C => q (m : Q) * c + z) (one_mul c).symm
  rw [cutAverage, hp]
  calc
    _ = (q (fieldInverse (n : Q)) * q (n : Q)) * c := by ac_rfl
    _ = c := by rw [← ofBase_mul, (scale_average n hn).1]; exact one_mul c

/-- Construct the lower rational approximation of an average from the
individual rational sample approximations at the same accuracy. -/
def average {f : ℕ → X → C} (P : ∀ i, CutRationalLowerPresentation (f i)) (n : ℕ) :
    CutRationalLowerPresentation (fun x => cutAverage (fun i => f i x) n) where
  estimate δ x := partialSum (fun i => (P i).estimate δ x) n * fieldInverse (n : Q)
  measurable δ a := by
    have H := HasMeasurableRationalFibers.partialSum (fun i => (P i).estimate δ)
      (fun i => HasMeasurableRationalFibers.of_lowerThresholds ((P i).measurable δ)) n
    exact (H.map (fun b => b * fieldInverse (n : Q))).preimage (fun b => a ≤ b)
  nonnegative δ x := by
    have hsum (m : ℕ) : 0 ≤ partialSum (fun i => (P i).estimate δ x) m := by
      induction m with
      | zero => exact le_rfl
      | succ m ih => exact _root_.add_nonneg ih ((P m).nonnegative δ x)
    cases n with
    | zero => simp only [partialSum, zero_mul, le_rfl]
    | succ m => exact mul_nonneg (hsum _) (scale_average _ (Nat.succ_pos m)).2
  below δ x := by
    cases n with
    | zero =>
      simp only [cutAverage, partialSum, zero_mul]
      exact BracketedReal.le_refl _
    | succ m =>
      rw [ofBase_mul]
      exact mul_le_mul_of_nonneg_right (partialSum_bounds P δ x (m + 1)).1
        (ofBase_le_iff.mpr (scale_average _ (Nat.succ_pos m)).2)
  above δ x := by
    cases n with
    | zero =>
      simp only [cutAverage, partialSum, zero_mul, _root_.zero_add]
      exact ofBase_le_iff.mpr δ.2.le
    | succ m =>
      let n := m + 1
      let a := partialSum (fun i => (P i).estimate δ x) n
      let b := fieldInverse (n : Q)
      change partialSum (fun i => f i x) n * q b ≤ q (a * b + δ.1)
      obtain ⟨hcancel, hb⟩ := scale_average n (Nat.succ_pos m)
      calc
        _ ≤ q (a + (n : Q) * δ.1) * q b :=
          mul_le_mul_of_nonneg_right (partialSum_bounds P δ x n).2 (ofBase_le_iff.mpr hb)
        _ = _ := by
          rw [← ofBase_mul]
          congr 1
          rw [add_mul, mul_right_comm (n : Q), mul_comm (n : Q), hcancel, one_mul]

private local instance (priority := 2000) : AddLeftReflectLE C where
  le_of_add_le_add_left {a x y} h := calc
    x = (-a) + (a + x) := by abel
    _ ≤ (-a) + (a + y) := BracketedReal.add_le_add (BracketedReal.le_refl _) h
    _ = y := by abel

private local instance (priority := 2000) : AddRightReflectLE C where
  le_of_add_le_add_right {a x y} h := calc
    x = (x + a) + (-a) := by abel
    _ ≤ (y + a) + (-a) := BracketedReal.add_le_add h (BracketedReal.le_refl _)
    _ = y := by abel

theorem ofBase_sub (a b : Q) : q (a - b) = q a - q b := by
  rw [sub_eq_add_neg, ofBase_add, ofBase_neg, sub_eq_add_neg]

/-- Exact embedded rational threshold events are measurable from the
rational lower tests at arbitrarily small precision. -/
theorem measurable_exactThreshold {f : X → C} (P : CutRationalLowerPresentation f) (r : Q) :
    MeasurableSet {x | q r ≤ f x} := by
  let δ (n : ℕ) : Accuracy := ⟨natReciprocal n, natReciprocal_pos n⟩
  let E (n : ℕ) : Set X := {x | r - (δ n).1 ≤ P.estimate (δ n) x}
  have hE (n : ℕ) : MeasurableSet (E n) := P.measurable _ _
  have he : {x | q r ≤ f x} = (⋃ n, (E n)ᶜ)ᶜ := by
    apply Set.ext
    intro x
    constructor
    · intro hx h
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
      apply hn
      change r - (δ n).1 ≤ P.estimate (δ n) x
      exact sub_le_iff_le_add.mpr (ofBase_le_iff.mp (hx.trans (P.above (δ n) x)))
    · intro hx
      change q r ≤ f x
      apply le_of_forall_le_add_ofBase
      intro ε hε
      obtain ⟨n, hn⟩ := exists_mul_natReciprocal_lt 1 hε
      have hδε : (δ n).1 ≤ ε := (one_mul (natReciprocal n)).symm.le.trans (hn n le_rfl).le
      have hnE : x ∈ E n := by
        by_cases H : r - (δ n).1 ≤ P.estimate (δ n) x
        · exact H
        · exact (hx (Set.mem_iUnion.mpr ⟨n, H⟩)).elim
      have h₀ : q (r - (δ n).1) ≤ f x := (ofBase_le_iff.mpr hnE).trans (P.below (δ n) x)
      calc
        q r = q (r - (δ n).1) + q (δ n).1 := by rw [← ofBase_add, sub_add_cancel]
        _ ≤ f x + q ε := BracketedReal.add_le_add h₀ (ofBase_le_iff.mpr hδε)
  rw [he]
  have hU : MeasurableSet (⋃ n, (E n)ᶜ) :=
    MeasurableSpace.measurableSet_iUnion _ _ (fun n => (hE n).compl)
  exact hU.compl

private def halfAccuracy (ε : Accuracy) : Accuracy :=
  ⟨ε.1 * natReciprocal 1, mul_pos ε.2 (natReciprocal_pos 1)⟩

private theorem halfAccuracy_sum (ε : Accuracy) :
    (halfAccuracy ε).1 + (halfAccuracy ε).1 = ε.1 := by
  change ε.1 * natReciprocal 1 + ε.1 * natReciprocal 1 = ε.1
  rw [← mul_add, show natReciprocal 1 + natReciprocal 1 = 1 by decide, mul_one]

private def absDiffEstimate (a b δ : Q) : Q := max 0 (max (a - (b + δ)) (b - (a + δ)))

/-- Numerical brackets for a fixed center and rational lower presentations
of the observations yield a measurable rational estimate of the absolute deviation. -/
def absSubConst {f : X → C} (P : CutRationalLowerPresentation f) (center : C)
    (lookup : Accuracy → Q)
    (hLookup : ∀ δ, q (lookup δ) ≤ center ∧ center ≤ q (lookup δ + δ.1)) :
    CutRationalLowerPresentation (fun x => cutAbs (f x - center)) := by
  let sample (ε : Accuracy) := P.estimate (halfAccuracy ε)
  let fixed (ε : Accuracy) := lookup (halfAccuracy ε)
  let est (ε : Accuracy) (x : X) := absDiffEstimate (sample ε x) (fixed ε) (halfAccuracy ε).1
  refine ⟨est, ?_, ?_, ?_, ?_⟩
  · intro ε r
    have H := HasMeasurableRationalFibers.of_lowerThresholds (P.measurable (halfAccuracy ε))
    exact (H.map (fun a => absDiffEstimate a (fixed ε) (halfAccuracy ε).1)).preimage (fun v => r ≤ v)
  · intro ε x
    exact le_max_left _ _
  · intro ε x
    let δ := halfAccuracy ε
    let a := sample ε x
    let b := fixed ε
    have hl : q (a - (b + δ.1)) ≤ f x - center := by
      rw [ofBase_sub]
      exact sub_le_sub (P.below δ x) (hLookup δ).2
    have hr : q (b - (a + δ.1)) ≤ center - f x := by
      rw [ofBase_sub]
      exact sub_le_sub (hLookup δ).1 (P.above δ x)
    change q (absDiffEstimate a b δ.1) ≤ cutAbs (f x - center)
    rw [absDiffEstimate, ← sup_ofBase, ← sup_ofBase]
    exact sup_le (cutAbs_nonneg _) (sup_le (hl.trans (le_cutAbs _))
      (hr.trans ((le_cutAbs (center - f x)).trans_eq (by rw [← neg_sub, cutAbs_neg]))))
  · intro ε x
    let δ := halfAccuracy ε
    let a := sample ε x
    let b := fixed ε
    let c := absDiffEstimate a b δ.1
    have ha : a - (b + δ.1) ≤ c := (le_max_left _ _).trans (le_max_right _ _)
    have hb : b - (a + δ.1) ≤ c := (le_max_right _ _).trans (le_max_right _ _)
    have hc : (0 : C) ≤ q (c + ε.1) :=
      ofBase_le_iff.mpr (_root_.add_nonneg (le_max_left _ _) ε.2.le)
    change cutAbs (f x - center) ≤ q (c + ε.1)
    rw [cutAbs_le_iff hc, neg_sub]
    constructor
    · calc
        f x - center ≤ q (a + δ.1) - q b := sub_le_sub (P.above δ x) (hLookup δ).1
        _ = q ((a - (b + δ.1)) + ε.1) := by rw [← ofBase_sub, ← halfAccuracy_sum ε]; congr 1; abel
        _ ≤ q (c + ε.1) := ofBase_le_iff.mpr (_root_.add_le_add ha le_rfl)
    · calc
        center - f x ≤ q (b + δ.1) - q a := sub_le_sub (hLookup δ).2 (P.below δ x)
        _ = q ((b - (a + δ.1)) + ε.1) := by rw [← ofBase_sub, ← halfAccuracy_sum ε]; congr 1; abel
        _ ≤ q (c + ε.1) := ofBase_le_iff.mpr (_root_.add_le_add hb le_rfl)

end CutRationalLowerPresentation

end PhiMeans.ChoiceFree
