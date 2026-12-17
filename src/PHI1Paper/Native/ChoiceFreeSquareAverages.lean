module

public import PHI1ACFree.Native.ChoiceFreeCutNorm
public import PHI1ACFree.Native.ChoiceFreeFiniteMeasure
@[expose] public section

/-! # Interpolation between square sample sizes

Monotonicity of the partial sums permits passage from convergence at square sample sizes
to convergence at all sample sizes for a nonnegative sequence.
-/

namespace PhiMeans.ChoiceFree

open BracketedReal

private local instance (priority := 2000) : IsOrderedRing ConstructiveRational :=
  orderedRingOfStrictLinearOrder

private local instance (priority := 2000) : Nontrivial ConstructiveRational :=
  IsStrictOrderedRing.toNontrivial

private theorem scalarNatCast_nonneg (n : ℕ) : (0 : ConstructiveRational) ≤ n := by
  induction n with
  | zero => rw [Nat.cast_zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    exact _root_.add_nonneg ih zero_le_one

private theorem scalarNatCast_le {m n : ℕ} (hmn : m ≤ n) :
    (m : ConstructiveRational) ≤ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Nat.cast_add]
  exact le_add_of_nonneg_right (scalarNatCast_nonneg k)

private theorem scalarNatCast_lt {m n : ℕ} (hmn : m < n) :
    (m : ConstructiveRational) < n := by
  have h : (m : ConstructiveRational) < (m + 1 : ℕ) := by
    rw [Nat.cast_succ]
    exact lt_add_of_pos_right _ zero_lt_one
  exact h.trans_le (scalarNatCast_le hmn)

private theorem scalarNatCast_pos {n : ℕ} (hn : 0 < n) :
    (0 : ConstructiveRational) < n := by
  simpa only [Nat.cast_zero] using scalarNatCast_lt hn

private local instance (priority := 2000) : CharZero ConstructiveRational where
  cast_injective m n h := by
    rcases Nat.lt_trichotomy m n with hlt | heq | hgt
    · exact ((scalarNatCast_lt hlt).ne h).elim
    · exact heq
    · exact ((scalarNatCast_lt hgt).ne h.symm).elim

private local instance (priority := 2000) : AddLeftReflectLE CutReal where
  le_of_add_le_add_left {a b c} h := by
    have h' := BracketedReal.add_le_add (BracketedReal.le_refl (-a)) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using h'

private local instance (priority := 2000) : AddRightReflectLE CutReal where
  le_of_add_le_add_right {a b c} h := by
    have h' := BracketedReal.add_le_add h (BracketedReal.le_refl (-a))
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using h'

/-- The mean of the first `n` terms, with value zero at `n = 0`. -/
def cutAverage (f : ℕ → CutReal) (n : ℕ) : CutReal :=
  partialSum f n * ofBase (fieldInverse (n : ConstructiveRational))

private theorem ofBase_nonneg {a : ConstructiveRational} (ha : 0 ≤ a) : 0 ≤ ofBase a :=
  ofBase_le_iff.mpr ha

private theorem scaled_le_scaled {x y c : CutReal} (hc : 0 ≤ c) (h : x ≤ y) :
    x * c ≤ y * c := by
  apply sub_nonneg.mp
  rw [← sub_mul, signedMul_eq_mulNonneg (sub_nonneg.mpr h) hc]
  exact mulNonneg_nonneg _ _ _ _

/-- Pointwise order passes to the means of finite prefixes. -/
theorem cutAverage_mono {f g : ℕ → CutReal} (h : ∀ i, f i ≤ g i) (n : ℕ) :
    cutAverage f n ≤ cutAverage g n := by
  have hsum (k : ℕ) : partialSum f k ≤ partialSum g k := by
    induction k with
    | zero => exact BracketedReal.le_refl _
    | succ k ih => exact BracketedReal.add_le_add ih (h k)
  cases n with
  | zero => simp only [cutAverage, partialSum, zero_mul, BracketedReal.le_refl]
  | succ n =>
    apply scaled_le_scaled _ (hsum _)
    apply ofBase_nonneg
    have hpos := fieldRatio_pos (show (0 : ConstructiveRational) < 1 from zero_lt_one)
      (scalarNatCast_pos (Nat.succ_pos n))
    rw [fieldRatio, one_mul] at hpos
    exact hpos.le

private theorem average_normalized (f : ℕ → CutReal) {n : ℕ} (hn : 0 < n) :
    cutAverage f n * ofBase (n : ConstructiveRational) = partialSum f n := by
  have hr : fieldInverse (n : ConstructiveRational) * (n : ConstructiveRational) = 1 := by
    have h := fieldRatio_mul_cancel (1 : ConstructiveRational) (n : ConstructiveRational)
      (scalarNatCast_pos hn).ne'
    rwa [fieldRatio, one_mul] at h
  rw [cutAverage, mul_assoc, ← ofBase_mul, hr]
  exact mul_one _

private theorem average_le_of_total_le (f : ℕ → CutReal) {n : ℕ} (hn : 0 < n) {t : CutReal}
    (h : partialSum f n ≤ t * ofBase (n : ConstructiveRational)) : cutAverage f n ≤ t := by
  have hpos : 0 < fieldInverse (n : ConstructiveRational) := by
    have h := fieldRatio_pos (show (0 : ConstructiveRational) < 1 from zero_lt_one)
      (scalarNatCast_pos hn)
    rwa [fieldRatio, one_mul] at h
  have h' := scaled_le_scaled (c := ofBase (fieldInverse (n : ConstructiveRational)))
    (ofBase_nonneg hpos.le) h
  have hr : (n : ConstructiveRational) * fieldInverse (n : ConstructiveRational) = 1 := by
    rw [mul_comm]
    have hh := fieldRatio_mul_cancel (1 : ConstructiveRational) (n : ConstructiveRational)
      (scalarNatCast_pos hn).ne'
    rwa [fieldRatio, one_mul] at hh
  rwa [mul_assoc, ← ofBase_mul, hr, show ofBase (1 : ConstructiveRational) = (1 : CutReal)
    from rfl, mul_one] at h'

private theorem le_average_of_le_total (f : ℕ → CutReal) {n : ℕ} (hn : 0 < n) {t : CutReal}
    (h : t * ofBase (n : ConstructiveRational) ≤ partialSum f n) : t ≤ cutAverage f n := by
  have hpos : 0 < fieldInverse (n : ConstructiveRational) := by
    have h := fieldRatio_pos (show (0 : ConstructiveRational) < 1 from zero_lt_one)
      (scalarNatCast_pos hn)
    rwa [fieldRatio, one_mul] at h
  have h' := scaled_le_scaled (c := ofBase (fieldInverse (n : ConstructiveRational)))
    (ofBase_nonneg hpos.le) h
  have hr : (n : ConstructiveRational) * fieldInverse (n : ConstructiveRational) = 1 := by
    rw [mul_comm]
    have hh := fieldRatio_mul_cancel (1 : ConstructiveRational) (n : ConstructiveRational)
      (scalarNatCast_pos hn).ne'
    rwa [fieldRatio, one_mul] at hh
  rwa [mul_assoc, ← ofBase_mul, hr, show ofBase (1 : ConstructiveRational) = (1 : CutReal)
    from rfl, mul_one] at h'

private theorem partialSum_mono (f : ℕ → CutReal) (hf : ∀ i, 0 ≤ f i) :
    Monotone (partialSum f) := by
  intro m n h
  induction h with
  | refl => exact BracketedReal.le_refl _
  | @step n _ ih =>
    apply ih.trans
    change partialSum f n ≤ partialSum f n + f n
    simpa only [_root_.add_zero] using
      BracketedReal.add_le_add (BracketedReal.le_refl (partialSum f n)) (hf n)

private theorem exists_square_bracket (n : ℕ) :
    ∃ k : ℕ, k * k ≤ n ∧ n < (k + 1) * (k + 1) := by
  induction n with
  | zero => exact ⟨0, Nat.le_refl _, Nat.zero_lt_one⟩
  | succ n ih =>
    obtain ⟨k, hlo, hhi⟩ := ih
    by_cases h : n + 1 < (k + 1) * (k + 1)
    · exact ⟨k, hlo.trans (Nat.le_succ n), h⟩
    · have heq : n + 1 = (k + 1) * (k + 1) :=
        Nat.le_antisymm hhi (Nat.le_of_not_gt h)
      refine ⟨k + 1, heq.ge, ?_⟩
      rw [heq]
      exact (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self (k + 1)) (Nat.succ_pos k)).trans_le
        (Nat.mul_le_mul_right _ (Nat.le_succ (k + 1)))

private theorem exists_pos_upper (x : CutReal) : ∃ c : ConstructiveRational, 0 < c ∧ x ≤ ofBase c := by
  obtain ⟨_, u, _, hu, _⟩ := x.bracket (show (0 : ConstructiveRational) < 1 from zero_lt_one)
  refine ⟨max 1 u, (show (0 : ConstructiveRational) < 1 from zero_lt_one).trans_le
    (le_max_left _ _), ?_⟩
  exact (le_ofBase_of_not_lower hu).trans (ofBase_le_iff.mpr (le_max_right _ _))

private theorem cutAverage_bounds_between (f : ℕ → CutReal) (hf : ∀ i, 0 ≤ f i)
    {center : CutReal} (hc : 0 ≤ center) {m n p : ℕ} (hm₀ : 0 < m) (hm : m ≤ n) (hp : n ≤ p)
    {η ε M : ConstructiveRational} (hη : 0 < η) (hηε : η + η ≤ ε) (hM : 0 < M)
    (hupper : center + ofBase η ≤ ofBase M)
    (hwindow : M * ((p : ConstructiveRational) - (m : ConstructiveRational)) ≤ η * n)
    (hlavg : center ≤ cutAverage f m + ofBase η)
    (huavg : cutAverage f p ≤ center + ofBase η) :
    cutAverage f n ≤ center + ofBase ε ∧ center ≤ cutAverage f n + ofBase ε := by
  have hn₀ := hm₀.trans_le hm
  have hp₀ := hn₀.trans_le hp
  let q (j : ℕ) := (j : ConstructiveRational)
  have hnq : q m ≤ q n := scalarNatCast_le hm
  have hpq : q n ≤ q p := scalarNatCast_le hp
  have hη₀ : (0 : CutReal) ≤ ofBase η := ofBase_nonneg hη.le
  have hcenter : center ≤ ofBase M :=
    (show center ≤ center + ofBase η by
      simpa only [_root_.add_zero] using BracketedReal.add_le_add (BracketedReal.le_refl center) hη₀
      ).trans hupper
  have hu : partialSum f p ≤ (center + ofBase η) * ofBase (q p) := by
    have h := scaled_le_scaled (c := ofBase (q p))
      (ofBase_nonneg (scalarNatCast_nonneg _)) huavg
    rw [average_normalized f hp₀] at h
    exact h
  have hl : (center - ofBase η) * ofBase (q m) ≤ partialSum f m := by
    have hl_avg : center - ofBase η ≤ cutAverage f m := sub_le_iff_le_add.mpr hlavg
    exact ((scaled_le_scaled (ofBase_nonneg (scalarNatCast_nonneg _)) hl_avg).trans_eq
      (average_normalized f hm₀))
  have low : (center - ofBase ε) * ofBase (q n) ≤ partialSum f n := by
    have hwin : center * ofBase (q n - q m) ≤ ofBase η * ofBase (q n) := by
      calc
        _ ≤ ofBase M * ofBase (q n - q m) :=
          mul_le_mul_of_nonnegative hc (ofBase_nonneg (sub_nonneg.mpr hnq)) hcenter
            (BracketedReal.le_refl _)
        _ ≤ ofBase M * ofBase (q p - q m) :=
          mul_le_mul_of_nonnegative (ofBase_nonneg hM.le) (ofBase_nonneg (sub_nonneg.mpr hnq))
            (BracketedReal.le_refl _) (ofBase_le_iff.mpr (sub_le_sub_right hpq _))
        _ ≤ _ := by rw [← ofBase_mul, ← ofBase_mul]; exact ofBase_le_iff.mpr hwindow
    have hsmall : ofBase η * ofBase (q m) ≤ ofBase η * ofBase (q n) := by
      rw [mul_comm (ofBase η), mul_comm (ofBase η)]
      exact scaled_le_scaled hη₀ (ofBase_le_iff.mpr hnq)
    have hdouble : (ofBase η + ofBase η) * ofBase (q n) ≤ ofBase ε * ofBase (q n) := by
      rw [← ofBase_add]
      exact scaled_le_scaled (ofBase_nonneg (scalarNatCast_nonneg _)) (ofBase_le_iff.mpr hηε)
    have hle : center * ofBase (q n - q m) + ofBase η * ofBase (q m) ≤
        ofBase ε * ofBase (q n) := by
      apply (BracketedReal.add_le_add hwin hsmall).trans
      simpa only [add_mul] using hdouble
    apply (show (center - ofBase ε) * ofBase (q n) ≤
        (center - ofBase η) * ofBase (q m) by
      have h := BracketedReal.add_le_add
        (BracketedReal.le_refl (center * ofBase (q n) - ofBase ε * ofBase (q n) -
          (center * ofBase (q n - q m) + ofBase η * ofBase (q m)))) hle
      rw [show ofBase (q n - q m) = ofBase (q n) - ofBase (q m) from
        by rw [sub_eq_add_neg, ofBase_add, ofBase_neg]; rfl] at h
      convert h using 1 <;> ring).trans
    exact hl.trans (partialSum_mono f hf hm)
  have high : partialSum f n ≤ (center + ofBase ε) * ofBase (q n) := by
    have hwin : (center + ofBase η) * ofBase (q p - q n) ≤ ofBase η * ofBase (q n) := by
      calc
        _ ≤ ofBase M * ofBase (q p - q n) :=
          mul_le_mul_of_nonnegative (BracketedReal.add_nonneg hc hη₀)
            (ofBase_nonneg (sub_nonneg.mpr hpq)) hupper (BracketedReal.le_refl _)
        _ ≤ ofBase M * ofBase (q p - q m) :=
          mul_le_mul_of_nonnegative (ofBase_nonneg hM.le) (ofBase_nonneg (sub_nonneg.mpr hpq))
            (BracketedReal.le_refl _) (ofBase_le_iff.mpr (sub_le_sub_left hnq _))
        _ ≤ _ := by rw [← ofBase_mul, ← ofBase_mul]; exact ofBase_le_iff.mpr hwindow
    refine ((partialSum_mono f hf hp).trans hu).trans ?_
    calc
      (center + ofBase η) * ofBase (q p) =
          (center + ofBase η) * ofBase (q n) +
            (center + ofBase η) * ofBase (q p - q n) := by
        rw [← mul_add, ← ofBase_add, add_sub_cancel]
      _ ≤ (center + ofBase η) * ofBase (q n) + ofBase η * ofBase (q n) :=
        BracketedReal.add_le_add (BracketedReal.le_refl _) hwin
      _ = (center + ofBase (η + η)) * ofBase (q n) := by rw [ofBase_add]; ring
      _ ≤ _ := scaled_le_scaled (ofBase_nonneg (scalarNatCast_nonneg _))
        (BracketedReal.add_le_add (BracketedReal.le_refl _) (ofBase_le_iff.mpr hηε))
  exact ⟨average_le_of_total_le f hn₀ high, sub_le_iff_le_add.mp (le_average_of_le_total f hn₀ low)⟩

/-- Tight bounds at sample sizes bracketing each large index imply convergence
at every index for nonnegative sequences. The relative bracket width can be
chosen small compared with any upper bound on the candidate limit. -/
theorem cutAverage_converges_of_eventual_brackets (f : ℕ → CutReal) (hf : ∀ i, 0 ≤ f i)
    {center : CutReal} (hc : 0 ≤ center)
    (hbrackets : ∀ η M : ConstructiveRational, 0 < η → 0 < M →
      ∃ N : ℕ, ∀ n ≥ N, ∃ m p : ℕ, 0 < m ∧ m ≤ n ∧ n ≤ p ∧
        M * ((p : ConstructiveRational) - (m : ConstructiveRational)) ≤ η * n ∧
        center ≤ cutAverage f m + ofBase η ∧ cutAverage f p ≤ center + ofBase η) :
    CutConvergesTo (cutAverage f) center := by
  intro ε hε
  let η := min 1 (fieldRatio ε 2)
  have htwo : (0 : ConstructiveRational) < 2 := by
    rw [← one_add_one_eq_two]
    exact add_pos zero_lt_one zero_lt_one
  have hη : 0 < η := lt_min zero_lt_one (fieldRatio_pos hε htwo)
  have hη₁ : η ≤ (1 : ConstructiveRational) := min_le_left _ _
  have hηε : η + η ≤ ε := by
    have h := _root_.add_le_add (min_le_right (1 : ConstructiveRational) (fieldRatio ε 2))
      (min_le_right (1 : ConstructiveRational) (fieldRatio ε 2))
    rw [← mul_two (fieldRatio ε 2), fieldRatio_mul_cancel _ _ htwo.ne'] at h
    exact h
  obtain ⟨M, hM, hbound⟩ := exists_pos_upper (center + 1)
  have hupper : center + ofBase η ≤ ofBase M :=
    (BracketedReal.add_le_add (BracketedReal.le_refl _) (ofBase_le_iff.mpr hη₁)).trans hbound
  obtain ⟨N, hN⟩ := hbrackets η M hη hM
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨m, p, hm₀, hm, hp, hw, hl, hu⟩ := hN n hn
  exact cutAverage_bounds_between f hf hc hm₀ hm hp hη hηε hM hupper hw hl hu

/-- A nonnegative sequence whose averages converge at square sample sizes has the same
limit at all sample sizes. No bound on the individual terms is needed. -/
theorem cutAverage_converges_of_square (f : ℕ → CutReal) (hf : ∀ i, 0 ≤ f i)
    {center : CutReal} (hc : 0 ≤ center)
    (hsquares : CutConvergesTo (fun k => cutAverage f (k * k)) center) :
    CutConvergesTo (cutAverage f) center := by
  apply cutAverage_converges_of_eventual_brackets f hf hc
  intro η M hη hM
  obtain ⟨A, hA⟩ := hsquares η hη
  obtain ⟨T, hT⟩ := Archimedean.arch (3 * M) hη
  rw [nsmul_eq_mul] at hT
  let K := max 1 (max T A)
  refine ⟨K * K, fun n hn => ?_⟩
  obtain ⟨k, hm, hnext⟩ := exists_square_bracket n
  have hk : K ≤ k := by
    by_cases h : K ≤ k
    · exact h
    · have hsucc : k + 1 ≤ K := Nat.lt_of_not_ge h
      exact (Nat.not_lt_of_ge ((Nat.mul_le_mul hsucc hsucc).trans hn) hnext).elim
  have hkT : T ≤ k := ((le_max_left T A).trans (le_max_right 1 _)).trans hk
  have hkA : A ≤ k := ((le_max_right T A).trans (le_max_right 1 _)).trans hk
  have hk₁ : 1 ≤ k := (le_max_left 1 _).trans hk
  have hk₀ : 0 < k := hk₁
  have hp : n ≤ (k + 1) * (k + 1) := hnext.le
  let m := (k * k : ℕ)
  let p := ((k + 1) * (k + 1) : ℕ)
  let q (j : ℕ) := (j : ConstructiveRational)
  have hnq : q m ≤ q n := scalarNatCast_le hm
  have hq₀ : 0 ≤ q k := scalarNatCast_nonneg _
  have hq₁ : 1 ≤ q k := by
    have h : q 1 ≤ q k := scalarNatCast_le hk₁
    simpa only [q, Nat.cast_one] using h
  have hlen : q p - q m = 2 * q k + 1 := by
    dsimp [p, m, q]
    push_cast
    ring
  have hwidth : q p - q m ≤ 3 * q k := by
    calc
      _ = 2 * q k + 1 := hlen
      _ ≤ 2 * q k + q k := _root_.add_le_add le_rfl hq₁
      _ = _ := by ring
  have hTk : 3 * M ≤ q k * η :=
    hT.trans (mul_le_mul_of_nonneg_right (scalarNatCast_le hkT) hη.le)
  have hwindow : M * (q p - q m) ≤ η * q n := calc
    _ ≤ M * (3 * q k) := mul_le_mul_of_nonneg_left hwidth hM.le
    _ = (3 * M) * q k := by ring
    _ ≤ (q k * η) * q k := mul_le_mul_of_nonneg_right hTk hq₀
    _ = η * q m := by dsimp [q, m]; push_cast; ring
    _ ≤ η * q n := mul_le_mul_of_nonneg_left hnq hη.le
  exact ⟨m, p, Nat.mul_pos hk₀ hk₀, hm, hp, hwindow, (hA k hkA).2,
    (hA (k + 1) (hkA.trans (Nat.le_succ k))).1⟩

private theorem dyadicIndex_increases (R k : ℕ) (hR : 0 < R) : R * 2 ^ k < R * 2 ^ (k + 1) := by
  have hk : 0 < (2 : ℕ) ^ k := Nat.pow_pos (by decide)
  rw [pow_succ]
  exact Nat.mul_lt_mul_of_pos_left (by omega) hR

private theorem exists_dyadic_bracket {R n : ℕ} (hR : 0 < R) (h : R ≤ n) :
    ∃ k : ℕ, R * 2 ^ k ≤ n ∧ n < R * 2 ^ (k + 1) := by
  induction n with
  | zero => exact (Nat.not_lt_of_ge h hR).elim
  | succ n ih =>
    by_cases hr : R ≤ n
    · obtain ⟨k, hlo, hhi⟩ := ih hr
      by_cases hlt : n + 1 < R * 2 ^ (k + 1)
      · exact ⟨k, hlo.trans (Nat.le_succ n), hlt⟩
      · have he : n + 1 = R * 2 ^ (k + 1) :=
          Nat.le_antisymm hhi (Nat.le_of_not_gt hlt)
        refine ⟨k + 1, he.ge, ?_⟩
        rw [he]
        exact dyadicIndex_increases R (k + 1) hR
    · have he : n + 1 = R := Nat.le_antisymm (Nat.lt_of_not_ge hr) h
      refine ⟨0, ?_, ?_⟩
      · simpa only [pow_zero, Nat.mul_one] using h
      · rw [he]
        simpa only [pow_zero, Nat.mul_one] using dyadicIndex_increases R 0 hR

private theorem finite_dyadic_windows {Ω : Type*} (f : Ω → ℕ → CutReal) (center : CutReal)
    (hdyadic : ∀ j : ℕ, 0 < j → ∀ ε : ConstructiveRational, 0 < ε →
      ∃ N : ℕ, ∀ k ≥ N, ∀ ω : Ω,
        cutAverage (f ω) (j * 2 ^ k) ≤ center + ofBase ε ∧
        center ≤ cutAverage (f ω) (j * 2 ^ k) + ofBase ε)
    (J : ℕ) {η : ConstructiveRational} (hη : 0 < η) :
    ∃ A : ℕ, ∀ j ≤ J, 0 < j → ∀ k ≥ A, ∀ ω : Ω,
      cutAverage (f ω) (j * 2 ^ k) ≤ center + ofBase η ∧
      center ≤ cutAverage (f ω) (j * 2 ^ k) + ofBase η := by
  induction J with
  | zero =>
    exact ⟨0, fun j hj hj₀ => (Nat.not_lt_of_ge hj hj₀).elim⟩
  | succ J ih =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨B, hB⟩ := hdyadic (J + 1) (Nat.succ_pos J) η hη
    refine ⟨max A B, fun j hj hj₀ k hk => ?_⟩
    by_cases h : j ≤ J
    · exact hA j h hj₀ k ((le_max_left _ _).trans hk)
    · have he : j = J + 1 := by omega
      subst j
      exact hB k ((le_max_right _ _).trans hk)

/-- Convergence along every positive integer multiple of the dyadic sequence
implies convergence through all sample sizes. The finitely many multiples
needed for a given accuracy give brackets whose relative widths are small. -/
theorem cutAverage_uniformBounds_of_dyadic_multiples {Ω : Type*}
    (f : Ω → ℕ → CutReal) (hf : ∀ ω i, 0 ≤ f ω i)
    {center : CutReal} (hc : 0 ≤ center)
    (hdyadic : ∀ j : ℕ, 0 < j → ∀ ε : ConstructiveRational, 0 < ε →
      ∃ N : ℕ, ∀ k ≥ N, ∀ ω : Ω,
        cutAverage (f ω) (j * 2 ^ k) ≤ center + ofBase ε ∧
        center ≤ cutAverage (f ω) (j * 2 ^ k) + ofBase ε) :
    ∀ ε : ConstructiveRational, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ ω : Ω, cutAverage (f ω) n ≤ center + ofBase ε ∧
        center ≤ cutAverage (f ω) n + ofBase ε := by
  intro ε hε
  let η := min 1 (fieldRatio ε 2)
  have htwo : (0 : ConstructiveRational) < 2 := by
    rw [← one_add_one_eq_two]
    exact add_pos zero_lt_one zero_lt_one
  have hη : 0 < η := lt_min zero_lt_one (fieldRatio_pos hε htwo)
  have hηε : η + η ≤ ε := by
    have h := _root_.add_le_add (min_le_right (1 : ConstructiveRational) (fieldRatio ε 2))
      (min_le_right (1 : ConstructiveRational) (fieldRatio ε 2))
    rw [← mul_two (fieldRatio ε 2), fieldRatio_mul_cancel _ _ htwo.ne'] at h
    exact h
  obtain ⟨M, hM, hbound⟩ := exists_pos_upper (center + 1)
  have hupper : center + ofBase η ≤ ofBase M :=
    (BracketedReal.add_le_add (BracketedReal.le_refl _) (ofBase_le_iff.mpr (min_le_left _ _))).trans hbound
  obtain ⟨T, hT⟩ := Archimedean.arch M hη
  rw [nsmul_eq_mul] at hT
  let R := T + 1
  have hR : 0 < R := Nat.succ_pos T
  have hRT : M ≤ (R : ConstructiveRational) * η :=
    hT.trans (mul_le_mul_of_nonneg_right (scalarNatCast_le (Nat.le_succ T)) hη.le)
  obtain ⟨A, hA⟩ := finite_dyadic_windows f center hdyadic (R + R) hη
  refine ⟨R * 2 ^ A, fun n hn ω => ?_⟩
  have hRn : R ≤ n :=
    (show R ≤ R * 2 ^ A by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left R
        (Nat.pow_pos (by decide : (0 : ℕ) < 2) (n := A))).trans hn
  obtain ⟨k, hlo, hhi⟩ := exists_dyadic_bracket hR hRn
  have hkA : A ≤ k := by
    by_cases h : A ≤ k
    · exact h
    have hpow : (2 : ℕ) ^ (k + 1) ≤ 2 ^ A := Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge h)
    exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_left R hpow).trans hn) hhi).elim
  let B : ℕ := 2 ^ k
  have hB : 0 < B := Nat.pow_pos (by decide)
  let j := n / B
  have hRj : R ≤ j := (Nat.le_div_iff_mul_le hB).mpr hlo
  have hj : j < R + R := by
    apply (Nat.div_lt_iff_lt_mul hB).mpr
    have he : R * 2 ^ (k + 1) = (R + R) * B := by
      rw [pow_succ]
      change R * (B * 2) = (R + R) * B
      calc
        _ = (R * B) * 2 := (Nat.mul_assoc R B 2).symm
        _ = R * B + R * B := Nat.mul_two (R * B)
        _ = _ := (Nat.add_mul R R B).symm
    exact he ▸ hhi
  let m := j * B
  let p := (j + 1) * B
  have hm : m ≤ n := Nat.div_mul_le_self n B
  have hp : n ≤ p := by
    simpa only [m, p, j, Nat.mul_comm B] using (Nat.lt_mul_div_succ n hB).le
  have hm₀ : 0 < m := Nat.mul_pos (hR.trans_le hRj) hB
  have hw : M * ((p : ConstructiveRational) - (m : ConstructiveRational)) ≤ η * n := by
    have he : (p : ConstructiveRational) - (m : ConstructiveRational) =
        (B : ConstructiveRational) := by
      change ((((j + 1) * B : ℕ) : ConstructiveRational)) -
        (((j * B : ℕ) : ConstructiveRational)) = _
      rw [Nat.add_mul, Nat.one_mul, Nat.cast_add, add_sub_cancel_left]
    rw [he]
    calc
      _ ≤ ((R : ConstructiveRational) * η) * (B : ConstructiveRational) :=
        mul_le_mul_of_nonneg_right hRT (scalarNatCast_nonneg B)
      _ = η * ((R * B : ℕ) : ConstructiveRational) := by rw [Nat.cast_mul]; ac_rfl
      _ ≤ η * n := mul_le_mul_of_nonneg_left (scalarNatCast_le hlo) hη.le
  exact cutAverage_bounds_between (f ω) (hf ω) hc hm₀ hm hp hη hηε hM hupper hw
    (hA j hj.le (hR.trans_le hRj) k hkA ω).2
    (hA (j + 1) hj (Nat.succ_pos j) k hkA ω).1

/-- Pointwise dyadic interpolation is the singleton case of the uniform estimate. -/
theorem cutAverage_converges_of_dyadic_multiples (f : ℕ → CutReal) (hf : ∀ i, 0 ≤ f i)
    {center : CutReal} (hc : 0 ≤ center)
    (hdyadic : ∀ j : ℕ, 0 < j → CutConvergesTo (fun k => cutAverage f (j * 2 ^ k)) center) :
    CutConvergesTo (cutAverage f) center := by
  intro ε hε
  obtain ⟨N, hN⟩ := cutAverage_uniformBounds_of_dyadic_multiples (fun _ : Unit => f)
    (fun _ => hf) hc (fun j hj δ hδ => by
      obtain ⟨K, hK⟩ := hdyadic j hj δ hδ
      exact ⟨K, fun k hk _ => hK k hk⟩) ε hε
  exact ⟨N, fun n hn => hN n hn ()⟩

/-- Cesàro convergence in the cut distance. An arbitrarily small bound on
individual late deviations controls the average after diluting the finite prefix. -/
theorem CutConvergesTo.cutAverage {f : ℕ → CutReal} {center : CutReal}
    (hf : CutConvergesTo f center) : CutConvergesTo (cutAverage f) center := by
  intro ε hε
  have htwo : (0 : ConstructiveRational) < 1 + 1 := _root_.add_pos zero_lt_one zero_lt_one
  let η := fieldRatio ε (1 + 1)
  have hη : 0 < η := fieldRatio_pos hε htwo
  have hηε : η + η = ε := by
    simpa only [η, mul_add, mul_one] using fieldRatio_mul_cancel ε (1 + 1) htwo.ne'
  let g (i : ℕ) := f i - center
  obtain ⟨A, hA⟩ := cutConvergesTo_iff_dist.mp hf η hη
  obtain ⟨M, hM, hMA⟩ := exists_pos_upper (cutAbs (partialSum g A))
  have hsum (k : ℕ) : cutAbs (partialSum g (A + k)) ≤
      ofBase M + ofBase ((k : ConstructiveRational) * η) := by
    induction k with
    | zero =>
      simp only [Nat.add_zero, Nat.cast_zero, zero_mul,
        show ofBase (0 : ConstructiveRational) = (0 : CutReal) from rfl, BracketedReal.add_zero]
      exact hMA
    | succ k ih =>
      rw [Nat.add_succ, partialSum]
      have hterm : cutAbs (g (A + k)) ≤ ofBase η := hA (A + k) (Nat.le_add_right A k)
      calc
        _ ≤ cutAbs (partialSum g (A + k)) + cutAbs (g (A + k)) := cutAbs_add_le _ _
        _ ≤ (ofBase M + ofBase ((k : ConstructiveRational) * η)) + ofBase η :=
          BracketedReal.add_le_add ih hterm
        _ = _ := by
          rw [BracketedReal.add_assoc, ← ofBase_add, Nat.cast_succ, add_mul, one_mul]
  obtain ⟨T, hT⟩ := Archimedean.arch M hη
  rw [nsmul_eq_mul] at hT
  refine ⟨max 1 (max T A), fun n hn => ?_⟩
  have hn₀ : 0 < n := (le_max_left 1 (max T A)).trans hn
  have hnT : T ≤ n := ((le_max_left T A).trans (le_max_right 1 _)).trans hn
  have hnA : A ≤ n := ((le_max_right T A).trans (le_max_right 1 _)).trans hn
  have habs : cutAbs (partialSum g n) ≤ ofBase (ε * n) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnA
    apply (hsum k).trans
    rw [← ofBase_add]
    apply ofBase_le_iff.mpr
    have h₁ : M ≤ ((A + k : ℕ) : ConstructiveRational) * η :=
      hT.trans (mul_le_mul_of_nonneg_right (scalarNatCast_le hnT) hη.le)
    have h₂ : (k : ConstructiveRational) * η ≤ ((A + k : ℕ) : ConstructiveRational) * η :=
      mul_le_mul_of_nonneg_right (scalarNatCast_le (Nat.le_add_left k A)) hη.le
    have hs := _root_.add_le_add h₁ h₂
    rwa [← mul_add, hηε, mul_comm (((A + k : ℕ) : ConstructiveRational)) ε] at hs
  have hcenter (k : ℕ) : partialSum g k =
      partialSum f k - center * ofBase (k : ConstructiveRational) := by
    induction k with
    | zero =>
      simp only [partialSum, Nat.cast_zero,
        show ofBase (0 : ConstructiveRational) = (0 : CutReal) from rfl, mul_zero, sub_zero]
    | succ k ih =>
      simp only [partialSum, Nat.cast_succ, ofBase_add, mul_add, ih, g,
        show ofBase (1 : ConstructiveRational) = (1 : CutReal) from rfl, mul_one]
      abel
  have hnon : 0 ≤ (ofBase (ε * n) : CutReal) :=
    ofBase_nonneg (mul_nonneg hε.le (scalarNatCast_nonneg n))
  obtain ⟨hhi, hlo⟩ := (cutAbs_le_iff hnon).mp habs
  rw [hcenter] at hhi hlo
  have he : ofBase (ε * n) = ofBase ε * ofBase (n : ConstructiveRational) := ofBase_mul _ _
  rw [he] at hhi hlo
  constructor
  · apply average_le_of_total_le f hn₀
    rw [add_mul]
    exact sub_le_iff_le_add'.mp hhi
  · apply sub_le_iff_le_add.mp
    apply le_average_of_le_total f hn₀
    rw [sub_mul]
    rw [neg_sub, sub_le_iff_le_add'] at hlo
    exact sub_le_iff_le_add'.mpr
      (hlo.trans_eq (_root_.add_comm (partialSum f n) (ofBase ε * ofBase (n : ConstructiveRational))))

/-- The sum of convergent cut sequences converges to the sum of their limits. -/
theorem CutConvergesTo.add {f g : ℕ → CutReal} {a b : CutReal}
    (hf : CutConvergesTo f a) (hg : CutConvergesTo g b) :
    CutConvergesTo (fun n => f n + g n) (a + b) := by
  intro ε hε
  have htwo : (0 : ConstructiveRational) < 1 + 1 := _root_.add_pos zero_lt_one zero_lt_one
  let η := fieldRatio ε (1 + 1)
  have hη : 0 < η := fieldRatio_pos hε htwo
  have hηε : η + η = ε := by
    simpa only [η, mul_add, mul_one] using fieldRatio_mul_cancel ε (1 + 1) htwo.ne'
  obtain ⟨N, hN⟩ := hf η hη
  obtain ⟨M, hM⟩ := hg η hη
  refine ⟨max N M, fun n hn => ?_⟩
  have ha := hN n ((le_max_left N M).trans hn)
  have hb := hM n ((le_max_right N M).trans hn)
  have he (x y : CutReal) : (x + ofBase η) + (y + ofBase η) = (x + y) + ofBase ε := by
    rw [← hηε, ofBase_add]
    abel
  exact ⟨(BracketedReal.add_le_add ha.1 hb.1).trans_eq (he _ _),
    (BracketedReal.add_le_add ha.2 hb.2).trans_eq (he _ _)⟩

/-- Changing finitely many observations preserves the limit of their averages. -/
theorem cutAverage_converges_of_eventually_eq {f g : ℕ → CutReal} {center : CutReal}
    (heq : ∃ A : ℕ, ∀ n ≥ A, f n = g n) (hg : CutConvergesTo (cutAverage g) center) :
    CutConvergesTo (cutAverage f) center := by
  let diff (n : ℕ) := f n - g n
  have hdiff : CutConvergesTo diff 0 := by
    intro ε hε
    obtain ⟨A, hA⟩ := heq
    refine ⟨A, fun n hn => ?_⟩
    change (f n - g n ≤ 0 + ofBase ε) ∧ (0 ≤ (f n - g n) + ofBase ε)
    rw [hA n hn, sub_self, BracketedReal.zero_add]
    exact ⟨ofBase_nonneg hε.le, ofBase_nonneg hε.le⟩
  have hsum (n : ℕ) : partialSum f n = partialSum g n + partialSum diff n := by
    induction n with
    | zero => simp only [partialSum, BracketedReal.zero_add]
    | succ n ih =>
      simp only [partialSum, ih, diff]
      abel
  have havg (n : ℕ) : cutAverage f n = cutAverage g n + cutAverage diff n := by
    simp only [cutAverage, hsum n, add_mul]
  have h := CutConvergesTo.add hg (CutConvergesTo.cutAverage hdiff)
  rw [BracketedReal.add_zero] at h
  exact (show (fun n => cutAverage g n + cutAverage diff n) = cutAverage f from
    funext fun n => (havg n).symm) ▸ h

end PhiMeans.ChoiceFree
