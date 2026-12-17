module

public import PHI1ACFree.Native.ChoiceFreeSummableBounds
public import PHI1ACFree.Native.ChoiceFreeUniformIntegral
public import PHI1ACFree.Native.ChoiceFreeMeasureLimits
@[expose] public section

/-! # Summability of dyadic prefix variances

A doubling sample schedule gives a recurrence for the normalized prefix variances.
The innovation in each step is bounded by the weighted variance over the corresponding
index block. The finite blocks telescope before taking any limit.
-/

namespace PhiMeans.ChoiceFree

open BracketedReal

private local instance (priority := 2000) : IsOrderedRing ConstructiveRational :=
  BracketedReal.orderedRingOfStrictLinearOrder

private local instance : IsOrderedRing CutReal := FiniteMeasurablePartition.cutOrderedRing

/-- The nonzero sample size `(j+1) * 2^k`. -/
def dyadicSampleCount (j k : ℕ) : ℕ := (j + 1) * 2 ^ k

private theorem dyadicSampleCount_pos (j k : ℕ) : 0 < dyadicSampleCount j k :=
  Nat.mul_pos (Nat.succ_pos j) (Nat.pow_pos (by decide))

private theorem dyadicSampleCount_succ (j k : ℕ) : dyadicSampleCount j (k + 1) = dyadicSampleCount j k * 2 := by
  rw [dyadicSampleCount, pow_succ, ← Nat.mul_assoc]
  rfl

private theorem succ_le_dyadicSampleCount (j k : ℕ) : k + 1 ≤ dyadicSampleCount j k := by
  induction k with
  | zero => change 1 ≤ (j + 1) * 2 ^ 0; rw [pow_zero, Nat.mul_one]; omega
  | succ k ih => rw [dyadicSampleCount_succ]; omega

private theorem scalarNatCast_le {m n : ℕ} (hmn : m ≤ n) :
    (m : ConstructiveRational) ≤ n := by
  induction hmn with
  | refl => exact le_rfl
  | @step n _ ih =>
    apply ih.trans
    rw [Nat.cast_succ]
    exact le_add_of_nonneg_right (by decide : (0 : ConstructiveRational) ≤ 1)

private theorem natReciprocal_antitone {i j : ℕ} (h : i ≤ j) : natReciprocal j ≤ natReciprocal i := by
  have hin : (i + 1 : ℕ) ≤ j + 1 := Nat.succ_le_succ h
  have hz := mul_le_mul_of_nonneg_left (scalarNatCast_le hin) (natReciprocal_pos j).le
  rw [natReciprocal_mul_cast] at hz
  have hw := mul_le_mul_of_nonneg_right hz (natReciprocal_pos i).le
  rwa [mul_assoc, mul_comm (((i + 1 : ℕ) : ConstructiveRational)) (natReciprocal i),
    natReciprocal_mul_cast, mul_one, one_mul] at hw

private theorem natReciprocal_zero : natReciprocal 0 = 1 := by
  simpa only [Nat.zero_add, Nat.cast_one, mul_one] using natReciprocal_mul_cast 0

local notation "qSq[" n "]" => (ofBase (natReciprocal n ^ 2) : CutReal)

private theorem qSq_nonneg (n : ℕ) : 0 ≤ qSq[n] :=
  ofBase_le_iff.mpr (pow_nonneg (natReciprocal_pos n).le _)

private theorem qSq_antitone {i j : ℕ} (h : i ≤ j) : qSq[j] ≤ qSq[i] := by
  have h' := natReciprocal_antitone h
  have hp := mul_le_mul_of_nonneg_left h' (natReciprocal_pos j).le
  have hq := mul_le_mul_of_nonneg_right h' (natReciprocal_pos i).le
  apply ofBase_le_iff.mpr
  rw [pow_two, pow_two]
  exact hp.trans hq

private theorem qSq_le_q (n : ℕ) : qSq[n] ≤ ofBase (natReciprocal n) := by
  apply ofBase_le_iff.mpr
  have hp := natReciprocal_antitone (Nat.zero_le n)
  rw [natReciprocal_zero] at hp
  rw [pow_two]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (natReciprocal_pos n).le

private theorem partialSum_append (v : ℕ → CutReal) (M n : ℕ) :
    partialSum v (M + n) = partialSum v M + partialSum (fun i => v (M + i)) n := by
  induction n with
  | zero => rw [Nat.add_zero, partialSum, _root_.add_zero]
  | succ n ih =>
    change partialSum v (M + n) + v (M + n) =
      partialSum v M + (partialSum (fun i => v (M + i)) n + v (M + n))
    rw [ih, _root_.add_assoc]

private theorem partialSum_nonneg {v : ℕ → CutReal} (hv : ∀ i, 0 ≤ v i) (n : ℕ) : 0 ≤ partialSum v n := by
  induction n with
  | zero => exact BracketedReal.le_refl _
  | succ n ih => exact BracketedReal.add_nonneg ih (hv n)

private theorem partialSum_pointwise_le {u v : ℕ → CutReal} {n : ℕ}
    (h : ∀ i < n, u i ≤ v i) : partialSum u n ≤ partialSum v n := by
  induction n with
  | zero => exact BracketedReal.le_refl _
  | succ n ih => exact BracketedReal.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self _))

private theorem mul_partialSum (c : CutReal) (v : ℕ → CutReal) (n : ℕ) :
    c * partialSum v n = partialSum (fun i => c * v i) n := by
  induction n with
  | zero => rw [partialSum, partialSum, mul_zero]
  | succ n ih =>
    change c * (partialSum v n + v n) = partialSum (fun i => c * v i) n + c * v n
    rw [mul_add, ih]

private theorem le_shift_tail {v : ℕ → CutReal} (hv : ∀ i, 0 ≤ v i) {N M : ℕ} (hNM : N ≤ M)
    (n : ℕ) : partialSum (fun i => v (M + i)) n ≤ partialSum (fun i => v (N + i)) ((M - N) + n) := by
  rw [partialSum_append]
  have he : N + (M - N) = M := Nat.add_sub_of_le hNM
  simp only [← Nat.add_assoc, he]
  have h := BracketedReal.add_le_add (partialSum_nonneg (v := fun i => v (N + i)) (fun i => hv (N+i)) (M - N))
    (BracketedReal.le_refl (partialSum (fun i => v (M + i)) n))
  rwa [_root_.zero_add] at h

private theorem normalized_block_le_weighted (v : ℕ → CutReal) (hv : ∀ i, 0 ≤ v i)
    (M n : ℕ) : qSq[M + n - 1] * partialSum (fun i => v (M + i)) n ≤
      partialSum (fun i => qSq[M + i] * v (M + i)) n := by
  rw [mul_partialSum]
  apply partialSum_pointwise_le
  intro i hi
  exact mul_le_mul_of_nonneg_right (qSq_antitone (show M + i ≤ M + n - 1 by omega)) (hv (M + i))

private theorem dyadicReciprocal_double (j k : ℕ) :
    (2 : CutReal) * ofBase (natReciprocal (dyadicSampleCount j (k + 1) - 1)) =
      ofBase (natReciprocal (dyadicSampleCount j k - 1)) := by
  let r (k : ℕ) : CutReal := ofBase (natReciprocal (dyadicSampleCount j k - 1))
  have hr (k : ℕ) : r k * (dyadicSampleCount j k : CutReal) = 1 := by
    have he := Nat.sub_add_cancel (Nat.one_le_of_lt (dyadicSampleCount_pos j k))
    have hp : (ofBase ((dyadicSampleCount j k : ℕ) : ConstructiveRational) : CutReal) =
        (dyadicSampleCount j k : CutReal) := map_natCast (ofBaseRingHom (Q := ConstructiveRational)) _
    rw [← hp]
    change ofBase (natReciprocal (dyadicSampleCount j k - 1)) *
      ofBase ((dyadicSampleCount j k : ℕ) : ConstructiveRational) = 1
    rw [← ofBase_mul]
    have he' := natReciprocal_mul_cast (dyadicSampleCount j k - 1)
    rw [he] at he'
    rw [he']
    rfl
  have h := hr (k + 1)
  have hp : (dyadicSampleCount j (k + 1) : CutReal) = (dyadicSampleCount j k : CutReal) * 2 := by
    rw [dyadicSampleCount_succ, Nat.cast_mul, Nat.cast_ofNat]
  change 2 * r (k + 1) = r k
  calc
    _ = (r k * (dyadicSampleCount j k : CutReal)) * (2 * r (k + 1)) := by rw [hr, one_mul]
    _ = r k * (r (k + 1) * (dyadicSampleCount j (k + 1) : CutReal)) := by rw [hp]; ring
    _ = _ := by rw [h, mul_one]

private theorem dyadicQSq_step (j k : ℕ) :
    (4 : CutReal) * qSq[dyadicSampleCount j (k + 1) - 1] = qSq[dyadicSampleCount j k - 1] := by
  have h := congrArg (fun x : CutReal => x ^ 2) (dyadicReciprocal_double j k)
  rw [pow_two, ofBase_mul, pow_two, ofBase_mul]
  calc
    _ = (2 * ofBase (natReciprocal (dyadicSampleCount j (k + 1) - 1))) ^ 2 := by ring
    _ = _ := h.trans (pow_two _)

/-- The variance of the dyadic prefix sum divided by the square of its sample size. -/
def dyadicPrefixVariance (v : ℕ → CutReal) (j k : ℕ) : CutReal :=
  qSq[dyadicSampleCount j k - 1] * partialSum v (dyadicSampleCount j k)

private def dyadicWeightedBlock (u : ℕ → CutReal) (j k : ℕ) : CutReal :=
  partialSum (fun i => u (dyadicSampleCount j k + i))
    (dyadicSampleCount j (k + 1) - dyadicSampleCount j k)

private theorem dyadicSampleCount_le_succ (j k : ℕ) : dyadicSampleCount j k ≤ dyadicSampleCount j (k + 1) := by
  rw [dyadicSampleCount_succ]
  omega

private theorem dyadicSampleCount_mono {j k l : ℕ} (h : k ≤ l) : dyadicSampleCount j k ≤ dyadicSampleCount j l := by
  induction h with
  | refl => exact le_rfl
  | @step l _ ih => exact ih.trans (dyadicSampleCount_le_succ j l)

private theorem dyadicBlock_append (u : ℕ → CutReal) (j K n : ℕ) :
    partialSum u (dyadicSampleCount j (K + n)) =
      partialSum u (dyadicSampleCount j K) + partialSum (fun k => dyadicWeightedBlock u j (K + k)) n := by
  induction n with
  | zero => rw [Nat.add_zero, partialSum, _root_.add_zero]
  | succ n ih =>
    have he : dyadicSampleCount j (K + n) + (dyadicSampleCount j (K + n + 1) - dyadicSampleCount j (K + n)) =
        dyadicSampleCount j (K + n + 1) := Nat.add_sub_of_le (dyadicSampleCount_le_succ j (K + n))
    change partialSum u (dyadicSampleCount j (K + n + 1)) =
      partialSum u (dyadicSampleCount j K) + (partialSum (fun k => dyadicWeightedBlock u j (K + k)) n +
        dyadicWeightedBlock u j (K + n))
    rw [← he, partialSum_append, ih, _root_.add_assoc]
    rfl

private theorem dyadicBlock_eq_shift (u : ℕ → CutReal) (j K n : ℕ) :
    partialSum (fun k => dyadicWeightedBlock u j (K + k)) n =
      partialSum (fun i => u (dyadicSampleCount j K + i))
        (dyadicSampleCount j (K + n) - dyadicSampleCount j K) := by
  have he : dyadicSampleCount j K + (dyadicSampleCount j (K + n) - dyadicSampleCount j K) =
      dyadicSampleCount j (K + n) := Nat.add_sub_of_le (dyadicSampleCount_mono (Nat.le_add_right K n))
  have h := dyadicBlock_append u j K n
  rw [← he, partialSum_append] at h
  exact (add_left_cancel h).symm

private theorem cutTwo_nonneg : (0 : CutReal) ≤ 2 := by
  have h₁ : (0 : CutReal) ≤ 1 := ofBase_le_iff.mpr (by decide : (0 : ConstructiveRational) ≤ 1)
  rw [show (2 : CutReal) = 1 + 1 by ring]
  exact BracketedReal.add_nonneg h₁ h₁

private theorem cutFour_nonneg : (0 : CutReal) ≤ 4 := by
  rw [show (4 : CutReal) = 2 + 2 by ring]
  exact BracketedReal.add_nonneg cutTwo_nonneg cutTwo_nonneg

private theorem dyadicPrefixVariance_nonneg {v : ℕ → CutReal} (hv : ∀ i, 0 ≤ v i) (j k : ℕ) :
    0 ≤ dyadicPrefixVariance v j k := mul_nonneg (qSq_nonneg _) (partialSum_nonneg hv _)

private theorem dyadicVariance_recurrence {v : ℕ → CutReal} (hv : ∀ i, 0 ≤ v i) (j k : ℕ) :
    (2 : CutReal) * dyadicPrefixVariance v j (k + 1) ≤ dyadicPrefixVariance v j k +
      4 * dyadicWeightedBlock (fun i => qSq[i] * v i) j k := by
  let p := dyadicSampleCount j k
  let q := dyadicSampleCount j (k + 1)
  have he : p + (q - p) = q := Nat.add_sub_of_le (dyadicSampleCount_le_succ j k)
  have hsplit : partialSum v q = partialSum v p + partialSum (fun i => v (p + i)) (q - p) := by
    rw [← partialSum_append, he]
  have hb : qSq[q - 1] * partialSum (fun i => v (p + i)) (q - p) ≤
      dyadicWeightedBlock (fun i => qSq[i] * v i) j k := by
    have hp := normalized_block_le_weighted v hv p (q - p)
    rwa [he] at hp
  have h₂₄ : (2 : CutReal) ≤ 4 := by
    have hp : (2 : CutReal) + 0 ≤ 2 + 2 := BracketedReal.add_le_add (BracketedReal.le_refl _) cutTwo_nonneg
    rwa [_root_.add_zero, show (2 + 2 : CutReal) = 4 by ring] at hp
  have hstep : (4 : CutReal) * qSq[q - 1] = qSq[p - 1] := dyadicQSq_step j k
  calc
    _ ≤ 4 * dyadicPrefixVariance v j (k + 1) :=
      mul_le_mul_of_nonneg_right h₂₄ (dyadicPrefixVariance_nonneg hv j (k + 1))
    _ = (4 * qSq[q - 1]) * partialSum v p +
        4 * (qSq[q - 1] * partialSum (fun i => v (p + i)) (q - p)) := by
      change 4 * (qSq[q - 1] * partialSum v q) = _
      rw [hsplit]
      ring
    _ ≤ _ := by
      rw [hstep]
      exact BracketedReal.add_le_add (BracketedReal.le_refl _) (mul_le_mul_of_nonneg_left hb cutFour_nonneg)

private theorem partialSum_of_recurrence {a b : ℕ → CutReal}
    (h : ∀ k, 2 * a (k + 1) ≤ a k + 4 * b k) (K n : ℕ) :
    partialSum (fun k => a (K + k)) n + 2 * a (K + n) ≤
      2 * a K + 4 * partialSum (fun k => b (K + k)) n := by
  induction n with
  | zero => rw [partialSum, partialSum, Nat.add_zero, _root_.zero_add, mul_zero, _root_.add_zero]
  | succ n ih =>
    let A := partialSum (fun k => a (K + k)) n
    let B := partialSum (fun k => b (K + k)) n
    change A + a (K + n) + 2 * a (K + n + 1) ≤ 2 * a K + 4 * (B + b (K + n))
    calc
      _ ≤ A + a (K + n) + (a (K + n) + 4 * b (K + n)) :=
        BracketedReal.add_le_add (BracketedReal.le_refl _) (h (K + n))
      _ = (A + 2 * a (K + n)) + 4 * b (K + n) := by ring
      _ ≤ (2 * a K + 4 * B) + 4 * b (K + n) := BracketedReal.add_le_add ih (BracketedReal.le_refl _)
      _ = _ := by ring

private theorem dyadicVariance_le_of_cutoffs {v : ℕ → CutReal} (hv : ∀ i, 0 ≤ v i)
    {N M j k : ℕ} (hNk : N ≤ k) (hMk : M ≤ k) {C δ : ConstructiveRational} (hC : 0 ≤ C)
    (hS : partialSum v N ≤ ofBase C)
    (hN : ∀ n : ℕ, partialSum (fun i => qSq[N + i] * v (N + i)) n ≤ ofBase δ)
    (hM : ∀ n ≥ M, C * natReciprocal n ≤ δ) :
    dyadicPrefixVariance v j k ≤ ofBase δ + ofBase δ := by
  let p := dyadicSampleCount j k
  have hp := succ_le_dyadicSampleCount j k
  have hNp : N ≤ p := (Nat.le_trans hNk (Nat.le_succ k)).trans hp
  have hMp : M ≤ p - 1 := hMk.trans (show k ≤ p - 1 by omega)
  have he : N + (p - N) = p := Nat.add_sub_of_le hNp
  have hsplit : partialSum v p = partialSum v N + partialSum (fun i => v (N + i)) (p - N) := by
    rw [← partialSum_append, he]
  have hB := normalized_block_le_weighted v hv N (p - N)
  rw [he] at hB
  have hsmall : qSq[p - 1] * partialSum v N ≤ ofBase δ := by
    calc
      _ ≤ qSq[p - 1] * ofBase C := mul_le_mul_of_nonneg_left hS (qSq_nonneg _)
      _ ≤ ofBase (natReciprocal (p - 1)) * ofBase C :=
        mul_le_mul_of_nonneg_right (qSq_le_q _) (ofBase_le_iff.mpr hC)
      _ = ofBase (C * natReciprocal (p - 1)) := by rw [← ofBase_mul, mul_comm]
      _ ≤ _ := ofBase_le_iff.mpr (hM (p - 1) hMp)
  calc
    _ = qSq[p - 1] * partialSum v N + qSq[p - 1] * partialSum (fun i => v (N + i)) (p - N) := by
      change qSq[p - 1] * partialSum v p = _
      rw [hsplit, mul_add]
    _ ≤ ofBase δ + ofBase δ := BracketedReal.add_le_add hsmall (hB.trans (hN (p - N)))


private theorem dyadicVariance_eventually_small {v : ℕ → CutReal} (hv : ∀ i, 0 ≤ v i)
    (hTail : ∀ ε : ConstructiveRational, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => qSq[N + k] * v (N + k)) n ≤ ofBase ε) (j : ℕ) :
    ∀ ε : ConstructiveRational, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, dyadicPrefixVariance v j k ≤ ofBase ε := by
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := UniformSimpleApproximation.exists_rational_half hε
  obtain ⟨N, hN⟩ := hTail δ hδ
  obtain ⟨C, hC, hS⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge (partialSum v N)
  obtain ⟨M, hM⟩ := exists_mul_natReciprocal_lt C hδ
  refine ⟨max N M, fun k hk => ?_⟩
  rw [← hδε, ofBase_add]
  exact dyadicVariance_le_of_cutoffs hv ((le_max_left N M).trans hk) ((le_max_right N M).trans hk)
    hC.le hS hN (fun n hn => (hM n hn).le)

private theorem dyadicPrefixVariance_tail_bound {v : ℕ → CutReal} (hv : ∀ i, 0 ≤ v i)
    {N K j : ℕ} (hNK : N ≤ K) {δ : ConstructiveRational}
    (hN : ∀ n : ℕ, partialSum (fun i => qSq[N + i] * v (N + i)) n ≤ ofBase δ) (n : ℕ) :
    partialSum (fun k => dyadicPrefixVariance v j (K + k)) n ≤
      2 * dyadicPrefixVariance v j K + 4 * ofBase δ := by
  let u (i : ℕ) : CutReal := qSq[i] * v i
  have hp : N ≤ dyadicSampleCount j K :=
    ((hNK.trans (Nat.le_succ K)).trans (succ_le_dyadicSampleCount j K))
  have hB (n : ℕ) : partialSum (fun k => dyadicWeightedBlock u j (K + k)) n ≤ ofBase δ := by
    rw [dyadicBlock_eq_shift]
    exact (le_shift_tail (fun i => mul_nonneg (qSq_nonneg i) (hv i)) hp _).trans (hN _)
  have hRec := partialSum_of_recurrence (dyadicVariance_recurrence hv j) K n
  calc
    _ ≤ partialSum (fun k => dyadicPrefixVariance v j (K + k)) n + 2 * dyadicPrefixVariance v j (K + n) := by
      have hp := BracketedReal.add_le_add (BracketedReal.le_refl (partialSum (fun k => dyadicPrefixVariance v j (K + k)) n))
        (mul_nonneg cutTwo_nonneg (dyadicPrefixVariance_nonneg hv j (K + n)))
      rwa [_root_.add_zero] at hp
    _ ≤ 2 * dyadicPrefixVariance v j K + 4 * partialSum (fun k => dyadicWeightedBlock u j (K + k)) n := hRec
    _ ≤ _ := BracketedReal.add_le_add (BracketedReal.le_refl _) (mul_le_mul_of_nonneg_left (hB n) cutFour_nonneg)

/-- Weighted summability of nonnegative individual variances implies weighted summability of
prefix variances along every fixed integer multiple of the dyadic sample sizes. -/
theorem dyadicPrefixVariance_small {v : ℕ → CutReal} (hv : ∀ i, 0 ≤ v i)
    (hTail : ∀ ε : ConstructiveRational, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => ofBase (natReciprocal (N + k) ^ 2) * v (N + k)) n ≤ ofBase ε) (j : ℕ) :
    ∀ ε : ConstructiveRational, 0 < ε → ∃ K : ℕ, ∀ n : ℕ,
      partialSum (fun k => dyadicPrefixVariance v j (K + k)) n ≤ ofBase ε := by
  intro ε hε
  obtain ⟨half, hhalf, hhalfε⟩ := UniformSimpleApproximation.exists_rational_half hε
  obtain ⟨quarter, hquarter, hquarterHalf⟩ := UniformSimpleApproximation.exists_rational_half hhalf
  obtain ⟨δ, hδ, hδquarter⟩ := UniformSimpleApproximation.exists_rational_half hquarter
  obtain ⟨N, hN⟩ := hTail δ hδ
  obtain ⟨M, hM⟩ := dyadicVariance_eventually_small hv hTail j quarter hquarter
  let K := max N M
  refine ⟨K, fun n => ?_⟩
  have hA := hM K (le_max_right N M)
  calc
    _ ≤ 2 * dyadicPrefixVariance v j K + 4 * ofBase δ :=
      dyadicPrefixVariance_tail_bound hv (le_max_left N M) hN n
    _ ≤ 2 * ofBase quarter + 4 * ofBase δ := BracketedReal.add_le_add
      (mul_le_mul_of_nonneg_left hA cutTwo_nonneg) (BracketedReal.le_refl _)
    _ = _ := by
      have h₂ : (2 : CutReal) * ofBase quarter = ofBase half := by
        rw [two_mul, ← ofBase_add, hquarterHalf]
      have h₄ : (4 : CutReal) * ofBase δ = ofBase half := by
        calc
          _ = (ofBase δ + ofBase δ) + (ofBase δ + ofBase δ) := by ring
          _ = _ := by rw [← ofBase_add, hδquarter, ← ofBase_add, hquarterHalf]
      rw [h₂, h₄, ← ofBase_add, hhalfε]

private theorem exists_smallReciprocal (c ε : ConstructiveRational) (hε : 0 < ε) :
    ∃ k : ℕ, c * natReciprocal k ≤ ε := by
  obtain ⟨k, hk⟩ := exists_mul_natReciprocal_lt c hε
  exact ⟨k, (hk k le_rfl).le⟩

private def smallReciprocalIndex (c ε : ConstructiveRational) (hε : 0 < ε) : ℕ :=
  Nat.find (exists_smallReciprocal c ε hε)

private def eighth (ε : ConstructiveRational) : ConstructiveRational := fieldRatio ε 8

private theorem eight_pos : (0 : ConstructiveRational) < 8 := by decide

theorem eighth_pos {ε : ConstructiveRational} (hε : 0 < ε) : 0 < eighth ε :=
  fieldRatio_pos hε eight_pos

/-- The sum of the first `n` terms, each bounded by the square of its
one-based index, is at most `n^3`. -/
theorem partialSum_le_natCube_of_squares {v : ℕ → CutReal}
    (h : ∀ i, v i ≤ ofBase (((i + 1 : ℕ) : ConstructiveRational)^2)) (n : ℕ) :
    partialSum v n ≤ ofBase ((n : ConstructiveRational)^3) := by
  let B := (n : ConstructiveRational)^2
  have hB (i : ℕ) (hi : i < n) : v i ≤ ofBase B := by
    refine (h i).trans (ofBase_le_iff.mpr ?_)
    exact pow_le_pow_left₀ (scalarNatCast_le (Nat.zero_le (i + 1))) (scalarNatCast_le hi) _
  have H (m : ℕ) (hm : m ≤ n) : partialSum v m ≤ ofBase ((m : ConstructiveRational)*B) := by
    induction m with
    | zero => rw [partialSum, Nat.cast_zero, zero_mul]; exact BracketedReal.le_refl _
    | succ m ih =>
      rw [partialSum, Nat.cast_succ, add_mul, one_mul, ofBase_add]
      exact BracketedReal.add_le_add (ih ((Nat.le_succ m).trans hm)) (hB m hm)
  exact (H n le_rfl).trans_eq (by dsimp [B]; congr 1; ring)

/-- A numerical weighted-variance tail and rational upper bounds on the early
unweighted prefixes give a single cutoff valid for every dyadic subsequence. -/
def dyadicVarianceCutoff (start : ∀ ε : ConstructiveRational, 0 < ε → ℕ)
    (cap : ℕ → ConstructiveRational) (ε : ConstructiveRational) (hε : 0 < ε) : ℕ :=
  let δ := eighth ε
  let N := start δ (eighth_pos hε)
  max N (smallReciprocalIndex (cap N) δ (eighth_pos hε))

theorem dyadicPrefixVariance_tail_at_cutoff {v : ℕ → CutReal} (hv : ∀ i, 0 ≤ v i)
    (start : ∀ ε : ConstructiveRational, 0 < ε → ℕ)
    (hTail : ∀ ε (hε : 0 < ε) n,
      partialSum (fun i => qSq[start ε hε + i] * v (start ε hε + i)) n ≤ ofBase ε)
    (cap : ℕ → ConstructiveRational) (hcap : ∀ n, 0 ≤ cap n)
    (hPrefix : ∀ n, partialSum v n ≤ ofBase (cap n))
    (ε : ConstructiveRational) (hε : 0 < ε) (j n : ℕ) :
    partialSum (fun k => dyadicPrefixVariance v j (dyadicVarianceCutoff start cap ε hε + k)) n ≤ ofBase ε := by
  let δ := eighth ε
  have hδ : 0 < δ := eighth_pos hε
  let N := start δ hδ
  let M := smallReciprocalIndex (cap N) δ hδ
  let K := max N M
  have hM (k : ℕ) (hk : M ≤ k) : cap N * natReciprocal k ≤ δ :=
    (mul_le_mul_of_nonneg_left (natReciprocal_antitone hk) (hcap N)).trans
      (Nat.find_spec (exists_smallReciprocal (cap N) δ hδ))
  have hA : dyadicPrefixVariance v j K ≤ ofBase δ + ofBase δ :=
    dyadicVariance_le_of_cutoffs hv (le_max_left N M) (le_max_right N M)
      (hcap N) (hPrefix N) (hTail δ hδ) hM
  have he : (ofBase (8 : ConstructiveRational) : CutReal) = 8 :=
    map_ofNat (ofBaseRingHom (Q := ConstructiveRational)) 8
  calc
    _ ≤ 2 * dyadicPrefixVariance v j K + 4 * ofBase δ :=
      dyadicPrefixVariance_tail_bound hv (le_max_left N M) (hTail δ hδ) n
    _ ≤ 2 * (ofBase δ + ofBase δ) + 4 * ofBase δ :=
      BracketedReal.add_le_add (mul_le_mul_of_nonneg_left hA cutTwo_nonneg) (BracketedReal.le_refl _)
    _ = (ofBase δ : CutReal) * 8 := by ring
    _ = _ := by rw [← he, ← ofBase_mul]; exact congrArg ofBase (fieldRatio_mul_cancel ε 8 eight_pos.ne')

/-- The weighted dyadic bound persists when the chosen start is moved later. -/
theorem dyadicPrefixVariance_tail_of_cutoff_le {v : ℕ → CutReal} (hv : ∀ i, 0 ≤ v i)
    (start : ∀ ε : ConstructiveRational, 0 < ε → ℕ)
    (hTail : ∀ ε (hε : 0 < ε) n,
      partialSum (fun i => qSq[start ε hε + i] * v (start ε hε + i)) n ≤ ofBase ε)
    (cap : ℕ → ConstructiveRational) (hcap : ∀ n, 0 ≤ cap n)
    (hPrefix : ∀ n, partialSum v n ≤ ofBase (cap n))
    (ε : ConstructiveRational) (hε : 0 < ε) (j : ℕ) {K : ℕ}
    (hK : dyadicVarianceCutoff start cap ε hε ≤ K) (n : ℕ) :
    partialSum (fun k => dyadicPrefixVariance v j (K + k)) n ≤ ofBase ε :=
  (le_shift_tail (dyadicPrefixVariance_nonneg hv j) hK n).trans
    (dyadicPrefixVariance_tail_at_cutoff hv start hTail cap hcap hPrefix ε hε j _)

/-- The probability of a tail of tests is bounded using a rational multiplier
and the numerical dyadic cutoff for the normalized variances. -/
theorem dyadicEventTail_le_of_prefixVariance_at {Ω : Type*} [MeasurableSpace Ω]
    (μ : CutMeasure Ω) {v : ℕ → CutReal} (E : ℕ → Set Ω) (hE : ∀ k, MeasurableSet (E k))
    {c : ConstructiveRational} (hc : 0 ≤ c) (j K n : ℕ)
    (hMass : ∀ k ≥ K, μ.value (E k) (hE k) ≤ ofBase c * dyadicPrefixVariance v j k)
    {ε : ConstructiveRational}
    (hvar : partialSum (fun k => dyadicPrefixVariance v j (K + k)) n ≤ ofBase ε) :
    partialSum (fun k => μ.value (E (K + k)) (hE (K + k))) n ≤ ofBase (c * ε) := by
  calc
    _ ≤ partialSum (fun k => ofBase c * dyadicPrefixVariance v j (K + k)) n :=
      partialSum_pointwise_le (fun k _ => hMass (K + k) (Nat.le_add_right _ _))
    _ = ofBase c * partialSum (fun k => dyadicPrefixVariance v j (K + k)) n := (mul_partialSum _ _ _).symm
    _ ≤ ofBase c * ofBase ε := mul_le_mul_of_nonneg_left hvar (ofBase_le_iff.mpr hc)
    _ = _ := (ofBase_mul _ _).symm

/-- The probability of a tail of tests is bounded using a rational multiplier
and the numerical dyadic cutoff for the normalized variances. -/
theorem dyadicEventTail_le_of_prefixVariance {Ω : Type*} [MeasurableSpace Ω]
    (μ : CutMeasure Ω) {v : ℕ → CutReal} (E : ℕ → Set Ω) (hE : ∀ k, MeasurableSet (E k))
    {c : ConstructiveRational} (hc : 0 ≤ c) (j K n : ℕ)
    (hMass : ∀ k, μ.value (E k) (hE k) ≤ ofBase c * dyadicPrefixVariance v j k)
    {ε : ConstructiveRational}
    (hvar : partialSum (fun k => dyadicPrefixVariance v j (K + k)) n ≤ ofBase ε) :
    partialSum (fun k => μ.value (E (K + k)) (hE (K + k))) n ≤ ofBase (c * ε) :=
  dyadicEventTail_le_of_prefixVariance_at μ E hE hc j K n (fun k _ => hMass k) hvar

/-- Transfer a constant-times-prefix-variance bound directly to the Cauchy tails of event masses. -/
theorem dyadicPrefixVariance_eventTails_small {Ω : Type*} [MeasurableSpace Ω]
    (μ : CutMeasure Ω) {v : ℕ → CutReal} (hv : ∀ i, 0 ≤ v i)
    (hTail : ∀ ε : ConstructiveRational, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => ofBase (natReciprocal (N + k) ^ 2) * v (N + k)) n ≤ ofBase ε)
    (j : ℕ) {C : CutReal} (hC : 0 ≤ C) (E : ℕ → Set Ω) (hE : ∀ k, MeasurableSet (E k))
    (hMass : ∀ k, μ.value (E k) (hE k) ≤ C * dyadicPrefixVariance v j k) :
    ∀ ε : ConstructiveRational, 0 < ε → ∃ K : ℕ, ∀ n : ℕ,
      partialSum (fun k => μ.value (E (K + k)) (hE (K + k))) n ≤ ofBase ε := by
  intro ε hε
  obtain ⟨δ, hδ, ht⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance C hε
  obtain ⟨K, hK⟩ := dyadicPrefixVariance_small hv hTail j δ hδ
  refine ⟨K, fun n => ?_⟩
  calc
    _ ≤ partialSum (fun k => C * dyadicPrefixVariance v j (K + k)) n :=
      partialSum_pointwise_le (fun k _ => hMass (K + k))
    _ = C * partialSum (fun k => dyadicPrefixVariance v j (K + k)) n := (mul_partialSum _ _ _).symm
    _ ≤ C * ofBase δ := mul_le_mul_of_nonneg_left (hK n) hC
    _ ≤ cutAbs C * ofBase δ := mul_le_mul_of_nonneg_right (le_cutAbs _) (ofBase_le_iff.mpr hδ.le)
    _ ≤ _ := ht

/-- A Chebyshev bound by a fixed multiple of normalized dyadic prefix variance implies that the
measured deviation events occur only finitely often outside a null event. -/
theorem dyadicPrefixVariance_infinitelyOften_null {Ω : Type*} [MeasurableSpace Ω]
    (μ : CutMeasure Ω) {v : ℕ → CutReal} (hv : ∀ i, 0 ≤ v i)
    (hTail : ∀ ε : ConstructiveRational, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => ofBase (natReciprocal (N + k) ^ 2) * v (N + k)) n ≤ ofBase ε)
    (j : ℕ) {C : CutReal} (hC : 0 ≤ C) (E : ℕ → Set Ω) (hE : ∀ k, MeasurableSet (E k))
    (d : ∀ E : Set Ω, MeasurableSet E → ∀ ω, Decidable (ω ∈ E))
    (hMass : ∀ k, μ.value (E k) (hE k) ≤ C * dyadicPrefixVariance v j k) :
    μ.value (infinitelyOftenEvent E) (measurableSet_infinitelyOftenEvent hE d) = 0 := by
  apply first_borelCantelli μ E hE d
  exact dyadicPrefixVariance_eventTails_small μ hv hTail j hC E hE hMass

end PhiMeans.ChoiceFree
