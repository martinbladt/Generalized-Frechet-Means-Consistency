module

public import PHI1ACFree.Native.ChoiceFreeSimpleIntegralBounds
@[expose] public section

/-! # Finite sums and second moments of simple random variables

All the summands are presented on a common finite measurable partition. The
cancellation of mixed moments is a separate hypothesis so that independence
can be supplied through any compatible model.
-/

namespace PhiMeans.ChoiceFree

variable {X R : Type*}

theorem sumFin_const [AddCommMonoid R] (n : ℕ) (x : R) :
    sumFin (fun _ : Fin n => x) = n • x := by
  induction n with
  | zero => exact (zero_nsmul x).symm
  | succ n ih =>
    change x + sumFin (fun _ : Fin n => x) = (n + 1) • x
    rw [ih, succ_nsmul, add_comm]

private theorem partialSum_append [AddCommMonoid R] (f : ℕ → R) (a b : ℕ) :
    partialSum f a + partialSum (fun i => f (a + i)) b = partialSum f (a + b) := by
  induction b with
  | zero => simp only [partialSum, add_zero]
  | succ b ih =>
    calc
      _ = (partialSum f a + partialSum (fun i => f (a + i)) b) + f (a + b) := by
        rw [partialSum, add_assoc]
      _ = partialSum f (a + b) + f (a + b) := by rw [ih]
      _ = _ := rfl

theorem sumFin_eq_partialSum_of_eq [AddCommMonoid R] {n : ℕ}
    (f : Fin n → R) (a : ℕ → R) (h : ∀ i : Fin n, a i.1 = f i) :
    sumFin f = partialSum a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have hnext (i : Fin n) : a (1 + i.1) = f i.succ := by
      simpa only [Nat.one_add, Fin.val_succ] using h i.succ
    calc
      _ = f 0 + partialSum (fun i => a (1 + i)) n :=
        congrArg (f 0 + ·) (ih (fun i => f i.succ) _ hnext)
      _ = partialSum a 1 + partialSum (fun i => a (1 + i)) n := by
        have h0 : partialSum a 1 = f 0 := (zero_add _).trans (h 0)
        rw [h0]
      _ = _ := by simpa only [Nat.one_add] using partialSum_append a 1 n

private def extendFin [Zero R] {n : ℕ} (f : Fin n → R) (k : ℕ) : R :=
  if hk : k < n then f ⟨k, hk⟩ else 0

private theorem extendFin_apply [Zero R] {n : ℕ} (f : Fin n → R) (i : Fin n) :
    extendFin f i.1 = f i := by
  unfold extendFin
  rw [dif_pos i.isLt]

/-- Summing over the canonical finite index of a rectangular array is iterated summation. -/
theorem sumFin_finProductEquiv [AddCommMonoid R] {n m : ℕ} (f : Fin n → Fin m → R) :
    sumFin (fun k : Fin (n * m) => f ((finProductEquiv n m).symm k).1
      ((finProductEquiv n m).symm k).2) =
      sumFin (fun i => sumFin (f i)) := by
  let entries (k : Fin (n * m)) := f ((finProductEquiv n m).symm k).1
    ((finProductEquiv n m).symm k).2
  let F := extendFin entries
  let rows (i : Fin n) := sumFin (f i)
  let G := extendFin rows
  have hblock (i : Fin n) : partialSum (fun j => F (m * i.1 + j)) m = rows i := by
    refine (sumFin_eq_partialSum_of_eq (f i) _ (fun j => ?_)).symm
    have hc : (finProductEquiv n m (i, j)).1 = m * i.1 + j.1 := Nat.add_comm _ _
    change extendFin entries (m * i.1 + j.1) = f i j
    rw [← hc, extendFin_apply]
    simp only [entries, Equiv.symm_apply_apply]
  have hsum (i : ℕ) (hi : i ≤ n) : partialSum F (i * m) = partialSum G i := by
    induction i with
    | zero => rw [Nat.zero_mul]; rfl
    | succ i ih =>
      let k : Fin n := ⟨i, hi⟩
      calc
        _ = partialSum F (i * m) + partialSum (fun j => F (i * m + j)) m := by
          rw [Nat.succ_mul, partialSum_append]
        _ = partialSum G i + rows k := by
          rw [ih (Nat.le_of_succ_le hi), Nat.mul_comm i m]
          exact congrArg (partialSum G i + ·) (hblock k)
        _ = _ := by
          change partialSum G i + rows k = partialSum G i + extendFin rows k.1
          rw [extendFin_apply]
  exact (sumFin_eq_partialSum_of_eq entries F (extendFin_apply entries)).trans
    ((hsum n le_rfl).trans (sumFin_eq_partialSum_of_eq rows G (extendFin_apply rows)).symm)

namespace FiniteMeasurablePartition

variable [MeasurableSpace X] {n m : ℕ}

/-- The product expectation factors when the mass of each cross cell is the product of the
two original cell masses. -/
theorem integral_joint_mul_of_mass_factorization [CommSemiring R] [PartialOrder R]
    (μ : FiniteOrderedMeasure X R) (P : FiniteMeasurablePartition X n)
    (Q : FiniteMeasurablePartition X m) (cross : ∀ i j, MeasurableSet (P.cell i ∩ Q.cell j))
    (a : Fin n → R) (b : Fin m → R)
    (hind : ∀ i j, μ.value (P.cell i ∩ Q.cell j) (cross i j) =
      μ.value (P.cell i) (P.measurable_cell i) * μ.value (Q.cell j) (Q.measurable_cell j)) :
    (P.joint Q cross).integral μ
      (fun k => a ((finProductEquiv n m).symm k).1 * b ((finProductEquiv n m).symm k).2) =
      P.integral μ a * Q.integral μ b := by
  let w (i : Fin n) (j : Fin m) := (a i * b j) * μ.value (P.cell i ∩ Q.cell j) (cross i j)
  let u (i : Fin n) := a i * μ.value (P.cell i) (P.measurable_cell i)
  let v (j : Fin m) := b j * μ.value (Q.cell j) (Q.measurable_cell j)
  have he (i : Fin n) (j : Fin m) : w i j = u i * v j := by
    change (a i * b j) * μ.value (P.cell i ∩ Q.cell j) (cross i j) = _
    rw [hind]
    unfold u v
    ac_rfl
  change sumFin (fun k => w ((finProductEquiv n m).symm k).1 ((finProductEquiv n m).symm k).2) =
    sumFin u * sumFin v
  calc
    _ = sumFin (fun i => sumFin (w i)) := sumFin_finProductEquiv w
    _ = sumFin (fun i => sumFin (fun j => u i * v j)) :=
      sumFin_congr (fun i => sumFin_congr (he i))
    _ = sumFin (fun i => u i * sumFin v) :=
      sumFin_congr (fun i => sumFin_mul_left (u i) v)
    _ = _ := by simpa only [mul_comm _ (sumFin v)] using sumFin_mul_left (sumFin v) u

end FiniteMeasurablePartition

namespace FiniteMeasurablePartition

variable [MeasurableSpace X] {n m : ℕ}

/-- Integration commutes with finite sums of coefficients on the same partition. -/
theorem integral_sumFin [Semiring R] [PartialOrder R] (μ : FiniteOrderedMeasure X R)
    (P : FiniteMeasurablePartition X n) (a : Fin m → Fin n → R) :
    P.integral μ (fun k => sumFin (fun i => a i k)) =
      sumFin (fun i => P.integral μ (a i)) := by
  induction m with
  | zero => exact P.integral_zero μ
  | succ m ih =>
    change P.integral μ (fun k => a 0 k + sumFin (fun i : Fin m => a i.succ k)) =
      P.integral μ (a 0) + sumFin (fun i : Fin m => P.integral μ (a i.succ))
    rw [integral_add, ih]

/-- Integration commutes with a finite sum of mixed moments on a common partition. -/
theorem integral_mul_sumFin [Semiring R] [PartialOrder R] (μ : FiniteOrderedMeasure X R)
    (P : FiniteMeasurablePartition X n) (a : Fin n → R) (b : Fin m → Fin n → R) :
    P.integral μ (fun k => a k * sumFin (fun i => b i k)) =
      sumFin (fun i => P.integral μ (fun k => a k * b i k)) := by
  simp only [← sumFin_mul_left, integral_sumFin]

/-- The second moment of a finite sum equals the sum of its second moments when the
mixed moments of distinct summands vanish. -/
theorem secondMoment_sumFin_of_mixed_eq_zero [CommRing R] [PartialOrder R]
    (μ : FiniteOrderedMeasure X R) (P : FiniteMeasurablePartition X n) (a : Fin m → Fin n → R)
    (hmix : ∀ i j, i ≠ j → P.integral μ (fun k => a i k * a j k) = 0) :
    P.integral μ (fun k => (sumFin (fun i => a i k)) ^ 2) =
      sumFin (fun i => P.integral μ (fun k => a i k ^ 2)) := by
  induction m with
  | zero =>
    change P.integral μ (fun _ => (0 : R) ^ 2) = 0
    simpa only [zero_pow (Nat.succ_ne_zero 1)] using P.integral_zero μ
  | succ m ih =>
    let b (i : Fin m) := a i.succ
    let s (k : Fin n) := sumFin (fun i => b i k)
    have hhead : P.integral μ (fun k => a 0 k * s k) = 0 := by
      change P.integral μ (fun k => a 0 k * sumFin (fun i => b i k)) = 0
      rw [integral_mul_sumFin]
      exact (sumFin_congr (fun i => hmix 0 i.succ (fun h => Fin.succ_ne_zero i h.symm))).trans
        (sumFin_zero m)
    have htail : P.integral μ (fun k => s k * a 0 k) = 0 := by
      simpa only [mul_comm (a 0 _) (s _)] using hhead
    have hrec : P.integral μ (fun k => s k ^ 2) = sumFin (fun i => P.integral μ (fun k => b i k ^ 2)) :=
      ih b (fun i j h => hmix i.succ j.succ (fun hij => h (Fin.succ_inj.mp hij)))
    change P.integral μ (fun k => (a 0 k + s k) ^ 2) =
      P.integral μ (fun k => a 0 k ^ 2) + sumFin (fun i => P.integral μ (fun k => b i k ^ 2))
    have hex
        (k : Fin n) : (a 0 k + s k) ^ 2 =
          a 0 k ^ 2 + a 0 k * s k + s k * a 0 k + s k ^ 2 := by ring
    rw [show (fun k => (a 0 k + s k) ^ 2) = _ from funext hex, integral_add, integral_add,
      integral_add, hhead, htail, add_zero, add_zero, hrec]

/-- Scaling a finite sum scales its second moment by the square of the multiplier. -/
theorem secondMoment_scaledSumFin_of_mixed_eq_zero [CommRing R] [PartialOrder R]
    (μ : FiniteOrderedMeasure X R) (P : FiniteMeasurablePartition X n)
    (a : Fin m → Fin n → R) (c : R)
    (hmix : ∀ i j, i ≠ j → P.integral μ (fun k => a i k * a j k) = 0) :
    P.integral μ (fun k => (c * sumFin (fun i => a i k)) ^ 2) =
      c ^ 2 * sumFin (fun i => P.integral μ (fun k => a i k ^ 2)) := by
  simp only [mul_pow, integral_mul_left, secondMoment_sumFin_of_mixed_eq_zero μ P a hmix]

/-- A common upper bound for centered second moments gives the corresponding bound for an
average of summands with vanishing mixed moments. The scale is specified by its inverse law
with the number of summands. -/
theorem secondMoment_average_le [CommRing R] [PartialOrder R] [IsOrderedRing R]
    (μ : FiniteOrderedMeasure X R) (P : FiniteMeasurablePartition X n)
    (a : Fin m → Fin n → R) {c v : R} (hc : 0 ≤ c) (hscale : c * (m : R) = 1)
    (hmix : ∀ i j, i ≠ j → P.integral μ (fun k => a i k * a j k) = 0)
    (hvar : ∀ i, P.integral μ (fun k => a i k ^ 2) ≤ v) :
    P.integral μ (fun k => (c * sumFin (fun i => a i k)) ^ 2) ≤ c * v := by
  rw [P.secondMoment_scaledSumFin_of_mixed_eq_zero μ a c hmix]
  calc
    _ ≤ c ^ 2 * sumFin (fun _ : Fin m => v) :=
      mul_le_mul_of_nonneg_left (sumFin_le_sumFin hvar) (pow_nonneg hc _)
    _ = c * v := by
      rw [sumFin_const, nsmul_eq_mul, pow_two, ← mul_assoc, mul_assoc c c (m : R), hscale, mul_one]

/-- Factorization of distinct centered mixed moments implies the required cancellation. -/
theorem mixed_eq_zero_of_factorization [Semiring R] [PartialOrder R]
    (μ : FiniteOrderedMeasure X R) (P : FiniteMeasurablePartition X n) (a : Fin m → Fin n → R)
    (hcenter : ∀ i, P.integral μ (a i) = 0)
    (hfact : ∀ i j, i ≠ j → P.integral μ (fun k => a i k * a j k) =
      P.integral μ (a i) * P.integral μ (a j)) :
    ∀ i j, i ≠ j → P.integral μ (fun k => a i k * a j k) = 0 := by
  intro i j hij
  rw [hfact i j hij, hcenter i, zero_mul]

/-- Centering a simple function at its expectation gives integral zero under a probability
measure. -/
theorem integral_centered_eq_zero [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R]
    (μ : FiniteOrderedMeasure X R) (P : FiniteMeasurablePartition X n) (a : Fin n → R)
    (hprob : μ.total = 1) :
    P.integral μ (fun k => a k - P.integral μ a) = 0 := by
  rw [integral_sub]
  rw [integral_const, hprob, mul_one, sub_self]

/-- Factorization of the uncentered product expectation gives a vanishing centered
mixed moment under a probability measure. -/
theorem integral_centered_mul_centered_eq_zero [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R]
    (μ : FiniteOrderedMeasure X R) (P : FiniteMeasurablePartition X n) (a b : Fin n → R)
    (hprob : μ.total = 1)
    (hfact : P.integral μ (fun k => a k * b k) = P.integral μ a * P.integral μ b) :
    P.integral μ (fun k => (a k - P.integral μ a) * (b k - P.integral μ b)) = 0 := by
  let A := P.integral μ a
  let B := P.integral μ b
  have hex (k : Fin n) : (a k - A) * (b k - B) =
      a k * b k - A * b k - B * a k + A * B := by ring
  change P.integral μ (fun k => (a k - A) * (b k - B)) = 0
  rw [show (fun k => (a k - A) * (b k - B)) = _ from funext hex, integral_add,
    integral_sub, integral_sub, integral_mul_left, integral_mul_left, integral_const, hprob,
    mul_one, hfact]
  change A * B - A * B - B * A + A * B = 0
  ring

/-- Under pairwise factorization, the second moment of a centered average is bounded by the
common variance bound divided by the number of summands. -/
theorem centeredSecondMoment_average_le [CommRing R] [PartialOrder R] [IsOrderedRing R]
    (μ : FiniteOrderedMeasure X R) (P : FiniteMeasurablePartition X n) (a : Fin m → Fin n → R)
    (hprob : μ.total = 1) {c v : R} (hc : 0 ≤ c) (hscale : c * (m : R) = 1)
    (hfact : ∀ i j, i ≠ j → P.integral μ (fun k => a i k * a j k) =
      P.integral μ (a i) * P.integral μ (a j))
    (hvar : ∀ i, P.integral μ (fun k => (a i k - P.integral μ (a i)) ^ 2) ≤ v) :
    P.integral μ (fun k => (c * sumFin (fun i => a i k - P.integral μ (a i))) ^ 2) ≤ c * v :=
  P.secondMoment_average_le μ (fun i k => a i k - P.integral μ (a i)) hc hscale
    (fun i j hij => P.integral_centered_mul_centered_eq_zero μ (a i) (a j) hprob (hfact i j hij))
    hvar

private local instance : IsOrderedRing CutReal := cutOrderedRing

/-- Chebyshev's bound for a centered finite average under pairwise factorization of the
uncentered mixed expectations and a common variance bound. -/
theorem cutChebyshev_centeredAverage (μ : CutMeasure X) (P : FiniteMeasurablePartition X n)
    (a : Fin m → Fin n → CutReal) (hprob : μ.total = 1)
    {c v : CutReal} (hc : 0 ≤ c) (hscale : c * (m : CutReal) = 1)
    (hfact : ∀ i j, i ≠ j → P.integral μ (fun k => a i k * a j k) =
      P.integral μ (a i) * P.integral μ (a j))
    (hvar : ∀ i, P.integral μ (fun k => (a i k - P.integral μ (a i)) ^ 2) ≤ v)
    {f : X → CutReal}
    (hf : P.Represents (fun k => c * sumFin (fun i => a i k - P.integral μ (a i))) f)
    {ε : CutReal} (hε : BracketedReal.HasPositiveLowerBound ε)
    {mask : Fin n → Bool}
    (hmask : ∀ i, mask i = true ↔ ε ≤ BracketedReal.cutAbs
      (c * sumFin (fun j => a j i - P.integral μ (a j)))) :
    ∃ htail : MeasurableSet {x | ε ≤ BracketedReal.cutAbs (f x)},
      μ.value {x | ε ≤ BracketedReal.cutAbs (f x)} htail ≤
        (BracketedReal.reciprocalPositive ε hε) ^ 2 * (c * v) := by
  let avg (k : Fin n) := c * sumFin (fun i => a i k - P.integral μ (a i))
  have hm (i : Fin n) : mask i = true ↔ ε ≤ BracketedReal.cutAbs (avg i - 0) := by
    simpa only [sub_zero] using hmask i
  obtain ⟨h, hb⟩ := cutChebyshev_upperTail μ hf 0 hε hm
  have he : {x | ε ≤ BracketedReal.cutAbs (f x - 0)} = {x | ε ≤ BracketedReal.cutAbs (f x)} := by
    simp only [sub_zero]
  let ht : MeasurableSet {x | ε ≤ BracketedReal.cutAbs (f x)} := he ▸ h
  have hmass := μ.value_congr he h ht
  have hi : P.integral μ (fun k => BracketedReal.cutAbs (avg k - 0) ^ 2) =
      P.integral μ (fun k => avg k ^ 2) := by
    apply congrArg (P.integral μ)
    funext k
    rw [sub_zero, cutAbs_sq]
  change μ.value {x | ε ≤ BracketedReal.cutAbs (f x - 0)} h ≤
    (BracketedReal.reciprocalPositive ε hε) ^ 2 *
      P.integral μ (fun k => BracketedReal.cutAbs (avg k - 0) ^ 2) at hb
  rw [hmass, hi] at hb
  have hE := P.centeredSecondMoment_average_le μ a hprob hc hscale hfact hvar
  exact ⟨ht, hb.trans (mul_le_mul_of_nonneg_left hE
    (pow_nonneg (BracketedReal.reciprocalPositive_hasPositiveLowerBound hε).nonneg _))⟩

end FiniteMeasurablePartition

end PhiMeans.ChoiceFree
