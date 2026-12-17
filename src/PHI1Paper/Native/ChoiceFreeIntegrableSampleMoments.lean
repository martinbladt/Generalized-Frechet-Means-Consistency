module

public import PHI1Paper.Native.ChoiceFreeTruncatedSecondMoment
public import PHI1Paper.Native.ChoiceFreeSquareAverages
@[expose] public section

/-! # Finite sums and mixed moments of represented functions -/

namespace PhiMeans.ChoiceFree

open BracketedReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : CutMeasure Ω}

namespace SimpleL1Representation

def finiteSum {f : ℕ → Ω → CutReal} (R : ∀ i, SimpleL1Representation μ (f i)) :
    ∀ n, SimpleL1Representation μ (fun ω => partialSum (fun i => f i ω) n)
  | 0 => (UniformSimpleApproximation.const 0).toSimpleL1Representation μ
  | n + 1 => (finiteSum R n).add (R n)

theorem integral_finiteSum {f : ℕ → Ω → CutReal} (R : ∀ i, SimpleL1Representation μ (f i))
    (n : ℕ) : (finiteSum R n).integral = partialSum (fun i => (R i).integral) n := by
  induction n with
  | zero =>
    change ((UniformSimpleApproximation.const (X := Ω) 0).toSimpleL1Representation μ).integral = 0
    rw [UniformSimpleApproximation.integral_toSimpleL1Representation, UniformSimpleApproximation.integral_const,
      zero_mul]
  | succ n ih =>
    change ((finiteSum R n).add (R n)).integral =
      partialSum (fun i => (R i).integral) n + (R n).integral
    rw [integral_add, ih]

theorem partialSum_product (f : ℕ → CutReal) (a : CutReal) (n : ℕ) :
    a * partialSum f n = partialSum (fun i => a * f i) n := by
  induction n with
  | zero => exact mul_zero _
  | succ n ih =>
    change a * (partialSum f n + f n) = partialSum (fun i => a * f i) n + a * f n
    rw [mul_add, ih]

def finiteMixedSum {f : ℕ → Ω → CutReal}
    (P : ∀ i j, SimpleL1Representation μ (fun ω => f i ω * f j ω)) (i n : ℕ) :
    SimpleL1Representation μ (fun ω => f i ω * partialSum (fun j => f j ω) n) :=
  (funext fun ω => (partialSum_product (fun j => f j ω) (f i ω) n).symm) ▸ finiteSum (P i) n

theorem integral_finiteMixedSum {f : ℕ → Ω → CutReal}
    (P : ∀ i j, SimpleL1Representation μ (fun ω => f i ω * f j ω)) (i n : ℕ) :
    (finiteMixedSum P i n).integral = partialSum (fun j => (P i j).integral) n := by
  rw [← integral_finiteSum (P i) n]
  exact integral_congr_target _ _ (fun ω => partialSum_product _ _ _)

/-- Every finite sum has an integrable square when all its pair products
are represented. -/
def finiteSumSquare {f : ℕ → Ω → CutReal}
    (P : ∀ i j, SimpleL1Representation μ (fun ω => f i ω * f j ω)) :
    ∀ n, SimpleL1Representation μ (fun ω => partialSum (fun i => f i ω) n ^ 2)
  | 0 => by
    simpa only [partialSum, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (UniformSimpleApproximation.const (X := Ω) 0).toSimpleL1Representation μ
  | n + 1 => by
    have he (ω : Ω) :
        partialSum (fun i => f i ω) n ^ 2 + 2 * (f n ω * partialSum (fun i => f i ω) n) +
          f n ω * f n ω = partialSum (fun i => f i ω) (n + 1) ^ 2 := by
      rw [partialSum]
      ring
    exact (funext he) ▸ (((finiteSumSquare P n).add (smul 2 (finiteMixedSum P n n))).add (P n n))

private theorem partialSum_zero_prefix (g : ℕ → CutReal) (n : ℕ) (h : ∀ i < n, g i = 0) :
    partialSum g n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change partialSum g n + g n = 0
    rw [h n (Nat.lt_succ_self _), ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      BracketedReal.add_zero]

/-- A finite sum of represented variables with vanishing mixed moments has
second moment equal to the sum of its individual second moments. -/
theorem integral_finiteSumSquare_of_cross_zero {f : ℕ → Ω → CutReal}
    (P : ∀ i j, SimpleL1Representation μ (fun ω => f i ω * f j ω))
    (hcross : ∀ i j, j < i → (P i j).integral = 0) (n : ℕ) :
    (finiteSumSquare P n).integral = partialSum (fun i => (P i i).integral) n := by
  induction n with
  | zero =>
    have he : (finiteSumSquare P 0).integral =
        ((UniformSimpleApproximation.const (X := Ω) 0).toSimpleL1Representation μ).integral :=
      integral_congr_target _ _ (fun _ => by simp only [partialSum, zero_pow (by decide : (2 : ℕ) ≠ 0)])
    rw [he, UniformSimpleApproximation.integral_toSimpleL1Representation,
      UniformSimpleApproximation.integral_const, zero_mul]
    rfl
  | succ n ih =>
    let M := ((finiteSumSquare P n).add (smul 2 (finiteMixedSum P n n))).add (P n n)
    have he : (finiteSumSquare P (n + 1)).integral = M.integral := by
      apply integral_congr_target
      intro ω
      change partialSum (fun i => f i ω) (n + 1) ^ 2 =
        partialSum (fun i => f i ω) n ^ 2 + 2 * (f n ω * partialSum (fun i => f i ω) n) +
          f n ω * f n ω
      rw [partialSum]
      ring
    rw [he]
    dsimp only [M]
    rw [integral_add, integral_add, integral_smul, integral_finiteMixedSum,
      partialSum_zero_prefix (fun j => (P n j).integral) n (hcross n), mul_zero,
      BracketedReal.add_zero, ih, partialSum]

/-- A squared finite average is represented by scaling the square of the sum. -/
def finiteAverageSquare {f : ℕ → Ω → CutReal}
    (P : ∀ i j, SimpleL1Representation μ (fun ω => f i ω * f j ω)) (n : ℕ) :
    SimpleL1Representation μ (fun ω => cutAverage (fun i => f i ω) n ^ 2) := by
  let r := ofBase (fieldInverse (n : ConstructiveRational))
  have he : (fun ω => r ^ 2 * partialSum (fun i => f i ω) n ^ 2) =
      fun ω => cutAverage (fun i => f i ω) n ^ 2 := by
    funext ω
    change r ^ 2 * partialSum (fun i => f i ω) n ^ 2 =
      (partialSum (fun i => f i ω) n * r) ^ 2
    rw [mul_pow, mul_comm]
  exact he ▸ smul (r ^ 2) (finiteSumSquare P n)

theorem integral_finiteAverageSquare_of_cross_zero {f : ℕ → Ω → CutReal}
    (P : ∀ i j, SimpleL1Representation μ (fun ω => f i ω * f j ω))
    (hcross : ∀ i j, j < i → (P i j).integral = 0) (n : ℕ) :
    (finiteAverageSquare P n).integral =
      (ofBase (fieldInverse (n : ConstructiveRational))) ^ 2 *
        partialSum (fun i => (P i i).integral) n := by
  let r := ofBase (fieldInverse (n : ConstructiveRational))
  have h : (finiteAverageSquare P n).integral = (smul (r ^ 2) (finiteSumSquare P n)).integral := by
    apply integral_congr_target
    intro ω
    change (partialSum (fun i => f i ω) n * r) ^ 2 =
      r ^ 2 * partialSum (fun i => f i ω) n ^ 2
    rw [mul_pow, mul_comm]
  rw [h, integral_smul, integral_finiteSumSquare_of_cross_zero P hcross]

end SimpleL1Representation

end PhiMeans.ChoiceFree
