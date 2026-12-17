module

public import PHI1ACFree.AtomSymmetry
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # The literal rational probability law behind the atom completion

The article's finite expectation is defined on the same explicit rooted
principal/threshold atoms as the integer completion.  Its probabilities
are the integer weights divided by their proved total.  All finite sums
are recursive; no probability law or expectation identity is supplied.
-/
namespace PHI1Paper.RationalTreeCompletion
open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra TreeAtoms NormalizedCompletion
set_option autoImplicit false
local notation "Q" => ConstructiveRational
local notation "C" => CutReal
local instance (priority := 2500) : IsOrderedRing Q := explicitOrderedRing
local instance (priority := 2500) : Nontrivial Q :=
  (inferInstance : IsStrictOrderedRing Q).toNontrivial
local instance (priority := 2500) : Inv Q :=
  (inferInstance : Field Q).toDivisionRing.toDivInvMonoid.toInv

theorem inverse_nonzero_explicit {a : Q} (ha : a≠0) : a⁻¹≠0 := by
  intro hi
  have h := mul_inv_cancel₀ ha
  rw [hi,mul_zero] at h
  exact ConstructiveRational.one_ne_zero h.symm

theorem inverse_eq_of_mul_explicit (a b : Q) (h : a*b=1) : a⁻¹=b := by
  have ha : a≠0 := by
    intro hz
    rw [hz,zero_mul] at h
    exact ConstructiveRational.one_ne_zero h.symm
  have hh := congrArg (fun z : Q => a⁻¹*z) h
  rw [← mul_assoc,inv_mul_cancel₀ ha,one_mul,mul_one] at hh
  exact hh.symm

/-- The rational order decides the cases used by the division laws.
The generic division-monoid bridge makes those decisions classically. -/
@[reducible] def explicitDivisionCommMonoid : DivisionCommMonoid Q where
  toDivInvMonoid := (inferInstance : Field Q).toDivisionRing.toDivInvMonoid
  mul_comm := mul_comm
  inv_inv a := by
    by_cases ha : a=0
    · rw [ha,inv_zero,inv_zero]
    · exact inverse_eq_of_mul_explicit _ _ (inv_mul_cancel₀ ha)
  mul_inv_rev a b := by
    by_cases ha : a=0
    · rw [ha,zero_mul,inv_zero,mul_zero]
    · by_cases hb : b=0
      · rw [hb,mul_zero,inv_zero,zero_mul]
      · apply inverse_eq_of_mul_explicit
        calc
          a*b*(b⁻¹*a⁻¹)=a*(b*b⁻¹)*a⁻¹ := by ac_rfl
          _ = 1 := by rw [mul_inv_cancel₀ hb,mul_one,mul_inv_cancel₀ ha]
  inv_eq_of_mul := inverse_eq_of_mul_explicit

theorem explicitNoZeroDivisors : NoZeroDivisors Q := {
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    by_cases ha : a=0
    · exact Or.inl ha
    · right
      have hh := congrArg (fun z : Q => a⁻¹*z) h
      rw [← mul_assoc,inv_mul_cancel₀ ha,one_mul,mul_zero] at hh
      exact hh
}

local instance (priority := 3000) : DivisionCommMonoid Q := explicitDivisionCommMonoid
local instance (priority := 3000) : NoZeroDivisors Q := explicitNoZeroDivisors

theorem inverse_product_explicit (a b : Q) : (a*b)⁻¹=b⁻¹*a⁻¹ :=
  explicitDivisionCommMonoid.mul_inv_rev a b

theorem inverse_positive_explicit {a : Q} (ha : 0<a) : 0<a⁻¹ := by
  apply lt_of_not_ge
  intro h
  have hh := mul_le_mul_of_nonneg_left h ha.le
  rw [mul_inv_cancel₀ ha.ne',mul_zero] at hh
  exact (not_le_of_gt (zero_lt_one_explicit : (0 : Q)<1)) hh

theorem multiply_left_cancel_explicit (a : Q) (ha : a≠0) {x y : Q}
    (h : a*x=a*y) : x=y := by
  have hh := congrArg (fun z : Q => a⁻¹*z) h
  simpa only [← mul_assoc,inv_mul_cancel₀ ha,one_mul] using hh

theorem covariance_polynomial (T N J A B iT iN : Q)
    (hT : T*iT=1) (hN : N*iN=1) :
    (T*N)*(N*(iT*J-(A*iN)*(B*iN)))=N*N*J-T*A*B := by
  calc
    _ = N*N*(T*iT)*J-T*A*B*(N*iN)*(N*iN) := by ring
    _ = _ := by rw [hT,hN,mul_one,mul_one,mul_one]

def total (n : ℕ) : ℕ := 2^(n-1)*2*n.choose 2

theorem total_positive {n : ℕ} (hn : 2≤n) : 0<total n :=
  Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (by decide)) (Nat.choose_pos hn)

theorem total_eq_root_factor (n : ℕ) : total n=n*(n-1)*2^(n-1) := by
  rw [two_choose_two]
  unfold total
  ring

theorem total_eq_power_choose {n : ℕ} (hn : 0<n) : total n=2^n*n.choose 2 := by
  have h : (n-1).succ=n := by omega
  unfold total
  rw [← Nat.pow_succ,h]

theorem atom_total (n : ℕ) (hn : 0<n) :
    (totalWeight n : Q)=(total n : Q) := by
  rw [totalWeight_choose_formula n hn]
  simp only [total,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

def probability {n : ℕ} (ω : Atom n) : Q := (total n : Q)⁻¹*(weight ω : Q)

def expectation {n : ℕ} (f : Atom n → Q) : Q :=
  (total n : Q)⁻¹*atomSum (fun ω => (weight ω : Q)*f ω)

def indicator {n : ℕ} (A : Mask n) (ω : Atom n) : Q :=
  if Accepts A ω then 1 else 0

def marginalProbability {n : ℕ} (A : Mask n) : Q :=
  ((card A).choose 2 : Q)*(n.choose 2 : Q)⁻¹

def jointProbability {n : ℕ} (A B : Mask n) : Q :=
  expectation (fun ω => indicator A ω*indicator B ω)

def epsilon (n : ℕ) : Q := (((n-1 : ℕ) : Q)*(2 : Q)^(n-1))⁻¹

theorem cast_total_ne_zero {n : ℕ} (hn : 2≤n) : (total n : Q)≠0 :=
  (nat_cast_pos_explicit (total_positive hn)).ne'

theorem probability_nonnegative {n : ℕ} (hn : 2≤n) (ω : Atom n) :
    0≤probability ω :=
  mul_nonneg (inverse_positive_explicit (nat_cast_pos_explicit (total_positive hn))).le
    (nat_cast_nonneg_explicit _)

theorem probability_positive_iff {n : ℕ} (hn : 2≤n) (ω : Atom n) :
    0<probability ω ↔ 0<weight ω := by
  have hT : (0 : Q)<(total n : Q) := nat_cast_pos_explicit (total_positive hn)
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos (weight ω) with hw | hw
    · unfold probability at h
      rw [hw,Nat.cast_zero,mul_zero] at h
      exact False.elim ((lt_irrefl _) h)
    · exact hw
  · intro h
    exact mul_pos (inverse_positive_explicit hT) (nat_cast_pos_explicit h)

theorem probability_sum_one {n : ℕ} (hn : 2≤n) :
    atomSum (probability (n := n))=1 := by
  unfold probability
  rw [atomSum_mul_left]
  change (total n : Q)⁻¹*totalWeight n=1
  rw [atom_total n (by omega),inv_mul_cancel₀ (cast_total_ne_zero hn)]

theorem expectation_eq_probability_sum {n : ℕ} (f : Atom n → Q) :
    expectation f=atomSum (fun ω => probability ω*f ω) := by
  unfold expectation probability
  rw [← atomSum_mul_left]
  apply congrArg atomSum
  funext ω
  exact (mul_assoc _ _ _).symm

theorem probability_principal {n : ℕ} (hn : 2≤n) (i : Fin n) (U : Mask n)
    (hU : bit U i=false ∧ 0<card U) :
    probability (principal i U)=(n : Q)⁻¹*epsilon n := by
  unfold probability
  rw [show weight (principal i U)=1 from if_pos hU,Nat.cast_one,mul_one]
  rw [total_eq_root_factor]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,epsilon,inverse_product_explicit]
  ac_rfl

theorem probability_threshold {n : ℕ} (hn : 2≤n) (i k : Fin n) (hk : 0<k.val) :
    probability (threshold i k)=(n : Q)⁻¹*
      (((n-1 : ℕ) : Q)⁻¹-epsilon n*(2 : Q)^(k.val-1)) := by
  have hm : (0 : Q)<((n-1 : ℕ) : Q) := nat_cast_pos_explicit (by omega)
  have hP : (2 : Q)^(n-1)≠0 := pow_ne_zero _ (by decide)
  unfold probability
  rw [show weight (threshold i k)=2^(n-1)-2^(k.val-1) from if_pos hk,
    Nat.cast_sub (Nat.pow_le_pow_right (by decide) (by have := k.isLt; omega)),
    Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,total_eq_root_factor]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,epsilon,inverse_product_explicit]
  calc
    _ = (n : Q)⁻¹*(((n-1 : ℕ) : Q)⁻¹*
      (((2 : Q)^(n-1))⁻¹*(2 : Q)^(n-1))-
      ((2 : Q)^(n-1))⁻¹*((n-1 : ℕ) : Q)⁻¹*(2 : Q)^(k.val-1)) := by
        rw [mul_sub,mul_sub]
        congr 1 <;> ac_rfl
    _ = _ := by rw [inv_mul_cancel₀ hP,mul_one]

theorem expectation_indicator {n : ℕ} (hn : 2≤n) (A : Mask n)
    (hA : 0<card A) : expectation (indicator A)=marginalProbability A := by
  have hN : (n.choose 2 : Q)≠0 := (nat_cast_pos_explicit (Nat.choose_pos hn)).ne'
  have hsum : atomSum (fun ω => (weight ω : Q)*indicator A ω)=marginal A := by
    apply congrArg atomSum
    funext ω
    unfold indicator
    split <;> simp only [mul_one,mul_zero]
  rw [expectation,hsum,marginal_choose_formula A hA]
  unfold marginalProbability
  apply multiply_left_cancel_explicit (total n : Q) (cast_total_ne_zero hn)
  rw [← mul_assoc,mul_inv_cancel₀ (cast_total_ne_zero hn),one_mul]
  unfold total
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ = (2 : Q)*((card A).choose 2 : Q)*(2 : Q)^(n-1)*
        ((n.choose 2 : Q)*(n.choose 2 : Q)⁻¹) := by rw [mul_inv_cancel₀ hN,mul_one]
    _ = _ := by simp only [mul_assoc,mul_comm,mul_left_comm]

theorem jointProbability_eq_jointMarginal {n : ℕ} (A B : Mask n) :
    jointProbability A B=(total n : Q)⁻¹*jointMarginal A B := by
  unfold jointProbability expectation jointMarginal
  congr 1
  apply congrArg atomSum
  funext ω
  unfold indicator
  by_cases ha : Accepts A ω <;> by_cases hb : Accepts B ω <;>
    simp only [ha,hb,true_and,false_and,and_false,↓reduceIte,mul_one,mul_zero]

def rationalCompletion {n : ℕ} (A B : Mask n) : Q :=
  scaledGram ((weightDenominator n : Q)⁻¹)
    (fun A => (denominator A : Q)⁻¹) A B

/-- The literal integer weighted Gram matrix equals the article's finite
probability covariance formula, with all normalizations derived. -/
theorem completion_eq_covariance {n : ℕ} (hn : 2≤n) (A B : Mask n)
    (hA : Proper A) (hB : Proper B) :
    rationalCompletion A B=
      (n.choose 2 : Q)*(jointProbability A B-marginalProbability A*marginalProbability B)*
        (denominator A : Q)⁻¹*(denominator B : Q)⁻¹ := by
  have hN : (n.choose 2 : Q)≠0 := (nat_cast_pos_explicit (Nat.choose_pos hn)).ne'
  have hW : (weightDenominator n : Q)=(total n : Q)*(n.choose 2 : Q) := by
    simp only [weightDenominator,total,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hG : (gram A B : Q)=(n.choose 2 : Q)*(n.choose 2 : Q)*jointMarginal A B-
      (total n : Q)*((card A).choose 2 : Q)*((card B).choose 2 : Q) := by
    rw [gram_covariance_identity,marginal_choose_formula A (by have := hA.1; omega),
      marginal_choose_formula B (by have := hB.1; omega),totalWeight_choose_formula n (by omega)]
    simp only [total,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  have hcore : (weightDenominator n : Q)⁻¹*(gram A B : Q)=
      (n.choose 2 : Q)*(jointProbability A B-marginalProbability A*marginalProbability B) := by
    apply multiply_left_cancel_explicit (weightDenominator n : Q)
      (nat_cast_pos_explicit (weightDenominator_positive hn)).ne'
    rw [← mul_assoc,mul_inv_cancel₀ (nat_cast_pos_explicit (weightDenominator_positive hn)).ne',one_mul]
    rw [hG,hW,jointProbability_eq_jointMarginal,marginalProbability,marginalProbability]
    exact (covariance_polynomial _ _ _ _ _ _ _
      (mul_inv_cancel₀ (cast_total_ne_zero hn)) (mul_inv_cancel₀ hN)).symm
  unfold rationalCompletion scaledGram
  calc
    _ = ((weightDenominator n : Q)⁻¹*(gram A B : Q))*
        (denominator A : Q)⁻¹*(denominator B : Q)⁻¹ := by
          dsimp only
          simp only [mul_assoc,mul_comm,mul_left_comm]
    _ = _ := by rw [hcore]

theorem rationalCompletion_positive {n : ℕ} (hn : 2≤n) (a : Mask n → Q)
    (ha : ProperSupport a) (hne : a≠0) : 0<quadratic rationalCompletion a := by
  have hscaled : ProperSupport (fun A => (denominator A : Q)⁻¹*a A) := by
    intro A hA
    change (denominator A : Q)⁻¹*a A=0
    rw [ha A hA,mul_zero]
  have hnz : (fun A => (denominator A : Q)⁻¹*a A)≠0 := by
    intro hz
    apply hne
    funext A
    by_cases hA : Proper A
    · have hD : (denominator A : Q)≠0 := (nat_cast_pos_explicit (denominator_positive hA)).ne'
      exact (mul_eq_zero.mp (congrFun hz A)).resolve_left (inverse_nonzero_explicit hD)
    · exact ha A hA
  unfold rationalCompletion
  rw [quadratic_scaledGram]
  exact mul_pos (inverse_positive_explicit (nat_cast_pos_explicit (weightDenominator_positive hn)))
    (gram_positive_on_proper_support hn _ hscaled hnz)

theorem rationalCompletion_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (A B : Mask n) :
    rationalCompletion (MaskPermutations.relabel σ A) (MaskPermutations.relabel σ B)=
      rationalCompletion A B := by
  unfold rationalCompletion scaledGram
  dsimp only
  rw [AtomSymmetry.denominator_relabel,AtomSymmetry.denominator_relabel,
    AtomSymmetry.gram_relabel]

theorem ofBase_finSum {m : ℕ} (f : Fin m → Q) :
    BracketedReal.ofBase (finSum f)=finSum (fun i => (BracketedReal.ofBase (f i) : C)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change BracketedReal.ofBase (f 0+finSum (fun i => f i.succ))=_
    rw [BracketedReal.ofBase_add,ih]
    rfl

theorem ofBase_maskSum {n : ℕ} (f : Mask n → Q) :
    BracketedReal.ofBase (sum f)=sum (fun A => (BracketedReal.ofBase (f A) : C)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change BracketedReal.ofBase (sum (fun A => f (false,A))+sum (fun A => f (true,A)))=_
    rw [BracketedReal.ofBase_add,ih,ih]
    rfl

theorem ofBase_atomSum {n : ℕ} (f : Atom n → Q) :
    BracketedReal.ofBase (atomSum f)=atomSum (fun ω => (BracketedReal.ofBase (f ω) : C)) := by
  unfold atomSum
  simp only [ofBase_finSum,BracketedReal.ofBase_add,ofBase_maskSum]

theorem ofBase_feature {n : ℕ} (A : Mask n) (ω : Atom n) :
    BracketedReal.ofBase (feature A ω : Q)=(feature A ω : C) := by
  unfold feature
  simp only [sub_eq_add_neg,BracketedReal.ofBase_add,BracketedReal.ofBase_neg,
    BracketedReal.ofBase_mul,ofBase_natCast]
  by_cases h : Accepts A ω
  · rw [if_pos h,if_pos h]
    rfl
  · rw [if_neg h,if_neg h]
    rfl

theorem ofBase_gram {n : ℕ} (A B : Mask n) :
    BracketedReal.ofBase (gram A B : Q)=(gram A B : C) := by
  unfold gram
  rw [ofBase_atomSum]
  apply congrArg atomSum
  funext ω
  rw [BracketedReal.ofBase_mul,BracketedReal.ofBase_mul,ofBase_natCast,
    ofBase_feature,ofBase_feature]

/-- The rational expectation completion is exactly the certified native
integer-atom completion, not merely a matrix with the same compatible entries. -/
theorem ofBase_rationalCompletion {n : ℕ} (A B : Mask n) :
    BracketedReal.ofBase (rationalCompletion A B)=NormalizedCompletion.completion A B := by
  unfold rationalCompletion NormalizedCompletion.completion scaledGram
  simp only [BracketedReal.ofBase_mul,ofBase_gram]
  rfl

end PHI1Paper.RationalTreeCompletion
