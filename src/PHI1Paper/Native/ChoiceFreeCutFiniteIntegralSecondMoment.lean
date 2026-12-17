module

public import PHI1Paper.Native.ChoiceFreeCutFiniteIntegralApproximation
public import PHI1Paper.Native.ChoiceFreeCutRelationalTruncation
public import PHI1Paper.Native.ChoiceFreeCutMeasurableScalarOperations
@[expose] public section

/-! # Weighted truncated moments from a finite lower integral

Only the bounded truncations have supplied L1 representations. The unbounded
nonnegative observable is assumed to have a finite lower simple integral.
One simple minorant and its small residual are used separately inside each
tail-estimate proof; no approximation sequence or event decisions are chosen.
-/

namespace PhiMeans.ChoiceFree.ExtendedCutIntegral

open Set BracketedReal SimpleL1Representation
set_option autoImplicit false

local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)

private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2000) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2000) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H

variable {X : Type*} [MeasurableSpace X]

private theorem cutAbs_nonnegative_eq {a : C} (ha : 0 ≤ a) : cutAbs a = a := by
  have hn : -a ≤ 0 := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) ha
    rwa [_root_.add_zero,neg_add_cancel] at H
  rw [cutAbs,posPart_of_nonneg ha,posPart_of_nonpos hn,_root_.add_zero]

private theorem two_nonnegative : (0 : C) ≤ 2 := natCastCut_nonneg 2

private theorem four_positive : HasPositiveLowerBound (4 : C) := by
  have h1 : HasPositiveLowerBound (1 : C) :=
    ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one
  have h14 : (1 : C) ≤ 1+3 := le_add_of_nonneg_right (natCastCut_nonneg 3)
  exact h1.mono (h14.trans_eq (by ring))

private theorem reciprocal_nonnegative (n : ℕ) : (0 : C) ≤ q (natReciprocal n) :=
  ofBase_le_iff.mpr (natReciprocal_pos n).le

private theorem sum_nonnegative (v : ℕ → C) (hv : ∀ i, 0 ≤ v i) (n : ℕ) :
    0 ≤ partialSum v n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact BracketedReal.add_nonneg ih (hv n)

private def normalizedSquareBlock {μ : CutMeasure X} (g : ℕ → X → C)
    (S : ∀ i, SimpleL1Representation μ (fun x => g i x ^ 2)) (N : ℕ) :
    ∀ n : ℕ, SimpleL1Representation μ
      (fun x => partialSum (fun k => q (natReciprocal (N+k)^2) * g (N+k) x^2) n)
  | 0 => (UniformSimpleApproximation.const 0).toSimpleL1Representation μ
  | n+1 => (normalizedSquareBlock g S N n).add
      (SimpleL1Representation.smul (q (natReciprocal (N+n)^2)) (S (N+n)))

private theorem integral_normalizedSquareBlock {μ : CutMeasure X} (g : ℕ → X → C)
    (S : ∀ i, SimpleL1Representation μ (fun x => g i x^2)) (N n : ℕ) :
    (normalizedSquareBlock g S N n).integral =
      partialSum (fun k => q (natReciprocal (N+k)^2) * (S (N+k)).integral) n := by
  induction n with
  | zero =>
    change ((UniformSimpleApproximation.const (X := X) 0).toSimpleL1Representation μ).integral = 0
    rw [UniformSimpleApproximation.integral_toSimpleL1Representation,
      UniformSimpleApproximation.integral_const,zero_mul]
  | succ n ih =>
    change ((normalizedSquareBlock g S N n).add
      (SimpleL1Representation.smul (q (natReciprocal (N+n)^2)) (S (N+n)))).integral = _
    rw [SimpleL1Representation.integral_add,SimpleL1Representation.integral_smul,ih,partialSum]

private theorem integerThreshold_ge (b : Q) :
    ∃ K : ℕ, q b ≤ ((K+1 : ℕ) : C) := by
  obtain ⟨K,hK⟩ := Archimedean.arch b (by decide : (0 : Q) < 1)
  rw [nsmul_eq_mul,mul_one] at hK
  refine ⟨K,?_⟩
  rw [← map_natCast (show Q →+* C from ofBaseRingHom) (K+1)]
  apply ofBase_le_iff.mpr (hK.trans ?_)
  rw [Nat.cast_succ]
  exact le_add_of_nonneg_right (by decide : (0 : Q) ≤ 1)

private theorem square_mono {a b : C} (ha : 0 ≤ a) (hab : a ≤ b) : a^2 ≤ b^2 := by
  simpa only [pow_two] using mul_le_mul_of_nonnegative ha ha hab hab

/-- A finite weighted square block is bounded by the actual lower integral
of one nonnegative simple-minorant residual. The residual need not have an
L1 representation or even a separately supplied measurability proof. -/
theorem truncations_weighted_secondMoment_bound_of_finiteValue
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) {f : X → C}
    (hprob : μ.total = 1) (hf : ∀ x, 0 ≤ f x)
    (E : ℕ → Set X) (g : ℕ → X → C)
    (hgm : ∀ k, HasMeasurableCutLowerRays (g k))
    (S : ∀ k, SimpleL1Representation μ (fun x => g k x^2))
    (hzero : ∀ k x, x ∈ E k → g k x = 0)
    (hretain : ∀ k x, x ∉ E k → g k x = f x)
    (hhigh : ∀ k x, x ∈ E k → (k : C) ≤ cutAbs (f x))
    (hlow : ∀ k x, x ∉ E k → cutAbs (f x) ≤ ((k+1 : ℕ) : C))
    (s : CutSimpleFunction X) (hs : Minorant f s)
    (hR : HasFiniteValue μ (fun x => f x-s.toFun x))
    (K N n : ℕ)
    (hS : ∀ x, cutAbs (s.toFun x)+cutAbs (s.toFun x) ≤ ((K+1 : ℕ) : C)) :
    partialSum (fun k => q (natReciprocal (N+k)^2) * (S (N+k)).integral) n ≤
      4 * finiteValue em μ (fun x => f x-s.toFun x)
        (fun x => sub_nonneg.mpr (hs x).2) hR +
        q (((((K+2 : ℕ) : Q)^2)+(((K+2 : ℕ) : Q)^2))*natReciprocal N) := by
  let R := fun x => f x-s.toFun x
  have hRn : ∀ x, 0 ≤ R x := fun x => sub_nonneg.mpr (hs x).2
  let cQ := (((K+2 : ℕ) : Q)^2)
  let c : C := q ((cQ+cQ)*natReciprocal N)
  have hc : 0 ≤ c := ofBase_le_iff.mpr
    (mul_nonneg (_root_.add_nonneg (sq_nonneg _) (sq_nonneg _)) (natReciprocal_pos N).le)
  let block := fun x => partialSum (fun k => q (natReciprocal (N+k)^2) * g (N+k) x^2) n
  have hg0 (k : ℕ) (x : X) : 0 ≤ g k x := by
    rcases em (x ∈ E k) with hx | hx
    · rw [hzero k x hx]
    · rw [hretain k x hx]; exact hf x
  have hbn : ∀ x, 0 ≤ block x := by
    intro x
    apply sum_nonnegative
    intro k
    apply mul_nonneg (ofBase_le_iff.mpr (pow_nonneg (natReciprocal_pos _).le _))
    simpa only [pow_two] using mul_nonneg (hg0 (N+k) x) (hg0 (N+k) x)
  have hbm : HasMeasurableCutLowerRays block := by
    apply HasMeasurableCutLowerRays.sumPrefix em
    intro k
    apply HasMeasurableCutLowerRays.mul em (HasMeasurableCutLowerRays.const em _)
    simpa only [pow_two] using HasMeasurableCutLowerRays.mul em (hgm (N+k)) (hgm (N+k))
  let hB := hasFiniteValue_of_representation μ (normalizedSquareBlock g S N n)
  have hPoint : ∀ x, block x ≤ 4*R x+c := by
    intro x
    have H (k : ℕ) (y : X) : g k y = 0 ∨
        (g k y = f y ∧ cutAbs (f y) ≤ ((k+1 : ℕ) : C)) := by
      rcases em (y ∈ E k) with hy | hy
      · exact Or.inl (hzero k y hy)
      · exact Or.inr ⟨hretain k y hy,hlow k y hy⟩
    obtain ⟨h1,h2⟩ := partialSum_normalizedSquare_le f g H N n x
    have hAbs : cutAbs (f x+(-1)*s.toFun x) = R x := by
      rw [show f x+(-1)*s.toFun x = f x-s.toFun x by ring]
      exact cutAbs_nonnegative_eq (hRn x)
    rcases em (x ∈ E (K+1)) with hx | hx
    · have hp := cutAbs_le_twice_absSub ((hS x).trans (hhigh (K+1) x hx))
      rw [hAbs] at hp
      calc
        _ ≤ 2*cutAbs (f x) := h1
        _ ≤ 2*(2*R x) := mul_le_mul_of_nonneg_left hp two_nonnegative
        _ = 4*R x := by ring
        _ ≤ _ := le_add_of_nonneg_right hc
    · have hp : cutAbs (f x) ≤ ((K+2 : ℕ) : C) := hlow (K+1) x hx
      have hCast : q (((K+2 : ℕ) : Q)) = ((K+2 : ℕ) : C) :=
        map_natCast (show Q →+* C from ofBaseRingHom) (K+2)
      have he : (((K+2 : ℕ) : C)^2) = q cQ := by
        rw [← hCast,pow_two,← ofBase_mul]
        exact congrArg ofBase (pow_two _).symm
      calc
        _ ≤ 2*(cutAbs (f x)^2*q (natReciprocal N)) := h2
        _ ≤ 2*((((K+2 : ℕ) : C)^2)*q (natReciprocal N)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (square_mono (cutAbs_nonneg _) hp)
              (reciprocal_nonnegative N)) two_nonnegative
        _ = c := by rw [he]; dsimp [c]; rw [ofBase_mul,ofBase_add]; ring
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg four_positive.nonneg (hRn x))
  have hIntegral := finiteValue_le_affine em μ hRn hbn hR hB four_positive hc hPoint
  rw [finiteValue_eq_representation em μ hbn (HasMeasurableCutLowerRays.thresholds em hbm)
      (normalizedSquareBlock g S N n) hB,
    integral_normalizedSquareBlock,hprob,mul_one] at hIntegral
  exact hIntegral

/-- The first lower moment suffices for summable weighted second moments
of measurable truncations with the stated unit-width bounds. -/
theorem truncations_weighted_secondMoment_small_of_finiteValue
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) {f : X → C}
    (hprob : μ.total = 1) (hf : ∀ x, 0 ≤ f x) (hFin : HasFiniteValue μ f)
    (E : ℕ → Set X) (g : ℕ → X → C)
    (hgm : ∀ k, HasMeasurableCutLowerRays (g k))
    (S : ∀ k, SimpleL1Representation μ (fun x => g k x^2))
    (hzero : ∀ k x, x ∈ E k → g k x = 0)
    (hretain : ∀ k x, x ∉ E k → g k x = f x)
    (hhigh : ∀ k x, x ∈ E k → (k : C) ≤ cutAbs (f x))
    (hlow : ∀ k x, x ∉ E k → cutAbs (f x) ≤ ((k+1 : ℕ) : C)) :
    ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => q (natReciprocal (N+k)^2) * (S (N+k)).integral) n ≤ q ε := by
  intro ε hε
  obtain ⟨half,hhalf,hhalfε⟩ := UniformSimpleApproximation.exists_rational_half hε
  obtain ⟨quarter,hquarter,hquarterHalf⟩ := UniformSimpleApproximation.exists_rational_half hhalf
  obtain ⟨δ,hδ,hδquarter⟩ := UniformSimpleApproximation.exists_rational_half hquarter
  obtain ⟨s,hs,hR,hSmall⟩ := exists_simpleMinorant_residual_small em μ hf hFin hδ
  let R := fun x => f x-s.toFun x
  let I := finiteValue em μ R (fun x => sub_nonneg.mpr (hs x).2) hR
  obtain ⟨b,_hb,hbnd⟩ := (s.map cutAbs).exists_rational_upper_bound
  obtain ⟨K,hK⟩ := integerThreshold_ge (b+b)
  let cQ := (((K+2 : ℕ) : Q)^2)
  obtain ⟨N,hN⟩ := exists_mul_natReciprocal_lt (cQ+cQ) hhalf
  have hS (x : X) : cutAbs (s.toFun x)+cutAbs (s.toFun x) ≤ ((K+1 : ℕ) : C) := by
    calc
      _ ≤ q b+q b := BracketedReal.add_le_add (hbnd x) (hbnd x)
      _ = q (b+b) := (ofBase_add _ _).symm
      _ ≤ _ := hK
  refine ⟨N,fun n => ?_⟩
  have hIntegral := truncations_weighted_secondMoment_bound_of_finiteValue em μ hprob hf
    E g hgm S hzero hretain hhigh hlow s hs hR K N n hS
  have hI : 4*I ≤ q half := by
    calc
      _ ≤ 4*q δ := mul_le_mul_of_nonneg_left hSmall four_positive.nonneg
      _ = (q δ+q δ)+(q δ+q δ) := by ring
      _ = _ := by rw [← ofBase_add,hδquarter,← ofBase_add,hquarterHalf]
  have hc : q ((cQ+cQ)*natReciprocal N) ≤ q half :=
    ofBase_le_iff.mpr (hN N le_rfl).le
  calc
    _ ≤ 4*I+q ((cQ+cQ)*natReciprocal N) := hIntegral
    _ ≤ q half+q half := BracketedReal.add_le_add hI hc
    _ = _ := by rw [← ofBase_add,hhalfε]

/-- Diagonal relational truncations have summable weighted second moments
from an actual finite first lower integral. Square representations may be
constructed independently for each bounded truncation. -/
theorem integerTruncation_weighted_secondMoment_small_of_finiteValue
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) {f : X → C}
    (hprob : μ.total = 1) (hf : ∀ x, 0 ≤ f x)
    (hm : HasMeasurableCutLowerRays f) (hFin : HasFiniteValue μ f)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (S : ∀ k, SimpleL1Representation μ (fun x => relationalIntegerTruncation f k hE em x^2)) :
    ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => q (natReciprocal (N+k)^2) * (S (N+k)).integral) n ≤ q ε := by
  apply truncations_weighted_secondMoment_small_of_finiteValue em μ hprob hf hFin
    (integerTruncationEvent f) (fun k => relationalIntegerTruncation f k hE em)
    (fun k => HasMeasurableCutLowerRays.integerTruncate em hm hE k) S
  · intro k x hx
    exact relationalIntegerTruncation_of_mem f k hE em hx
  · intro k x hx
    exact relationalIntegerTruncation_of_not_mem f k hE em hx
  · intro k x hx
    have hStep : (k : C) ≤ ((k+1 : ℕ) : C) := by
      rw [Nat.cast_succ]
      have hOne : (0 : C) ≤ 1 := by
        simpa only [Nat.cast_one] using natCastCut_nonneg 1
      exact le_add_of_nonneg_right hOne
    exact hStep.trans hx
  · intro k x hx
    have H := cutAbs_relationalIntegerTruncation_le f k hE em x
    rw [relationalIntegerTruncation_of_not_mem f k hE em hx] at H
    exact H

set_option maxHeartbeats 1200000 in
/-- The bounded truncation representations have summable weighted
centered variances; the original function needs only its first lower moment. -/
theorem integerTruncation_weighted_variance_small_of_finiteValue
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) {f : X → C}
    (hprob : μ.total = 1) (hf : ∀ x, 0 ≤ f x)
    (hm : HasMeasurableCutLowerRays f) (hFin : HasFiniteValue μ f)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (B : ∀ k, SimpleL1Representation μ (relationalIntegerTruncation f k hE em)) :
    ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => q (natReciprocal (N+k)^2) *
        ((B (N+k)).centeredSquare
          ((B (N+k)).squareBounded (natCastCut_nonneg (N+k+1))
            (cutAbs_relationalIntegerTruncation_le f (N+k) hE em))).integral) n ≤ q ε := by
  let S : ∀ k, SimpleL1Representation μ
      (fun x => relationalIntegerTruncation f k hE em x^2) :=
    fun k => (B k).squareBounded (natCastCut_nonneg (k+1))
      (cutAbs_relationalIntegerTruncation_le f k hE em)
  have hTail := integerTruncation_weighted_secondMoment_small_of_finiteValue
    em μ hprob hf hm hFin hE S
  exact weighted_centeredVariance_small_of_secondMoment
    (g := fun k => relationalIntegerTruncation f k hE em) B S hprob hTail

end PhiMeans.ChoiceFree.ExtendedCutIntegral
