module

public import PHI1Paper.Native.ChoiceFreeTruncatedIntegral
public import PHI1ACFree.Native.ChoiceFreeSummableBounds
@[expose] public section

/-! # Second moments for truncated integrable samples -/

namespace PhiMeans.ChoiceFree

open Set BracketedReal

variable {X : Type*} [MeasurableSpace X]

private local instance (priority := 2000) : IsOrderedRing ConstructiveRational :=
  BracketedReal.orderedRingOfStrictLinearOrder

private local instance : IsOrderedRing CutReal := FiniteMeasurablePartition.cutOrderedRing

private theorem cutNeg_mono {a b : CutReal} (h : a ≤ b) : -b ≤ -a := by
  have hp := BracketedReal.add_le_add h (BracketedReal.le_refl (-a + -b))
  have he₁ : a + (-a + -b) = -b := by abel
  have he₂ : b + (-a + -b) = -a := by abel
  rwa [he₁, he₂] at hp

private def cutMeet (x y : CutReal) : CutReal := -((-x) ⊔ (-y))

private theorem cutMeet_le_left (x y : CutReal) : cutMeet x y ≤ x := by
  have h := cutNeg_mono (le_sup_left (a := -x) (b := -y))
  rwa [neg_neg] at h

theorem cutMeet_le_right (x y : CutReal) : cutMeet x y ≤ y := by
  have h := cutNeg_mono (le_sup_right (a := -x) (b := -y))
  rwa [neg_neg] at h

theorem le_cutMeet {x y z : CutReal} (hx : x ≤ y) (hy : x ≤ z) : x ≤ cutMeet y z := by
  have h := cutNeg_mono (sup_le (cutNeg_mono hx) (cutNeg_mono hy))
  rwa [neg_neg] at h

private theorem cutMeet_mono {x y z w : CutReal} (h : x ≤ z) (h' : y ≤ w) :
    cutMeet x y ≤ cutMeet z w := le_cutMeet ((cutMeet_le_left _ _).trans h) ((cutMeet_le_right _ _).trans h')

theorem cutMeet_eq_left {x y : CutReal} (h : x ≤ y) : cutMeet x y = x :=
  BracketedReal.le_antisymm (cutMeet_le_left _ _) (le_cutMeet (BracketedReal.le_refl _) h)

private theorem cutMeet_add (x y c : CutReal) : cutMeet x y + c = cutMeet (x + c) (y + c) := by
  unfold cutMeet
  rw [show -(x + c) = -c + -x by abel, show -(y + c) = -c + -y by abel, ← BracketedReal.add_sup]
  abel

theorem cutDistance_meet_right_le (c x y : CutReal) :
    cutDistanceData.dist (cutMeet x c) (cutMeet y c) ≤ cutDistanceData.dist x y := by
  let r := cutDistanceData.dist x y
  have hr : 0 ≤ r := cutDistanceData.nonnegative _ _
  have h := (cutDistanceData_dist_le_iff hr).mp (BracketedReal.le_refl r)
  have hc : c ≤ c + r := by
    have hp : c + 0 ≤ c + r := BracketedReal.add_le_add (BracketedReal.le_refl _) hr
    rwa [_root_.add_zero] at hp
  apply (cutDistanceData_dist_le_iff hr).mpr
  refine ⟨?_, ?_⟩
  · rw [cutMeet_add]
    exact cutMeet_mono h.1 hc
  · rw [cutMeet_add]
    exact cutMeet_mono h.2 hc

private theorem cutAbs_nonnegative_eq {x : CutReal} (hx : 0 ≤ x) : cutAbs x = x := by
  have hn := cutNeg_mono hx
  rw [neg_zero] at hn
  rw [cutAbs, posPart_of_nonneg hx, posPart_of_nonpos hn, _root_.add_zero]

theorem cutDistance_sq_le_of_bounds {c x y : CutReal} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxc : x ≤ c) (hyc : y ≤ c) :
    cutDistanceData.dist (x ^ 2) (y ^ 2) ≤ (c + c) * cutDistanceData.dist x y := by
  change cutAbs (x ^ 2 - y ^ 2) ≤ (c + c) * cutAbs (x - y)
  rw [show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring]
  apply (cutAbs_mul_le _ _).trans
  rw [cutAbs_nonnegative_eq (BracketedReal.add_nonneg hx hy)]
  exact mul_le_mul_of_nonneg_right (BracketedReal.add_le_add hxc hyc) (cutAbs_nonneg _)

private theorem cutMeet_eq_right {x y : CutReal} (h : y ≤ x) : cutMeet x y = y :=
  BracketedReal.le_antisymm (cutMeet_le_right _ _) (le_cutMeet h (BracketedReal.le_refl _))

local notation "𝓇[" n "]" => (ofBase (natReciprocal n) : CutReal)

private theorem cutReciprocal_nonneg (n : ℕ) : 0 ≤ 𝓇[n] :=
  ofBase_le_iff.mpr (natReciprocal_pos n).le

private theorem cutReciprocal_mul_cast (n : ℕ) : 𝓇[n] * ((n + 1 : ℕ) : CutReal) = 1 := by
  have he : (ofBase (((n + 1 : ℕ) : ConstructiveRational)) : CutReal) = ((n + 1 : ℕ) : CutReal) :=
    map_natCast (ofBaseRingHom (Q := ConstructiveRational)) (n + 1)
  rw [← he, ← ofBase_mul, natReciprocal_mul_cast]
  rfl

private theorem cutReciprocal_succ_le (n : ℕ) : 𝓇[n + 1] ≤ 𝓇[n] := by
  have hn := natReciprocal_pos (n + 1)
  have he : natReciprocal (n + 1) * ((n + 1 : ℕ) : ConstructiveRational) + natReciprocal (n + 1) = 1 := by
    calc
      _ = natReciprocal (n + 1) * (((n + 1 : ℕ) : ConstructiveRational) + 1) := by ring
      _ = _ := by rw [← Nat.cast_succ]; exact natReciprocal_mul_cast (n + 1)
  have hp := (le_add_of_nonneg_right (a := natReciprocal (n + 1) * ((n + 1 : ℕ) : ConstructiveRational))
    hn.le).trans_eq he
  have hc := mul_le_mul_of_nonneg_right hp (natReciprocal_pos n).le
  rw [mul_assoc, mul_comm (((n + 1 : ℕ) : ConstructiveRational)) (natReciprocal n),
    natReciprocal_mul_cast, mul_one, one_mul] at hc
  exact ofBase_le_iff.mpr hc

/-- The nonnegative upper envelope for the remaining weighted square terms. -/
private def momentPotential (t : CutReal) (n : ℕ) : CutReal := cutMeet t (t ^ 2 * 𝓇[n])

private theorem momentPotential_nonneg {t : CutReal} (ht : 0 ≤ t) (n : ℕ) : 0 ≤ momentPotential t n :=
  le_cutMeet ht (mul_nonneg (pow_nonneg ht _) (cutReciprocal_nonneg n))

private theorem momentPotential_succ_le {t : CutReal} (ht : 0 ≤ t) (n : ℕ) :
    momentPotential t (n + 1) ≤ momentPotential t n :=
  cutMeet_mono (BracketedReal.le_refl _) (mul_le_mul_of_nonneg_left (cutReciprocal_succ_le n) (pow_nonneg ht _))

private theorem momentPotential_eq_sq_mul {t : CutReal} (ht : 0 ≤ t) (n : ℕ)
    (h : t ≤ ((n + 1 : ℕ) : CutReal)) : momentPotential t n = t ^ 2 * 𝓇[n] := by
  apply cutMeet_eq_right
  calc
    _ = (t * t) * 𝓇[n] := by ring
    _ ≤ (t * ((n + 1 : ℕ) : CutReal)) * 𝓇[n] :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h ht) (cutReciprocal_nonneg n)
    _ = t := by rw [mul_assoc, mul_comm (((n + 1 : ℕ) : CutReal)) (𝓇[n]), cutReciprocal_mul_cast, mul_one]

private theorem natSucc_le_next (n : ℕ) : ((n + 1 : ℕ) : CutReal) ≤ ((n + 1 + 1 : ℕ) : CutReal) := by
  have h₁ : (0 : CutReal) ≤ 1 := ofBase_le_iff.mpr (by decide : (0 : ConstructiveRational) ≤ 1)
  rw [Nat.cast_succ (n + 1)]
  have h : ((n + 1 : ℕ) : CutReal) + 0 ≤ ((n + 1 : ℕ) : CutReal) + 1 :=
    BracketedReal.add_le_add (BracketedReal.le_refl _) h₁
  rwa [_root_.add_zero] at h

private theorem cut_le_of_not_cutNat_le {t : CutReal} {n : ℕ} (h : ¬ (n : CutReal) ≤ t) : t ≤ n := by
  have he : (ofBase (n : ConstructiveRational) : CutReal) = n :=
    map_natCast (ofBaseRingHom (Q := ConstructiveRational)) n
  rw [← he] at h ⊢
  intro q hq
  change q < (n : ConstructiveRational)
  by_cases hlt : q < (n : ConstructiveRational)
  · exact hlt
  · exact (h (ofBase_le_of_lower (t.downward (le_of_not_gt hlt) hq))).elim

private theorem cutTwo_nonneg : (0 : CutReal) ≤ 2 := by
  have h₁ : (0 : CutReal) ≤ 1 := ofBase_le_iff.mpr (by decide : (0 : ConstructiveRational) ≤ 1)
  rw [show (2 : CutReal) = 1 + 1 by ring]
  exact BracketedReal.add_nonneg h₁ h₁

omit [MeasurableSpace X] in
private theorem normalizedSquare_le_potential_step {x y : CutReal} (n : ℕ)
    (h : y = 0 ∨ (y = x ∧ cutAbs x ≤ ((n + 1 : ℕ) : CutReal))) :
    ofBase (natReciprocal n ^ 2) * y ^ 2 ≤
      2 * (momentPotential (cutAbs x) n - momentPotential (cutAbs x) (n + 1)) := by
  let t := cutAbs x
  have ht : 0 ≤ t := cutAbs_nonneg _
  rcases h with hy | ⟨hy, hp⟩
  · rw [hy, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    apply mul_nonneg cutTwo_nonneg
    have hp := momentPotential_succ_le ht n
    have h := BracketedReal.add_le_add hp (BracketedReal.le_refl (-momentPotential t (n + 1)))
    rwa [add_neg_cancel, ← sub_eq_add_neg] at h
  · rw [hy, ← FiniteMeasurablePartition.cutAbs_sq x]
    change ofBase (natReciprocal n ^ 2) * t ^ 2 ≤ 2 * (momentPotential t n - momentPotential t (n + 1))
    rw [momentPotential_eq_sq_mul ht n hp, momentPotential_eq_sq_mul ht (n + 1) (hp.trans (natSucc_le_next n))]
    calc
      _ ≤ ofBase ((1 + 1) * (natReciprocal n - natReciprocal (n + 1))) * t ^ 2 :=
        mul_le_mul_of_nonneg_right (ofBase_le_iff.mpr (natReciprocal_square_le_step n)) (pow_nonneg ht _)
      _ = _ := by
        have he : ofBase (natReciprocal n - natReciprocal (n + 1)) = 𝓇[n] - 𝓇[n + 1] :=
          by rw [sub_eq_add_neg, ofBase_add, ofBase_neg, ← sub_eq_add_neg]
        rw [ofBase_mul, ofBase_add, he]
        change (1 + 1 : CutReal) * (𝓇[n] - 𝓇[n + 1]) * t ^ 2 = _
        ring

omit [MeasurableSpace X] in
private theorem partialSum_normalizedSquare_le_potential (f : X → CutReal)
    (g : ℕ → X → CutReal)
    (hg : ∀ i x, g i x = 0 ∨ (g i x = f x ∧ cutAbs (f x) ≤ ((i + 1 : ℕ) : CutReal)))
    (N n : ℕ) (x : X) :
    partialSum (fun k => ofBase (natReciprocal (N + k) ^ 2) * g (N + k) x ^ 2) n ≤
      2 * (momentPotential (cutAbs (f x)) N - momentPotential (cutAbs (f x)) (N + n)) := by
  induction n with
  | zero => rw [partialSum, Nat.add_zero, sub_self, mul_zero]
  | succ n ih =>
    let t := cutAbs (f x)
    calc
      _ ≤ (2 : CutReal) * (momentPotential t N - momentPotential t (N + n)) +
          2 * (momentPotential t (N + n) - momentPotential t (N + n + 1)) :=
        BracketedReal.add_le_add ih (normalizedSquare_le_potential_step (N + n) (hg (N + n) x))
      _ = _ := by rw [← mul_add, sub_add_sub_cancel, Nat.add_assoc]

omit [MeasurableSpace X] in
/-- A finite block of weighted squares is controlled by the original first moment
when each term is either zero or the original value within its size bound. -/
theorem partialSum_normalizedSquare_le (f : X → CutReal) (g : ℕ → X → CutReal)
    (hg : ∀ i x, g i x = 0 ∨ (g i x = f x ∧ cutAbs (f x) ≤ ((i + 1 : ℕ) : CutReal)))
    (N n : ℕ) (x : X) :
    partialSum (fun k => ofBase (natReciprocal (N + k) ^ 2) * g (N + k) x ^ 2) n ≤
      2 * cutAbs (f x) ∧
    partialSum (fun k => ofBase (natReciprocal (N + k) ^ 2) * g (N + k) x ^ 2) n ≤
      2 * (cutAbs (f x) ^ 2 * 𝓇[N]) := by
  let t := cutAbs (f x)
  have hs : momentPotential t N - momentPotential t (N + n) ≤ momentPotential t N := by
    have hn := cutNeg_mono (momentPotential_nonneg (cutAbs_nonneg (f x)) (N + n))
    rw [neg_zero] at hn
    have hp := BracketedReal.add_le_add (BracketedReal.le_refl (momentPotential t N)) hn
    rwa [← sub_eq_add_neg, _root_.add_zero] at hp
  have h := (partialSum_normalizedSquare_le_potential f g hg N n x).trans
    (mul_le_mul_of_nonneg_left hs cutTwo_nonneg)
  exact ⟨h.trans (mul_le_mul_of_nonneg_left (cutMeet_le_left _ _) cutTwo_nonneg),
    h.trans (mul_le_mul_of_nonneg_left (cutMeet_le_right _ _) cutTwo_nonneg)⟩

omit [MeasurableSpace X] in
/-- The diagonal integer truncations satisfy the finite weighted square bound. -/
theorem partialSum_normalizedTruncateSquare_le (f : X → CutReal)
    (dE : ∀ k x, Decidable (x ∈ integerTruncationEvent f k)) (N n : ℕ) (x : X) :
    partialSum (fun k => ofBase (natReciprocal (N + k) ^ 2) * integerTruncation f (N + k) dE x ^ 2) n ≤
      2 * cutAbs (f x) ∧
    partialSum (fun k => ofBase (natReciprocal (N + k) ^ 2) * integerTruncation f (N + k) dE x ^ 2) n ≤
      2 * (cutAbs (f x) ^ 2 * 𝓇[N]) := by
  refine partialSum_normalizedSquare_le f (fun i => integerTruncation f i dE) (fun i z => ?_) N n x
  cases dE i z with
  | isTrue h => exact Or.inl (integerTruncation_of_mem f i dE h)
  | isFalse h => exact Or.inr ⟨integerTruncation_of_not_mem f i dE h, cut_le_of_not_cutNat_le h⟩

namespace CutSimpleFunction

private theorem l1Distance_map_le (μ : CutMeasure X) (s t : CutSimpleFunction X)
    (φ : CutReal → CutReal) (C : CutReal)
    (h : ∀ a b, cutDistanceData.dist (φ a) (φ b) ≤ C * cutDistanceData.dist a b) :
    l1Distance μ (s.map φ) (t.map φ) ≤ C * l1Distance μ s t := by
  change ((s.map φ).pointwiseDistance (t.map φ)).integral μ ≤ C * (s.pointwiseDistance t).integral μ
  rw [← integral_smul]
  apply integral_mono μ
  intro x
  change ((s.map φ).pointwiseDistance (t.map φ)).toFun x ≤ C * (s.pointwiseDistance t).toFun x
  rw [pointwiseDistance_apply, pointwiseDistance_apply]
  exact h _ _

end CutSimpleFunction

namespace SimpleL1Representation

variable {μ : CutMeasure X} {f : X → CutReal}

/-- A Lipschitz scalar transform preserves a function's L¹ representation. -/
def mapLipschitz (A : SimpleL1Representation μ f) (φ : CutReal → CutReal) {C : CutReal}
    (hC : 0 ≤ C) (h : ∀ a b, cutDistanceData.dist (φ a) (φ b) ≤ C * cutDistanceData.dist a b) :
    SimpleL1Representation μ (φ ∘ f) where
  approximation :=
    { step := fun n => (A.approximation.step n).map φ
      cauchy := by
        intro ε hε
        obtain ⟨δ, hδ, ht⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance C hε
        obtain ⟨N, hN⟩ := A.approximation.cauchy δ hδ
        refine ⟨N, fun m hm n hn => ?_⟩
        calc
          _ ≤ C * CutSimpleFunction.l1Distance μ (A.approximation.step m) (A.approximation.step n) :=
            CutSimpleFunction.l1Distance_map_le μ _ _ φ C h
          _ ≤ C * ofBase δ := mul_le_mul_of_nonneg_left (hN m hm n hn) hC
          _ ≤ cutAbs C * ofBase δ := mul_le_mul_of_nonneg_right (le_cutAbs _) (ofBase_le_iff.mpr hδ.le)
          _ ≤ _ := ht }
  approaches := by
    intro ε hε η hη
    obtain ⟨δ, hδ, ht⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance C hε
    obtain ⟨N, hN⟩ := A.approaches δ hδ η hη
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨E, hE, hdec, hm, hEδ⟩ := hN n hn
    refine ⟨E, hE, hdec, hm, fun x hx => ?_⟩
    calc
      _ ≤ C * cutDistanceData.dist ((A.approximation.step n).toFun x) (f x) := h _ _
      _ ≤ C * ofBase δ := mul_le_mul_of_nonneg_left (hEδ x hx) hC
      _ ≤ cutAbs C * ofBase δ := mul_le_mul_of_nonneg_right (le_cutAbs _) (ofBase_le_iff.mpr hδ.le)
      _ ≤ _ := ht

/-- The square of a bounded represented function is integrable. The approximant uses a globally
Lipschitz square of the clipped absolute value. -/
def squareBounded (A : SimpleL1Representation μ f) {c : CutReal} (hc : 0 ≤ c)
    (hf : ∀ x, cutAbs (f x) ≤ c) : SimpleL1Representation μ (fun x => f x ^ 2) := by
  let φ (x : CutReal) := cutMeet (cutAbs x) c ^ 2
  have h (x y : CutReal) : cutDistanceData.dist (φ x) (φ y) ≤ (c + c) * cutDistanceData.dist x y := by
    calc
      _ ≤ (c + c) * cutDistanceData.dist (cutMeet (cutAbs x) c) (cutMeet (cutAbs y) c) :=
        cutDistance_sq_le_of_bounds (le_cutMeet (cutAbs_nonneg _) hc) (le_cutMeet (cutAbs_nonneg _) hc)
          (cutMeet_le_right _ _) (cutMeet_le_right _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((cutDistance_meet_right_le c _ _).trans (cutDistanceData_cutAbs_le _ _))
        (BracketedReal.add_nonneg hc hc)
  have he : φ ∘ f = fun x => f x ^ 2 := by
    funext x
    change cutMeet (cutAbs (f x)) c ^ 2 = f x ^ 2
    rw [cutMeet_eq_left (hf x), FiniteMeasurablePartition.cutAbs_sq]
  rw [← he]
  exact A.mapLipschitz φ (BracketedReal.add_nonneg hc hc) h

theorem natCastCut_nonneg (n : ℕ) : (0 : CutReal) ≤ n := by
  have h₁ : (0 : CutReal) ≤ 1 := ofBase_le_iff.mpr (by decide : (0 : ConstructiveRational) ≤ 1)
  induction n with
  | zero => exact BracketedReal.le_refl _
  | succ n ih => rw [Nat.cast_succ]; exact BracketedReal.add_nonneg ih h₁

/-- Second moment of diagonal truncation. No square integrability of the original function
is required. -/
def integerTruncateSquare (A : SimpleL1Representation μ f) (n : ℕ)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (dE : ∀ k x, Decidable (x ∈ integerTruncationEvent f k)) :
    SimpleL1Representation μ (fun x => integerTruncation f n dE x ^ 2) :=
  (A.integerTruncate n hE dE).squareBounded (natCastCut_nonneg (n + 1)) (cutAbs_integerTruncation_le f n dE)

private def normalizedSquareBlock (g : ℕ → X → CutReal)
    (S : ∀ i, SimpleL1Representation μ (fun x => g i x ^ 2)) (N : ℕ) :
    ∀ n : ℕ, SimpleL1Representation μ
      (fun x => partialSum (fun k => ofBase (natReciprocal (N + k) ^ 2) * g (N + k) x ^ 2) n)
  | 0 => (UniformSimpleApproximation.const 0).toSimpleL1Representation μ
  | n + 1 => (normalizedSquareBlock g S N n).add
      (smul (ofBase (natReciprocal (N + n) ^ 2)) (S (N + n)))

private theorem integral_normalizedSquareBlock (g : ℕ → X → CutReal)
    (S : ∀ i, SimpleL1Representation μ (fun x => g i x ^ 2)) (N n : ℕ) :
    (normalizedSquareBlock g S N n).integral = partialSum
      (fun k => ofBase (natReciprocal (N + k) ^ 2) * (S (N + k)).integral) n := by
  induction n with
  | zero =>
    change ((UniformSimpleApproximation.const (X := X) 0).toSimpleL1Representation μ).integral = 0
    rw [UniformSimpleApproximation.integral_toSimpleL1Representation, UniformSimpleApproximation.integral_const, zero_mul]
  | succ n ih =>
    change ((normalizedSquareBlock g S N n).add
      (smul (ofBase (natReciprocal (N + n) ^ 2)) (S (N + n)))).integral = _
    rw [integral_add, integral_smul, ih, partialSum]

theorem cutAbs_le_twice_absSub {u v : CutReal} (h : cutAbs v + cutAbs v ≤ cutAbs u) :
    cutAbs u ≤ (2 : CutReal) * cutAbs (u + (-1) * v) := by
  let r := cutAbs (u + (-1) * v)
  have htri : cutAbs u ≤ r + cutAbs v := by
    rw [show cutAbs u = cutAbs ((u + (-1) * v) + v) by congr 1; ring]
    exact cutAbs_add_le _ _
  have hv : cutAbs v ≤ r := by
    have hp := BracketedReal.add_le_add (h.trans htri) (BracketedReal.le_refl (-cutAbs v))
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using hp
  exact htri.trans (by simpa only [two_mul] using BracketedReal.add_le_add (BracketedReal.le_refl r) hv)

private theorem cutIntegerThreshold_ge (C : ConstructiveRational) :
    ∃ K : ℕ, (ofBase C : CutReal) ≤ ((K + 1 : ℕ) : CutReal) := by
  have h1 : (0 : ConstructiveRational) < 1 := by decide
  obtain ⟨K, hK⟩ := Archimedean.arch C h1
  rw [nsmul_eq_mul, mul_one] at hK
  refine ⟨K, ?_⟩
  rw [← map_natCast (ofBaseRingHom (Q := ConstructiveRational)) (K + 1)]
  apply ofBase_le_iff.mpr (hK.trans ?_)
  rw [Nat.cast_succ]
  exact le_add_of_nonneg_right h1.le

private theorem cutSq_mono {x y : CutReal} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x ^ 2 ≤ y ^ 2 := by
  simpa only [pow_two] using mul_le_mul_of_nonnegative hx hx hxy hxy

/-- The weighted square tail is bounded by the error of one bounded
simple approximation and the reciprocal of the tail's starting index. -/
theorem truncations_weighted_secondMoment_bound (A : SimpleL1Representation μ f)
    (hprob : μ.total = 1) (E : ℕ → Set X) (dE : ∀ k x, Decidable (x ∈ E k))
    (g : ℕ → X → CutReal) (S : ∀ k, SimpleL1Representation μ (fun x => g k x ^ 2))
    (hzero : ∀ k x, x ∈ E k → g k x = 0)
    (hretain : ∀ k x, x ∉ E k → g k x = f x)
    (hhigh : ∀ k x, x ∈ E k → (k : CutReal) ≤ cutAbs (f x))
    (hlow : ∀ k x, x ∉ E k → cutAbs (f x) ≤ ((k + 1 : ℕ) : CutReal))
    (s : CutSimpleFunction X) (K N n : ℕ)
    (hS : ∀ x : X, cutAbs (s.toFun x) + cutAbs (s.toFun x) ≤ ((K + 1 : ℕ) : CutReal)) :
    partialSum (fun k => ofBase (natReciprocal (N + k) ^ 2) * (S (N + k)).integral) n ≤
      4 * (A.absoluteResidual s).integral +
        ofBase ((((K + 2 : ℕ) : ConstructiveRational) ^ 2 +
          ((K + 2 : ℕ) : ConstructiveRational) ^ 2) * natReciprocal N) := by
  let R := A.absoluteResidual s
  let C := ((K + 2 : ℕ) : ConstructiveRational) ^ 2
  let c : CutReal := ofBase ((C + C) * natReciprocal N)
  have hc : 0 ≤ c := ofBase_le_iff.mpr (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (natReciprocal_pos N).le)
  let U : SimpleL1Representation μ (fun _ : X => c) :=
    (UniformSimpleApproximation.const c).toSimpleL1Representation μ
  have hU : U.integral = c := by
    change ((UniformSimpleApproximation.const (X := X) c).toSimpleL1Representation μ).integral = c
    rw [UniformSimpleApproximation.integral_toSimpleL1Representation, UniformSimpleApproximation.integral_const,
      hprob, mul_one]
  have h4 : (0 : CutReal) ≤ 4 := by
    rw [show (4 : CutReal) = 2 + 2 by ring]
    exact BracketedReal.add_nonneg cutTwo_nonneg cutTwo_nonneg
  have hIntegral : (normalizedSquareBlock g S N n).integral ≤ ((smul 4 R).add U).integral := by
    apply integral_mono
    intro x
    change partialSum (fun k => ofBase (natReciprocal (N + k) ^ 2) * g (N + k) x ^ 2) n ≤
      4 * cutAbs (f x + (-1) * s.toFun x) + c
    have H (k : ℕ) (y : X) : g k y = 0 ∨ (g k y = f y ∧
        cutAbs (f y) ≤ ((k + 1 : ℕ) : CutReal)) := by
      cases dE k y with
      | isTrue hy => exact Or.inl (hzero k y hy)
      | isFalse hy => exact Or.inr ⟨hretain k y hy, hlow k y hy⟩
    obtain ⟨h₁, h₂⟩ := partialSum_normalizedSquare_le f g H N n x
    cases dE (K + 1) x with
    | isTrue hx =>
      have hp := cutAbs_le_twice_absSub ((hS x).trans (hhigh (K + 1) x hx))
      calc
        _ ≤ 2 * cutAbs (f x) := h₁
        _ ≤ 2 * (2 * cutAbs (f x + (-1) * s.toFun x)) := mul_le_mul_of_nonneg_left hp cutTwo_nonneg
        _ = 4 * cutAbs (f x + (-1) * s.toFun x) := by ring
        _ ≤ _ := by
          have he := BracketedReal.add_le_add (BracketedReal.le_refl (4 * cutAbs (f x + (-1) * s.toFun x))) hc
          rwa [_root_.add_zero] at he
    | isFalse hx =>
      have hp : cutAbs (f x) ≤ ((K + 2 : ℕ) : CutReal) := hlow (K + 1) x hx
      have hCast : (ofBase (((K + 2 : ℕ) : ConstructiveRational)) : CutReal) = ((K + 2 : ℕ) : CutReal) :=
        map_natCast (ofBaseRingHom (Q := ConstructiveRational)) (K + 2)
      have he : (((K + 2 : ℕ) : CutReal) ^ 2) = ofBase C := by
        rw [← hCast, pow_two, ← ofBase_mul]
        exact congrArg ofBase (pow_two _).symm
      calc
        _ ≤ 2 * (cutAbs (f x) ^ 2 * 𝓇[N]) := h₂
        _ ≤ 2 * ((((K + 2 : ℕ) : CutReal) ^ 2) * 𝓇[N]) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (cutSq_mono (cutAbs_nonneg _) hp) (cutReciprocal_nonneg N)) cutTwo_nonneg
        _ = c := by rw [he]; dsimp [c]; rw [ofBase_mul, ofBase_add]; ring
        _ ≤ _ := by
          have hp := BracketedReal.add_le_add (mul_nonneg h4 (cutAbs_nonneg (f x + (-1) * s.toFun x)))
            (BracketedReal.le_refl c)
          rwa [_root_.zero_add] at hp
  rw [integral_normalizedSquareBlock, integral_add, integral_smul, hU] at hIntegral
  exact hIntegral

/-- Weighted second moments of measured diagonal truncations with a unit-width
transition band have uniformly small tails under the original first absolute moment. -/
theorem truncations_weighted_secondMoment_small (A : SimpleL1Representation μ f)
    (hprob : μ.total = 1) (E : ℕ → Set X) (dE : ∀ k x, Decidable (x ∈ E k))
    (g : ℕ → X → CutReal) (S : ∀ k, SimpleL1Representation μ (fun x => g k x ^ 2))
    (hzero : ∀ k x, x ∈ E k → g k x = 0)
    (hretain : ∀ k x, x ∉ E k → g k x = f x)
    (hhigh : ∀ k x, x ∈ E k → (k : CutReal) ≤ cutAbs (f x))
    (hlow : ∀ k x, x ∉ E k → cutAbs (f x) ≤ ((k + 1 : ℕ) : CutReal)) :
    ∀ ε : ConstructiveRational, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => ofBase (natReciprocal (N + k) ^ 2) * (S (N + k)).integral) n ≤ ofBase ε := by
  intro ε hε
  obtain ⟨half, hhalf, hhalfε⟩ := UniformSimpleApproximation.exists_rational_half hε
  obtain ⟨quarter, hquarter, hquarterHalf⟩ := UniformSimpleApproximation.exists_rational_half hhalf
  obtain ⟨δ, hδ, hδquarter⟩ := UniformSimpleApproximation.exists_rational_half hquarter
  obtain ⟨m, hm⟩ := A.exists_step_absoluteResidual_le hδ
  let s := A.approximation.step m
  let R := A.absoluteResidual s
  obtain ⟨B, _hB, hBnd⟩ := (s.map cutAbs).exists_rational_upper_bound
  obtain ⟨K, hK⟩ := cutIntegerThreshold_ge (B + B)
  let C := ((K + 2 : ℕ) : ConstructiveRational) ^ 2
  have hC : 0 ≤ C := sq_nonneg _
  obtain ⟨N, hN⟩ := exists_mul_natReciprocal_lt (C + C) hhalf
  let c : CutReal := ofBase ((C + C) * natReciprocal N)
  have hc : 0 ≤ c := ofBase_le_iff.mpr (mul_nonneg (add_nonneg hC hC) (natReciprocal_pos N).le)
  let U : SimpleL1Representation μ (fun _ : X => c) :=
    (UniformSimpleApproximation.const c).toSimpleL1Representation μ
  have hU : U.integral = c := by
    change ((UniformSimpleApproximation.const (X := X) c).toSimpleL1Representation μ).integral = c
    rw [UniformSimpleApproximation.integral_toSimpleL1Representation, UniformSimpleApproximation.integral_const,
      hprob, mul_one]
  have hS (x : X) : cutAbs (s.toFun x) + cutAbs (s.toFun x) ≤ ((K + 1 : ℕ) : CutReal) := by
    calc
      _ ≤ ofBase B + ofBase B := BracketedReal.add_le_add (hBnd x) (hBnd x)
      _ = ofBase (B + B) := (ofBase_add _ _).symm
      _ ≤ _ := hK
  refine ⟨N, fun n => ?_⟩
  have h4 : (0 : CutReal) ≤ 4 := by
    rw [show (4 : CutReal) = 2 + 2 by ring]
    exact BracketedReal.add_nonneg cutTwo_nonneg cutTwo_nonneg
  have hIntegral := truncations_weighted_secondMoment_bound A hprob E dE g S
    hzero hretain hhigh hlow s K N n hS
  have hS' : 4 * R.integral ≤ ofBase half := by
    calc
      _ ≤ 4 * ofBase δ := mul_le_mul_of_nonneg_left hm h4
      _ = (ofBase δ + ofBase δ) + (ofBase δ + ofBase δ) := by ring
      _ = _ := by rw [← ofBase_add, hδquarter, ← ofBase_add, hquarterHalf]
  have hc' : c ≤ ofBase half := ofBase_le_iff.mpr (hN N le_rfl).le
  calc
    _ ≤ 4 * R.integral + c := hIntegral
    _ ≤ ofBase half + ofBase half := BracketedReal.add_le_add hS' hc'
    _ = _ := by rw [← ofBase_add, hhalfε]

/-- Numerical simple approximations in the absolute-residual norm.
The height certificate controls twice the magnitude of the approximation. -/
structure AbsoluteResidualSchedule (A : SimpleL1Representation μ f) where
  approximation : ∀ ε : ConstructiveRational, 0 < ε → CutSimpleFunction X
  height : ∀ ε : ConstructiveRational, 0 < ε → ℕ
  height_bound : ∀ ε hε x,
    cutAbs ((approximation ε hε).toFun x) + cutAbs ((approximation ε hε).toFun x) ≤
      ((height ε hε + 1 : ℕ) : CutReal)
  error_bound : ∀ ε hε, (A.absoluteResidual (approximation ε hε)).integral ≤ ofBase ε

/-- Numerical (L^1) Cauchy cutoffs and integer bounds for the steps
supply numerical absolute residual data. -/
def AbsoluteResidualSchedule.ofCauchyCutoff (A : SimpleL1Representation μ f)
    (cutoff : ∀ ε : ConstructiveRational, 0 < ε → ℕ)
    (hCauchy : ∀ ε (hε : 0 < ε), ∀ m ≥ cutoff ε hε, ∀ n ≥ cutoff ε hε,
      CutSimpleFunction.l1Distance μ (A.approximation.step m) (A.approximation.step n) ≤ ofBase ε)
    (height : ℕ → ℕ)
    (hHeight : ∀ n x, cutAbs ((A.approximation.step n).toFun x) +
      cutAbs ((A.approximation.step n).toFun x) ≤ ((height n + 1 : ℕ) : CutReal)) :
    AbsoluteResidualSchedule A where
  approximation ε hε := A.approximation.step (cutoff ε hε)
  height ε hε := height (cutoff ε hε)
  height_bound ε hε := hHeight (cutoff ε hε)
  error_bound ε hε := A.step_absoluteResidual_le_of_cauchy_cutoff (cutoff ε hε) (hCauchy ε hε)

private def residualAccuracy (ε : ConstructiveRational) : ConstructiveRational := fieldRatio ε 8

theorem residualAccuracy_pos {ε : ConstructiveRational} (hε : 0 < ε) :
    0 < residualAccuracy ε :=
  fieldRatio_pos hε (by decide)

private def tailSquareCap (K : ℕ) : ConstructiveRational :=
  ((K + 2 : ℕ) : ConstructiveRational) ^ 2

theorem exists_varianceCutoff (K : ℕ) (δ : ConstructiveRational) (hδ : 0 < δ) :
    ∃ N : ℕ, (tailSquareCap K + tailSquareCap K) * natReciprocal N ≤ δ * 4 := by
  obtain ⟨N, hN⟩ := exists_mul_natReciprocal_lt (tailSquareCap K + tailSquareCap K)
    (mul_pos hδ (by decide : (0 : ConstructiveRational) < 4))
  exact ⟨N, (hN N le_rfl).le⟩

/-- Turn numerical residual estimates into a cutoff for weighted second moments. -/
def AbsoluteResidualSchedule.varianceCutoff {A : SimpleL1Representation μ f}
    (W : AbsoluteResidualSchedule A) (ε : ConstructiveRational) (hε : 0 < ε) : ℕ :=
  let δ := residualAccuracy ε
  let hδ := residualAccuracy_pos hε
  Nat.find (exists_varianceCutoff (W.height δ hδ) δ hδ)

theorem truncations_weighted_secondMoment_at_cutoff (A : SimpleL1Representation μ f)
    (W : AbsoluteResidualSchedule A)
    (hprob : μ.total = 1) (E : ℕ → Set X) (dE : ∀ k x, Decidable (x ∈ E k))
    (g : ℕ → X → CutReal) (S : ∀ k, SimpleL1Representation μ (fun x => g k x ^ 2))
    (hzero : ∀ k x, x ∈ E k → g k x = 0)
    (hretain : ∀ k x, x ∉ E k → g k x = f x)
    (hhigh : ∀ k x, x ∈ E k → (k : CutReal) ≤ cutAbs (f x))
    (hlow : ∀ k x, x ∉ E k → cutAbs (f x) ≤ ((k + 1 : ℕ) : CutReal))
    (ε : ConstructiveRational) (hε : 0 < ε) (n : ℕ) :
    partialSum (fun k => ofBase (natReciprocal (W.varianceCutoff ε hε + k) ^ 2) *
      (S (W.varianceCutoff ε hε + k)).integral) n ≤ ofBase ε := by
  let δ := residualAccuracy ε
  let hδ := residualAccuracy_pos hε
  let K := W.height δ hδ
  let N := W.varianceCutoff ε hε
  have hN : (tailSquareCap K + tailSquareCap K) * natReciprocal N ≤ δ * 4 :=
    Nat.find_spec (exists_varianceCutoff K δ hδ)
  have h₄ : (ofBase (4 : ConstructiveRational) : CutReal) = 4 :=
    map_ofNat (ofBaseRingHom (Q := ConstructiveRational)) 4
  have h4 : (0 : CutReal) ≤ 4 := by
    rw [show (4 : CutReal) = 2 + 2 by ring]
    exact BracketedReal.add_nonneg cutTwo_nonneg cutTwo_nonneg
  have hEqual : δ * 4 + δ * 4 = ε := by
    calc
      _ = δ * 8 := by ring
      _ = _ := fieldRatio_mul_cancel ε 8 (by decide)
  calc
    _ ≤ 4 * (A.absoluteResidual (W.approximation δ hδ)).integral +
        ofBase ((tailSquareCap K + tailSquareCap K) * natReciprocal N) :=
      truncations_weighted_secondMoment_bound A hprob E dE g S hzero hretain hhigh hlow
        (W.approximation δ hδ) K N n (W.height_bound δ hδ)
    _ ≤ 4 * ofBase δ + ofBase (δ * 4) :=
      BracketedReal.add_le_add (mul_le_mul_of_nonneg_left (W.error_bound δ hδ) h4) (ofBase_le_iff.mpr hN)
    _ = _ := by
      rw [← h₄, ← ofBase_mul, _root_.mul_comm (4 : ConstructiveRational), ← ofBase_add, hEqual]

/-- The weighted second moments of the diagonal integer truncations have small tails. -/
theorem integerTruncate_weighted_secondMoment_small (A : SimpleL1Representation μ f)
    (hprob : μ.total = 1) (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (dE : ∀ k x, Decidable (x ∈ integerTruncationEvent f k)) :
    ∀ ε : ConstructiveRational, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => ofBase (natReciprocal (N + k) ^ 2) *
        (A.integerTruncateSquare (N + k) hE dE).integral) n ≤ ofBase ε :=
  truncations_weighted_secondMoment_small A hprob (integerTruncationEvent f) dE
    (fun k => integerTruncation f k dE) (fun k => A.integerTruncateSquare k hE dE)
    (fun k _ h => integerTruncation_of_mem f k dE h)
    (fun k _ h => integerTruncation_of_not_mem f k dE h)
    (fun k _ h => (show (k : CutReal) ≤ ((k + 1 : ℕ) : CutReal) by
      rw [Nat.cast_succ]
      have h₁ : (0 : CutReal) ≤ 1 := ofBase_le_iff.mpr (by decide : (0 : ConstructiveRational) ≤ 1)
      simpa only [BracketedReal.add_zero] using
        BracketedReal.add_le_add (BracketedReal.le_refl (k : CutReal)) h₁).trans h)
    (fun _ _ h => cut_le_of_not_cutNat_le h)

/-- Centering a square-integrable represented function produces a represented centered square. -/
def centeredSquare (A : SimpleL1Representation μ f) (S : SimpleL1Representation μ (fun x => f x ^ 2)) :
    SimpleL1Representation μ (fun x => (f x - A.integral) ^ 2) := by
  let c := A.integral
  let U : SimpleL1Representation μ (fun _ : X => c ^ 2) :=
    (UniformSimpleApproximation.const (c ^ 2)).toSimpleL1Representation μ
  have he : (fun x => f x ^ 2 + (-2 * c) * f x + c ^ 2) = fun x => (f x - A.integral) ^ 2 := by
    funext x
    change f x ^ 2 + (-2 * c) * f x + c ^ 2 = (f x - c) ^ 2
    ring
  exact he ▸ (S.add (smul (-2 * c) A)).add U

/-- The expected centered square is the second moment minus the square of the mean. -/
theorem integral_centeredSquare (A : SimpleL1Representation μ f)
    (S : SimpleL1Representation μ (fun x => f x ^ 2)) (hprob : μ.total = 1) :
    (A.centeredSquare S).integral = S.integral - A.integral ^ 2 := by
  let c := A.integral
  let U : SimpleL1Representation μ (fun _ : X => c ^ 2) :=
    (UniformSimpleApproximation.const (c ^ 2)).toSimpleL1Representation μ
  have hU : U.integral = c ^ 2 := by
    change ((UniformSimpleApproximation.const (X := X) (c ^ 2)).toSimpleL1Representation μ).integral = c ^ 2
    rw [UniformSimpleApproximation.integral_toSimpleL1Representation, UniformSimpleApproximation.integral_const,
      hprob, mul_one]
  calc
    _ = ((S.add (smul (-2 * c) A)).add U).integral := by
      apply integral_congr_target
      intro x
      change (f x - c) ^ 2 = f x ^ 2 + (-2 * c) * f x + c ^ 2
      ring
    _ = _ := by
      rw [integral_add, integral_add, integral_smul, hU]
      change S.integral + (-2 * c) * c + c ^ 2 = S.integral - c ^ 2
      ring

private theorem cutSq_nonneg (x : CutReal) : 0 ≤ x ^ 2 := by
  rw [← FiniteMeasurablePartition.cutAbs_sq]
  exact pow_nonneg (cutAbs_nonneg _) _

private theorem cutPartialSum_le (a b : ℕ → CutReal) (h : ∀ n, a n ≤ b n) (n : ℕ) :
    partialSum a n ≤ partialSum b n := by
  induction n with
  | zero => exact BracketedReal.le_refl _
  | succ n ih => exact BracketedReal.add_le_add ih (h n)

/-- Centering cannot increase the second moment under a probability measure. -/
theorem integral_centeredSquare_le (A : SimpleL1Representation μ f)
    (S : SimpleL1Representation μ (fun x => f x ^ 2)) (hprob : μ.total = 1) :
    (A.centeredSquare S).integral ≤ S.integral := by
  rw [integral_centeredSquare _ _ hprob]
  have hp := BracketedReal.add_le_add (BracketedReal.le_refl S.integral)
    (cutNeg_mono (cutSq_nonneg A.integral))
  rwa [neg_zero, _root_.add_zero, ← sub_eq_add_neg] at hp

/-- A weighted tail bound on second moments also bounds the centered variances. -/
theorem weighted_centeredVariance_small_of_secondMoment {g : ℕ → X → CutReal}
    (B : ∀ i, SimpleL1Representation μ (g i))
    (S : ∀ i, SimpleL1Representation μ (fun x => g i x ^ 2)) (hprob : μ.total = 1)
    (hTail : ∀ ε : ConstructiveRational, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => ofBase (natReciprocal (N + k) ^ 2) * (S (N + k)).integral) n ≤ ofBase ε) :
    ∀ ε : ConstructiveRational, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => ofBase (natReciprocal (N + k) ^ 2) *
        ((B (N + k)).centeredSquare (S (N + k))).integral) n ≤ ofBase ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := hTail ε hε
  refine ⟨N, fun n => ?_⟩
  apply BracketedReal.le_trans _ (hN n)
  apply cutPartialSum_le
  intro k
  let j := N + k
  change ofBase (natReciprocal j ^ 2) * ((B j).centeredSquare (S j)).integral ≤
    ofBase (natReciprocal j ^ 2) * (S j).integral
  exact mul_le_mul_of_nonneg_left (integral_centeredSquare_le (B j) (S j) hprob)
    (ofBase_le_iff.mpr (pow_nonneg (natReciprocal_pos _).le _))

/-- The weighted variances of the diagonal hard truncations satisfy the uniform Cauchy tail bound. -/
theorem integerTruncate_weighted_variance_small (A : SimpleL1Representation μ f)
    (hprob : μ.total = 1) (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (dE : ∀ k x, Decidable (x ∈ integerTruncationEvent f k)) :
    ∀ ε : ConstructiveRational, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => ofBase (natReciprocal (N + k) ^ 2) *
        ((A.integerTruncate (N + k) hE dE).centeredSquare
          (A.integerTruncateSquare (N + k) hE dE)).integral) n ≤ ofBase ε :=
  weighted_centeredVariance_small_of_secondMoment (fun k => A.integerTruncate k hE dE)
    (fun k => A.integerTruncateSquare k hE dE) hprob (A.integerTruncate_weighted_secondMoment_small hprob hE dE)

end SimpleL1Representation

end PhiMeans.ChoiceFree
