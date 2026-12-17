module

public import PHI1ACFree.Native.ChoiceFreeCutExponential
public import PHI1ACFree.Native.ChoiceFreeExpTaylorAddition
@[expose] public section

/-! # Bounds for extending the exponential Taylor limit -/

namespace PhiMeans.ChoiceFree

open BracketedReal

local notation "Q" => ConstructiveRational

private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder

private local instance (priority := 2000) : Nontrivial Q := IsStrictOrderedRing.toNontrivial

private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h

private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right {a b c} h := by
    rw [_root_.add_comm b a, _root_.add_comm c a] at h
    exact IsOrderedCancelAddMonoid.le_of_add_le_add_left a b c h

private theorem baseLimit_le_of_eventually_le {f : ℕ → Q} {x : CutReal} {b : Q}
    (hx : BaseConvergesTo f x) {M : ℕ} (h : ∀ n ≥ M, f n ≤ b) : x ≤ ofBase b := by
  apply le_of_forall_le_add_ofBase
  intro ε hε
  obtain ⟨N, hN⟩ := hx ε hε
  have hn := (hN (max M N) (le_max_right _ _)).2
  rw [← ofBase_add]
  exact hn.trans (ofBase_le_iff.mpr (_root_.add_le_add (h _ (le_max_left _ _)) le_rfl))

private theorem expTaylorPartialSum_succ (x : Q) (m : ℕ) :
    expTaylorPartialSum x (m + 1) = 1 + partialSum (fun j => expTaylorTerm x (1 + j)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change expTaylorPartialSum x (m + 1) + expTaylorTerm x (m + 1) =
      1 + (partialSum (fun j => expTaylorTerm x (1 + j)) m + expTaylorTerm x (1 + m))
    rw [ih, _root_.add_assoc, Nat.add_comm m 1]

/-- On the base interval from zero to one, the exponential Taylor limit is at
most one plus twice the argument. -/
theorem expTaylorLimit_le_one_add_twice {x : Q} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    expTaylorLimit x ≤ ofBase (1 + (1 + 1) * x) := by
  have ht1 : expTaylorTerm x 1 = x := by
    have h := natReciprocal_mul_cast 0
    change natReciprocal 0 * 1 = 1 at h
    rw [mul_one] at h
    change 1 * x * natReciprocal 0 = x
    rw [h, one_mul, mul_one]
  have hcut : |x| + |x| ≤ ((1 + 1 : ℕ) : Q) := by
    rw [abs_of_nonneg hx₀, Nat.cast_add, Nat.cast_one]
    exact _root_.add_le_add hx₁ hx₁
  apply baseLimit_le_of_eventually_le (baseConvergesTo_expTaylorLimit x) (M := 1)
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 k, expTaylorPartialSum_succ]
  have ht := abs_expTaylor_tail_le x hcut k
  rw [ht1, abs_of_nonneg hx₀] at ht
  exact _root_.add_le_add le_rfl ((le_abs_self _).trans ht)

theorem expTaylorLimit_monotone : Monotone expTaylorLimit := by
  intro a b hab
  by_cases h : a = b
  · rw [h]
  · exact (expTaylorLimit_strictMono (lt_of_le_of_ne hab h)).le

/-- The addition law and the local Taylor bound give a uniform modulus on
every bounded base interval. -/
theorem expTaylorLimit_hasSmallBaseOscillation : HasSmallBaseOscillation expTaylorLimit := by
  have hm := expTaylorLimit_monotone
  have hp := expTaylorLimit_hasPositiveLowerBound
  intro A B ε hε
  have hone : (0 : Q) < 1 := zero_lt_one
  obtain ⟨_, U, _, hU, _⟩ := (expTaylorLimit B).bracket hone
  let R := max 1 U
  have hR : 0 < R := hone.trans_le (le_max_left _ _)
  have hB : expTaylorLimit B ≤ ofBase R := (le_ofBase_of_not_lower hU).trans
    (ofBase_le_iff.mpr (le_max_right _ _))
  have hRR : 0 < R + R := add_pos hR hR
  let η := fieldRatio ε (R + R)
  have hη : 0 < η := fieldRatio_pos hε hRR
  refine ⟨min 1 η, lt_min hone hη, ?_⟩
  intro a b _ hb hab hw
  let s := b - a
  have hs₀ : 0 ≤ s := sub_nonneg.mpr hab
  have hs₁ : s ≤ 1 := hw.le.trans (min_le_left _ _)
  have hsη : s ≤ η := hw.le.trans (min_le_right _ _)
  have hsmall := expTaylorLimit_le_one_add_twice hs₀ hs₁
  have hae : expTaylorLimit a ≤ ofBase R := (hm (hab.trans hb)).trans hB
  have hterm : 0 ≤ (1 + 1) * s := mul_nonneg (_root_.add_nonneg hone.le hone.le) hs₀
  calc
    expTaylorLimit b = expTaylorLimit a * expTaylorLimit s := by
      rw [← expTaylorLimit_add, show a + s = b by dsimp [s]; abel]
    _ ≤ expTaylorLimit a * ofBase (1 + (1 + 1) * s) :=
      mul_le_mul_of_nonnegative (hp a).nonneg (hp s).nonneg
        (BracketedReal.le_refl _) hsmall
    _ = expTaylorLimit a + expTaylorLimit a * ofBase ((1 + 1) * s) := by
      rw [ofBase_add, mul_add, show ofBase (1 : Q) = (1 : CutReal) from rfl, mul_one]
    _ ≤ expTaylorLimit a + ofBase R * ofBase ((1 + 1) * s) :=
      BracketedReal.add_le_add (BracketedReal.le_refl _)
        (mul_le_mul_of_nonnegative (hp a).nonneg (ofBase_le_iff.mpr hterm) hae (BracketedReal.le_refl _))
    _ ≤ expTaylorLimit a + ofBase ε := by
      rw [← ofBase_mul]
      apply BracketedReal.add_le_add (BracketedReal.le_refl _)
      apply ofBase_le_iff.mpr
      calc
        R * ((1 + 1) * s) = (R + R) * s := by simp only [← mul_assoc, mul_add, mul_one]
        _ ≤ (R + R) * η := mul_le_mul_of_nonneg_left hsη hRR.le
        _ = ε := (mul_comm _ _).trans (fieldRatio_mul_cancel _ _ hRR.ne')

/-- Every positive cut is bracketed by exponential Taylor values. The upper
bound follows from linear growth and the lower bound follows by inversion. -/
theorem expTaylorLimit_brackets_positive
    (y : PositiveCut) : IsBracketedByImage expTaylorLimit y.1 := by
  have hp := expTaylorLimit_hasPositiveLowerBound
  have hone : (0 : Q) < 1 := zero_lt_one
  obtain ⟨r, hr, hyr⟩ := y.2
  obtain ⟨_, u, _, hu, _⟩ := y.1.bracket hone
  let B := max 0 u + 1
  have hB : 0 ≤ B := _root_.add_nonneg (le_max_left _ _) hone.le
  have huB : u < B := (le_max_right (0 : Q) u).trans_lt (lt_add_of_pos_right _ hone)
  have hlarge (t : Q) (ht : 0 ≤ t) : ofBase t ≤ expTaylorLimit t :=
    (ofBase_le_iff.mpr (le_add_of_nonneg_left hone.le)).trans (expTaylorLimit_one_add_le ht)
  let ri := fieldInverse r
  have hri : 0 < ri := by
    simpa only [ri, fieldRatio, one_mul] using fieldRatio_pos hone hr
  let t := ri + ri
  have ht : 0 < t := add_pos hri hri
  let ti := fieldInverse t
  have hti : 0 < ti := by
    simpa only [ti, fieldRatio, one_mul] using fieldRatio_pos hone ht
  have htit : ti * t = 1 := by
    simpa only [ti, fieldRatio, one_mul] using fieldRatio_mul_cancel (1 : Q) t ht.ne'
  have hrir : ri * r = 1 := by
    simpa only [ri, fieldRatio, one_mul] using fieldRatio_mul_cancel (1 : Q) r hr.ne'
  have htr : t * r = 1 + 1 := by rw [show t = ri + ri from rfl, add_mul, hrir]
  have htir : ti < r := by
    apply lt_of_not_ge
    intro h
    have hh := mul_le_mul_of_nonneg_right h ht.le
    rw [mul_comm r t, htr, htit] at hh
    exact (not_le_of_gt (lt_add_of_pos_right (1 : Q) hone)) hh
  have hprod : expTaylorLimit (-t) * expTaylorLimit t = 1 := by
    rw [← expTaylorLimit_add, neg_add_cancel, expTaylorLimit_zero]
  have hsmall : expTaylorLimit (-t) ≤ ofBase ti := by
    have h := mul_le_mul_of_nonnegative (hp (-t)).nonneg (ofBase_le_iff.mpr ht.le)
      (BracketedReal.le_refl _) (hlarge t ht.le)
    rw [hprod] at h
    have ht₀ : (0 : CutReal) ≤ ofBase t := ofBase_le_iff.mpr ht.le
    have hnon : 0 ≤ expTaylorLimit (-t) * ofBase t := by
      rw [signedMul_eq_mulNonneg (hp (-t)).nonneg ht₀]
      exact mulNonneg_nonneg _ _ _ _
    have h' := mul_le_mul_of_nonnegative
      hnon (ofBase_le_iff.mpr hti.le) h (BracketedReal.le_refl _)
    rwa [mul_assoc, ← ofBase_mul, mul_comm t ti, htit,
      show ofBase (1 : Q) = (1 : CutReal) from rfl, mul_one, one_mul] at h'
  exact ⟨-t, B, separated_of_ofBase_le htir hsmall (ofBase_le_of_lower hyr),
    separated_of_ofBase_le huB (le_ofBase_of_not_lower hu) (hlarge B hB)⟩

/-- Strict monotonicity of the exponential limit with a separating rational
witness for strictly ordered base arguments. -/
theorem expTaylorLimit_separated
    {a b : Q} (hab : a < b) : Separated (expTaylorLimit a) (expTaylorLimit b) := by
  obtain ⟨r, hr, hra⟩ := expTaylorLimit_hasPositiveLowerBound a
  let s := b - a
  have hs : 0 < s := sub_pos.mpr hab
  have hgap := expTaylorLimit_add_ofBase_mul_le hab.le hr.le (ofBase_le_of_lower hra)
  obtain ⟨l, u, hl, hu, hw⟩ := (expTaylorLimit a).bracket (mul_pos hr hs)
  refine ⟨u, hu, hgap _ (add_ofBase_lower.mpr ?_)⟩
  have hh : u - r * s < l := sub_lt_comm.mp hw
  exact (expTaylorLimit a).downward hh.le hl

/-- Exponential and logarithm on all constructive cuts, with the exponential
addition law and mutually inverse order-preserving maps. -/
def cutExponentialTaylor : CutExponential :=
  cutExponentialOfBase expTaylorLimit_monotone
    expTaylorLimit_hasSmallBaseOscillation (fun h => expTaylorLimit_separated h)
    expTaylorLimit_hasPositiveLowerBound expTaylorLimit_add expTaylorLimit_brackets_positive

theorem cutExponentialTaylor_ofBase (a : Q) :
    (cutExponentialTaylor.equiv (ofBase a)).1 = expTaylorLimit a :=
  extendMonotone_ofBase expTaylorLimit expTaylorLimit_monotone
    expTaylorLimit_hasSmallBaseOscillation a

end PhiMeans.ChoiceFree
