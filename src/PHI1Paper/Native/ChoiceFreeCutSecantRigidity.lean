module

public import PHI1Paper.Native.ChoiceFreeCutScaleBalance
public import PHI1ACFree.Native.ChoiceFreeSummableBounds
@[expose] public section

/-! # Recovering a cut-valued loss from common secant bounds -/

namespace PhiMeans.ChoiceFree

open BracketedReal

private local instance (priority := 2000) : AddLeftReflectLE CutReal where
  le_of_add_le_add_left {a _ _} h := by
    have h' := BracketedReal.add_le_add (BracketedReal.le_refl (-a)) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using h'

private local instance (priority := 2000) : AddRightReflectLE CutReal where
  le_of_add_le_add_right {a _ _} h := by
    have h' := BracketedReal.add_le_add h (BracketedReal.le_refl (-a))
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using h'

/-- Forward increments between positive cuts are bounded by the endpoint
slopes times the step. At the origin, the lower bound is zero. -/
def HasCutSecantBounds (F D : CutReal → CutReal) : Prop :=
  (∀ b, HasPositiveLowerBound b → 0 ≤ F b - F 0 ∧ F b - F 0 ≤ b * D b) ∧
  ∀ a b, HasPositiveLowerBound a → HasPositiveLowerBound (b - a) →
    (b - a) * D a ≤ F b - F a ∧ F b - F a ≤ (b - a) * D b

private theorem baseOne_nonnegative : (0 : CutReal) ≤ 1 :=
  ofBase_le_iff.mpr (by decide : (0 : ConstructiveRational) ≤ 1)

private theorem cutNatCast_nonnegative (n : ℕ) : (0 : CutReal) ≤ n := by
  induction n with
  | zero => rw [Nat.cast_zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    exact BracketedReal.add_nonneg ih baseOne_nonnegative

private theorem cutNatCast_succ_positive (n : ℕ) : HasPositiveLowerBound (((n + 1 : ℕ) : CutReal)) := by
  have h : (1 : CutReal) ≤ (((n + 1 : ℕ) : CutReal)) := by
    rw [Nat.cast_succ]
    calc
      (1 : CutReal) = 0 + 1 := (BracketedReal.zero_add _).symm
      _ ≤ _ := BracketedReal.add_le_add (cutNatCast_nonnegative n) (BracketedReal.le_refl _)
  have hp : HasPositiveLowerBound (1 : CutReal) :=
    ofBase_hasPositiveLowerBound (by decide : (0 : ConstructiveRational) < 1)
  obtain ⟨q, hq, hq1⟩ := hp
  exact ⟨q, hq, h _ hq1⟩

private theorem baseReciprocal_mul_cutNatCast (n : ℕ) :
    ofBase (natReciprocal n) * (((n + 1 : ℕ) : CutReal)) = 1 := by
  have hm : ofBase (((n + 1 : ℕ) : ConstructiveRational)) = (((n + 1 : ℕ) : CutReal)) :=
    map_natCast ofBaseRingHom _
  rw [← hm, ← ofBase_mul, natReciprocal_mul_cast]
  rfl

private theorem le_of_common_cutSecantBounds {F G D : CutReal → CutReal}
    (hF : HasCutSecantBounds F D) (hG : HasCutSecantBounds G D) (hzero : F 0 = G 0)
    {t : CutReal} (ht : HasPositiveLowerBound t) : F t ≤ G t := by
  apply le_of_forall_le_add_ofBase
  intro ε hε
  let E (x : CutReal) := F x - G x
  let v := t * D t
  obtain ⟨_, R, _, hR, _⟩ := v.bracket (by decide : (0 : ConstructiveRational) < 1)
  obtain ⟨N, hN⟩ := exists_mul_natReciprocal_lt R hε
  let u := ofBase (natReciprocal N)
  let s := t * u
  have hu : HasPositiveLowerBound u := ofBase_hasPositiveLowerBound (natReciprocal_pos N)
  have hs : HasPositiveLowerBound s := hasPositiveLowerBound_mul ht hu
  let x (i : ℕ) : CutReal := (i : CutReal) * s
  have hxpos (i : ℕ) : HasPositiveLowerBound (x (i + 1)) :=
    hasPositiveLowerBound_mul (cutNatCast_succ_positive i) hs
  have hxDiff (i : ℕ) : x (i + 1) - x i = s := by
    dsimp [x]
    rw [Nat.cast_succ, add_mul, one_mul, add_sub_cancel_left]
  have hxN : x (N + 1) = t := calc
    _ = t * (u * (((N + 1 : ℕ) : CutReal))) := by dsimp [x, s]; ac_rfl
    _ = _ := by rw [baseReciprocal_mul_cutNatCast, mul_one]
  have hsum (i : ℕ) : E (x (i + 1)) ≤ s * D (x (i + 1)) := by
    induction i with
    | zero =>
      have h := sub_le_sub (hF.1 _ (hxpos 0)).2 (hG.1 _ (hxpos 0)).1
      have hs₁ : x (0 + 1) = s := by simp only [x, Nat.zero_add, Nat.cast_one, one_mul]
      rw [← hzero, sub_zero, show (F (x (0 + 1)) - F 0) - (G (x (0 + 1)) - F 0) =
        E (x (0 + 1)) by dsimp [E]; abel] at h
      exact h.trans_eq (congrArg (· * D (x (0 + 1))) hs₁)
    | succ i ih =>
      have hstep : HasPositiveLowerBound (x (i + 1 + 1) - x (i + 1)) := by rwa [hxDiff]
      have h := sub_le_sub (hF.2 _ _ (hxpos i) hstep).2 (hG.2 _ _ (hxpos i) hstep).1
      have he : E (x (i + 1 + 1)) - E (x (i + 1)) ≤
          s * (D (x (i + 1 + 1)) - D (x (i + 1))) := by
        rw [hxDiff (i + 1), ← mul_sub] at h
        have heq : E (x (i + 1 + 1)) - E (x (i + 1)) =
            (F (x (i + 1 + 1)) - F (x (i + 1))) -
              (G (x (i + 1 + 1)) - G (x (i + 1))) := by
          dsimp only [E]
          abel
        exact heq.symm ▸ h
      calc
        E (x (i + 1 + 1)) ≤ s * (D (x (i + 1 + 1)) - D (x (i + 1))) + E (x (i + 1)) :=
          sub_le_iff_le_add.mp he
        _ ≤ s * (D (x (i + 1 + 1)) - D (x (i + 1))) + s * D (x (i + 1)) :=
          BracketedReal.add_le_add (BracketedReal.le_refl _) ih
        _ = _ := by rw [← mul_add, sub_add_cancel]
  have hb := hsum N
  rw [hxN] at hb
  apply sub_le_iff_le_add'.mp
  calc
    E t ≤ s * D t := hb
    _ = v * u := by dsimp [s, v]; ac_rfl
    _ ≤ ofBase R * u := cut_mul_le_mul_right (le_ofBase_of_not_lower hR) hu.nonneg
    _ = ofBase (R * natReciprocal N) := (ofBase_mul _ _).symm
    _ ≤ ofBase ε := ofBase_le_iff.mpr (hN N (Nat.le_refl _)).le

/-- On positive cuts, common secant bounds determine the loss relative to
its value at zero. -/
theorem eq_of_common_cutSecantBounds {F G D : CutReal → CutReal}
    (hF : HasCutSecantBounds F D) (hG : HasCutSecantBounds G D) (hzero : F 0 = G 0)
    {t : CutReal} (ht : HasPositiveLowerBound t) : F t = G t :=
  BracketedReal.le_antisymm (le_of_common_cutSecantBounds hF hG hzero ht)
    (le_of_common_cutSecantBounds hG hF hzero.symm ht)

private theorem upper_point_positive {a b : CutReal}
    (ha : 0 ≤ a) (hstep : HasPositiveLowerBound (b - a)) :
    HasPositiveLowerBound b := by
  have hh := BracketedReal.add_le_add (BracketedReal.le_refl (b - a)) ha
  rw [BracketedReal.add_zero, sub_add_cancel] at hh
  obtain ⟨q, hq, h⟩ := hstep
  exact ⟨q, hq, hh _ h⟩

/-- Once a common slope scales multiplicatively, the cut-valued secant
bounds recover the corresponding normalized multiplicative law for the loss. -/
theorem cutLoss_mul_of_slope_mul {φ D : CutReal → CutReal}
    (hφ0 : φ 0 = 0) (hD1 : HasPositiveLowerBound (D 1))
    (hD : ∀ t, HasPositiveLowerBound t → HasPositiveLowerBound (D t))
    (hsec : HasCutSecantBounds φ D)
    (hmul : ∀ c x, HasPositiveLowerBound c → HasPositiveLowerBound x →
      D (c * x) * D 1 = D c * D x)
    {c x : CutReal} (hc : HasPositiveLowerBound c) (hx : HasPositiveLowerBound x) :
    φ (c * x) * φ 1 = φ c * φ x := by
  let r := cutRatio (D c) (D 1) hD1
  have hr : HasPositiveLowerBound r := cutRatio_positive (hD c hc) hD1
  have hDmul (t : CutReal) (ht : HasPositiveLowerBound t) : D (c * t) = r * D t := by
    have h := congrArg (· * reciprocalPositive (D 1) hD1) (hmul c t hc ht)
    calc
      D (c * t) = (D (c * t) * D 1) * reciprocalPositive (D 1) hD1 := by
        rw [mul_assoc, signedMul_reciprocalPositive hD1, mul_one]
      _ = (D c * D t) * reciprocalPositive (D 1) hD1 := h
      _ = r * D t := by dsimp [r, cutRatio]; ac_rfl
  let F (t : CutReal) := φ (c * t)
  let G (t : CutReal) := c * r * φ t
  let S (t : CutReal) := c * r * D t
  have hcornerF (a b : CutReal) (ha : HasPositiveLowerBound a)
      (hab : HasPositiveLowerBound (b - a)) :
      (b - a) * S a ≤ F b - F a ∧ F b - F a ≤ (b - a) * S b := by
    have hab' : HasPositiveLowerBound (c * b - c * a) := by
      rw [← mul_sub]
      exact hasPositiveLowerBound_mul hc hab
    have h := hsec.2 (c * a) (c * b) (hasPositiveLowerBound_mul hc ha) hab'
    rw [← mul_sub, hDmul a ha, hDmul b (upper_point_positive ha.nonneg hab)] at h
    have he (t : CutReal) : c * (b - a) * (r * D t) = (b - a) * S t := by
      dsimp [S]
      ac_rfl
    rwa [he a, he b] at h
  have hF : HasCutSecantBounds F S := ⟨fun b hb => by
    have h := hsec.1 (c * b) (hasPositiveLowerBound_mul hc hb)
    have he : c * b * D (c * b) = b * S b := by rw [hDmul b hb]; dsimp [S]; ac_rfl
    rw [he] at h
    change 0 ≤ φ (c * b) - φ (c * 0) ∧ φ (c * b) - φ (c * 0) ≤ b * S b
    rw [mul_zero]
    exact h, hcornerF⟩
  have hcornerG (a b : CutReal) (ha : HasPositiveLowerBound a)
      (hab : HasPositiveLowerBound (b - a)) :
      (b - a) * S a ≤ G b - G a ∧ G b - G a ≤ (b - a) * S b := by
    obtain ⟨hl, hu⟩ := hsec.2 a b ha hab
    have hs := (hasPositiveLowerBound_mul hc hr).nonneg
    have he (t : CutReal) : c * r * ((b - a) * D t) = (b - a) * S t := by
      dsimp [S]
      ac_rfl
    constructor
    · have h := cut_mul_le_mul_left hl hs
      rwa [he a, mul_sub] at h
    · have h := cut_mul_le_mul_left hu hs
      rwa [he b, mul_sub] at h
  have hG : HasCutSecantBounds G S := ⟨fun b hb => by
    obtain ⟨hl, hu⟩ := hsec.1 b hb
    have hs := (hasPositiveLowerBound_mul hc hr).nonneg
    change 0 ≤ c * r * φ b - c * r * φ 0 ∧ c * r * φ b - c * r * φ 0 ≤ b * S b
    rw [← mul_sub]
    refine ⟨(mul_zero (c * r)).symm.le.trans (cut_mul_le_mul_left hl hs), ?_⟩
    have h := cut_mul_le_mul_left hu hs
    have he : c * r * (b * D b) = b * S b := by dsimp [S]; ac_rfl
    rwa [he] at h, hcornerG⟩
  have hFG : F 0 = G 0 := by simp only [F, G, mul_zero, hφ0]
  have hres : φ (c * x) = c * r * φ x := eq_of_common_cutSecantBounds hF hG hFG hx
  have hone : HasPositiveLowerBound (1 : CutReal) :=
    ofBase_hasPositiveLowerBound (by decide : (0 : ConstructiveRational) < 1)
  have h1 : F 1 = G 1 := eq_of_common_cutSecantBounds hF hG hFG hone
  have hc' : φ c = c * r * φ 1 := by simpa only [F, G, mul_one] using h1
  rw [hres, hc']
  ac_rfl

end PhiMeans.ChoiceFree
