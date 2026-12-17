module

public import PHI1ACFree.Native.ChoiceFreeRational
@[expose] public section

/-! # The algebraic step of the two-point scale-invariance characterization -/

namespace PhiMeans.ChoiceFree

variable {Q : Type*} [Field Q]

/-- Inversion from the supplied field structure. -/
def fieldInverse (x : Q) : Q :=
  @Inv.inv Q (inferInstance : GroupWithZero Q).toDivInvMonoid.toInv x

/-- The ratio defined by the field's given multiplication and inverse. -/
def fieldRatio (a b : Q) : Q := a * fieldInverse b

private theorem mul_fieldInverse {b : Q} (hb : b ≠ 0) : b * fieldInverse b = 1 :=
  @GroupWithZero.mul_inv_cancel Q inferInstance b hb

theorem fieldRatio_mul_cancel (a b : Q) (hb : b ≠ 0) : fieldRatio a b * b = a := by
  have hi : fieldInverse b * b = 1 := (mul_comm _ _).trans (mul_fieldInverse hb)
  rw [fieldRatio, mul_assoc, hi, mul_one]

private theorem cancel_right_factor {a b c : Q} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h' := congrArg (fun r => r * fieldInverse c) h
  simp only [mul_assoc, mul_fieldInverse hc, mul_one] at h'
  exact h'

variable [LinearOrder Q] [IsStrictOrderedRing Q]

private theorem positive_inverse {b : Q} (hb : 0 < b) : 0 < fieldInverse b := by
  apply lt_of_not_ge
  intro h
  have hne : fieldInverse b ≠ 0 := by
    intro hi
    have h' := mul_fieldInverse hb.ne'
    rw [hi, mul_zero] at h'
    apply hb.ne'
    calc
      b = b * 1 := (mul_one b).symm
      _ = b * 0 := congrArg (fun r : Q => b * r) h'.symm
      _ = 0 := mul_zero b
  have hlt : fieldInverse b < 0 := (lt_iff_le_not_ge).mpr ⟨h, fun h' => hne (le_antisymm h h')⟩
  have h' := mul_lt_mul_of_pos_left hlt hb
  rw [mul_fieldInverse hb.ne', mul_zero] at h'
  exact (not_lt_of_ge zero_le_one) h'

theorem fieldRatio_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < fieldRatio a b :=
  mul_pos ha (positive_inverse hb)

/-- In the segment of length `x + y`, the point at distance `x` from the
first endpoint minimizes the objective with mass `w` there. The bounds on
`x`, `y`, and `w` are supplied by the theorems using this predicate. -/
def IsTwoPointLocation (φ : Q → Q) (w x y : Q) : Prop :=
  ∀ t, 0 ≤ t → t ≤ x + y →
    w * φ x + (1 - w) * φ y ≤ w * φ t + (1 - w) * φ (x + y - t)

/-- If the minimizing location is invariant under scaling, its positive
first-order term has invariant ratios. The premise relating minima to
first-order balance isolates the analytic part of the characterization. -/
theorem scaleInvariant_twoPointLocation_cross_mul {φ D : Q → Q}
    (hD : ∀ t, 0 < t → 0 < D t)
    (hopt : ∀ w x y, 0 < w → w < 1 → 0 < x → 0 < y →
      (IsTwoPointLocation φ w x y ↔ w * D x = (1 - w) * D y))
    (hscale : ∀ w c x y, 0 < w → w < 1 → 0 < c → 0 < x → 0 < y →
      (IsTwoPointLocation φ w x y ↔ IsTwoPointLocation φ w (c * x) (c * y)))
    {c x y : Q} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) :
    D (c * x) * D y = D x * D (c * y) := by
  let : IsOrderedCancelAddMonoid Q := IsStrictOrderedRing.toIsOrderedCancelAddMonoid
  let : IsOrderedAddMonoid Q := IsOrderedCancelAddMonoid.toIsOrderedAddMonoid
  let : AddLeftStrictMono Q :=
    ⟨fun a b c h => (lt_iff_le_not_ge).mpr
      ⟨IsOrderedAddMonoid.add_le_add_right b c h.le a, fun hc =>
        (not_le_of_gt h) (IsOrderedCancelAddMonoid.le_of_add_le_add_left a c b hc)⟩⟩
  have hsum : 0 < D x + D y := add_pos (hD x hx) (hD y hy)
  let w := fieldRatio (D y) (D x + D y)
  have hw : 0 < w := fieldRatio_pos (hD y hy) hsum
  have hw' : w < 1 := by
    apply lt_of_not_ge
    intro h
    have hlt : D y < D x + D y := by
      have h' := add_lt_add_right (hD x hx) (D y)
      rwa [add_zero, add_comm (D y)] at h'
    have hwS : w * (D x + D y) = D y := fieldRatio_mul_cancel _ _ hsum.ne'
    by_cases he : w = 1
    · rw [he, one_mul] at hwS
      exact (ne_of_lt hlt) hwS.symm
    · have hpos : 1 < w := (lt_iff_le_not_ge).mpr ⟨h, fun h' => he (le_antisymm h' h)⟩
      have h' := mul_lt_mul_of_pos_right hpos hsum
      rw [one_mul, hwS] at h'
      exact (not_lt_of_ge hlt.le) h'
  have h₁ : 1 - w = fieldRatio (D x) (D x + D y) := by
    apply cancel_right_factor hsum.ne'
    dsimp [w]
    rw [sub_mul, one_mul, fieldRatio_mul_cancel _ _ hsum.ne',
      fieldRatio_mul_cancel _ _ hsum.ne', add_sub_cancel_right]
  have hmul (a b : Q) :
      (fieldRatio a (D x + D y) * b) * (D x + D y) = a * b := by
    rw [mul_right_comm, fieldRatio_mul_cancel _ _ hsum.ne']
  have hbal : w * D x = (1 - w) * D y := by
    rw [h₁]
    apply cancel_right_factor hsum.ne'
    exact (hmul (D y) (D x)).trans ((mul_comm _ _).trans (hmul (D x) (D y)).symm)
  have hmin := (hopt w x y hw hw' hx hy).mpr hbal
  have hmin' := (hscale w c x y hw hw' hc hx hy).mp hmin
  have hb' := (hopt w (c * x) (c * y) hw hw' (mul_pos hc hx) (mul_pos hc hy)).mp hmin'
  rw [h₁] at hb'
  exact (mul_comm _ _).trans ((hmul (D y) (D (c * x))).symm.trans
    ((congrArg (fun t => t * (D x + D y)) hb').trans (hmul (D x) (D (c * y)))))

/-- The positive first-order term normalized at one is multiplicative.
The statement applies to the constructive rational field. -/
theorem scaleInvariant_twoPointLocation_div_one_mul {φ D : Q → Q}
    (hD : ∀ t, 0 < t → 0 < D t)
    (hopt : ∀ w x y, 0 < w → w < 1 → 0 < x → 0 < y →
      (IsTwoPointLocation φ w x y ↔ w * D x = (1 - w) * D y))
    (hscale : ∀ w c x y, 0 < w → w < 1 → 0 < c → 0 < x → 0 < y →
      (IsTwoPointLocation φ w x y ↔ IsTwoPointLocation φ w (c * x) (c * y)))
    {c x : Q} (hc : 0 < c) (hx : 0 < x) :
    fieldRatio (D (c * x)) (D 1) = fieldRatio (D c) (D 1) * fieldRatio (D x) (D 1) := by
  have hone : (0 : Q) < 1 := by
    apply lt_of_not_ge
    intro h
    have h₀ : (1 : Q) = 0 := le_antisymm h zero_le_one
    apply hc.ne'
    calc
      c = 1 * c := (one_mul c).symm
      _ = 0 * c := congrArg (fun r : Q => r * c) h₀
      _ = 0 := zero_mul c
  have hcross := scaleInvariant_twoPointLocation_cross_mul hD hopt hscale hc hx hone
  rw [mul_one, mul_comm (D x)] at hcross
  have h₁ : D 1 ≠ 0 := (hD 1 hone).ne'
  apply cancel_right_factor h₁
  rw [fieldRatio_mul_cancel _ _ h₁, mul_assoc, fieldRatio_mul_cancel _ _ h₁]
  apply cancel_right_factor h₁
  rw [mul_right_comm _ (D x) _, fieldRatio_mul_cancel _ _ h₁]
  exact hcross

end PhiMeans.ChoiceFree
