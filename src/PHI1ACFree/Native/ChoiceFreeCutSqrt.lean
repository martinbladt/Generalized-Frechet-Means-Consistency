module

public import PHI1ACFree.Native.ChoiceFreeCutAdditiveLinear
public import PHI1ACFree.Native.ChoiceFreeCutNorm
@[expose] public section

/-! # Square roots of nonnegative bracketed cuts

A square root is given by the lower tests on squares. Trisection produces
arbitrarily fine brackets through located comparisons in the base field.
-/

namespace PhiMeans.ChoiceFree.BracketedReal

variable {Q : Type*} [Field Q] [LinearOrder Q] [IsStrictOrderedRing Q] [DenselyOrdered Q]

attribute [local instance 2000] orderedRingOfStrictLinearOrder

private local instance (priority := 2000) nontrivialOfStrictOrder : Nontrivial Q :=
  IsStrictOrderedRing.toNontrivial

private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h :=
    (@IsOrderedCancelAddMonoid.le_of_add_le_add_left Q _ _
      (IsStrictOrderedRing.toIsOrderedCancelAddMonoid (R := Q))) _ _ _ h

private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right h :=
    (@IsOrderedCancelAddMonoid.le_of_add_le_add_right Q _ _
      (IsStrictOrderedRing.toIsOrderedCancelAddMonoid (R := Q))) _ _ _ h

local notation "C" => BracketedReal Q

omit [DenselyOrdered Q] in
private theorem scalar_square_le {a b : Q} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b :=
  mul_le_mul hab hab ha (ha.trans hab)

omit [DenselyOrdered Q] in
private theorem scalar_square_lt {a b : Q} (ha : 0 ≤ a) (hab : a < b) : a * a < b * b :=
  (mul_le_mul_of_nonneg_right hab.le ha).trans_lt (mul_lt_mul_of_pos_left hab (ha.trans_lt hab))

private theorem square_upper_bound (x : C) : ∃ B > (0 : Q), x ≤ ofBase (B * B) := by
  obtain ⟨_, u, _, hu, _⟩ := x.bracket (zero_lt_one : (0 : Q) < 1)
  let B := max u 1
  have hB : 1 ≤ B := le_max_right _ _
  refine ⟨B, zero_lt_one.trans_le hB, (le_ofBase_of_not_lower hu).trans (ofBase_le_iff.mpr ?_)⟩
  have hBB : 1 * B ≤ B * B := mul_le_mul_of_nonneg_right hB (zero_le_one.trans hB)
  exact (le_max_left u 1).trans (by simpa only [one_mul] using hBB)

private def SquareBracket (x : C) (B l u : Q) : Prop :=
  0 ≤ l ∧ l ≤ u ∧ u ≤ B ∧ ofBase (l * l) ≤ x ∧ x ≤ ofBase (u * u)

omit [DenselyOrdered Q] in
omit [DenselyOrdered Q] in
private theorem scalar_two_pos : (0 : Q) < 2 := by
  rw [← one_add_one_eq_two]
  exact add_pos zero_lt_one zero_lt_one

private theorem scalar_three_pos : (0 : Q) < 3 := by
  have h : (2 : Q) + 1 = 3 := by ring
  rw [← h]
  exact add_pos scalar_two_pos zero_lt_one

omit [DenselyOrdered Q] in
private theorem scalar_natCast_nonneg (n : ℕ) : (0 : Q) ≤ (n : Q) := by
  induction n with
  | zero => rw [Nat.cast_zero]
  | succ n ih => rw [Nat.cast_succ]; exact _root_.add_nonneg ih zero_le_one

omit [DenselyOrdered Q] in
private theorem scalar_le_of_mul_right_le {a b d : Q} (hd : 0 < d) (h : a * d ≤ b * d) : a ≤ b :=
  le_of_not_gt fun h' => (not_lt_of_ge h) (mul_lt_mul_of_pos_right h' hd)

private theorem squareBracket_refine {x : C} {B l u : Q} (h : SquareBracket x B l u) :
    ∃ a b, SquareBracket x B a b ∧ (b - a) * 3 = (u - l) * 2 := by
  rcases h with ⟨hl, hlu, hu, hxl, hxu⟩
  by_cases he : l = u
  · subst u
    exact ⟨l, l, ⟨hl, le_rfl, hu, hxl, hxu⟩, by simp only [sub_self, zero_mul]⟩
  have hlt : l < u := lt_of_not_ge fun h => he (_root_.le_antisymm hlu h)
  let δ := fieldRatio (u - l) 3
  have hδ : 0 < δ := fieldRatio_pos (sub_pos.mpr hlt) scalar_three_pos
  have hd : δ * 3 = u - l := fieldRatio_mul_cancel _ _ scalar_three_pos.ne'
  let a := l + δ
  let b := a + δ
  have hu_eq : u = b + δ := by
    change u = l + δ + δ + δ
    calc
      u = l + (u - l) := by ring
      _ = l + δ + δ + δ := by rw [← hd]; ring
  have hla : l ≤ a := (lt_add_of_pos_right l hδ).le
  have hab : a < b := lt_add_of_pos_right a hδ
  have hbu : b ≤ u := by rw [hu_eq]; exact (lt_add_of_pos_right b hδ).le
  rcases x.located (scalar_square_lt (hl.trans hla) hab) with ha | hb
  · refine ⟨a, u, ⟨hl.trans hla, hab.le.trans hbu, hu, ofBase_le_of_lower ha, hxu⟩, ?_⟩
    rw [← hd, hu_eq]
    dsimp [a, b]
    ring
  · refine ⟨l, b, ⟨hl, hla.trans hab.le, hbu.trans hu, hxl, le_ofBase_of_not_lower hb⟩, ?_⟩
    rw [← hd]
    dsimp [a, b]
    ring

variable [Archimedean Q]

private theorem squareBracket_fine {x : C} (hx : 0 ≤ x) {B ε : Q}
    (hB : 0 < B) (hupper : x ≤ ofBase (B * B)) (hε : 0 < ε) :
    ∃ l u, SquareBracket x B l u ∧ u - l < ε := by
  have hmesh (n : ℕ) : ∃ l u, SquareBracket x B l u ∧ ((n : Q) + 2) * (u - l) ≤ 2 * B := by
    induction n with
    | zero =>
      exact ⟨0, B, ⟨le_rfl, hB.le, le_rfl, by rw [zero_mul]; exact hx, hupper⟩,
        by rw [Nat.cast_zero, _root_.zero_add, sub_zero]⟩
    | succ n ih =>
      obtain ⟨l, u, h, hgap⟩ := ih
      obtain ⟨a, b, hab, hsmall⟩ := squareBracket_refine h
      have hn := scalar_natCast_nonneg (Q := Q) n
      have hscale : ((n : Q) + 3) * 2 ≤ ((n : Q) + 2) * 3 := by
        have hs : ((n : Q) + 3) * 2 ≤ ((n : Q) + 3) * 2 + (n : Q) := le_add_of_nonneg_right hn
        convert hs using 1
        ring
      refine ⟨a, b, hab, scalar_le_of_mul_right_le scalar_three_pos ?_⟩
      calc
        (((n.succ : Q) + 2) * (b - a)) * 3 = ((n : Q) + 3) * ((b - a) * 3) := by
          rw [Nat.cast_succ]; ring
        _ = (((n : Q) + 3) * 2) * (u - l) := by rw [hsmall]; ring
        _ ≤ (((n : Q) + 2) * 3) * (u - l) := mul_le_mul_of_nonneg_right hscale (sub_nonneg.mpr h.2.1)
        _ = (((n : Q) + 2) * (u - l)) * 3 := by ring
        _ ≤ (2 * B) * 3 := mul_le_mul_of_nonneg_right hgap scalar_three_pos.le
  obtain ⟨n, hn⟩ := Archimedean.arch (2 * B) hε
  rw [nsmul_eq_mul] at hn
  have hn' : 2 * B < (n.succ : Q) * ε := by
    rw [Nat.cast_succ, add_mul, one_mul]
    exact hn.trans_lt (lt_add_of_pos_right _ hε)
  obtain ⟨l, u, h, hgap⟩ := hmesh n.succ
  refine ⟨l, u, h, lt_of_not_ge fun hlarge => ?_⟩
  have hn'' : (n.succ : Q) ≤ (n.succ : Q) + 2 := le_add_of_nonneg_right scalar_two_pos.le
  have hmul := mul_le_mul hn'' hlarge hε.le ((scalar_natCast_nonneg n.succ).trans hn'')
  exact (not_lt_of_ge (hmul.trans hgap)) hn'

/-- The nonnegative square root, formed without selecting an infinite sequence
of approximants. -/
def cutSqrt (x : C) (hx : 0 ≤ x) : C where
  lower q := q < 0 ∨ (0 ≤ q ∧ x.lower (q * q))
  downward {a b} hab hb := by
    by_cases ha : a < 0
    · exact Or.inl ha
    have ha₀ := le_of_not_gt ha
    obtain ⟨_, hbs⟩ := hb.resolve_left (not_lt_of_ge (ha₀.trans hab))
    exact Or.inr ⟨ha₀, x.downward (scalar_square_le ha₀ hab) hbs⟩
  rounded {q} hq := by
    rcases hq with hq | ⟨hq, hsq⟩
    · obtain ⟨r, hqr, hr⟩ := exists_between hq
      exact ⟨r, hqr, Or.inl hr⟩
    obtain ⟨s, hs, hsx⟩ := x.rounded hsq
    let δ := min 1 (fieldRatio (s - q * q) (2 * q + 1))
    have hden : 0 < 2 * q + 1 := add_pos_of_nonneg_of_pos (mul_nonneg scalar_two_pos.le hq) zero_lt_one
    have hδ : 0 < δ := lt_min zero_lt_one (fieldRatio_pos (sub_pos.mpr hs) hden)
    have hδ₁ : δ ≤ 1 := min_le_left _ _
    have hδ₂ : δ * (2 * q + 1) ≤ s - q * q := calc
      _ ≤ fieldRatio (s - q * q) (2 * q + 1) * (2 * q + 1) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hden.le
      _ = _ := fieldRatio_mul_cancel _ _ hden.ne'
    have hdiff : (q + δ) * (q + δ) - q * q = δ * (2 * q + δ) := by ring
    have hb : 2 * q + δ ≤ 2 * q + 1 := _root_.add_le_add le_rfl hδ₁
    have hbound := mul_le_mul_of_nonneg_left hb hδ.le
    refine ⟨q + δ, lt_add_of_pos_right _ hδ, Or.inr ⟨_root_.add_nonneg hq hδ.le, x.downward ?_ hsx⟩⟩
    exact (sub_le_sub_iff_right (q * q)).mp (hdiff.le.trans (hbound.trans hδ₂))
  bracket {ε} hε := by
    obtain ⟨B, hB, hupper⟩ := square_upper_bound x
    let δ := fieldRatio ε 2
    have hδ : 0 < δ := fieldRatio_pos hε scalar_two_pos
    have hδ₂ : δ * 2 = ε := fieldRatio_mul_cancel _ _ scalar_two_pos.ne'
    obtain ⟨l, u, ⟨hl, hlu, _, hxl, hxu⟩, hgap⟩ := squareBracket_fine hx hB hupper hδ
    have hg : u - (l - δ) < ε := calc
      _ = (u - l) + δ := by ring
      _ < δ + δ := add_lt_add_left hgap δ
      _ = ε := by rw [← mul_two, hδ₂]
    refine ⟨l - δ, u, ?_, ?_, hg⟩
    · by_cases h : l - δ < 0
      · exact Or.inl h
      have hq := le_of_not_gt h
      exact Or.inr ⟨hq, hxl _ (scalar_square_lt hq (sub_lt_self _ hδ))⟩
    · intro h
      have hu := (h.resolve_left (not_lt_of_ge (hl.trans hlu))).2
      exact (lt_irrefl _) (hxu _ hu)

theorem cutSqrt_nonnegative {x : C} (hx : 0 ≤ x) : 0 ≤ cutSqrt x hx :=
  fun _ h => Or.inl h

private theorem ofBase_le_cutSqrt {x : C} {hx : 0 ≤ x} {l : Q}
    (h : ofBase (l * l) ≤ x) : ofBase l ≤ cutSqrt x hx := by
  intro q hq
  change q < l at hq
  by_cases hq₀ : q < 0
  · exact Or.inl hq₀
  exact Or.inr ⟨le_of_not_gt hq₀, h _ (scalar_square_lt (le_of_not_gt hq₀) hq)⟩

private theorem cutSqrt_le_ofBase {x : C} {hx : 0 ≤ x} {u : Q}
    (hu : 0 ≤ u) (h : x ≤ ofBase (u * u)) : cutSqrt x hx ≤ ofBase u := by
  intro q hq
  change q < u
  rcases hq with hq | ⟨hq, hsq⟩
  · exact hq.trans_le hu
  · exact lt_of_not_ge fun hqu => (not_lt_of_ge (scalar_square_le hu hqu)) (h _ hsq)

/-- The square-root cut squares back to its defining value. -/
theorem cutSqrt_mul_self {x : C} (hx : 0 ≤ x) : cutSqrt x hx * cutSqrt x hx = x := by
  let y := cutSqrt x hx
  have hy : 0 ≤ y := cutSqrt_nonnegative hx
  obtain ⟨B, hB, hupper⟩ := square_upper_bound x
  have hclose ε (hε : 0 < ε) : y * y ≤ x + ofBase ε ∧ x ≤ y * y + ofBase ε := by
    have hd : 0 < B + B := add_pos hB hB
    let δ := fieldRatio ε (B + B)
    have hδ : 0 < δ := fieldRatio_pos hε hd
    obtain ⟨l, u, ⟨hl, hlu, hu, hxl, hxu⟩, hgap⟩ := squareBracket_fine hx hB hupper hδ
    have hylo : ofBase l ≤ y := ofBase_le_cutSqrt hxl
    have hyhi : y ≤ ofBase u := cutSqrt_le_ofBase (hl.trans hlu) hxu
    have hyl : ofBase (l * l) ≤ y * y := by
      rw [ofBase_mul]
      exact mul_le_mul_of_nonnegative (ofBase_le_iff.mpr hl) (ofBase_le_iff.mpr hl) hylo hylo
    have hyu : y * y ≤ ofBase (u * u) := by
      rw [ofBase_mul]
      exact mul_le_mul_of_nonnegative hy hy hyhi hyhi
    have hgap' : u * u - l * l ≤ ε := calc
      _ = (u - l) * (u + l) := by ring
      _ ≤ δ * (B + B) := mul_le_mul hgap.le
        (_root_.add_le_add hu (hlu.trans hu)) (_root_.add_nonneg (hl.trans hlu) hl) hδ.le
      _ = ε := fieldRatio_mul_cancel _ _ hd.ne'
    have hcut : ofBase (u * u) ≤ ofBase (l * l) + ofBase ε := by
      rw [← ofBase_add]
      exact ofBase_le_iff.mpr (sub_le_iff_le_add'.mp hgap')
    exact ⟨hyu.trans (hcut.trans (BracketedReal.add_le_add hxl le_rfl)),
      hxu.trans (hcut.trans (BracketedReal.add_le_add hyl le_rfl))⟩
  exact le_antisymm (le_of_forall_le_add_ofBase fun ε hε => (hclose ε hε).1)
    (le_of_forall_le_add_ofBase fun ε hε => (hclose ε hε).2)

omit [Archimedean Q] in
/-- Squaring reflects order on nonnegative cuts. -/
theorem le_of_cutMul_self_le_cutMul_self {a b : C} (hb : 0 ≤ b)
    (h : a * a ≤ b * b) : a ≤ b := by
  intro q haq
  by_cases hq : q < 0
  · exact hb _ hq
  obtain ⟨r, hqr, har⟩ := a.rounded haq
  obtain ⟨s, hqs, hsr⟩ := exists_between hqr
  rcases b.located hqs with hbq | hbs
  · exact hbq
  have hq₀ := le_of_not_gt hq
  have hs₀ := hq₀.trans hqs.le
  have hr₀ := hs₀.trans hsr.le
  have hleft : ofBase (r * r) ≤ a * a := by
    rw [ofBase_mul]
    exact mul_le_mul_of_nonnegative (ofBase_le_iff.mpr hr₀) (ofBase_le_iff.mpr hr₀)
      (ofBase_le_of_lower har) (ofBase_le_of_lower har)
  have hright : b * b ≤ ofBase (s * s) := by
    rw [ofBase_mul]
    exact mul_le_mul_of_nonnegative hb hb (le_ofBase_of_not_lower hbs) (le_ofBase_of_not_lower hbs)
  exact False.elim ((not_lt_of_ge (ofBase_le_iff.mp (hleft.trans (h.trans hright))))
    (scalar_square_lt hs₀ hsr))

/-- The nonnegative square root is uniquely determined by its square. -/
theorem cutSqrt_eq_of_mul_self {x y : C} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y * y = x) :
    cutSqrt x hx = y := by
  have hroot := cutSqrt_nonnegative hx
  have hsq := (cutSqrt_mul_self hx).trans h.symm
  exact le_antisymm (le_of_cutMul_self_le_cutMul_self hy hsq.le)
    (le_of_cutMul_self_le_cutMul_self hroot hsq.ge)

end PhiMeans.ChoiceFree.BracketedReal
