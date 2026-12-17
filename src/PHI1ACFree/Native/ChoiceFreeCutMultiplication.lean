module

public import PHI1ACFree.Native.ChoiceFreeRational
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

/-! # Multiplication on nonnegative bracketed cuts -/

namespace PhiMeans.ChoiceFree.BracketedReal

variable {Q : Type*} [Field Q] [LinearOrder Q] [IsStrictOrderedRing Q] [DenselyOrdered Q]

-- Supply these order instances explicitly to keep the bracket proofs free of Choice.
private local instance (priority := 2000) nontrivialOfStrictOrder : Nontrivial Q :=
  IsStrictOrderedRing.toNontrivial

omit [DenselyOrdered Q] in
/-- Non-strict multiplicative order obtained directly from the strict order and
decidable comparisons on the scalar base. -/
theorem orderedRingOfStrictLinearOrder : IsOrderedRing Q where
  toIsOrderedAddMonoid :=
    (IsStrictOrderedRing.toIsOrderedCancelAddMonoid (R := Q)).toIsOrderedAddMonoid
  zero_le_one := (IsStrictOrderedRing.toZeroLEOneClass (R := Q)).zero_le_one
  mul_le_mul_of_nonneg_left a ha b c hbc := by
    by_cases hz : a = 0
    · rw [hz, zero_mul, zero_mul]
    by_cases he : b = c
    · rw [he]
    have ha' : 0 < a := lt_of_not_ge fun h => hz (_root_.le_antisymm h ha)
    have hbc' : b < c := lt_of_not_ge fun h => he (_root_.le_antisymm hbc h)
    exact (mul_lt_mul_of_pos_left hbc' ha').le
  mul_le_mul_of_nonneg_right a ha b c hbc := by
    by_cases hz : a = 0
    · rw [hz, mul_zero, mul_zero]
    by_cases he : b = c
    · rw [he]
    have ha' : 0 < a := lt_of_not_ge fun h => hz (_root_.le_antisymm h ha)
    have hbc' : b < c := lt_of_not_ge fun h => he (_root_.le_antisymm hbc h)
    exact (mul_lt_mul_of_pos_right hbc' ha').le

attribute [local instance 2000] orderedRingOfStrictLinearOrder

private local instance (priority := 2000) addLeftReflectLE_of_orderedGroup : AddLeftReflectLE Q where
  le_of_add_le_add_left {a b c} h := by
    have h' := IsOrderedAddMonoid.add_le_add_right _ _ h (-a)
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using h'

private local instance (priority := 2000) addRightReflectLE_of_orderedGroup : AddRightReflectLE Q where
  le_of_add_le_add_right {b a c} h := by
    have h' := IsOrderedAddMonoid.add_le_add_left _ _ h (-b)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using h'

omit [DenselyOrdered Q] in
private theorem scalar_two_pos : (0 : Q) < 2 := by
  rw [← one_add_one_eq_two]
  exact add_pos zero_lt_one zero_lt_one

omit [LinearOrder Q] [IsStrictOrderedRing Q] [DenselyOrdered Q] in
private theorem scalar_div_mul_cancel (a : Q) {b : Q} (hb : b ≠ 0) : a / b * b = a := by
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hb, mul_one]

omit [DenselyOrdered Q] in
private theorem scalar_div_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  apply lt_of_not_ge
  intro h
  have h' := mul_le_mul_of_nonneg_right h hb.le
  rw [scalar_div_mul_cancel _ hb.ne', zero_mul] at h'
  exact (not_le_of_gt ha) h'

/-- Every nonnegative cut below a uniform scalar bound has arbitrarily fine
brackets with a nonnegative lower endpoint and a bounded upper endpoint.
The scalar endpoints need only give weak bounds on the cut. -/
private theorem exists_nonneg_bracket {x : BracketedReal Q} (hx : 0 ≤ x)
    {M : Q} (hM : x ≤ ofBase M) {ε : Q} (hε : 0 < ε) :
    ∃ a b : Q, 0 ≤ a ∧ ofBase a ≤ x ∧ x ≤ ofBase b ∧ b ≤ M ∧ b - a < ε := by
  obtain ⟨l, u, hl, hu, hgap⟩ := x.bracket hε
  refine ⟨max l 0, min u M, le_max_right _ _, ?_, ?_, min_le_right _ _,
    (sub_le_sub (min_le_left u M) (le_max_left l 0)).trans_lt hgap⟩
  · rcases le_total l 0 with h | h
    · rw [max_eq_right h]
      exact hx
    · rw [max_eq_left h]
      exact ofBase_le_of_lower hl
  · rcases le_total u M with h | h
    · rw [min_eq_left h]
      exact le_ofBase_of_not_lower hu
    · rw [min_eq_right h]
      exact hM

private theorem product_bracket {x y : BracketedReal Q} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {ε : Q} (hε : 0 < ε) :
    ∃ a b l u : Q, 0 ≤ a ∧ 0 ≤ b ∧ ofBase a ≤ x ∧ ofBase b ≤ y ∧
      x ≤ ofBase l ∧ y ≤ ofBase u ∧ l * u - a * b < ε := by
  obtain ⟨_, ux, _, hux, _⟩ := x.bracket (zero_lt_one : (0 : Q) < 1)
  obtain ⟨_, uy, _, huy, _⟩ := y.bracket (zero_lt_one : (0 : Q) < 1)
  let M := max 1 (max ux uy)
  have hM : 0 < M := (zero_lt_one : (0 : Q) < 1).trans_le (le_max_left _ _)
  have hxM : x ≤ ofBase M := le_trans (le_ofBase_of_not_lower hux)
    (ofBase_le_iff.mpr ((le_max_left ux uy).trans (le_max_right _ _)))
  have hyM : y ≤ ofBase M := le_trans (le_ofBase_of_not_lower huy)
    (ofBase_le_iff.mpr ((le_max_right ux uy).trans (le_max_right _ _)))
  let δ := ε / (M + M)
  have htwo : 0 < M + M := add_pos hM hM
  have hδ : 0 < δ := scalar_div_pos hε htwo
  obtain ⟨a, l, ha, hax, hxl, hlM, hl⟩ := exists_nonneg_bracket hx hxM hδ
  obtain ⟨b, u, hb, hby, hyu, huM, hu⟩ := exists_nonneg_bracket hy hyM hδ
  have hal : a ≤ l := ofBase_le_iff.mp (le_trans hax hxl)
  have hbu : b ≤ u := ofBase_le_iff.mp (le_trans hby hyu)
  have haM : a ≤ M := hal.trans hlM
  refine ⟨a, b, l, u, ha, hb, hax, hby, hxl, hyu, ?_⟩
  calc
    l * u - a * b = (l - a) * u + a * (u - b) := by rw [sub_mul, mul_sub, sub_add_sub_cancel]
    _ ≤ (l - a) * M + M * (u - b) := _root_.add_le_add
      (mul_le_mul_of_nonneg_left huM (sub_nonneg.mpr hal))
      (mul_le_mul_of_nonneg_right haM (sub_nonneg.mpr hbu))
    _ < δ * M + M * δ := add_lt_add (mul_lt_mul_of_pos_right hl hM)
      (mul_lt_mul_of_pos_left hu hM)
    _ = ε := by
      rw [mul_comm M δ, ← mul_add, scalar_div_mul_cancel _ htwo.ne']

/-- Multiply two nonnegative cuts using products of nonnegative rational lower
bounds. A rational used as a witness is allowed to equal the cut. -/
def mulNonneg (x y : BracketedReal Q) (hx : 0 ≤ x) (hy : 0 ≤ y) : BracketedReal Q where
  lower q := ∃ a b : Q, 0 ≤ a ∧ 0 ≤ b ∧ ofBase a ≤ x ∧ ofBase b ≤ y ∧ q < a * b
  downward hab := by
    rintro ⟨a, b, ha, hb, hax, hby, h⟩
    exact ⟨a, b, ha, hb, hax, hby, hab.trans_lt h⟩
  rounded := by
    rintro q ⟨a, b, ha, hb, hax, hby, h⟩
    obtain ⟨u, hqu, hu⟩ := exists_between h
    exact ⟨u, hqu, a, b, ha, hb, hax, hby, hu⟩
  bracket {ε} hε := by
    have hε' : 0 < ε / 2 := scalar_div_pos hε scalar_two_pos
    obtain ⟨a, b, l, u, ha, hb, hax, hby, hxl, hyu, hgap⟩ := product_bracket hx hy hε'
    have hnonneg : 0 ≤ l := ha.trans (ofBase_le_iff.mp (le_trans hax hxl))
    refine ⟨a * b - ε / 2, l * u, ⟨a, b, ha, hb, hax, hby, sub_lt_self _ hε'⟩, ?_, ?_⟩
    · rintro ⟨c, d, hc, hd, hcx, hdy, h⟩
      have hcl : c ≤ l := ofBase_le_iff.mp (le_trans hcx hxl)
      have hdu : d ≤ u := ofBase_le_iff.mp (le_trans hdy hyu)
      exact (not_lt_of_ge (mul_le_mul hcl hdu hd hnonneg)) h
    · calc
        l * u - (a * b - ε / 2) = (l * u - a * b) + ε / 2 := by
          rw [sub_sub_eq_add_sub, sub_add_eq_add_sub]
        _ < ε / 2 + ε / 2 := add_lt_add_left hgap _
        _ = ε := by
          rw [← mul_two, scalar_div_mul_cancel _ (scalar_two_pos (Q := Q)).ne']

theorem mulNonneg_lower {x y : BracketedReal Q} {hx : 0 ≤ x} {hy : 0 ≤ y} {q : Q} :
    (mulNonneg x y hx hy).lower q ↔
      ∃ a b : Q, 0 ≤ a ∧ 0 ≤ b ∧ ofBase a ≤ x ∧ ofBase b ≤ y ∧ q < a * b :=
  Iff.rfl

theorem mulNonneg_nonneg (x y : BracketedReal Q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ mulNonneg x y hx hy := by
  intro q hq
  exact ⟨0, 0, le_rfl, le_rfl, hx, hy, by rw [zero_mul]; exact hq⟩

theorem mulNonneg_comm (x y : BracketedReal Q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    mulNonneg x y hx hy = mulNonneg y x hy hx := by
  apply ext
  intro q
  exact ⟨fun ⟨a, b, ha, hb, hax, hby, h⟩ => ⟨b, a, hb, ha, hby, hax, by rwa [mul_comm]⟩,
    fun ⟨b, a, hb, ha, hby, hax, h⟩ => ⟨a, b, ha, hb, hax, hby, by rwa [mul_comm]⟩⟩

theorem mulNonneg_mono {x y X Y : BracketedReal Q} {hx : 0 ≤ x} {hy : 0 ≤ y}
    {hX : 0 ≤ X} {hY : 0 ≤ Y} (h₁ : x ≤ X) (h₂ : y ≤ Y) :
    mulNonneg x y hx hy ≤ mulNonneg X Y hX hY := by
  rintro q ⟨a, b, ha, hb, hax, hby, h⟩
  exact ⟨a, b, ha, hb, le_trans hax h₁, le_trans hby h₂, h⟩

theorem mulNonneg_ofBase {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    mulNonneg (ofBase a) (ofBase b) (ofBase_le_iff.mpr ha) (ofBase_le_iff.mpr hb) =
      ofBase (a * b) := by
  apply ext
  intro q
  constructor
  · rintro ⟨c, d, _, hd, hc, hdb, h⟩
    exact h.trans_le (mul_le_mul (ofBase_le_iff.mp hc) (ofBase_le_iff.mp hdb) hd ha)
  · intro h
    exact ⟨a, b, ha, hb, le_refl _, le_refl _, h⟩

theorem mulNonneg_zero (x : BracketedReal Q) (hx : 0 ≤ x) :
    mulNonneg x 0 hx (le_refl 0) = 0 := by
  apply ext
  intro q
  refine ⟨?_, fun h => mulNonneg_nonneg x 0 hx (le_refl 0) q h⟩
  rintro ⟨a, b, _, hb, _, hbo, h⟩
  have he : b = 0 := _root_.le_antisymm (ofBase_le_iff.mp hbo) hb
  rw [he, mul_zero] at h
  exact h

/-- Squaring a nonnegative rational cut agrees with rational squaring. -/
theorem squareNonneg_ofBase {a : Q} (ha : 0 ≤ a) :
    mulNonneg (ofBase a) (ofBase a) (ofBase_le_iff.mpr ha) (ofBase_le_iff.mpr ha) =
      ofBase (a ^ 2) := by
  rw [mulNonneg_ofBase ha ha, pow_two]


private theorem ofBase_mul_le_mulNonneg {x y : BracketedReal Q} {hx : 0 ≤ x} {hy : 0 ≤ y}
    {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) (hax : ofBase a ≤ x) (hby : ofBase b ≤ y) :
    ofBase (a * b) ≤ mulNonneg x y hx hy :=
  fun _ h => ⟨a, b, ha, hb, hax, hby, h⟩

omit [DenselyOrdered Q] in
private theorem scalar_div_lt_iff {q c a : Q} (hc : 0 < c) : q / c < a ↔ q < a * c := by
  constructor
  · intro h
    have hh := mul_lt_mul_of_pos_right h hc
    rwa [scalar_div_mul_cancel _ hc.ne'] at hh
  · intro hq
    apply lt_of_not_ge
    intro h
    have hh := mul_le_mul_of_nonneg_right h hc.le
    rw [scalar_div_mul_cancel _ hc.ne'] at hh
    exact not_le_of_gt hq hh

private theorem mulNonneg_assoc_le (x y z : BracketedReal Q) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) :
    mulNonneg (mulNonneg x y hx hy) z (mulNonneg_nonneg x y hx hy) hz ≤
      mulNonneg x (mulNonneg y z hy hz) hx (mulNonneg_nonneg y z hy hz) := by
  rintro q ⟨a, c, _, hc, haxy, hcz, hq⟩
  by_cases hczero : c = 0
  · rw [hczero, mul_zero] at hq
    exact mulNonneg_nonneg x (mulNonneg y z hy hz) hx (mulNonneg_nonneg y z hy hz) q hq
  have hc' : 0 < c := lt_of_not_ge fun h => hczero (_root_.le_antisymm h hc)
  obtain ⟨l, b, hl, hb, hlx, hby, hlt⟩ := haxy (q / c) ((scalar_div_lt_iff hc').mpr hq)
  refine ⟨l, b * c, hl, mul_nonneg hb hc, hlx, ofBase_mul_le_mulNonneg hb hc hby hcz, ?_⟩
  rw [← mul_assoc]
  exact (scalar_div_lt_iff hc').mp hlt

theorem mulNonneg_assoc (x y z : BracketedReal Q) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    mulNonneg (mulNonneg x y hx hy) z (mulNonneg_nonneg x y hx hy) hz =
      mulNonneg x (mulNonneg y z hy hz) hx (mulNonneg_nonneg y z hy hz) := by
  apply le_antisymm (mulNonneg_assoc_le x y z hx hy hz)
  have h₁ : mulNonneg y z hy hz ≤ mulNonneg z y hz hy := by
    rw [mulNonneg_comm y z hy hz]
  have h₂ : mulNonneg y x hy hx ≤ mulNonneg x y hx hy := by
    rw [mulNonneg_comm y x hy hx]
  have h := le_trans (mulNonneg_mono (hy := hx) (hY := hx)
    (hx := mulNonneg_nonneg y z hy hz) h₁ (le_refl x))
    (le_trans (mulNonneg_assoc_le z y x hz hy hx)
      (mulNonneg_mono (hx := hz) (hX := hz) (hY := mulNonneg_nonneg x y hx hy) (le_refl z) h₂))
  rwa [mulNonneg_comm (mulNonneg y z hy hz) x (mulNonneg_nonneg y z hy hz) hx,
    mulNonneg_comm z (mulNonneg x y hx hy) hz (mulNonneg_nonneg x y hx hy)] at h

theorem mulNonneg_one (x : BracketedReal Q) (hx : 0 ≤ x) :
    mulNonneg x (ofBase (1 : Q)) hx (ofBase_le_iff.mpr zero_le_one) = x := by
  apply ext
  intro q
  constructor
  · rintro ⟨a, b, ha, _, hax, hb, h⟩
    have h' := mul_le_mul_of_nonneg_left (ofBase_le_iff.mp hb) ha
    rw [mul_one] at h'
    exact hax q (h.trans_le h')
  · intro h
    by_cases hq : q < 0
    · exact ⟨0, 0, le_rfl, le_rfl, hx, ofBase_le_iff.mpr zero_le_one, by rwa [zero_mul]⟩
    obtain ⟨a, ha, ha'⟩ := x.rounded h
    exact ⟨a, 1, (le_of_not_gt hq).trans ha.le, zero_le_one, ofBase_le_of_lower ha', le_refl _,
      by rwa [mul_one]⟩


/-- The nonnegative cuts are closed under addition. -/
theorem add_nonneg {x y : BracketedReal Q} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + y := by
  simpa only [zero_add] using add_le_add hx hy

private theorem ofBase_add_le_add {x y : BracketedReal Q} {a b : Q}
    (ha : ofBase a ≤ x) (hb : ofBase b ≤ y) : ofBase (a + b) ≤ x + y := by
  rw [ofBase_add]
  exact add_le_add ha hb

private theorem ofBase_max_le {x : BracketedReal Q} {a b : Q}
    (ha : ofBase a ≤ x) (hb : ofBase b ≤ x) : ofBase (max a b) ≤ x := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

/-- Multiplication of nonnegative cuts distributes over their existing addition. -/
theorem mulNonneg_add (x y z : BracketedReal Q) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    mulNonneg x (y + z) hx (add_nonneg hy hz) =
      mulNonneg x y hx hy + mulNonneg x z hx hz := by
  apply le_antisymm
  · rintro q ⟨a, r, ha, _, hax, hryz, hq⟩
    by_cases hzero : a = 0
    · rw [hzero, zero_mul] at hq
      exact add_nonneg (mulNonneg_nonneg x y hx hy) (mulNonneg_nonneg x z hx hz) q hq
    have ha' : 0 < a := lt_of_not_ge fun h => hzero (_root_.le_antisymm h ha)
    have hdiv : q / a < r := (scalar_div_lt_iff ha').mpr (by rwa [mul_comm])
    obtain ⟨b, c, hby, hcz, hlt⟩ := add_lower.mp (hryz (q / a) hdiv)
    let B := max b 0
    let C := max c 0
    have hB : 0 ≤ B := le_max_right _ _
    have hC : 0 ≤ C := le_max_right _ _
    have hBy : ofBase B ≤ y := ofBase_max_le (ofBase_le_of_lower hby) hy
    have hCz : ofBase C ≤ z := ofBase_max_le (ofBase_le_of_lower hcz) hz
    have hlt' := (scalar_div_lt_iff ha').mp
      (hlt.trans_le (_root_.add_le_add (le_max_left b 0) (le_max_left c 0)))
    have hsum : ofBase (a * B + a * C) ≤
        mulNonneg x y hx hy + mulNonneg x z hx hz :=
      ofBase_add_le_add (ofBase_mul_le_mulNonneg ha hB hax hBy)
        (ofBase_mul_le_mulNonneg ha hC hax hCz)
    rw [mul_comm (B + C) a, mul_add] at hlt'
    exact hsum q hlt'
  · rintro q ⟨l, u, hl, hu, hq⟩
    obtain ⟨a, b, ha, hb, hax, hby, hlt⟩ := mulNonneg_lower.mp hl
    obtain ⟨c, d, _, hd, hcx, hdz, hut⟩ := mulNonneg_lower.mp hu
    let m := max a c
    have hm : 0 ≤ m := ha.trans (le_max_left _ _)
    refine ⟨m, b + d, hm, _root_.add_nonneg hb hd, ofBase_max_le hax hcx,
      ofBase_add_le_add hby hdz, ?_⟩
    rw [mul_add]
    exact hq.trans ((add_lt_add hlt hut).trans_le
      (_root_.add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hb)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hd)))


theorem add_mulNonneg (x y z : BracketedReal Q) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    mulNonneg (x + y) z (add_nonneg hx hy) hz =
      mulNonneg x z hx hz + mulNonneg y z hy hz := by
  rw [mulNonneg_comm (x + y) z (add_nonneg hx hy) hz, mulNonneg_add z x y hz hx hy,
    mulNonneg_comm z x hz hx, mulNonneg_comm z y hz hy]

end PhiMeans.ChoiceFree.BracketedReal



