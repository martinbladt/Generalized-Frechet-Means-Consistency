module

public import PHI1Paper.BridgeRat
public import PHI1ACFree.Native.ChoiceFreeCutRing
public import PHI1ACFree.Native.ChoiceFreeSimpleIntegralBounds
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Hom.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! # The cut reals are Mathlib's real numbers (classical)

With the axiom of choice (here through `sSup` on `ℝ` and excluded middle) the Dedekind-cut reals
of the choice-free core, `CutReal = BracketedReal ConstructiveRational`, are an ordered ring
isomorphic to Mathlib's `ℝ`.  The isomorphism sends a cut `x` to the supremum of its lower
rationals, and a real number `r` to the cut of the rationals below `r`.
-/

namespace PHI1Paper.Bridge

open PhiMeans.ChoiceFree
open PhiMeans.ChoiceFree.BracketedReal (ofBase)

private local instance cutOrdRing : IsOrderedRing CutReal :=
  FiniteMeasurablePartition.cutOrderedRing

/-- A constructive rational as a real number. -/
def qr (q : ConstructiveRational) : ℝ := ((toRat q : ℚ) : ℝ)

theorem qr_le {a b : ConstructiveRational} : qr a ≤ qr b ↔ a ≤ b := by
  unfold qr; rw [Rat.cast_le, toRat_le]

theorem qr_lt {a b : ConstructiveRational} : qr a < qr b ↔ a < b := by
  unfold qr; rw [Rat.cast_lt, toRat_lt]

theorem qr_zero : qr 0 = 0 := by unfold qr; rw [toRat_zero]; simp

theorem qr_one : qr 1 = 1 := by unfold qr; rw [toRat_one]; simp

theorem qr_add (a b : ConstructiveRational) : qr (a + b) = qr a + qr b := by
  unfold qr; rw [toRat_add]; simp

theorem qr_neg (a : ConstructiveRational) : qr (-a) = -qr a := by
  unfold qr; rw [toRat_neg]; simp

theorem qr_sub (a b : ConstructiveRational) : qr (a - b) = qr a - qr b := by
  unfold qr; rw [toRat_sub]; simp

theorem qr_mul (a b : ConstructiveRational) : qr (a * b) = qr a * qr b := by
  unfold qr; rw [toRat_mul]; simp

theorem exists_qr_between {x y : ℝ} (h : x < y) : ∃ q, x < qr q ∧ qr q < y := by
  obtain ⟨p, h1, h2⟩ := exists_rat_btwn h
  refine ⟨ofRat p, ?_, ?_⟩ <;> simpa [qr, toRat_ofRat]

/-- The cut of a real number: the rationals strictly below it. -/
def ofReal (r : ℝ) : CutReal where
  lower q := qr q < r
  downward {a b} hab hb := lt_of_le_of_lt (qr_le.mpr hab) hb
  rounded {a} ha := by
    obtain ⟨q, h1, h2⟩ := exists_qr_between ha
    exact ⟨q, qr_lt.mp h1, h2⟩
  bracket {ε} hε := by
    have hε' : (0 : ℝ) < qr ε := by
      have := qr_lt.mpr hε
      rwa [qr_zero] at this
    obtain ⟨l, hl1, hl2⟩ := exists_qr_between (show r - qr ε / 2 < r by linarith)
    obtain ⟨u, hu1, hu2⟩ := exists_qr_between (show r < r + qr ε / 2 by linarith)
    refine ⟨l, u, hl2, not_lt.mpr hu1.le, ?_⟩
    rw [← qr_lt, qr_sub]
    linarith

@[simp] theorem ofReal_lower (r : ℝ) (q : ConstructiveRational) :
    (ofReal r).lower q ↔ qr q < r := Iff.rfl

private theorem bddAbove_lower (x : CutReal) : BddAbove (qr '' {q | x.lower q}) := by
  obtain ⟨l, u, hl, hu, -⟩ := x.bracket (ε := 1) ConstructiveRational.zero_lt_fraction_one
  refine ⟨qr u, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact qr_le.mpr (x.lt_of_lower_of_not_lower hq hu).le

private theorem nonempty_lower (x : CutReal) : (qr '' {q | x.lower q}).Nonempty := by
  obtain ⟨l, u, hl, hu, -⟩ := x.bracket (ε := 1) ConstructiveRational.zero_lt_fraction_one
  exact ⟨qr l, l, hl, rfl⟩

/-- The real number of a cut: the supremum of its lower rationals. -/
noncomputable def toReal (x : CutReal) : ℝ := sSup (qr '' {q | x.lower q})

theorem qr_lt_toReal_iff (x : CutReal) (q : ConstructiveRational) :
    qr q < toReal x ↔ x.lower q := by
  constructor
  · intro h
    obtain ⟨_, ⟨p, hp, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (nonempty_lower x) h
    exact x.downward (qr_lt.mp hlt).le hp
  · intro h
    obtain ⟨p, hqp, hp⟩ := x.rounded h
    exact lt_of_lt_of_le (qr_lt.mpr hqp) (le_csSup (bddAbove_lower x) ⟨p, hp, rfl⟩)

theorem ofReal_toReal (x : CutReal) : ofReal (toReal x) = x :=
  BracketedReal.ext fun q => qr_lt_toReal_iff x q

theorem toReal_ofReal (r : ℝ) : toReal (ofReal r) = r := by
  apply le_antisymm
  · apply csSup_le
    · obtain ⟨q, hq1, hq2⟩ := exists_qr_between (show r - 1 < r by linarith)
      exact ⟨qr q, q, hq2, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact le_of_lt hq
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨q, hq1, hq2⟩ := exists_qr_between hlt
    have : qr q ≤ toReal (ofReal r) :=
      le_csSup (bddAbove_lower (ofReal r)) ⟨q, hq2, rfl⟩
    linarith

theorem ofReal_injective : Function.Injective ofReal := fun a b h => by
  have := congrArg toReal h
  rwa [toReal_ofReal, toReal_ofReal] at this

theorem ofReal_le {a b : ℝ} : ofReal a ≤ ofReal b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨q, hq1, hq2⟩ := exists_qr_between hlt
    have := h q hq2
    exact absurd (ofReal_lower b q |>.mp this) (not_lt.mpr hq1.le)
  · intro h q hq
    exact lt_of_lt_of_le hq h

theorem ofReal_lt {a b : ℝ} : ofReal a < ofReal b ↔ a < b := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, ofReal_le, ofReal_le]

theorem ofReal_qr (q : ConstructiveRational) : ofReal (qr q) = ofBase q :=
  BracketedReal.ext fun p => by simp [qr_lt]

theorem ofReal_zero : ofReal 0 = 0 := by
  rw [← qr_zero, ofReal_qr]; rfl

theorem ofReal_one : ofReal 1 = 1 := by
  rw [← qr_one, ofReal_qr]; rfl

theorem ofReal_add (a b : ℝ) : ofReal (a + b) = ofReal a + ofReal b := by
  apply BracketedReal.ext
  intro q
  rw [BracketedReal.add_lower]
  constructor
  · intro h
    change qr q < a + b at h
    have hδ : 0 < (a + b - qr q) / 3 := by linarith [h]
    obtain ⟨s, hs1, hs2⟩ := exists_qr_between (show a - (a + b - qr q) / 3 < a by linarith)
    obtain ⟨t, ht1, ht2⟩ := exists_qr_between (show b - (a + b - qr q) / 3 < b by linarith)
    refine ⟨s, t, hs2, ht2, ?_⟩
    rw [← qr_lt, qr_add]
    linarith
  · rintro ⟨s, t, hs, ht, hq⟩
    change qr s < a at hs
    change qr t < b at ht
    have := qr_lt.mpr hq
    rw [qr_add] at this
    change qr q < a + b
    linarith

theorem ofReal_neg (a : ℝ) : ofReal (-a) = -ofReal a := by
  have h : ofReal a + ofReal (-a) = 0 := by
    rw [← ofReal_add, add_neg_cancel, ofReal_zero]
  exact eq_neg_of_add_eq_zero_right h

theorem ofReal_sub (a b : ℝ) : ofReal (a - b) = ofReal a - ofReal b := by
  rw [sub_eq_add_neg, ofReal_add, ofReal_neg, sub_eq_add_neg]

theorem lower_iff_ofBase_lt (x : CutReal) (q : ConstructiveRational) :
    x.lower q ↔ ofBase q < x := by
  constructor
  · intro h
    obtain ⟨p, hqp, hp⟩ := x.rounded h
    exact lt_of_lt_of_le (lt_iff_le_not_ge.mpr ⟨BracketedReal.ofBase_le_iff.mpr hqp.le,
      fun h' => (not_lt.mpr (BracketedReal.ofBase_le_iff.mp h')) hqp⟩)
      (BracketedReal.ofBase_le_of_lower hp)
  · intro h
    by_contra hn
    apply (lt_iff_le_not_ge.mp h).2
    exact BracketedReal.le_ofBase_of_not_lower hn

theorem ofBase_lt_ofBase {a b : ConstructiveRational} : ofBase a < ofBase b ↔ a < b := by
  rw [lt_iff_le_not_ge, BracketedReal.ofBase_le_iff, BracketedReal.ofBase_le_iff, ← lt_iff_le_not_ge]

theorem ofReal_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ ofReal a := by
  rw [← ofReal_zero]; exact ofReal_le.mpr ha

private theorem exists_shrink {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) (h : t < a * b) :
    ∃ u v : ConstructiveRational, 0 < qr u ∧ qr u < a ∧ 0 < qr v ∧ qr v < b ∧ t < qr u * qr v := by
  have hab : 0 < a + b := by linarith
  set m := min a b with hm
  have hm0 : 0 < m := lt_min ha hb
  have hma : m ≤ a := min_le_left _ _
  have hmb : m ≤ b := min_le_right _ _
  set δ : ℝ := min (m / 2) ((a * b - t) / (2 * (a + b))) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (div_pos (by linarith) (by linarith))
  have h1 : δ ≤ m / 2 := min_le_left _ _
  have h2 : δ ≤ (a * b - t) / (2 * (a + b)) := min_le_right _ _
  have h3 : δ * (a + b) ≤ (a * b - t) / 2 := by
    calc δ * (a + b) ≤ (a * b - t) / (2 * (a + b)) * (a + b) := by gcongr
      _ = (a * b - t) / 2 := by field_simp
  obtain ⟨u, hu1, hu2⟩ := exists_qr_between (show a - δ < a by linarith)
  obtain ⟨v, hv1, hv2⟩ := exists_qr_between (show b - δ < b by linarith)
  have hu0 : 0 < a - δ := by linarith
  have hv0 : 0 < b - δ := by linarith
  refine ⟨u, v, by linarith, hu2, by linarith, hv2, ?_⟩
  have h4 : (a - δ) * (b - δ) < qr u * qr v := mul_lt_mul'' hu1 hv1 hu0.le hv0.le
  have e : (a - δ) * (b - δ) = a * b - δ * (a + b) + δ * δ := by ring
  nlinarith [mul_pos hδ0 hδ0]

private theorem exists_grow {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * b < t) :
    ∃ u v : ConstructiveRational, a < qr u ∧ b < qr v ∧ qr u * qr v < t := by
  have hs : 0 < a + b + 1 := by linarith
  set δ : ℝ := min 1 ((t - a * b) / (2 * (a + b + 1))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (div_pos (by linarith) (by linarith))
  have h1 : δ ≤ 1 := min_le_left _ _
  have h2 : δ ≤ (t - a * b) / (2 * (a + b + 1)) := min_le_right _ _
  have h3 : δ * (a + b + 1) ≤ (t - a * b) / 2 := by
    calc δ * (a + b + 1) ≤ (t - a * b) / (2 * (a + b + 1)) * (a + b + 1) := by gcongr
      _ = (t - a * b) / 2 := by field_simp
  obtain ⟨u, hu1, hu2⟩ := exists_qr_between (show a < a + δ by linarith)
  obtain ⟨v, hv1, hv2⟩ := exists_qr_between (show b < b + δ by linarith)
  refine ⟨u, v, hu1, hv1, ?_⟩
  have hu0 : 0 ≤ qr u := by linarith
  have hv0 : 0 ≤ qr v := by linarith
  have h4 : qr u * qr v < (a + δ) * (b + δ) := mul_lt_mul'' hu2 hv2 hu0 hv0
  have h5 : δ * δ ≤ δ * 1 := mul_le_mul_of_nonneg_left h1 hδ0.le
  have e : (a + δ) * (b + δ) = a * b + δ * (a + b + 1) + δ * δ - δ := by ring
  nlinarith

theorem ofBase_zero_eq : (0 : CutReal) = ofBase 0 := rfl

theorem ofBase_nonneg {q : ConstructiveRational} (hq : 0 ≤ q) : (0 : CutReal) ≤ ofBase q := by
  rw [ofBase_zero_eq]; exact BracketedReal.ofBase_le_iff.mpr hq

theorem ofReal_mul_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ofReal (a * b) = ofReal a * ofReal b := by
  apply le_antisymm
  · intro q hq
    change qr q < a * b at hq
    rw [lower_iff_ofBase_lt]
    by_cases hq0 : qr q < 0
    · have h0 : ofBase q < 0 := by
        rw [ofBase_zero_eq, ofBase_lt_ofBase]
        exact qr_lt.mp (by rwa [qr_zero])
      exact lt_of_lt_of_le h0 (mul_nonneg (ofReal_nonneg ha) (ofReal_nonneg hb))
    · have hq0' : 0 ≤ qr q := not_lt.mp hq0
      have ha0 : 0 < a := by
        by_contra h
        have : a = 0 := le_antisymm (not_lt.mp h) ha
        rw [this, zero_mul] at hq; linarith
      have hb0 : 0 < b := by
        by_contra h
        have : b = 0 := le_antisymm (not_lt.mp h) hb
        rw [this, mul_zero] at hq; linarith
      obtain ⟨u, v, hu0, hu, hv0, hv, htuv⟩ := exists_shrink ha0 hb0 hq0' hq
      have h1 : ofBase q < ofBase (u * v) :=
        ofBase_lt_ofBase.mpr (qr_lt.mp (by rw [qr_mul]; exact htuv))
      rw [BracketedReal.ofBase_mul] at h1
      have h2 : ofBase u ≤ ofReal a := by rw [← ofReal_qr]; exact ofReal_le.mpr hu.le
      have h3 : ofBase v ≤ ofReal b := by rw [← ofReal_qr]; exact ofReal_le.mpr hv.le
      have hv' : (0 : CutReal) ≤ ofBase v := ofBase_nonneg (qr_le.mp (by rw [qr_zero]; exact hv0.le))
      exact lt_of_lt_of_le h1 (mul_le_mul h2 h3 hv' (ofReal_nonneg ha))
  · intro q hq
    obtain ⟨q', hqq', hq'⟩ := (ofReal a * ofReal b).rounded hq
    have hq'' := (lower_iff_ofBase_lt _ _).mp hq'
    have hle : qr q' ≤ a * b := by
      by_contra h
      rw [not_le] at h
      obtain ⟨u, v, hu, hv, huv⟩ := exists_grow ha hb h
      have h2 : ofReal a ≤ ofBase u := by rw [← ofReal_qr]; exact ofReal_le.mpr hu.le
      have h3 : ofReal b ≤ ofBase v := by rw [← ofReal_qr]; exact ofReal_le.mpr hv.le
      have hu0 : (0 : CutReal) ≤ ofBase u :=
        ofBase_nonneg (qr_le.mp (by rw [qr_zero]; exact (le_trans ha hu.le)))
      have h4 : ofReal a * ofReal b ≤ ofBase (u * v) := by
        rw [BracketedReal.ofBase_mul]
        exact mul_le_mul h2 h3 (ofReal_nonneg hb) hu0
      have h5 : ofBase q' < ofBase (u * v) := lt_of_lt_of_le hq'' h4
      have h6 : q' < u * v := ofBase_lt_ofBase.mp h5
      have h7 := qr_lt.mpr h6
      rw [qr_mul] at h7
      linarith
    have := qr_lt.mpr hqq'
    change qr q < a * b
    linarith

theorem ofReal_mul (a b : ℝ) : ofReal (a * b) = ofReal a * ofReal b := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · exact ofReal_mul_nonneg ha hb
  · have h := ofReal_mul_nonneg ha (neg_nonneg.mpr hb)
    rw [mul_neg, ofReal_neg, ofReal_neg] at h
    have h2 : -(ofReal (a * b)) = -(ofReal a * ofReal b) := by rw [h]; ring
    exact neg_injective h2
  · have h := ofReal_mul_nonneg (neg_nonneg.mpr ha) hb
    rw [neg_mul, ofReal_neg, ofReal_neg] at h
    have h2 : -(ofReal (a * b)) = -(ofReal a * ofReal b) := by rw [h]; ring
    exact neg_injective h2
  · have h := ofReal_mul_nonneg (neg_nonneg.mpr ha) (neg_nonneg.mpr hb)
    rw [neg_mul_neg, ofReal_neg, ofReal_neg] at h
    rw [h]; ring

/-- The ordered ring isomorphism between Mathlib's reals and the cut reals of the core. -/
noncomputable def realCutEquiv : ℝ ≃+*o CutReal where
  toFun := ofReal
  invFun := toReal
  left_inv := toReal_ofReal
  right_inv := ofReal_toReal
  map_mul' := ofReal_mul
  map_add' := ofReal_add
  map_le_map_iff' := ofReal_le

/-- The ordered ring isomorphism from the cut reals of the core to Mathlib's reals. -/
noncomputable def cutRealEquiv : CutReal ≃+*o ℝ := realCutEquiv.symm

theorem cutRealEquiv_apply (x : CutReal) : cutRealEquiv x = toReal x := rfl

theorem cutRealEquiv_symm_apply (r : ℝ) : cutRealEquiv.symm r = ofReal r := rfl

theorem toReal_add (x y : CutReal) : toReal (x + y) = toReal x + toReal y :=
  cutRealEquiv.map_add x y

theorem toReal_mul (x y : CutReal) : toReal (x * y) = toReal x * toReal y :=
  cutRealEquiv.map_mul x y

theorem toReal_le {x y : CutReal} : toReal x ≤ toReal y ↔ x ≤ y :=
  cutRealEquiv.toOrderIso.le_iff_le

theorem toReal_ofBase (q : ConstructiveRational) : toReal (ofBase q) = qr q := by
  rw [← ofReal_qr, toReal_ofReal]

theorem toReal_zero : toReal (0 : CutReal) = 0 := by
  rw [ofBase_zero_eq, toReal_ofBase, qr_zero]

theorem toReal_one : toReal (1 : CutReal) = 1 := by
  have : (1 : CutReal) = ofBase 1 := rfl
  rw [this, toReal_ofBase, qr_one]

end PHI1Paper.Bridge
