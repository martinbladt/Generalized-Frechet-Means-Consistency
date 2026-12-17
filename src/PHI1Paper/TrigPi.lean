module

public import PHI1Paper.TrigSigns
public import PHI1Paper.TrigCircle

@[expose] public section

/-! # The first positive sine zero on constructive real cuts -/

namespace PhiMeans.ChoiceFree.CutEuclidean

open BracketedReal

local notation "Q" => ConstructiveRational
local notation "C" => CutReal
local notation "q" => (ofBase : ConstructiveRational → CutReal)

attribute [local instance 2000] BracketedReal.orderedRingOfStrictLinearOrder

private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

private local instance (priority := 2000) : IsOrderedAddMonoid Q :=
  ConstructiveRational.instIsOrderedAddMonoid

private local instance (priority := 2000) rationalAddLeftReflectLE : AddLeftReflectLE Q where
  le_of_add_le_add_left {a _ _} h := by
    have h' := IsOrderedAddMonoid.add_le_add_right _ _ h (-a)
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using h'

private def sineRootSlopeRate : Q := ConstructiveRational.fraction 1 64 (by decide)

private theorem qOnePos : 0 < (1 : Q) := ConstructiveRational.zero_lt_fraction_one

private theorem q_sub (a b : Q) : q (a - b) = q a - q b := by
  rw [sub_eq_add_neg, ofBase_add, ofBase_neg, sub_eq_add_neg]

private theorem cut_mul_nonneg {a b : C} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  (signedMul_eq_mulNonneg ha hb).symm ▸ mulNonneg_nonneg a b ha hb

private theorem abs_nonneg_eq {x : C} (hx : 0 ≤ x) : cutAbs x = x :=
  BracketedReal.le_antisymm
    ((cutAbs_le_iff hx).mpr ⟨le_rfl, (neg_nonpos.mpr hx).trans hx⟩) (le_cutAbs x)

private theorem cast_mono_q {i j : ℕ} (h : i ≤ j) : (i : Q) ≤ j := by
  have hn (k : ℕ) : (0 : Q) ≤ k := by
    induction k with
    | zero => rw [Nat.cast_zero]
    | succ k ih => rw [Nat.cast_succ]; exact add_nonneg ih qOnePos.le
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.cast_add]
  exact le_add_of_nonneg_right (hn k)

private theorem sine_piBracket_slope {a b : C} (ha : q 3 ≤ a) (hab : a ≤ b)
    (hb : b ≤ q (sineRootUpper)) :
    cutSin b + q sineRootSlopeRate * (b - a) ≤ cutSin a := by
  obtain ⟨B, hB, _, hRem⟩ := cutTrig_uniformTaylor_estimate 4 (by decide)
  let δ := fieldRatio sineRootSlopeRate B
  have hδ : 0 < δ := fieldRatio_pos (by decide) hB
  obtain ⟨N, hN⟩ := exists_mul_natReciprocal_lt 1 hδ
  let r := natReciprocal N
  have hr : 0 ≤ r := (natReciprocal_pos N).le
  have hrδ : r ≤ δ := by simpa only [one_mul] using (hN N le_rfl).le
  let d := (b - a) * q r
  have hd : 0 ≤ d := cut_mul_nonneg (sub_nonneg.mpr hab) (ofBase_le_iff.mpr hr)
  have hlength : b - a ≤ 1 := calc
    _ ≤ q (sineRootUpper) - q 3 := sub_le_sub hb ha
    _ ≤ _ := by rw [← q_sub]; exact ofBase_le_iff.mpr (by decide)
  have hdδ : d ≤ q δ := calc
    _ ≤ 1 * q r := cut_mul_le_mul_right hlength (ofBase_le_iff.mpr hr)
    _ = q r := one_mul _
    _ ≤ _ := ofBase_le_iff.mpr hrδ
  have hsmall : (d * d) * q B ≤ q sineRootSlopeRate * d := calc
    _ = (d * q B) * d := by ring
    _ ≤ (q δ * q B) * d := cut_mul_le_mul_right
      (cut_mul_le_mul_right hdδ (ofBase_le_iff.mpr hB.le)) hd
    _ = _ := by rw [← ofBase_mul, fieldRatio_mul_cancel _ _ hB.ne']
  let x (i : ℕ) := a + q (i : Q) * d
  have hxZero : x 0 = a := by change a + 0 * d = a; rw [zero_mul, _root_.add_zero]
  have hxFinal : x (N + 1) = b := by
    change a + q ((N + 1 : ℕ) : Q) * ((b - a) * q r) = b
    rw [mul_left_comm, ← ofBase_mul, mul_comm _ r, natReciprocal_mul_cast]
    change a + ((b - a) * 1) = b
    rw [mul_one]
    abel
  have hxStep (i : ℕ) : x (i + 1) = x i + d := by
    simp only [x, Nat.cast_succ, ofBase_add, add_mul, _root_.add_assoc,
      show (q (1 : Q) : C) = 1 from rfl, one_mul]
  have hxMono {i j : ℕ} (h : i ≤ j) : x i ≤ x j :=
    _root_.add_le_add le_rfl (cut_mul_le_mul_right (ofBase_le_iff.mpr (cast_mono_q h)) hd)
  have hxLeft (i : ℕ) : q 3 ≤ x i := ha.trans (hxZero ▸ hxMono (Nat.zero_le i))
  have hxRight (i : ℕ) (hi : i ≤ N + 1) : x i ≤ q (sineRootUpper) :=
    ((hxMono hi).trans_eq hxFinal).trans hb
  have hxAbs (i : ℕ) (hi : i ≤ N + 1) : cutAbs (x i) ≤ q 4 := by
    have hc : (0 : C) ≤ q 3 := ofBase_le_iff.mpr (by decide)
    rw [abs_nonneg_eq (hc.trans (hxLeft i))]
    exact (hxRight i hi).trans (ofBase_le_iff.mpr (by decide))
  have hxIneq (i : ℕ) (hi : i < N + 1) :
      cutSin (x (i + 1)) + q sineRootSlopeRate * d ≤ cutSin (x i) := by
    have hnext : cutAbs (x i + d) ≤ q 4 := by
      rw [← hxStep]
      exact hxAbs (i + 1) (Nat.succ_le_iff.mpr hi)
    have hrem := (hRem (x i) d (hxAbs i (Nat.le_of_lt hi)) hnext).2
    rw [abs_nonneg_eq hd] at hrem
    have hcos := cutCos_le_neg_on_piBracket (hxLeft i) (hxRight i (Nat.le_of_lt hi))
    have hmid := (le_cutAbs _).trans (hrem.trans hsmall)
    rw [hxStep]
    calc
      _ = cutSin (x i) + ((cutSin (x i + d) - cutSin (x i) - d * cutCos (x i)) +
          (cutCos (x i) * d + q sineRootSlopeRate * d)) := by ring
      _ ≤ cutSin (x i) + (q sineRootSlopeRate * d + (q cosineRootUpper * d + q sineRootSlopeRate * d)) :=
        _root_.add_le_add le_rfl (_root_.add_le_add hmid
          (_root_.add_le_add (cut_mul_le_mul_right hcos hd) le_rfl))
      _ = _ := by
        rw [← add_mul, ← add_mul, ← ofBase_add, ← ofBase_add]
        rw [show sineRootSlopeRate + (cosineRootUpper + sineRootSlopeRate) = 0 by decide]
        change cutSin (x i) + 0 * d = _
        rw [zero_mul, _root_.add_zero]
  have hs (i : ℕ) (hi : i ≤ N + 1) :
      cutSin (x i) + q sineRootSlopeRate * (x i - a) ≤ cutSin a := by
    induction i with
    | zero => rw [hxZero, sub_self, mul_zero, _root_.add_zero]
    | succ i ih =>
      have hi' := Nat.succ_le_iff.mp hi
      calc
        _ = (cutSin (x (i + 1)) + q sineRootSlopeRate * d) + q sineRootSlopeRate * (x i - a) := by
          rw [hxStep]
          ring
        _ ≤ cutSin (x i) + q sineRootSlopeRate * (x i - a) :=
          _root_.add_le_add (hxIneq i hi') le_rfl
        _ ≤ _ := ih hi'.le
  have h := hs (N + 1) le_rfl
  rwa [hxFinal] at h

private theorem sine_piBracket_antitone {a b : C} (ha : q 3 ≤ a) (hab : a ≤ b)
    (hb : b ≤ q (sineRootUpper)) : cutSin b ≤ cutSin a :=
  (le_add_of_nonneg_right (cut_mul_nonneg (ofBase_le_iff.mpr (by decide))
    (sub_nonneg.mpr hab))).trans (sine_piBracket_slope ha hab hb)

private theorem sine_piBracket_drop {a b : C} (ha : q 3 ≤ a) (hg : HasPositiveLowerBound (b - a))
    (hb : b ≤ q (sineRootUpper)) : HasPositiveLowerBound (cutSin a - cutSin b) := by
  have h := sine_piBracket_slope ha (sub_nonneg.mp hg.nonneg) hb
  have hp := hasPositiveLowerBound_mul
    (ofBase_hasPositiveLowerBound (by decide : (0 : Q) < sineRootSlopeRate)) hg
  exact hp.mono (le_sub_iff_add_le.mpr ((_root_.add_comm _ _).le.trans h))

private theorem sine_positive_three : HasPositiveLowerBound (cutSin (q 3)) :=
  cutSin_positive_le_pi_left_overlap (ofBase_hasPositiveLowerBound (by decide))
    (ofBase_le_iff.mpr (by decide))

private theorem signs_grid {f : Q → C} {lo hi : Q}
    (hDrop : ∀ a b : Q, lo ≤ a → a < b → b ≤ hi → HasPositiveLowerBound (f a - f b))
    {d : Q} (hd : 0 < d) (n : ℕ) {a : Q} (ha : lo ≤ a)
    (hb : a + (n + 1) • d ≤ hi)
    (hpos : HasPositiveLowerBound (f a))
    (hneg : HasPositiveLowerBound (-f (a + (n + 1) • d))) :
    ∃ l u : Q, a ≤ l ∧ l ≤ u ∧ u ≤ a + (n + 1) • d ∧
      HasPositiveLowerBound (f l) ∧ HasPositiveLowerBound (-f u) ∧ u - l ≤ d + d := by
  induction n generalizing a with
  | zero =>
    rw [one_nsmul] at hb hneg ⊢
    refine ⟨a, a+d, le_rfl, le_add_of_nonneg_right hd.le, le_rfl, hpos, hneg, ?_⟩
    rw [add_sub_cancel_left]
    exact le_add_of_nonneg_right hd.le
  | succ n ih =>
    have hShift : a + (n + 1 + 1) • d = (a + d) + (n + 1) • d := by
      rw [succ_nsmul]
      abel
    have hAdd : a ≤ a + d := le_add_of_nonneg_right hd.le
    have h₂ : a + d + d ≤ a + (n + 1 + 1) • d := by
      rw [hShift]
      have hNd : d ≤ (n + 1) • d := by
        rw [succ_nsmul]
        exact le_add_of_nonneg_left (nsmul_nonneg hd.le n)
      exact _root_.add_le_add le_rfl hNd
    have hDrop' := hDrop (a+d) (a+d+d) (ha.trans hAdd) (lt_add_of_pos_right _ hd) (h₂.trans hb)
    rw [sub_eq_add_neg] at hDrop'
    rcases hDrop'.add_cases with hPositive | hNegative
    · obtain ⟨l, u, hl, hlu, hu, hlP, huN, hdif⟩ := ih (ha.trans hAdd)
        (hShift ▸ hb) hPositive (hShift ▸ hneg)
      exact ⟨l, u, hAdd.trans hl, hlu, hu.trans_eq hShift.symm, hlP, huN, hdif⟩
    · refine ⟨a, a+d+d, le_rfl, hAdd.trans (le_add_of_nonneg_right hd.le), h₂, hpos, hNegative, ?_⟩
      exact (show a + d + d - a = d + d by abel).le

/-- Arbitrarily close rational arguments with opposite witnessed sine signs. -/
theorem sine_brackets (ε : Q) (hε : 0 < ε) :
    ∃ l u : Q, 3 ≤ l ∧ l ≤ u ∧ u ≤ sineRootUpper ∧ HasPositiveLowerBound (cutSin (q l)) ∧
      HasPositiveLowerBound (-cutSin (q u)) ∧ u - l < ε := by
  let L : Q := sineRootUpper-3
  have hL : 0 < L := by decide
  obtain ⟨N, hN⟩ := exists_mul_natReciprocal_lt (L + L) hε
  let d := L * natReciprocal N
  have hd : 0 < d := mul_pos hL (natReciprocal_pos N)
  have hEnd : (3 : Q) + (N + 1) • d = sineRootUpper := by
    rw [nsmul_eq_mul]
    change 3 + ((N + 1 : ℕ) : Q) * (L * natReciprocal N) = _
    rw [mul_left_comm, mul_comm ((N + 1 : ℕ) : Q), natReciprocal_mul_cast, mul_one]
    dsimp [L]
    abel
  have hDrop (a b : Q) (ha : 3 ≤ a) (hab : a < b) (hb : b ≤ sineRootUpper) :
      HasPositiveLowerBound (cutSin (q a) - cutSin (q b)) := by
    apply sine_piBracket_drop (ofBase_le_iff.mpr ha) _ (ofBase_le_iff.mpr hb)
    rw [← q_sub]
    exact ofBase_hasPositiveLowerBound (sub_pos.mpr hab)
  obtain ⟨l, u, hl, hlu, hu, hlP, huN, hdif⟩ := signs_grid hDrop hd N
    (show (3 : Q) ≤ 3 from le_rfl) hEnd.le sine_positive_three (hEnd.symm ▸ cutSin_tenThirds_negative)
  have hd2 : d + d < ε := by
    rw [show d + d = (L+L)*natReciprocal N by unfold d; ring]
    exact hN N le_rfl
  exact ⟨l, u, hl, hlu, hu.trans_eq hEnd, hlP, huN, hdif.trans_lt hd2⟩

private theorem negative_sine_no_positive_later {u r : Q}
    (hu : 3 ≤ u) (hr : r ≤ sineRootUpper) (hur : u ≤ r)
    (huN : HasPositiveLowerBound (-cutSin (q u))) :
    ¬ HasPositiveLowerBound (cutSin (q r)) := by
  intro hp
  have ha := sine_piBracket_antitone (ofBase_le_iff.mpr hu) (ofBase_le_iff.mpr hur) (ofBase_le_iff.mpr hr)
  have hu₀ := neg_nonpos.mpr (hp.nonneg.trans ha)
  obtain ⟨z, hz, hl⟩ := huN
  exact (not_lt_of_ge hz.le) (hu₀ z hl)

/-- The constructive cut defined by the positive-sine arguments in the
first-root bracket. It names the first positive sine zero. -/
def cutPi : CutReal where
  lower a := ∃ r : Q, a < r ∧ 3 ≤ r ∧ r ≤ sineRootUpper ∧ HasPositiveLowerBound (cutSin (q r))
  downward hab := by
    rintro ⟨r, hr, hr₀, hr₁, hrP⟩
    exact ⟨r, hab.trans_lt hr, hr₀, hr₁, hrP⟩
  rounded := by
    rintro a ⟨r, har, hr₀, hr₁, hrP⟩
    obtain ⟨b, hab, hbr⟩ := exists_between har
    exact ⟨b, hab, r, hbr, hr₀, hr₁, hrP⟩
  bracket {ε} hε := by
    have h2 : (0 : Q) < 1 + 1 := add_pos qOnePos qOnePos
    let δ := fieldRatio ε (1 + 1)
    have hδ : 0 < δ := fieldRatio_pos hε h2
    have hδ₂ : δ + δ = ε := by
      simpa only [mul_add, mul_one] using fieldRatio_mul_cancel ε (1 + 1) h2.ne'
    obtain ⟨l, u, hl₀, hlu, hu₁, hlP, huN, hd⟩ := sine_brackets δ hδ
    refine ⟨l - δ, u, ⟨l, sub_lt_self _ hδ, hl₀, hlu.trans hu₁, hlP⟩, ?_, ?_⟩
    · rintro ⟨r, hr, _, hr₁, hrP⟩
      exact negative_sine_no_positive_later (hl₀.trans hlu) hr₁ hr.le huN hrP
    · calc
        _ = (u - l) + δ := by abel
        _ < δ + δ := add_lt_add_left hd _
        _ = _ := hδ₂

/-- The cut π is inside the rational Taylor sign bracket. -/
theorem cutPi_bracket : q 3 ≤ cutPi ∧ cutPi ≤ q sineRootUpper := by
  constructor
  · intro a ha
    exact ⟨3, ha, le_rfl, (by decide), sine_positive_three⟩
  · intro a ha
    obtain ⟨r, hr, _, hr₁, _⟩ := ha
    exact hr.trans_le hr₁

theorem cutPi_positive : HasPositiveLowerBound cutPi :=
  (ofBase_hasPositiveLowerBound (by decide : (0 : Q) < 3)).mono cutPi_bracket.1

/-- A positive sine witness in the root bracket is a lower bound for π. -/
theorem cutPi_ge_of_positive_sign {l : Q} (hl₀ : 3 ≤ l) (hl₁ : l ≤ sineRootUpper)
    (hlP : HasPositiveLowerBound (cutSin (q l))) : q l ≤ cutPi := by
  intro a ha
  exact ⟨l, ha, hl₀, hl₁, hlP⟩

/-- A negative sine witness to the right of three is an upper bound for π. -/
theorem cutPi_le_of_negative_sign {u : Q} (hu₀ : 3 ≤ u)
    (huN : HasPositiveLowerBound (-cutSin (q u))) : cutPi ≤ q u := by
  intro a ha
  change a < u
  obtain ⟨r, h_ar, _, hr₁, hrP⟩ := ha
  exact lt_of_not_ge fun hua =>
    negative_sine_no_positive_later hu₀ hr₁ (hua.trans h_ar.le) huN hrP

private theorem sine_small_increment {x h : C} {B : Q} (hB : 0 ≤ B)
    (hCos : cutAbs (cutCos x) ≤ q B) (hh : cutAbs h ≤ 1)
    (hRem : cutAbs (cutSin (x+h) - cutSin x - h * cutCos x) ≤ (cutAbs h * cutAbs h) * q B) :
    cutAbs (cutSin (x+h) - cutSin x) ≤ q (B+B) * cutAbs h := by
  let A := cutAbs h
  have hA := cutAbs_nonneg h
  have hAA : A * A ≤ A := (mul_le_mul_of_nonnegative hA hA hh le_rfl).trans_eq (one_mul _)
  have hsplit : cutSin (x+h) - cutSin x =
      (cutSin (x+h) - cutSin x - h * cutCos x) + h * cutCos x := by abel
  conv_lhs => rw [hsplit]
  calc
    _ ≤ cutAbs (cutSin (x+h) - cutSin x - h * cutCos x) + cutAbs (h * cutCos x) :=
      cutAbs_add_le _ _
    _ ≤ (A * A) * q B + A * q B := _root_.add_le_add hRem ((cutAbs_mul_le _ _).trans
      (mul_le_mul_of_nonnegative hA (cutAbs_nonneg _) le_rfl hCos))
    _ ≤ A * q B + A * q B :=
      _root_.add_le_add (cut_mul_le_mul_right hAA (ofBase_le_iff.mpr hB)) le_rfl
    _ = _ := by rw [ofBase_add]; ring

/-- The constructive constant π is a zero of the cut sine. -/
theorem cutSin_cutPi : cutSin cutPi = 0 := by
  obtain ⟨B, hB, hVal, hRem⟩ := cutTrig_uniformTaylor_estimate 4 (by decide)
  have hBound (x : C) (hx₀ : q 3 ≤ x) (hx₁ : x ≤ q sineRootUpper) : cutAbs x ≤ q 4 := by
    have hpos : (0 : C) ≤ q 3 := ofBase_le_iff.mpr (by decide)
    rw [abs_nonneg_eq (hpos.trans hx₀)]
    exact hx₁.trans (ofBase_le_iff.mpr (by decide))
  have hLipschitz (x y : C) (hx₀ : q 3 ≤ x) (hxy : x ≤ y) (hy₁ : y ≤ q sineRootUpper)
      (hd : y - x ≤ 1) : cutAbs (cutSin y - cutSin x) ≤ q (B+B) * (y - x) := by
    let d := y - x
    have hd₀ : 0 ≤ d := sub_nonneg.mpr hxy
    have habs : cutAbs d = d := abs_nonneg_eq hd₀
    have he : x + d = y := by unfold d; abel
    have hx := hBound x hx₀ (hxy.trans hy₁)
    have hy := hBound y (hx₀.trans hxy) hy₁
    have h' := (hRem x d hx (he.symm ▸ hy)).2
    have h := sine_small_increment hB.le (hVal x hx).1 (habs.symm ▸ hd) h'
    rwa [he, habs] at h
  have hclose (ε : Q) (hε : 0 < ε) :
      cutSin cutPi ≤ q ε ∧ (0 : C) ≤ cutSin cutPi + q ε := by
    let η := fieldRatio ε (B + B)
    have hBB := add_pos hB hB
    have hη : 0 < η := fieldRatio_pos hε hBB
    let δ := min 1 η
    have hδ : 0 < δ := lt_min qOnePos hη
    obtain ⟨l, u, hl₀, hlu, hu₁, hlP, huN, hwidth⟩ := sine_brackets δ hδ
    have hlP' := cutPi_ge_of_positive_sign hl₀ (hlu.trans hu₁) hlP
    have huN' := cutPi_le_of_negative_sign (hl₀.trans hlu) huN
    have hwidthCut : q u - q l ≤ q δ := by
      rw [← q_sub]
      exact ofBase_le_iff.mpr hwidth.le
    have hloWidth := (sub_le_sub_right huN' (q l)).trans hwidthCut
    have hhiWidth := (sub_le_sub_left hlP' (q u)).trans hwidthCut
    have h1 : q δ ≤ 1 := ofBase_le_iff.mpr (min_le_left (1 : Q) η)
    have hηCut : q δ ≤ q η := ofBase_le_iff.mpr (min_le_right (1 : Q) η)
    have hLo := hLipschitz (q l) cutPi (ofBase_le_iff.mpr hl₀) hlP' cutPi_bracket.2 (hloWidth.trans h1)
    have hHi := hLipschitz cutPi (q u) cutPi_bracket.1 huN' (ofBase_le_iff.mpr hu₁) (hhiWidth.trans h1)
    have htol {v : C} (hv : v ≤ q δ) : q (B+B) * v ≤ q ε := calc
      _ ≤ q (B+B) * q η := cut_mul_le_mul_left (hv.trans hηCut) (ofBase_le_iff.mpr hBB.le)
      _ = _ := by rw [mul_comm, ← ofBase_mul, fieldRatio_mul_cancel _ _ hBB.ne']
    have hε₀ : (0 : C) ≤ q ε := ofBase_le_iff.mpr hε.le
    have hlo := (cutDistanceData_dist_le_iff hε₀).mp (hLo.trans (htol hloWidth))
    have hhi := (cutDistanceData_dist_le_iff hε₀).mp (hHi.trans (htol hhiWidth))
    have hupper : cutSin (q u) + q ε ≤ q ε := by
      simpa only [_root_.zero_add] using
        (_root_.add_le_add (neg_nonneg.mp huN.nonneg) (le_rfl : q ε ≤ q ε))
    exact ⟨hhi.2.trans hupper, hlP.nonneg.trans hlo.2⟩
  apply BracketedReal.le_antisymm
  · apply le_of_forall_le_add_ofBase
    intro ε hε
    simpa only [_root_.zero_add] using (hclose ε hε).1
  · exact le_of_forall_le_add_ofBase fun ε hε => (hclose ε hε).2

/-- Every witnessed positive argument strictly before π has witnessed
positive sine. -/
theorem cutSin_positive_before_cutPi {t : C} (ht : HasPositiveLowerBound t)
    (hπt : HasPositiveLowerBound (cutPi - t)) : HasPositiveLowerBound (cutSin t) := by
  rcases t.located (show (3 : Q) < sinePositiveThrough by decide) with h | h
  · have hdrop := sine_piBracket_drop (ofBase_le_of_lower h) hπt cutPi_bracket.2
    rwa [cutSin_cutPi, sub_zero] at hdrop
  · exact cutSin_positive_le_pi_left_overlap ht (le_ofBase_of_not_lower h)

/-- The cut cosine equals minus one at the first positive sine zero. -/
theorem cutCos_cutPi : cutCos cutPi = -1 := by
  have hsq := cutSin_sq_add_cutCos_sq cutPi
  rw [cutSin_cutPi, pow_two, pow_two, zero_mul, _root_.zero_add] at hsq
  have hcos₀ := (cutCos_le_neg_on_piBracket cutPi_bracket.1 cutPi_bracket.2).trans
    (ofBase_le_iff.mpr (by decide : cosineRootUpper ≤ 0))
  have hpos : HasPositiveLowerBound (1 - cutCos cutPi) :=
    (ofBase_hasPositiveLowerBound qOnePos).mono
      ((sub_zero (1 : C)).symm.le.trans (sub_le_sub_left hcos₀ 1))
  have hmul : (1 + cutCos cutPi) * (1 - cutCos cutPi) = 0 := calc
    _ = 1 - cutCos cutPi * cutCos cutPi := by ring
    _ = _ := by rw [hsq, sub_self]
  have h := congrArg (· * reciprocalPositive _ hpos) hmul
  rw [mul_assoc, signedMul_reciprocalPositive hpos, mul_one, zero_mul] at h
  calc
    cutCos cutPi = (1 + cutCos cutPi) - 1 := by abel
    _ = -1 := by rw [h, zero_sub]

/-- Sine of π times a witnessed interior point of the unit interval is
witnessed positive. -/
theorem cutSin_cutPi_mul_positive {t : C} (ht : HasPositiveLowerBound t)
    (ht₁ : HasPositiveLowerBound (1 - t)) : HasPositiveLowerBound (cutSin (cutPi * t)) := by
  apply cutSin_positive_before_cutPi (hasPositiveLowerBound_mul cutPi_positive ht)
  rw [show cutPi - cutPi * t = cutPi * (1 - t) by ring]
  exact hasPositiveLowerBound_mul cutPi_positive ht₁

end PhiMeans.ChoiceFree.CutEuclidean
