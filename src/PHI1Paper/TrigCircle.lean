module

public import PHI1Paper.TrigUniformTaylor

@[expose] public section

/-! # The cut sine and cosine lie on the unit circle

On a bounded interval the first-order energy terms cancel. The uniform
quadratic Taylor estimate then bounds the change in energy on a finite
subdivision, and the bound tends to zero as the mesh shrinks.
-/

namespace PhiMeans.ChoiceFree.CutEuclidean

open BracketedReal

local notation "Q" => ConstructiveRational
local notation "C" => CutReal

attribute [local instance 2000] BracketedReal.orderedRingOfStrictLinearOrder

private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

private local instance (priority := 2000) : IsOrderedAddMonoid Q :=
  ConstructiveRational.instIsOrderedAddMonoid

private theorem qOnePos : 0 < (1 : Q) :=
  ConstructiveRational.zero_lt_fraction_one

private theorem cut_mul_nonneg {a b : C} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  (signedMul_eq_mulNonneg ha hb).symm ▸ mulNonneg_nonneg a b ha hb

private theorem abs_mul_bound {a b A B : C} (ha : cutAbs a ≤ A) (hb : cutAbs b ≤ B) :
    cutAbs (a * b) ≤ A * B :=
  (cutAbs_mul_le a b).trans (mul_le_mul_of_nonnegative (cutAbs_nonneg a) (cutAbs_nonneg b) ha hb)

private theorem abs_le_self_of_nonneg {x : C} (hx : 0 ≤ x) : cutAbs x ≤ x :=
  (cutAbs_le_iff hx).mpr ⟨le_rfl, (neg_nonpos.mpr hx).trans hx⟩

private theorem natCast_nonneg_q (n : ℕ) : (0 : Q) ≤ n := by
  induction n with
  | zero => rw [Nat.cast_zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    exact add_nonneg ih qOnePos.le

private theorem natCast_mono_q {i j : ℕ} (h : i ≤ j) : (i : Q) ≤ j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.cast_add]
  exact le_add_of_nonneg_right (natCast_nonneg_q k)

private theorem exists_pos_ofBase_ge (a : C) : ∃ B : Q, 0 < B ∧ a ≤ ofBase B := by
  obtain ⟨_, U, _, hU, _⟩ := a.bracket qOnePos
  exact ⟨max 1 U, qOnePos.trans_le (le_max_left _ _),
    (le_ofBase_of_not_lower hU).trans (ofBase_le_iff.mpr (le_max_right _ _))⟩

private def cutRotationEnergy (f g : C → C) (x : C) : C := f x ^ 2 + g x ^ 2

/-- Uniform quadratic estimates for a pair satisfying f′ = −g and g′ = f
on bounded cut intervals. -/
def HasUniformCutRotationEstimates (f g : C → C) : Prop :=
  ∀ R : Q, 0 ≤ R → ∃ B : Q, 0 < B ∧
    (∀ x : C, cutAbs x ≤ ofBase R → cutAbs (f x) ≤ ofBase B ∧ cutAbs (g x) ≤ ofBase B) ∧
    (∀ x h : C, cutAbs x ≤ ofBase R → cutAbs (x+h) ≤ ofBase R →
      cutAbs (f (x+h) - f x + h * g x) ≤ (cutAbs h * cutAbs h) * ofBase B ∧
      cutAbs (g (x+h) - g x - h * f x) ≤ (cutAbs h * cutAbs h) * ofBase B)

private theorem increment_le {d e h slope b : C} (hrep : d = e + h * slope)
    (hb : 0 ≤ b) (hs : cutAbs slope ≤ b) (hh : cutAbs h ≤ 1)
    (he : cutAbs e ≤ (cutAbs h * cutAbs h) * b) :
    cutAbs d ≤ (b + b) * cutAbs h := by
  let A := cutAbs h
  have hA := cutAbs_nonneg h
  have hAA : A * A ≤ A := (mul_le_mul_of_nonnegative hA hA hh le_rfl).trans_eq (one_mul _)
  rw [hrep]
  calc
    _ ≤ cutAbs e + cutAbs (h * slope) := cutAbs_add_le _ _
    _ ≤ (A * A) * b + A * b := _root_.add_le_add he (abs_mul_bound le_rfl hs)
    _ ≤ A * b + A * b :=
      _root_.add_le_add (mul_le_mul_of_nonnegative (cut_mul_nonneg hA hA) hb hAA le_rfl) le_rfl
    _ = _ := by ring

private theorem energy_step_le {f g : C → C} {x h b : C} (hb : 0 ≤ b)
    (hCos : cutAbs (f x) ≤ b) (hSin : cutAbs (g x) ≤ b) (hh : cutAbs h ≤ 1)
    (hrCos : cutAbs (f (x + h) - f x + h * g x) ≤ (cutAbs h * cutAbs h) * b)
    (hrSin : cutAbs (g (x + h) - g x - h * f x) ≤ (cutAbs h * cutAbs h) * b) :
    cutAbs (cutRotationEnergy f g (x + h) - cutRotationEnergy f g x) ≤
      (12 * (b * b)) * (cutAbs h * cutAbs h) := by
  let A := cutAbs h
  let dCos := f (x + h) - f x
  let dSin := g (x + h) - g x
  let eCos := dCos + h * g x
  let eSin := dSin - h * f x
  have hdCos : cutAbs dCos ≤ (b + b) * A :=
    increment_le (d := dCos) (e := eCos) (slope := -g x)
      (by unfold eCos; ring) hb ((cutAbs_neg _).trans_le hSin) hh hrCos
  have hdSin : cutAbs dSin ≤ (b + b) * A :=
    increment_le (d := dSin) (e := eSin) (slope := f x) (by unfold eSin; ring) hb hCos hh hrSin
  have h1 : (0 : C) ≤ 1 := ofBase_le_iff.mpr qOnePos.le
  have h2 : (0 : C) ≤ 2 := by
    rw [show (2 : C) = 1 + 1 by ring]
    exact _root_.add_nonneg h1 h1
  have hterm {v e : C} (hv : cutAbs v ≤ b) (he : cutAbs e ≤ (A * A) * b) :
      cutAbs (2 * v * e) ≤ 2 * b * ((A * A) * b) :=
    abs_mul_bound (abs_mul_bound (abs_le_self_of_nonneg h2) hv) he
  have hsplit : cutRotationEnergy f g (x + h) - cutRotationEnergy f g x =
      (2 * f x * eCos + 2 * g x * eSin) + (dCos * dCos + dSin * dSin) := by
    unfold cutRotationEnergy eCos eSin dCos dSin
    ring
  rw [hsplit]
  calc
    _ ≤ cutAbs (2 * f x * eCos + 2 * g x * eSin) + cutAbs (dCos * dCos + dSin * dSin) :=
      cutAbs_add_le _ _
    _ ≤ (cutAbs (2 * f x * eCos) + cutAbs (2 * g x * eSin)) +
        (cutAbs (dCos * dCos) + cutAbs (dSin * dSin)) :=
      _root_.add_le_add (cutAbs_add_le _ _) (cutAbs_add_le _ _)
    _ ≤ (2 * b * ((A * A) * b) + 2 * b * ((A * A) * b)) +
        (((b + b) * A) * ((b + b) * A) + ((b + b) * A) * ((b + b) * A)) :=
      _root_.add_le_add (_root_.add_le_add (hterm hCos hrCos) (hterm hSin hrSin))
        (_root_.add_le_add (abs_mul_bound hdCos hdCos) (abs_mul_bound hdSin hdSin))
    _ = _ := by ring

/-- The energy of a cut-valued rotation pair is constant. -/
theorem cut_rotation_energy_constant {f g : C → C}
    (hRotation : HasUniformCutRotationEstimates f g) (t : C) :
    f t ^ 2 + g t ^ 2 = f 0 ^ 2 + g 0 ^ 2 := by
  change cutRotationEnergy f g t = cutRotationEnergy f g 0
  obtain ⟨R, hR, hRt⟩ := exists_pos_ofBase_ge (cutAbs t)
  obtain ⟨B, hB, hVal, hRem⟩ := hRotation R hR.le
  let b : C := ofBase B
  have hb : 0 ≤ b := ofBase_le_iff.mpr hB.le
  let K₀ := 12 * (b * b)
  have hK₀ : 0 ≤ K₀ := by
    have h4 : 0 ≤ (4 : C) := (cutMul_self_nonneg (2 : C)).trans_eq (by ring)
    have h12 : (0 : C) ≤ 12 := (_root_.add_nonneg (_root_.add_nonneg h4 h4) h4).trans_eq (by ring)
    exact cut_mul_nonneg h12 (cut_mul_nonneg hb hb)
  obtain ⟨K, hK, hKK⟩ := exists_pos_ofBase_ge K₀
  apply sub_eq_zero.mp
  apply (cutAbs_eq_zero_iff _).mp
  apply BracketedReal.le_antisymm ?_ (cutAbs_nonneg _)
  apply le_of_forall_le_add_ofBase
  intro ε hε
  obtain ⟨n₁, hn₁⟩ := exists_mul_natReciprocal_lt R qOnePos
  obtain ⟨n₂, hn₂⟩ := exists_mul_natReciprocal_lt (K * R * R) hε
  let N := max n₁ n₂
  let r := natReciprocal N
  have hr : 0 < r := natReciprocal_pos N
  let d : C := ofBase r * t
  let x (i : ℕ) : C := ofBase (i : Q) * d
  have hd : cutAbs d ≤ ofBase (R * r) := calc
    _ ≤ ofBase r * ofBase R := abs_mul_bound (abs_le_self_of_nonneg (ofBase_le_iff.mpr hr.le)) hRt
    _ = _ := by rw [← ofBase_mul, mul_comm]
  have hd₁ : cutAbs d ≤ (1 : C) := hd.trans (ofBase_le_iff.mpr (hn₁ N (Nat.le_max_left n₁ n₂)).le)
  have hxZero : x 0 = 0 := by change (0 : C) * d = 0; rw [zero_mul]
  have hxFinal : x (N + 1) = t := by
    change ofBase ((N + 1 : ℕ) : Q) * (ofBase r * t) = t
    rw [← mul_assoc, ← ofBase_mul, mul_comm _ r, natReciprocal_mul_cast]
    exact one_mul _
  have hxStep (i : ℕ) : x (i + 1) = x i + d := by
    simp only [x, Nat.cast_succ, ofBase_add, add_mul, show (ofBase (1 : Q) : C) = 1 from rfl, one_mul]
  have hxi (i : ℕ) (hi : i ≤ N + 1) : cutAbs (x i) ≤ ofBase R := by
    have hq : (i : Q) * r ≤ 1 := calc
      _ ≤ ((N + 1 : ℕ) : Q) * r := mul_le_mul_of_nonneg_right (natCast_mono_q hi) hr.le
      _ = _ := (mul_comm _ _).trans (natReciprocal_mul_cast N)
    have hq₀ : 0 ≤ (i : Q) * r := mul_nonneg (natCast_nonneg_q i) hr.le
    have he : x i = ofBase ((i : Q) * r) * t := by unfold x d; rw [ofBase_mul, mul_assoc]
    rw [he]
    calc
      _ ≤ ofBase ((i : Q) * r) * ofBase R :=
        abs_mul_bound (abs_le_self_of_nonneg (ofBase_le_iff.mpr hq₀)) hRt
      _ ≤ 1 * ofBase R := mul_le_mul_of_nonnegative (ofBase_le_iff.mpr hq₀)
        (ofBase_le_iff.mpr hR.le) (ofBase_le_iff.mpr hq) le_rfl
      _ = _ := one_mul _
  have hstep (i : ℕ) (hi : i < N + 1) :
      cutAbs (cutRotationEnergy f g (x (i + 1)) - cutRotationEnergy f g (x i)) ≤ ofBase (ε * r) := by
    have hi₀ := hxi i (Nat.le_of_lt hi)
    have hi₁ : cutAbs (x i + d) ≤ ofBase R := by
      rw [← hxStep]
      exact hxi (i + 1) (Nat.succ_le_iff.mpr hi)
    obtain ⟨hC, hS⟩ := hVal (x i) hi₀
    obtain ⟨hrC, hrS⟩ := hRem (x i) d hi₀ hi₁
    rw [hxStep]
    calc
      _ ≤ K₀ * (cutAbs d * cutAbs d) := energy_step_le hb hC hS hd₁ hrC hrS
      _ ≤ ofBase K * (ofBase (R * r) * ofBase (R * r)) :=
        mul_le_mul_of_nonnegative hK₀ (cut_mul_nonneg (cutAbs_nonneg d) (cutAbs_nonneg d))
          hKK (mul_le_mul_of_nonnegative (cutAbs_nonneg d) (cutAbs_nonneg d) hd hd)
      _ = ofBase (((K * R * R) * r) * r) := by simp only [ofBase_mul]; ring
      _ ≤ _ := ofBase_le_iff.mpr
        (mul_le_mul_of_nonneg_right (hn₂ N (Nat.le_max_right n₁ n₂)).le hr.le)
  have hsum (i : ℕ) (hi : i ≤ N + 1) :
      cutAbs (cutRotationEnergy f g (x i) - cutRotationEnergy f g 0) ≤ ofBase ((i : Q) * (ε * r)) := by
    induction i with
    | zero =>
      rw [hxZero, sub_self, (cutAbs_eq_zero_iff (0 : C)).mpr rfl]
      change (0 : C) ≤ ofBase ((0 : Q) * (ε * r))
      rw [zero_mul]; exact le_rfl
    | succ i ih =>
      have h := ih (Nat.le_of_succ_le hi)
      calc
        _ = cutAbs ((cutRotationEnergy f g (x (i + 1)) - cutRotationEnergy f g (x i)) +
            (cutRotationEnergy f g (x i) - cutRotationEnergy f g 0)) := congrArg cutAbs (by abel)
        _ ≤ cutAbs (cutRotationEnergy f g (x (i + 1)) - cutRotationEnergy f g (x i)) +
            cutAbs (cutRotationEnergy f g (x i) - cutRotationEnergy f g 0) := cutAbs_add_le _ _
        _ ≤ ofBase (ε * r) + ofBase ((i : Q) * (ε * r)) :=
          _root_.add_le_add (hstep i (Nat.succ_le_iff.mp hi)) h
        _ = _ := by rw [← ofBase_add, Nat.cast_succ]; congr 1; ring
  have h := hsum (N + 1) le_rfl
  have hεsum : ((N + 1 : ℕ) : Q) * (ε * r) = ε := calc
    _ = ε * (r * ((N + 1 : ℕ) : Q)) := by ac_rfl
    _ = _ := by rw [natReciprocal_mul_cast, mul_one]
  rw [hxFinal, hεsum] at h
  simpa only [_root_.zero_add] using h

/-- Sine and cosine defined by the cut Taylor series satisfy the unit-circle
identity at every cut input. -/
theorem cutSin_sq_add_cutCos_sq (t : CutReal) : cutSin t ^ 2 + cutCos t ^ 2 = 1 := by
  have h := cut_rotation_energy_constant (f := cutCos) (g := cutSin) cutTrig_uniformTaylor_estimate t
  rw [cutCos_zero, cutSin_zero] at h
  calc
    _ = cutCos t ^ 2 + cutSin t ^ 2 := _root_.add_comm _ _
    _ = _ := h.trans (by ring)

end PhiMeans.ChoiceFree.CutEuclidean
