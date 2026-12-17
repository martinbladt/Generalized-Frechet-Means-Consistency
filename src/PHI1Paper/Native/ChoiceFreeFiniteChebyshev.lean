module

public import PHI1ACFree.Native.ChoiceFreeRational
@[expose] public section

/-! # The finite Chebyshev limit for natural powers

The largest distance on a nonempty finite support gives the radius. A weight
at a farthest atom bounds the power objective from below, and the total
weight gives its upper bound. An Archimedean estimate then compares radii
without taking roots. The finite positive-gap lemma yields exact eventual
containment of the power minimizers in the Chebyshev minimizer set.
-/

namespace PhiMeans.ChoiceFree

section OrderedPowerBounds

variable {X Q : Type*} [CommRing Q] [LinearOrder Q] [IsStrictOrderedRing Q]

private local instance (priority := 2000) : IsOrderedCancelAddMonoid Q :=
  IsStrictOrderedRing.toIsOrderedCancelAddMonoid

private local instance (priority := 2000) : Nontrivial Q :=
  IsStrictOrderedRing.toNontrivial

private theorem scalar_zero_lt_one : (0 : Q) < 1 :=
  lt_of_not_ge fun h => (one_ne_zero : (1 : Q) ≠ 0) (le_antisymm h zero_le_one)

-- Supply the weak multiplication laws by separating equality and positivity in
-- the given linear order. The library's general strict-to-weak construction
-- uses classical reasoning even when the comparisons here are decidable.
private theorem mul_le_right_of_nonneg {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  by_cases hz : c = 0
  · rw [hz, mul_zero, mul_zero]
  by_cases he : a = b
  · rw [he]
  have hc' : 0 < c := lt_of_not_ge fun h' => hz (le_antisymm h' hc)
  have h' : a < b := lt_of_not_ge fun h' => he (le_antisymm h h')
  exact (mul_lt_mul_of_pos_right h' hc').le

private local instance (priority := 2000) : IsOrderedRing Q where
  toIsOrderedAddMonoid := IsOrderedCancelAddMonoid.toIsOrderedAddMonoid
  zero_le_one := IsStrictOrderedRing.toZeroLEOneClass.zero_le_one
  mul_le_mul_of_nonneg_left a ha b c hbc := by
    rw [mul_comm a b, mul_comm a c]
    exact mul_le_right_of_nonneg hbc ha
  mul_le_mul_of_nonneg_right _ ha _ _ hbc := mul_le_right_of_nonneg hbc ha

private theorem natCast_nonneg (n : ℕ) : (0 : Q) ≤ (n : Q) := by
  induction n with
  | zero => rw [Nat.cast_zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    exact add_nonneg ih zero_le_one

private theorem natCast_le {m n : ℕ} (hmn : m ≤ n) : (m : Q) ≤ (n : Q) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Nat.cast_add]
  exact le_add_of_nonneg_right (natCast_nonneg k)

/-- The largest distance to a listed atom, with initial value zero. -/
def finiteSupportRadius (d : X → X → Q) (atoms : List (X × Q)) (x : X) : Q :=
  atoms.foldr (fun a r => max (d x a.1) r) 0

/-- The minimum weight capped at one, computed by scanning the atom list. -/
def finiteWeightLowerBound (atoms : List (X × Q)) : Q :=
  atoms.foldr (fun a w => min a.2 w) 1

theorem finiteSupportRadius_nonneg (d : X → X → Q) (atoms : List (X × Q)) (x : X) :
    0 ≤ finiteSupportRadius d atoms x := by
  induction atoms with
  | nil => exact le_refl 0
  | cons a atoms ih =>
    exact ih.trans (le_max_right (d x a.1) (finiteSupportRadius d atoms x))

theorem dist_le_finiteSupportRadius (d : X → X → Q) (x : X)
    {atoms : List (X × Q)} {a : X × Q} (ha : a ∈ atoms) :
    d x a.1 ≤ finiteSupportRadius d atoms x := by
  induction atoms with
  | nil => exact (List.not_mem_nil ha).elim
  | cons b atoms ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact le_max_left _ _
    · exact (ih ha).trans (le_max_right _ _)

theorem exists_dist_eq_finiteSupportRadius (d : X → X → Q) (hd : ∀ x y, 0 ≤ d x y)
    (x : X) {atoms : List (X × Q)} (hne : atoms ≠ []) :
    ∃ a ∈ atoms, d x a.1 = finiteSupportRadius d atoms x := by
  induction atoms with
  | nil => exact (hne rfl).elim
  | cons a atoms ih =>
    cases atoms with
    | nil =>
      refine ⟨a, List.mem_cons_self, ?_⟩
      exact (max_eq_left (hd x a.1)).symm
    | cons b tail =>
      by_cases h : d x a.1 ≤ finiteSupportRadius d (b :: tail) x
      · obtain ⟨c, hc, hr⟩ := ih (List.cons_ne_nil b tail)
        refine ⟨c, List.mem_cons_of_mem _ hc, ?_⟩
        exact hr.trans (max_eq_right h).symm
      · exact ⟨a, List.mem_cons_self, (max_eq_left (le_of_not_ge h)).symm⟩

theorem finiteWeightLowerBound_pos (atoms : List (X × Q))
    (hw : ∀ a ∈ atoms, 0 < a.2) : 0 < finiteWeightLowerBound atoms := by
  induction atoms with
  | nil => exact scalar_zero_lt_one
  | cons a atoms ih =>
    exact lt_min (hw a List.mem_cons_self)
      (ih fun b hb => hw b (List.mem_cons_of_mem _ hb))

theorem finiteWeightLowerBound_le_weight {atoms : List (X × Q)} {a : X × Q}
    (ha : a ∈ atoms) : finiteWeightLowerBound atoms ≤ a.2 := by
  induction atoms with
  | nil => exact (List.not_mem_nil ha).elim
  | cons b atoms ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact min_le_left _ _
    · exact (min_le_right b.2 (finiteWeightLowerBound atoms)).trans (ih ha)

private theorem weightedLoss_pow_nonneg (d : X → X → Q) (hd : ∀ x y, 0 ≤ d x y)
    (p : ℕ) (atoms : List (X × Q)) (hw : ∀ a ∈ atoms, 0 ≤ a.2) (x : X) :
    0 ≤ weightedLoss d (· ^ p) atoms x := by
  induction atoms with
  | nil => exact le_refl 0
  | cons a atoms ih =>
    change 0 ≤ a.2 * d x a.1 ^ p + weightedLoss d (· ^ p) atoms x
    exact add_nonneg (mul_nonneg (hw a List.mem_cons_self) (pow_nonneg (hd x a.1) p))
      (ih fun b hb => hw b (List.mem_cons_of_mem _ hb))

private theorem atom_le_weightedLoss_pow (d : X → X → Q) (hd : ∀ x y, 0 ≤ d x y)
    (p : ℕ) {atoms : List (X × Q)} (hw : ∀ a ∈ atoms, 0 ≤ a.2) (x : X)
    {a : X × Q} (ha : a ∈ atoms) :
    a.2 * d x a.1 ^ p ≤ weightedLoss d (· ^ p) atoms x := by
  induction atoms with
  | nil => exact (List.not_mem_nil ha).elim
  | cons b atoms ih =>
    have htail (c : X × Q) (hc : c ∈ atoms) : 0 ≤ c.2 := hw c (List.mem_cons_of_mem _ hc)
    change _ ≤ b.2 * d x b.1 ^ p + weightedLoss d (· ^ p) atoms x
    rcases List.mem_cons.mp ha with rfl | ha
    · exact le_add_of_nonneg_right (weightedLoss_pow_nonneg d hd p atoms htail x)
    · exact (ih htail ha).trans
        (le_add_of_nonneg_left (mul_nonneg (hw b List.mem_cons_self) (pow_nonneg (hd x b.1) p)))

private theorem weightedLoss_pow_le_of_bound (d : X → X → Q) (hd : ∀ x y, 0 ≤ d x y)
    (p : ℕ) (atoms : List (X × Q)) (hw : ∀ a ∈ atoms, 0 ≤ a.2) (x : X)
    (r : Q) (hr : ∀ a ∈ atoms, d x a.1 ≤ r) :
    weightedLoss d (· ^ p) atoms x ≤ (atoms.map Prod.snd).sum * r ^ p := by
  induction atoms with
  | nil =>
    change 0 ≤ 0 * r ^ p
    rw [zero_mul]
  | cons a atoms ih =>
    change a.2 * d x a.1 ^ p + weightedLoss d (· ^ p) atoms x ≤
      (a.2 + (atoms.map Prod.snd).sum) * r ^ p
    rw [add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hd x a.1) (hr a List.mem_cons_self) p)
        (hw a List.mem_cons_self))
      (ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))
        (fun b hb => hr b (List.mem_cons_of_mem _ hb)))

/-- The contribution of a farthest atom and the total weight give lower and
upper bounds for the finite weighted natural-power objective. -/
theorem weightedLoss_pow_radius_bounds (d : X → X → Q) (hd : ∀ x y, 0 ≤ d x y)
    {atoms : List (X × Q)} (hne : atoms ≠ []) (hw : ∀ a ∈ atoms, 0 ≤ a.2)
    (x : X) (p : ℕ) :
    let r := finiteSupportRadius d atoms x
    finiteWeightLowerBound atoms * r ^ p ≤ weightedLoss d (· ^ p) atoms x ∧
      weightedLoss d (· ^ p) atoms x ≤ (atoms.map Prod.snd).sum * r ^ p := by
  intro r
  obtain ⟨a, ha, hra⟩ := exists_dist_eq_finiteSupportRadius d hd x hne
  constructor
  · have hpow : 0 ≤ d x a.1 ^ p := pow_nonneg (hd x a.1) p
    have h := mul_le_mul_of_nonneg_right (finiteWeightLowerBound_le_weight ha) hpow
    change finiteWeightLowerBound atoms * finiteSupportRadius d atoms x ^ p ≤ _
    rw [← hra]
    exact h.trans (atom_le_weightedLoss_pow d hd p hw x ha)
  · exact weightedLoss_pow_le_of_bound d hd p atoms hw x r
      (fun a ha => dist_le_finiteSupportRadius d x ha)

/-- The Bernoulli lower bound at an arbitrary nonnegative radius, written
without division and valid even when the radius is zero. -/
theorem add_natCast_mul_mul_pow_le_mul_pow_add {r δ : Q} (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (n : ℕ) : (r + (n : Q) * δ) * r ^ n ≤ r * (r + δ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hterm : 0 ≤ (n : Q) * δ * δ * r ^ n :=
      mul_nonneg (mul_nonneg (mul_nonneg (natCast_nonneg n) hδ) hδ) (pow_nonneg hr n)
    have hEq : ((r + (n : Q) * δ) * r ^ n) * (r + δ) =
        (r + ((n + 1 : ℕ) : Q) * δ) * r ^ (n + 1) + (n : Q) * δ * δ * r ^ n := by
      rw [Nat.cast_succ, pow_succ r]
      ring
    calc
      (r + ((n + 1 : ℕ) : Q) * δ) * r ^ (n + 1) ≤
          ((r + (n : Q) * δ) * r ^ n) * (r + δ) := by
        rw [hEq]
        exact le_add_of_nonneg_right hterm
      _ ≤ (r * (r + δ) ^ n) * (r + δ) :=
        mul_le_mul_of_nonneg_right ih (add_nonneg hr hδ)
      _ = r * (r + δ) ^ (n + 1) := by rw [pow_succ, mul_assoc]

variable [Archimedean Q]

/-- An additive Archimedean witness already bounds the exponent needed to
make a weighted power at a larger radius dominate the power at the
original radius. -/
theorem exists_pow_radius_threshold {r w δ : Q} (hr : 0 ≤ r) (hw : 0 < w) (hδ : 0 < δ)
    (S : Q) : ∃ N : ℕ, ∀ n ≥ N, S * r ^ n < w * (r + δ) ^ n := by
  obtain ⟨m, hm⟩ := Archimedean.arch (S * r) (mul_pos hw hδ)
  rw [nsmul_eq_mul] at hm
  refine ⟨m + 1, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := ((Nat.succ_pos m).trans_le hn).ne'
  by_cases hz : r = 0
  · rw [hz, zero_add, zero_pow hn0, mul_zero]
    exact mul_pos hw (pow_pos hδ n)
  have hr' : 0 < r := lt_of_not_ge fun h => hz (le_antisymm h hr)
  have hmn : (m : Q) ≤ (n : Q) := natCast_le ((Nat.le_succ m).trans hn)
  have hc : S * r < w * (r + (n : Q) * δ) := by
    rw [show w * (r + (n : Q) * δ) = (n : Q) * (w * δ) + w * r by ring]
    exact (hm.trans (mul_le_mul_of_nonneg_right hmn (mul_nonneg hw.le hδ.le))).trans_lt
      (lt_add_of_pos_right _ (mul_pos hw hr'))
  have hcomp : (S * r ^ n) * r < (w * (r + δ) ^ n) * r := by
    calc
      _ = (S * r) * r ^ n := by ring
      _ < (w * (r + (n : Q) * δ)) * r ^ n := mul_lt_mul_of_pos_right hc (pow_pos hr' n)
      _ = w * ((r + (n : Q) * δ) * r ^ n) := by rw [mul_assoc]
      _ ≤ w * (r * (r + δ) ^ n) :=
        mul_le_mul_of_nonneg_left (add_natCast_mul_mul_pow_le_mul_pow_add hr hδ.le n) hw.le
      _ = _ := by ring
  exact lt_of_not_ge fun hrev => (not_lt_of_ge (mul_le_mul_of_nonneg_right hrev hr)) hcomp

/-- For large natural powers, every point that improves on a specified
comparator has radius below its radius plus any prescribed positive gap.
This only uses finiteness of the support. The candidate space is arbitrary. -/
theorem eventually_radius_lt_add_of_weightedLoss_pow_le (d : X → X → Q)
    (hd : ∀ x y, 0 ≤ d x y) {atoms : List (X × Q)} (hne : atoms ≠ [])
    (hw : ∀ a ∈ atoms, 0 < a.2) (z : X) {ε : Q} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x,
      weightedLoss d (· ^ n) atoms x ≤ weightedLoss d (· ^ n) atoms z →
      finiteSupportRadius d atoms x < finiteSupportRadius d atoms z + ε := by
  let r := finiteSupportRadius d atoms z
  let w := finiteWeightLowerBound atoms
  let S := (atoms.map Prod.snd).sum
  have hr : 0 ≤ r := finiteSupportRadius_nonneg d atoms z
  have hw' : 0 < w := finiteWeightLowerBound_pos atoms hw
  obtain ⟨N, hS⟩ := exists_pow_radius_threshold hr hw' hε S
  refine ⟨N, fun n hn x hx => ?_⟩
  apply lt_of_not_ge
  intro hbig
  change r + ε ≤ finiteSupportRadius d atoms x at hbig
  have hpow : (r + ε) ^ n ≤ finiteSupportRadius d atoms x ^ n :=
    pow_le_pow_left₀ (add_nonneg hr hε.le) hbig n
  have hupper := (weightedLoss_pow_radius_bounds d hd hne (fun a ha => (hw a ha).le) z n).2
  have hlower := (weightedLoss_pow_radius_bounds d hd hne (fun a ha => (hw a ha).le) x n).1
  have hbad : S * r ^ n < w * finiteSupportRadius d atoms x ^ n :=
    (hS n hn).trans_le (mul_le_mul_of_nonneg_left hpow hw'.le)
  exact (not_lt_of_ge (hlower.trans (hx.trans hupper))) hbad

/-- On a finite candidate list, sufficiently large natural exponents place
every weighted power minimizer among the Chebyshev minimizers. -/
theorem eventually_powerMinimizer_isChebyshevMinimizer (d : X → X → Q)
    (hd : ∀ x y, 0 ≤ d x y) {atoms : List (X × Q)} (hne : atoms ≠ [])
    (hw : ∀ a ∈ atoms, 0 < a.2) (candidates : List X) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x,
      IsListMinimizer (weightedLoss d (· ^ n) atoms) candidates x →
        IsListMinimizer (finiteSupportRadius d atoms) candidates x := by
  cases candidates with
  | nil => exact ⟨0, fun _ _ _ hx => (List.not_mem_nil hx.1).elim⟩
  | cons a rest =>
    let R := finiteSupportRadius d atoms
    let z := bestCandidate R a rest
    have hz : IsListMinimizer R (a :: rest) z := bestCandidate_spec R a rest
    obtain ⟨Δ, hΔ, hgap⟩ := exists_positive_listGap R (R z) (a :: rest) scalar_zero_lt_one
    obtain ⟨N, hN⟩ := eventually_radius_lt_add_of_weightedLoss_pow_le d hd hne hw z hΔ
    refine ⟨N, fun n hn x hx => ⟨hx.1, fun y hy => ?_⟩⟩
    have hclose : R x < R z + Δ := hN n hn x (hx.2 z hz.1)
    have hle : R x ≤ R z := le_of_not_gt fun h => (not_lt_of_ge (hgap x hx.1 h)) hclose
    exact hle.trans (hz.2 y hy)

end OrderedPowerBounds

/-- A concrete instance using the constructive rational ordered field. -/
theorem eventually_rational_powerMinimizer_isChebyshevMinimizer {X : Type*}
    (d : X → X → ConstructiveRational) (hd : ∀ x y, 0 ≤ d x y)
    {atoms : List (X × ConstructiveRational)} (hne : atoms ≠ [])
    (hw : ∀ a ∈ atoms, 0 < a.2) (candidates : List X) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x,
      IsListMinimizer (weightedLoss d (· ^ n) atoms) candidates x →
        IsListMinimizer (finiteSupportRadius d atoms) candidates x :=
  eventually_powerMinimizer_isChebyshevMinimizer d hd hne hw candidates

end PhiMeans.ChoiceFree
