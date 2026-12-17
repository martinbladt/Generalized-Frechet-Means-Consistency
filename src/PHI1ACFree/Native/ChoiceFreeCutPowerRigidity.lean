module

public import PHI1ACFree.Native.ChoiceFreeCutAdditiveLinear
public import PHI1ACFree.Native.ChoiceFreeCutReciprocal
@[expose] public section

/-! # Multiplicative rigidity in exponential coordinates

An increasing multiplicative map on positive cuts becomes additive after
conjugating by an order-preserving exponential and its inverse.
-/

namespace PhiMeans.ChoiceFree

open BracketedReal

/-- Cuts with a positive rational lower witness. -/
abbrev PositiveCut := {x : CutReal // HasPositiveLowerBound x}

/-- The product of two cuts with positive rational lower witnesses has such a witness. -/
theorem hasPositiveLowerBound_mul {x y : CutReal} (hx : HasPositiveLowerBound x)
    (hy : HasPositiveLowerBound y) : HasPositiveLowerBound (x * y) := by
  obtain ⟨a, ha, hax⟩ := hx
  obtain ⟨b, hb, hby⟩ := hy
  have hl := ofBase_hasPositiveLowerBound (mul_pos ha hb)
  have h :=
    mul_le_mul_of_nonnegative (ofBase_le_iff.mpr ha.le) (ofBase_le_iff.mpr hb.le)
      (ofBase_le_of_lower hax) (ofBase_le_of_lower hby)
  rw [← ofBase_mul] at h
  obtain ⟨q, hq, hqbase⟩ := hl
  exact ⟨q, hq, h q hqbase⟩

/-- The positive-cut product used by the exponential and multiplicative maps. -/
def positiveCutMul (x y : PositiveCut) : PositiveCut :=
  ⟨x.1 * y.1, hasPositiveLowerBound_mul x.2 y.2⟩

/-- The laws needed of an exponential and logarithm on the cut reals. -/
structure CutExponential where
  equiv : CutReal ≃ PositiveCut
  monotone_exp : ∀ {s t : CutReal}, s ≤ t → (equiv s).1 ≤ (equiv t).1
  monotone_log : ∀ {s t : PositiveCut}, s.1 ≤ t.1 → equiv.symm s ≤ equiv.symm t
  map_add : ∀ s t, equiv (s + t) = positiveCutMul (equiv s) (equiv t)

namespace CutExponential

theorem log_map_mul (e : CutExponential) (x y : PositiveCut) :
    e.equiv.symm (positiveCutMul x y) = e.equiv.symm x + e.equiv.symm y := by
  apply e.equiv.injective
  rw [e.equiv.apply_symm_apply, e.map_add, e.equiv.apply_symm_apply, e.equiv.apply_symm_apply]

/-- Raising a positive cut to an exponent in the supplied exponential coordinates. -/
def power (e : CutExponential) (x : PositiveCut) (c : CutReal) : PositiveCut :=
  e.equiv (c * e.equiv.symm x)

theorem exp_zero (e : CutExponential) : (e.equiv 0).1 = 1 := by
  have hp : HasPositiveLowerBound (1 : CutReal) :=
    ofBase_hasPositiveLowerBound (by decide : (0 : ConstructiveRational) < 1)
  let one : PositiveCut := ⟨1, hp⟩
  have he := congrArg Subtype.val (e.map_add 0 (e.equiv.symm one))
  rw [BracketedReal.zero_add, e.equiv.apply_symm_apply] at he
  change (1 : CutReal) = (e.equiv 0).1 * 1 at he
  simpa only [mul_one] using he.symm

/-- In exponential coordinates, natural exponents recover repeated multiplication. -/
theorem power_natCast (e : CutExponential) (x : PositiveCut) (n : ℕ) :
    (e.power x n).1 = x.1 ^ n := by
  induction n with
  | zero => simpa only [power, Nat.cast_zero, zero_mul, pow_zero] using e.exp_zero
  | succ n ih =>
    unfold power at ih ⊢
    rw [Nat.cast_succ, add_mul, one_mul, e.map_add, pow_succ]
    change (e.equiv ((n : CutReal) * e.equiv.symm x)).1 * (e.equiv (e.equiv.symm x)).1 =
      x.1 ^ n * x.1
    rw [ih, e.equiv.apply_symm_apply]

/-- With the indicated exponential laws, every positive monotone multiplicative map
is a power with a unique nonnegative cut exponent. -/
theorem monotone_multiplicative_is_power (e : CutExponential) (f : PositiveCut → PositiveCut)
    (hmono : ∀ {s t : PositiveCut}, s.1 ≤ t.1 → (f s).1 ≤ (f t).1)
    (hmul : ∀ s t, f (positiveCutMul s t) = positiveCutMul (f s) (f t)) :
    ∃! c : CutReal, 0 ≤ c ∧ ∀ x, f x = e.power x c := by
  let g (t : CutReal) := e.equiv.symm (f (e.equiv t))
  have ha (s t : CutReal) : g (s + t) = g s + g t := by
    change e.equiv.symm (f (e.equiv (s + t))) = _
    rw [e.map_add, hmul, e.log_map_mul]
  have hm : Monotone g := fun _ _ hst => e.monotone_log (hmono (e.monotone_exp hst))
  have hg (t : CutReal) : g t = g 1 * t := monotone_additive_linear ha hm t
  have hg0 : g 0 = 0 := (hg 0).trans (mul_zero _)
  have hc : 0 ≤ g 1 := by
    have h := hm (ofBase_le_iff.mpr (zero_le_one : (0 : ConstructiveRational) ≤ 1))
    change g 0 ≤ g 1 at h
    rw [hg0] at h
    exact h
  refine ⟨g 1, ⟨hc, fun x => ?_⟩, ?_⟩
  · have h := congrArg e.equiv (hg (e.equiv.symm x))
    simpa only [power, g, e.equiv.apply_symm_apply] using h
  · intro c hc'
    have h := congrArg e.equiv.symm (hc'.2 (e.equiv 1))
    have h' : g 1 = c := by
      simpa only [power, g, e.equiv.symm_apply_apply, mul_one] using h
    exact h'.symm

end CutExponential

end PhiMeans.ChoiceFree
