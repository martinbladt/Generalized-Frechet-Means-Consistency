module

public import PHI1ACFree.Native.ChoiceFreeCutNorm
public import PHI1ACFree.Native.ChoiceFreeScaleBalance
@[expose] public section

/-! # Monotone additive functions on the constructive cut reals -/

namespace PhiMeans.ChoiceFree.BracketedReal

section OrderedCompletion

variable {Q : Type*} [Field Q] [LinearOrder Q] [IsStrictOrderedRing Q] [DenselyOrdered Q]

private local instance (priority := 2000) orderedAddMonoidOfStrictOrder : IsOrderedAddMonoid Q :=
  (IsStrictOrderedRing.toIsOrderedCancelAddMonoid (R := Q)).toIsOrderedAddMonoid

private local instance (priority := 2000) nontrivialOfStrictOrder : Nontrivial Q :=
  IsStrictOrderedRing.toNontrivial

private local instance (priority := 2000) addLeftReflectLE_of_orderedGroup
    {A : Type*} [AddCommGroup A] [Preorder A] [IsOrderedAddMonoid A] : AddLeftReflectLE A where
  le_of_add_le_add_left {a _ _} h := by
    have h' := IsOrderedAddMonoid.add_le_add_right _ _ h (-a)
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using h'

private local instance (priority := 2000) addRightReflectLE_of_orderedGroup
    {A : Type*} [AddCommGroup A] [Preorder A] [IsOrderedAddMonoid A] : AddRightReflectLE A where
  le_of_add_le_add_right {b _ _} h := by
    have h' := IsOrderedAddMonoid.add_le_add_left _ _ h (-b)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using h'

/-- Arbitrarily small positive base-field errors disappear in the cut order. -/
theorem le_of_forall_le_add_ofBase {x y : BracketedReal Q}
    (h : ∀ ε : Q, 0 < ε → x ≤ y + ofBase ε) : x ≤ y := by
  intro q hq
  obtain ⟨r, hqr, hr⟩ := x.rounded hq
  have hh := add_ofBase_lower.mp (h (r - q) (sub_pos.mpr hqr) r hr)
  rwa [sub_sub_cancel] at hh

private theorem mul_monotone_of_nonnegative {c : BracketedReal Q} (hc : 0 ≤ c) :
    Monotone (fun x : BracketedReal Q => c * x) := by
  intro x y hxy
  have hnon : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hp := mulNonneg_nonneg c (y - x) hc hnon
  rw [← signedMul_eq_mulNonneg hc hnon, signedMul_sub] at hp
  exact sub_nonneg.mp hp

private theorem exists_pos_ofBase_ge (x : BracketedReal Q) :
    ∃ B : Q, 0 < B ∧ x ≤ ofBase B := by
  obtain ⟨_, u, _, hu, _⟩ := x.bracket (zero_lt_one : (0 : Q) < 1)
  exact ⟨max u 1, (zero_lt_one : (0 : Q) < 1).trans_le (le_max_right _ _),
    (le_ofBase_of_not_lower hu).trans (ofBase_le_iff.mpr (le_max_left _ _))⟩

/-- A monotone map which agrees with a nonnegative linear map on the base field
agrees with it on all cuts. Arbitrarily fine rational bracketing suffices. -/
theorem monotone_eq_mul_of_forall_ofBase {f : BracketedReal Q → BracketedReal Q}
    (hf : Monotone f) {c : BracketedReal Q} (hc : 0 ≤ c)
    (hbase : ∀ a : Q, f (ofBase a) = c * ofBase a) (x : BracketedReal Q) :
    f x = c * x := by
  obtain ⟨B, hB, hcB⟩ := exists_pos_ofBase_ge c
  have hm := mul_monotone_of_nonnegative hc
  have hclose (ε : Q) (hε : 0 < ε) : f x ≤ c * x + ofBase ε ∧ c * x ≤ f x + ofBase ε := by
    let δ := fieldRatio ε B
    have hδ : 0 < δ := fieldRatio_pos hε hB
    obtain ⟨l, u, hl, hu, hg⟩ := x.bracket hδ
    have hlu := x.lt_of_lower_of_not_lower hl hu
    have hxl := ofBase_le_of_lower hl
    have hxu := le_ofBase_of_not_lower hu
    have hlc := hm hxl
    have hcu := hm hxu
    have hlf := hf hxl
    have hfu := hf hxu
    rw [hbase] at hlf hfu
    have hmul := mul_le_mul_of_nonnegative hc
      (ofBase_le_iff.mpr (sub_nonneg.mpr hlu.le)) hcB (ofBase_le_iff.mpr hg.le)
    have hmul' : c * ofBase (u - l) ≤ ofBase ε := by
      rwa [← ofBase_mul, mul_comm B δ, fieldRatio_mul_cancel ε B hB.ne'] at hmul
    have heq : c * ofBase u = c * ofBase l + c * ofBase (u - l) := by
      rw [← signedMul_add, ← ofBase_add, _root_.add_comm l (u - l), sub_add_cancel]
    have huc : c * ofBase u ≤ c * ofBase l + ofBase ε :=
      heq ▸ add_le_add (BracketedReal.le_refl (c * ofBase l)) hmul'
    exact ⟨hfu.trans (huc.trans (add_le_add hlc (BracketedReal.le_refl _))),
      hcu.trans (huc.trans (add_le_add hlf (BracketedReal.le_refl _)))⟩
  exact BracketedReal.le_antisymm (le_of_forall_le_add_ofBase fun ε hε => (hclose ε hε).1)
    (le_of_forall_le_add_ofBase fun ε hε => (hclose ε hε).2)

end OrderedCompletion

section ConcreteRationals

open ConstructiveRational

private theorem natCast_eq_fraction (n : ℕ) :
    (n : ConstructiveRational) = fraction (n : Int) 1 (by decide) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.cast_succ, ih]
    apply Quotient.sound
    change ((n : Int) * 1 + 1 * 1) * 1 = ((n + 1 : Nat) : Int) * (1 * 1)
    rw [Int.natCast_succ]
    ring

private theorem intCast_eq_fraction (n : ℤ) :
    (n : ConstructiveRational) = fraction n 1 (by decide) := by
  cases n with
  | ofNat n => exact natCast_eq_fraction n
  | negSucc n =>
    rw [Int.cast_negSucc, natCast_eq_fraction]
    apply Quotient.sound
    change (-((n + 1 : ℕ) : ℤ)) * 1 = Int.negSucc n * 1
    rw [Int.negSucc_eq, Int.natCast_succ]

private theorem exists_integer_ratio (q : ConstructiveRational) :
    ∃ n d : Int, (d : ConstructiveRational) ≠ 0 ∧ q * (d : ConstructiveRational) = (n : ConstructiveRational) := by
  refine Quotient.inductionOn q ?_
  rintro ⟨n, d, hd⟩
  change ∃ a b : Int, (b : ConstructiveRational) ≠ 0 ∧
    fraction n d hd * (b : ConstructiveRational) = (a : ConstructiveRational)
  refine ⟨n, d, ?_, ?_⟩
  · intro h
    rw [intCast_eq_fraction] at h
    have hh := Quotient.exact h
    change d * 1 = 0 * 1 at hh
    simp only [Int.mul_one, hd.ne'] at hh
  · rw [intCast_eq_fraction d, intCast_eq_fraction n]
    apply Quotient.sound
    change (n * d) * 1 = n * (d * 1)
    rw [Int.mul_one, Int.mul_one]

private theorem mapCut_neg (f : CutReal →+ CutReal) (x : CutReal) : f (-x) = -f x := by
  have he : f x + f (-x) = 0 := by
    rw [← f.map_add, BracketedReal.add_neg, f.map_zero]
  have h := congrArg (fun z => -(f x) + z) he
  simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add, _root_.add_zero] using h

private theorem map_mul_base_nat (f : CutReal →+ CutReal) (x : CutReal) (n : ℕ) :
    f (x * ofBase (n : ConstructiveRational)) = f x * ofBase (n : ConstructiveRational) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero]
    change f (x * 0) = f x * 0
    rw [signedMul_zero, signedMul_zero, f.map_zero]
  | succ n ih =>
    simp only [Nat.cast_succ, ofBase_add, signedMul_add, signedMul_one, f.map_add, ih]

private theorem map_mul_base_int (f : CutReal →+ CutReal) (x : CutReal) (n : ℤ) :
    f (x * ofBase (n : ConstructiveRational)) = f x * ofBase (n : ConstructiveRational) := by
  cases n with
  | ofNat n => exact map_mul_base_nat f x n
  | negSucc n =>
    have hneg (a b : CutReal) : a * (-b) = -(a * b) := by
      rw [signedMul_comm a (-b), neg_signedMul, signedMul_comm b a]
    rw [Int.cast_negSucc, ofBase_neg, hneg, hneg, mapCut_neg, map_mul_base_nat]

private theorem cancel_mul_base {u v : CutReal} {r : ConstructiveRational} (hr : r ≠ 0)
    (h : u * ofBase r = v * ofBase r) : u = v := by
  have hunit : (ofBase r : CutReal) * ofBase (fieldInverse r) = 1 := by
    have h' := fieldRatio_mul_cancel 1 r hr
    rw [fieldRatio, one_mul] at h'
    rw [← ofBase_mul, mul_comm r, h']
    rfl
  have h' := congrArg (fun z : CutReal => z * ofBase (fieldInverse r)) h
  simpa only [signedMul_assoc, hunit, _root_.mul_one] using h'

private theorem additive_eq_mul_on_base (f : CutReal →+ CutReal) (a : ConstructiveRational) :
    f (ofBase a) = f 1 * ofBase a := by
  obtain ⟨n, d, hd, had⟩ := exists_integer_ratio a
  apply cancel_mul_base hd
  calc
    f (ofBase a) * ofBase (d : ConstructiveRational) =
        f (ofBase a * ofBase (d : ConstructiveRational)) := (map_mul_base_int f _ d).symm
    _ = f (ofBase (n : ConstructiveRational)) := by rw [← ofBase_mul, had]
    _ = f 1 * ofBase (n : ConstructiveRational) := by
      simpa only [_root_.one_mul] using map_mul_base_int f 1 n
    _ = (f 1 * ofBase a) * ofBase (d : ConstructiveRational) := by
      rw [signedMul_assoc, ← ofBase_mul, had]

/-- Every monotone additive map of constructive cut reals is multiplication by
its value at one. This is the additive rigidity step used after taking logarithms
in the real-power characterization. -/
theorem monotone_additive_eq_mul_value_one (f : CutReal →+ CutReal) (hf : Monotone f)
    (x : CutReal) : f x = f 1 * x := by
  have h01 : (0 : CutReal) ≤ 1 := ofBase_le_iff.mpr zero_le_one
  have hc := hf h01
  rw [f.map_zero] at hc
  exact monotone_eq_mul_of_forall_ofBase hf hc (additive_eq_mul_on_base f) x

theorem monotone_additive_linear {f : CutReal → CutReal} (hadd : ∀ x y, f (x + y) = f x + f y)
    (hmono : Monotone f) (x : CutReal) : f x = f 1 * x := by
  have h := hadd 0 0
  rw [BracketedReal.zero_add] at h
  have h' := congrArg (fun t => t - f 0) h
  have h0 : f 0 = 0 := by simpa only [sub_self, add_sub_cancel_right] using h'.symm
  let F : CutReal →+ CutReal := ⟨⟨f, h0⟩, hadd⟩
  exact monotone_additive_eq_mul_value_one F hmono x

end ConcreteRationals

end PhiMeans.ChoiceFree.BracketedReal
