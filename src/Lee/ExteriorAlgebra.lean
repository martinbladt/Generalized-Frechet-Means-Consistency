module
public import Lee.Topology
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.LinearAlgebra.Alternating.Basic
set_option autoImplicit false
set_option Elab.async false

/-! Part 37: Lee.LinearAlgebra.ChoiceFreeAlternationCharacteristic
Source SHA256: ccf777a9e811a51f3fc8a2f8a920cc90e3b904c7030181e2773ef642059f3553
-/
section LeeChoiceFreePart37




/-!
# Degreewise characteristic hypotheses for the explicit averaging operators

The existing normalized symmetrization and alternation constructions are kept
unchanged. This module weakens their characteristic-zero hypotheses to
the degreewise nonvanishing of the factorial at the degree under consideration. It also
proves the collapse of either normalized average when that factorial is zero.
No choice of a basis or characteristic is made.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.AlternationCharacteristic

open Function

variable {R V W U : Type*} [Field R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup U] [Module R U]

local instance directInv : Inv R := DivisionRing.toDivInvMonoid.toInv

/-- The only scalar condition needed to cancel a factorial average. -/
theorem factorial_cancel_of_ne_zero (n : Nat) (hn : (n.factorial : R) ≠ 0) (x : W) :
    (n.factorial : R)⁻¹ • (n.factorial • x) = x := by
  rw [← Nat.cast_smul_eq_nsmul R, ← mul_smul, inv_mul_cancel₀ hn, one_smul]

/-- In characteristic different from two, skew symmetry implies diagonal vanishing. -/
theorem alternating_of_skew_of_two_ne_zero {n : Nat} (h2 : (2 : R) ≠ 0)
    (a : MultilinearMap R (fun _ : Fin n => V) W) (ha : Alternation.IsSkewSymmetric a) :
    Alternation.IsAlternating a := by
  intro v i j he hij
  have hv : v ∘ Permutations.swap i j = v := by
    funext k
    by_cases hi : k = i
    · subst k
      simpa only [Function.comp_apply, Permutations.swap_apply_left] using he.symm
    · by_cases hj : k = j
      · subst k
        simpa only [Function.comp_apply, Permutations.swap_apply_right] using he
      · simp only [Function.comp_apply, Permutations.swap_apply_of_ne_of_ne hi hj]
  have hs := ha i j hij v
  rw [hv] at hs
  have hz : (2 : R) • a v = 0 := by
    rw [← one_add_one_eq_two, add_smul, one_smul]
    calc
      a v + a v = a v + (-a v) := congrArg (fun w => a v + w) hs
      _ = 0 := add_neg_cancel _
  have hh : (2 : R)⁻¹ • ((2 : R) • a v) = a v := by
    rw [← mul_smul, inv_mul_cancel₀ h2, one_smul]
  rw [hz, smul_zero] at hh
  exact hh.symm

theorem isAlternating_iff_skew_of_two_ne_zero {n : Nat} (h2 : (2 : R) ≠ 0)
    (a : MultilinearMap R (fun _ : Fin n => V) W) :
    Alternation.IsAlternating a ↔ Alternation.IsSkewSymmetric a :=
  ⟨Alternation.skew_of_alternating a, alternating_of_skew_of_two_ne_zero h2 a⟩

/-- Nonvanishing of the degree factorial entails nonvanishing of every
positive scalar integer at most that degree. -/
theorem cast_ne_zero_of_le_factorial_ne_zero {m n : Nat} (hm : 0 < m) (hmn : m ≤ n)
    (hn : (n.factorial : R) ≠ 0) : (m : R) ≠ 0 := by
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hm hmn
  intro hz
  apply hn
  rw [hk, Nat.cast_mul, hz, zero_mul]

/-- The signed normalized average is alternating whenever its degree
factorial is nonzero, including degrees zero and one in every characteristic. -/
theorem alternatize_isAlternating_of_factorial_ne_zero {n : Nat}
    (hn : (n.factorial : R) ≠ 0) (a : MultilinearMap R (fun _ : Fin n => V) W) :
    Alternation.IsAlternating (Alternation.alternatize a) := by
  cases n with
  | zero =>
    intro v i
    exact Fin.elim0 i
  | succ n =>
    cases n with
    | zero =>
      intro v i j _ hij
      exact False.elim (hij ((Fin.eq_zero i).trans (Fin.eq_zero j).symm))
    | succ n =>
      apply alternating_of_skew_of_two_ne_zero
        (cast_ne_zero_of_le_factorial_ne_zero (Nat.zero_lt_succ 1)
          (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))) hn)
      exact Alternation.alternatize_isSkewSymmetric a

/-- Fixed alternating maps need only an invertible degree factorial. -/
theorem alternatize_of_isAlternating_of_factorial_ne_zero {n : Nat}
    (hn : (n.factorial : R) ≠ 0) (a : MultilinearMap R (fun _ : Fin n => V) W)
    (ha : Alternation.IsAlternating a) : Alternation.alternatize a = a := by
  apply MultilinearMap.ext
  intro v
  rw [Alternation.alternatize_apply]
  have hm : (Permutations.finPermList n).map
      (fun σ => PermutationSign.sign (R := R) σ • a (v ∘ σ)) =
      (Permutations.finPermList n).map (fun _ => a v) := by
    apply List.map_congr_left
    intro σ _
    rw [Alternation.map_perm_of_isAlternating a ha σ v, ← mul_smul,
      PermutationSign.sign_square, one_smul]
  rw [hm, Symmetrization.list_sum_const, Permutations.length_finPermList,
    factorial_cancel_of_ne_zero n hn]

theorem alternatize_eq_self_iff_of_factorial_ne_zero {n : Nat}
    (hn : (n.factorial : R) ≠ 0) (a : MultilinearMap R (fun _ : Fin n => V) W) :
    Alternation.alternatize a = a ↔ Alternation.IsAlternating a := by
  constructor
  · intro h
    exact h ▸ alternatize_isAlternating_of_factorial_ne_zero hn a
  · exact alternatize_of_isAlternating_of_factorial_ne_zero hn a

theorem alternatize_idempotent_of_factorial_ne_zero {n : Nat}
    (hn : (n.factorial : R) ≠ 0) (a : MultilinearMap R (fun _ : Fin n => V) W) :
    Alternation.alternatize (Alternation.alternatize a) = Alternation.alternatize a :=
  alternatize_of_isAlternating_of_factorial_ne_zero hn _
    (alternatize_isAlternating_of_factorial_ne_zero hn a)

/-- The native alternating-map output under the weaker degreewise premise. -/
def toAlternatingOfFactorialNeZero {n : Nat} (hn : (n.factorial : R) ≠ 0)
    (a : MultilinearMap R (fun _ : Fin n => V) W) : V [⋀^Fin n]→ₗ[R] W :=
  Alternation.nativeOfAlternating (Alternation.alternatize a)
    (alternatize_isAlternating_of_factorial_ne_zero hn a)

@[simp] theorem toAlternatingOfFactorialNeZero_apply {n : Nat}
    (hn : (n.factorial : R) ≠ 0) (a : MultilinearMap R (fun _ : Fin n => V) W) (v : Fin n → V) :
    toAlternatingOfFactorialNeZero hn a v = Alternation.alternatize a v := rfl

/-- A linear retraction onto native alternating maps without CharZero. -/
def toAlternatingLinearOfFactorialNeZero (n : Nat) (hn : (n.factorial : R) ≠ 0) :
    (MultilinearMap R (fun _ : Fin n => V) W) →ₗ[R] (V [⋀^Fin n]→ₗ[R] W) where
  toFun := toAlternatingOfFactorialNeZero hn
  map_add' a b := by
    apply AlternatingMap.ext
    intro v
    exact congrArg (fun c : MultilinearMap R (fun _ : Fin n => V) W => c v) (Alternation.alternatize_add a b)
  map_smul' c a := by
    apply AlternatingMap.ext
    intro v
    exact congrArg (fun b : MultilinearMap R (fun _ : Fin n => V) W => b v) (Alternation.alternatize_smul c a)

theorem toAlternatingOfFactorialNeZero_retract {n : Nat}
    (hn : (n.factorial : R) ≠ 0) (a : V [⋀^Fin n]→ₗ[R] W) :
    toAlternatingOfFactorialNeZero hn a.toMultilinearMap = a := by
  apply AlternatingMap.ext
  intro v
  change Alternation.alternatize a.toMultilinearMap v = a v
  rw [alternatize_of_isAlternating_of_factorial_ne_zero hn
    a.toMultilinearMap a.map_eq_zero_of_eq']
  rfl

/-- The degreewise output remains compatible with pullback. -/
theorem toAlternatingOfFactorialNeZero_pullback {n : Nat}
    (hn : (n.factorial : R) ≠ 0) (a : MultilinearMap R (fun _ : Fin n => V) W) (F : U →ₗ[R] V) :
    (toAlternatingOfFactorialNeZero hn
      (Symmetrization.pullback a F)).toMultilinearMap =
      Symmetrization.pullback (toAlternatingOfFactorialNeZero hn a).toMultilinearMap F :=
  (Alternation.pullback_alternatize a F).symm

/-- Characteristic-zero output is exactly the same map, with a different
proof of its diagonal-vanishing property. -/
theorem toAlternatingOfFactorialNeZero_eq_toAlternating [CharZero R] {n : Nat}
    (hn : (n.factorial : R) ≠ 0) (a : MultilinearMap R (fun _ : Fin n => V) W) :
    toAlternatingOfFactorialNeZero hn a = Alternation.toAlternating a := by
  apply AlternatingMap.ext
  intro v
  rfl

/-- The same degreewise improvement applies to the symmetric average. -/
theorem symmetrize_of_isSymmetric_of_factorial_ne_zero {n : Nat}
    (hn : (n.factorial : R) ≠ 0) (a : MultilinearMap R (fun _ : Fin n => V) W)
    (ha : Symmetrization.IsSymmetric a) : Symmetrization.symmetrize a = a := by
  apply MultilinearMap.ext
  intro v
  rw [Symmetrization.symmetrize_apply]
  have hm : (Permutations.finPermList n).map (fun (σ : Equiv.Perm (Fin n)) => a (v ∘ σ)) =
      (Permutations.finPermList n).map (fun _ => a v) := by
    apply List.map_congr_left
    intro σ _
    exact ha σ v
  rw [hm, Symmetrization.list_sum_const, Permutations.length_finPermList,
    factorial_cancel_of_ne_zero n hn]

theorem symmetrize_eq_self_iff_of_factorial_ne_zero {n : Nat}
    (hn : (n.factorial : R) ≠ 0) (a : MultilinearMap R (fun _ : Fin n => V) W) :
    Symmetrization.symmetrize a = a ↔ Symmetrization.IsSymmetric a := by
  constructor
  · intro h
    exact h ▸ Symmetrization.symmetrize_isSymmetric a
  · exact symmetrize_of_isSymmetric_of_factorial_ne_zero hn a

theorem symmetrize_idempotent_of_factorial_ne_zero {n : Nat}
    (hn : (n.factorial : R) ≠ 0) (a : MultilinearMap R (fun _ : Fin n => V) W) :
    Symmetrization.symmetrize (Symmetrization.symmetrize a) = Symmetrization.symmetrize a :=
  symmetrize_of_isSymmetric_of_factorial_ne_zero hn _
    (Symmetrization.symmetrize_isSymmetric a)

/-- If the factorial vanishes in the field, normalization makes the signed
average zero; this is a property of the defined operator, not of all alternating maps. -/
theorem alternatize_eq_zero_of_factorial_eq_zero {n : Nat}
    (hn : (n.factorial : R) = 0) (a : MultilinearMap R (fun _ : Fin n => V) W) :
    Alternation.alternatize a = 0 := by
  unfold Alternation.alternatize
  rw [hn, inv_zero, zero_smul]

theorem symmetrize_eq_zero_of_factorial_eq_zero {n : Nat}
    (hn : (n.factorial : R) = 0) (a : MultilinearMap R (fun _ : Fin n => V) W) :
    Symmetrization.symmetrize a = 0 := by
  unfold Symmetrization.symmetrize
  rw [hn, inv_zero, zero_smul]

/-- A nonzero fixed point forces the normalization denominator to be nonzero. -/
theorem factorial_ne_zero_of_nonzero_alternating_fixed_point {n : Nat}
    (a : MultilinearMap R (fun _ : Fin n => V) W) (ha : a ≠ 0)
    (hfix : Alternation.alternatize a = a) : (n.factorial : R) ≠ 0 := by
  intro hn
  exact ha (hfix.symm.trans (alternatize_eq_zero_of_factorial_eq_zero hn a))

theorem factorial_ne_zero_of_nonzero_symmetric_fixed_point {n : Nat}
    (a : MultilinearMap R (fun _ : Fin n => V) W) (ha : a ≠ 0)
    (hfix : Symmetrization.symmetrize a = a) : (n.factorial : R) ≠ 0 := by
  intro hn
  exact ha (hfix.symm.trans (symmetrize_eq_zero_of_factorial_eq_zero hn a))

end Lee.ChoiceFree.AlternationCharacteristic
end -- Close the original anonymous public section.
end LeeChoiceFreePart37

/-! Part 38: Lee.LinearAlgebra.ChoiceFreeExteriorProduct
Source SHA256: 3fe454c96adc09883d4ea3482c24105cdb1170727ed1e1136584a0abc5cb9bb5
-/
section LeeChoiceFreePart38




/-!
# Choice-free exterior products of scalar-valued alternating maps

The block product is constructed directly as a native multilinear map.
Exterior multiplication is the conventional factorial multiple of the
previously constructed normalized alternation. All finite index operations
are explicit. No vector-space basis, chosen finite enumeration, or exterior
product law is assumed.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Exterior

open Function

/-- The first block of arguments. -/
def leftArgs {V : Type*} {m n : Nat} (v : Fin (m + n) → V) : Fin m → V :=
  fun i => v (Fin.castAdd n i)

/-- The second block of arguments. -/
def rightArgs {V : Type*} {m n : Nat} (v : Fin (m + n) → V) : Fin n → V :=
  fun i => v (Fin.natAdd m i)

theorem castAdd_ne_natAdd {m n : Nat} (i : Fin m) (j : Fin n) :
    Fin.castAdd n i ≠ Fin.natAdd m j := by
  intro h
  have hv := congrArg Fin.val h
  have hi := i.isLt
  change i.val = m + j.val at hv
  omega

theorem leftArgs_update_left {V : Type*} {m n : Nat} [DecidableEq (Fin (m + n))]
    (v : Fin (m + n) → V) (i : Fin m) (x : V) :
    leftArgs (update v (Fin.castAdd n i) x) = update (leftArgs v) i x := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [leftArgs, update_self]
  · have hh : Fin.castAdd n j ≠ Fin.castAdd n i := by
      intro he
      exact h (Fin.ext (congrArg (fun k : Fin (m + n) => k.val) he))
    simp only [leftArgs, update_of_ne h, update_of_ne hh]

theorem rightArgs_update_left {V : Type*} {m n : Nat} [DecidableEq (Fin (m + n))]
    (v : Fin (m + n) → V) (i : Fin m) (x : V) :
    rightArgs (update v (Fin.castAdd n i) x) = rightArgs v := by
  funext j
  exact update_of_ne (Ne.symm (castAdd_ne_natAdd i j)) x v

theorem leftArgs_update_right {V : Type*} {m n : Nat} [DecidableEq (Fin (m + n))]
    (v : Fin (m + n) → V) (i : Fin n) (x : V) :
    leftArgs (update v (Fin.natAdd m i) x) = leftArgs v := by
  funext j
  exact update_of_ne (castAdd_ne_natAdd j i) x v

theorem rightArgs_update_right {V : Type*} {m n : Nat} [DecidableEq (Fin (m + n))]
    (v : Fin (m + n) → V) (i : Fin n) (x : V) :
    rightArgs (update v (Fin.natAdd m i) x) = update (rightArgs v) i x := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [rightArgs, update_self]
  · have hh : Fin.natAdd m j ≠ Fin.natAdd m i := by
      intro he
      apply h
      apply Fin.ext
      exact Nat.add_left_cancel (congrArg Fin.val he)
    simp only [rightArgs, update_of_ne h, update_of_ne hh]

variable {R V U : Type*} [Field R]
  [AddCommGroup V] [Module R V] [AddCommGroup U] [Module R U]

local instance directInv : Inv R := DivisionRing.toDivInvMonoid.toInv

/-- Multiplication of scalar-valued multilinear maps on consecutive blocks. -/
def tensor {m n : Nat} (a : MultilinearMap R (fun _ : Fin m => V) R)
    (b : MultilinearMap R (fun _ : Fin n => V) R) : MultilinearMap R (fun _ : Fin (m + n) => V) R where
  toFun v := a (leftArgs v) * b (rightArgs v)
  map_update_add' v k x y := by
    induction k using Fin.addCases with
    | left i =>
      rw [leftArgs_update_left, leftArgs_update_left, leftArgs_update_left,
        rightArgs_update_left, rightArgs_update_left, rightArgs_update_left,
        a.map_update_add, add_mul]
    | right i =>
      rw [leftArgs_update_right, leftArgs_update_right, leftArgs_update_right,
        rightArgs_update_right, rightArgs_update_right, rightArgs_update_right,
        b.map_update_add, mul_add]
  map_update_smul' v k c x := by
    change a (leftArgs (update v k (c • x))) * b (rightArgs (update v k (c • x))) =
      c • (a (leftArgs (update v k x)) * b (rightArgs (update v k x)))
    induction k using Fin.addCases with
    | left i =>
      rw [leftArgs_update_left, leftArgs_update_left,
        rightArgs_update_left, rightArgs_update_left, a.map_update_smul,
        smul_eq_mul, smul_eq_mul, mul_assoc]
    | right i =>
      rw [leftArgs_update_right, leftArgs_update_right,
        rightArgs_update_right, rightArgs_update_right, b.map_update_smul,
        smul_eq_mul, smul_eq_mul, mul_left_comm]

@[simp] theorem tensor_apply {m n : Nat} (a : MultilinearMap R (fun _ : Fin m => V) R)
    (b : MultilinearMap R (fun _ : Fin n => V) R) (v : Fin (m + n) → V) :
    tensor a b v = a (leftArgs v) * b (rightArgs v) := rfl

theorem tensor_add_left {m n : Nat} (a a' : MultilinearMap R (fun _ : Fin m => V) R)
    (b : MultilinearMap R (fun _ : Fin n => V) R) : tensor (a + a') b = tensor a b + tensor a' b := by
  apply MultilinearMap.ext
  intro v
  exact add_mul _ _ _

theorem tensor_add_right {m n : Nat} (a : MultilinearMap R (fun _ : Fin m => V) R)
    (b b' : MultilinearMap R (fun _ : Fin n => V) R) : tensor a (b + b') = tensor a b + tensor a b' := by
  apply MultilinearMap.ext
  intro v
  exact mul_add _ _ _

theorem tensor_smul_left {m n : Nat} (c : R) (a : MultilinearMap R (fun _ : Fin m => V) R)
    (b : MultilinearMap R (fun _ : Fin n => V) R) : tensor (c • a) b = c • tensor a b := by
  apply MultilinearMap.ext
  intro v
  exact mul_assoc _ _ _

theorem tensor_smul_right {m n : Nat} (c : R) (a : MultilinearMap R (fun _ : Fin m => V) R)
    (b : MultilinearMap R (fun _ : Fin n => V) R) : tensor a (c • b) = c • tensor a b := by
  apply MultilinearMap.ext
  intro v
  exact mul_left_comm _ _ _

theorem tensor_zero_left {m n : Nat} (b : MultilinearMap R (fun _ : Fin n => V) R) :
    tensor (0 : MultilinearMap R (fun _ : Fin m => V) R) b = 0 := by
  apply MultilinearMap.ext
  intro v
  exact zero_mul _

theorem tensor_zero_right {m n : Nat} (a : MultilinearMap R (fun _ : Fin m => V) R) :
    tensor a (0 : MultilinearMap R (fun _ : Fin n => V) R) = 0 := by
  apply MultilinearMap.ext
  intro v
  exact mul_zero _

/-- Tensor multiplication as a native bilinear map. -/
def tensorBilinear (m n : Nat) : (MultilinearMap R (fun _ : Fin m => V) R) →ₗ[R]
    (MultilinearMap R (fun _ : Fin n => V) R) →ₗ[R] (MultilinearMap R (fun _ : Fin (m + n) => V) R) where
  toFun a := {
    toFun := tensor a
    map_add' := tensor_add_right a
    map_smul' := fun c b => tensor_smul_right c a b }
  map_add' a a' := by
    apply LinearMap.ext
    exact tensor_add_left a a'
  map_smul' c a := by
    apply LinearMap.ext
    exact tensor_smul_left c a

/-- A supplied linear map pulls back each block separately. -/
theorem pullback_tensor {m n : Nat} (a : MultilinearMap R (fun _ : Fin m => V) R)
    (b : MultilinearMap R (fun _ : Fin n => V) R) (F : U →ₗ[R] V) :
    Symmetrization.pullback (tensor a b) F =
      tensor (Symmetrization.pullback a F) (Symmetrization.pullback b F) := by
  apply MultilinearMap.ext
  intro v
  rfl

/-- Pullback as an actual native alternating map. -/
def pullback {n : Nat} (a : V [⋀^Fin n]→ₗ[R] R) (F : U →ₗ[R] V) :
    U [⋀^Fin n]→ₗ[R] R :=
  Alternation.nativeOfAlternating (Symmetrization.pullback a.toMultilinearMap F)
    (Alternation.pullback_isAlternating a.toMultilinearMap a.map_eq_zero_of_eq' F)

@[simp] theorem pullback_apply {n : Nat} (a : V [⋀^Fin n]→ₗ[R] R)
    (F : U →ₗ[R] V) (v : Fin n → U) : pullback a F v = a (fun i => F (v i)) := rfl

/-- The conventional factorial coefficient converting normalized alternation
of a block tensor to exterior multiplication. -/
def coefficient (m n : Nat) : R :=
  ((m + n).factorial : R) * ((m.factorial : R) * (n.factorial : R))⁻¹

theorem coefficient_comm (m n : Nat) : coefficient (R := R) m n = coefficient n m := by
  unfold coefficient
  rw [Nat.add_comm m n, mul_comm (m.factorial : R)]

variable [CharZero R]

/-- Exterior multiplication in arbitrary finite degrees. -/
def wedge {m n : Nat} (a : V [⋀^Fin m]→ₗ[R] R)
    (b : V [⋀^Fin n]→ₗ[R] R) : V [⋀^Fin (m + n)]→ₗ[R] R :=
  coefficient (R := R) m n • Alternation.toAlternating (tensor a.toMultilinearMap b.toMultilinearMap)

@[simp] theorem wedge_apply {m n : Nat} (a : V [⋀^Fin m]→ₗ[R] R)
    (b : V [⋀^Fin n]→ₗ[R] R) (v : Fin (m + n) → V) :
    wedge a b v = coefficient (R := R) m n *
      Alternation.alternatize (tensor a.toMultilinearMap b.toMultilinearMap) v := rfl

/-- The actual wedge vanishes when two distinct arguments agree. -/
theorem wedge_eq_zero_of_eq {m n : Nat} (a : V [⋀^Fin m]→ₗ[R] R)
    (b : V [⋀^Fin n]→ₗ[R] R) (v : Fin (m + n) → V)
    (i j : Fin (m + n)) (h : v i = v j) (hij : i ≠ j) : wedge a b v = 0 :=
  (wedge a b).map_eq_zero_of_eq' v i j h hij

theorem wedge_add_left {m n : Nat} (a a' : V [⋀^Fin m]→ₗ[R] R)
    (b : V [⋀^Fin n]→ₗ[R] R) : wedge (a + a') b = wedge a b + wedge a' b := by
  apply AlternatingMap.ext
  intro v
  change coefficient m n * Alternation.alternatize
    (tensor (a.toMultilinearMap + a'.toMultilinearMap) b.toMultilinearMap) v = _
  rw [tensor_add_left, Alternation.alternatize_add]
  exact mul_add _ _ _

theorem wedge_add_right {m n : Nat} (a : V [⋀^Fin m]→ₗ[R] R)
    (b b' : V [⋀^Fin n]→ₗ[R] R) : wedge a (b + b') = wedge a b + wedge a b' := by
  apply AlternatingMap.ext
  intro v
  change coefficient m n * Alternation.alternatize
    (tensor a.toMultilinearMap (b.toMultilinearMap + b'.toMultilinearMap)) v = _
  rw [tensor_add_right, Alternation.alternatize_add]
  exact mul_add _ _ _

theorem wedge_smul_left {m n : Nat} (c : R) (a : V [⋀^Fin m]→ₗ[R] R)
    (b : V [⋀^Fin n]→ₗ[R] R) : wedge (c • a) b = c • wedge a b := by
  apply AlternatingMap.ext
  intro v
  change coefficient m n * Alternation.alternatize
    (tensor (c • a.toMultilinearMap) b.toMultilinearMap) v = _
  rw [tensor_smul_left, Alternation.alternatize_smul]
  exact mul_left_comm _ _ _

theorem wedge_smul_right {m n : Nat} (c : R) (a : V [⋀^Fin m]→ₗ[R] R)
    (b : V [⋀^Fin n]→ₗ[R] R) : wedge a (c • b) = c • wedge a b := by
  apply AlternatingMap.ext
  intro v
  change coefficient m n * Alternation.alternatize
    (tensor a.toMultilinearMap (c • b.toMultilinearMap)) v = _
  rw [tensor_smul_right, Alternation.alternatize_smul]
  exact mul_left_comm _ _ _

theorem wedge_zero_left {m n : Nat} (b : V [⋀^Fin n]→ₗ[R] R) :
    wedge (0 : V [⋀^Fin m]→ₗ[R] R) b = 0 := by
  have h := wedge_smul_left (0 : R) (0 : V [⋀^Fin m]→ₗ[R] R) b
  simpa only [zero_smul] using h

theorem wedge_zero_right {m n : Nat} (a : V [⋀^Fin m]→ₗ[R] R) :
    wedge a (0 : V [⋀^Fin n]→ₗ[R] R) = 0 := by
  have h := wedge_smul_right (0 : R) a (0 : V [⋀^Fin n]→ₗ[R] R)
  simpa only [zero_smul] using h

/-- The actual exterior product as a native bilinear map. -/
def wedgeBilinear (m n : Nat) : (V [⋀^Fin m]→ₗ[R] R) →ₗ[R]
    (V [⋀^Fin n]→ₗ[R] R) →ₗ[R] (V [⋀^Fin (m + n)]→ₗ[R] R) where
  toFun a := {
    toFun := wedge a
    map_add' := wedge_add_right a
    map_smul' := fun c b => wedge_smul_right c a b }
  map_add' a a' := by
    apply LinearMap.ext
    exact wedge_add_left a a'
  map_smul' c a := by
    apply LinearMap.ext
    exact wedge_smul_left c a

/-- Exterior multiplication commutes with pullback by a supplied linear map. -/
theorem pullback_wedge {m n : Nat} (a : V [⋀^Fin m]→ₗ[R] R)
    (b : V [⋀^Fin n]→ₗ[R] R) (F : U →ₗ[R] V) :
    pullback (wedge a b) F = wedge (pullback a F) (pullback b F) := by
  apply AlternatingMap.ext
  intro v
  change coefficient m n * Symmetrization.pullback
    (Alternation.alternatize (tensor a.toMultilinearMap b.toMultilinearMap)) F v = _
  rw [Alternation.pullback_alternatize, pullback_tensor]
  rfl

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart38

/-! Part 39: Lee.LinearAlgebra.ChoiceFreeExteriorUnits
Source SHA256: fbb9ee8f32591d38ae2ff5a06dd62d7b0308d2f89c15f5660b5846dffc65351c
-/
section LeeChoiceFreePart39




/-!
# Exterior-product normalization and scalar units

The full permutation sum, normalization cancellation and degree-zero unit laws
are proved for the actual exterior multiplication. Degree changes use only
transport along supplied equalities of natural numbers.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Exterior

variable {R V : Type*} [Field R] [AddCommGroup V] [Module R V]

local instance unitsDirectInv : Inv R := DivisionRing.toDivInvMonoid.toInv

/-- A scalar as a degree-zero alternating map. -/
def scalar (c : R) : V [⋀^Fin 0]→ₗ[R] R where
  toFun _ := c
  map_update_add' _ i := Fin.elim0 i
  map_update_smul' _ i := Fin.elim0 i
  map_eq_zero_of_eq' _ i := Fin.elim0 i

@[simp] theorem scalar_apply (c : R) (v : Fin 0 → V) : scalar c v = c := rfl

theorem scalar_add (a b : R) : scalar (V := V) (a + b) = scalar a + scalar b := rfl

theorem scalar_smul (a b : R) : scalar (V := V) (a * b) = a • scalar b := rfl

/-- Regrade an alternating map along a supplied degree equality. -/
def regrade {m n : Nat} (h : m = n) (a : V [⋀^Fin m]→ₗ[R] R) :
    V [⋀^Fin n]→ₗ[R] R := h ▸ a

theorem regrade_apply {m n : Nat} (h : m = n) (a : V [⋀^Fin m]→ₗ[R] R)
    (v : Fin n → V) : regrade h a v = a (fun i => v (Fin.cast h i)) := by
  cases h
  rfl

theorem regrade_refl {n : Nat} (a : V [⋀^Fin n]→ₗ[R] R) : regrade rfl a = a := rfl

theorem regrade_trans {l m n : Nat} (h : l = m) (k : m = n)
    (a : V [⋀^Fin l]→ₗ[R] R) : regrade k (regrade h a) = regrade (h.trans k) a := by
  cases h
  cases k
  rfl

theorem regrade_add {m n : Nat} (h : m = n) (a b : V [⋀^Fin m]→ₗ[R] R) :
    regrade h (a + b) = regrade h a + regrade h b := by
  cases h
  rfl

theorem regrade_smul {m n : Nat} (h : m = n) (c : R) (a : V [⋀^Fin m]→ₗ[R] R) :
    regrade h (c • a) = c • regrade h a := by
  cases h
  rfl

/-- Multiplication by a scalar in the empty first block is already alternating. -/
theorem tensor_scalar_left_alternating {n : Nat} (c : R) (b : V [⋀^Fin n]→ₗ[R] R) :
    Alternation.IsAlternating (tensor (scalar c).toMultilinearMap b.toMultilinearMap) := by
  intro v i j hv hij
  induction i using Fin.addCases with
  | left i => exact Fin.elim0 i
  | right i =>
    induction j using Fin.addCases with
    | left j => exact Fin.elim0 j
    | right j =>
      change c * b (rightArgs v) = 0
      have hb : b (rightArgs v) = 0 := b.map_eq_zero_of_eq' (rightArgs v) i j hv
        (fun h => hij (congrArg (Fin.natAdd 0) h))
      rw [hb, mul_zero]

/-- Multiplication by a scalar in the empty second block is already alternating. -/
theorem tensor_scalar_right_alternating {n : Nat} (c : R) (a : V [⋀^Fin n]→ₗ[R] R) :
    Alternation.IsAlternating (tensor a.toMultilinearMap (scalar c).toMultilinearMap) := by
  intro v i j hv hij
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      change a (leftArgs v) * c = 0
      have ha : a (leftArgs v) = 0 := a.map_eq_zero_of_eq' (leftArgs v) i j hv
        (fun h => hij (congrArg (Fin.castAdd 0) h))
      rw [ha, zero_mul]
    | right j => exact Fin.elim0 j
  | right i => exact Fin.elim0 i

variable [CharZero R]

theorem coefficient_zero_left (n : Nat) : coefficient (R := R) 0 n = 1 := by
  unfold coefficient
  rw [Nat.zero_add, Nat.factorial_zero, Nat.cast_one, one_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

theorem coefficient_zero_right (n : Nat) : coefficient (R := R) n 0 = 1 := by
  rw [coefficient_comm, coefficient_zero_left]

/-- Cancellation of the normalized average gives the usual full signed sum. -/
theorem wedge_signed_sum {m n : Nat} (a : V [⋀^Fin m]→ₗ[R] R)
    (b : V [⋀^Fin n]→ₗ[R] R) (v : Fin (m + n) → V) :
    wedge a b v = ((m.factorial : R) * (n.factorial : R))⁻¹ *
      ((Permutations.finPermList (m + n)).map fun σ =>
        PermutationSign.sign (R := R) σ *
          (a (leftArgs (v ∘ σ)) * b (rightArgs (v ∘ σ)))).sum := by
  rw [wedge_apply, Alternation.alternatize_apply]
  change coefficient m n * (( (m + n).factorial : R)⁻¹ * _) = _
  unfold coefficient
  rw [mul_right_comm ((m + n).factorial : R), ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + n))), one_mul]
  exact mul_comm _ _

theorem wedge_scalar_left_apply {n : Nat} (c : R) (b : V [⋀^Fin n]→ₗ[R] R)
    (v : Fin (0 + n) → V) : wedge (scalar c) b v = c * b (rightArgs v) := by
  rw [wedge_apply, coefficient_zero_left, one_mul,
    Alternation.alternatize_of_isAlternating _ (tensor_scalar_left_alternating c b)]
  rfl

theorem wedge_scalar_right_apply {n : Nat} (c : R) (a : V [⋀^Fin n]→ₗ[R] R)
    (v : Fin (n + 0) → V) : wedge a (scalar c) v = a (leftArgs v) * c := by
  rw [wedge_apply, coefficient_zero_right, one_mul,
    Alternation.alternatize_of_isAlternating _ (tensor_scalar_right_alternating c a)]
  rfl

/-- Scalar exterior multiplication on the left, with the exact degree transport. -/
theorem wedge_scalar_left {n : Nat} (c : R) (b : V [⋀^Fin n]→ₗ[R] R) :
    regrade (Nat.zero_add n) (wedge (scalar c) b) = c • b := by
  apply AlternatingMap.ext
  intro v
  rw [regrade_apply, wedge_scalar_left_apply]
  change c * b (rightArgs (fun i => v (Fin.cast (Nat.zero_add n) i))) = c * b v
  congr 2
  funext i
  apply congrArg v
  apply Fin.ext
  exact Nat.zero_add i.val

/-- Scalar exterior multiplication on the right, with the exact degree transport. -/
theorem wedge_scalar_right {n : Nat} (c : R) (a : V [⋀^Fin n]→ₗ[R] R) :
    regrade (Nat.add_zero n) (wedge a (scalar c)) = c • a := by
  apply AlternatingMap.ext
  intro v
  rw [regrade_apply, wedge_scalar_right_apply]
  change a (leftArgs (fun i => v (Fin.cast (Nat.add_zero n) i))) * c = c * a v
  have h : leftArgs (fun i : Fin (n + 0) => v (Fin.cast (Nat.add_zero n) i)) = v := by
    funext i
    rfl
  rw [h, mul_comm]

theorem wedge_one_left {n : Nat} (b : V [⋀^Fin n]→ₗ[R] R) :
    regrade (Nat.zero_add n) (wedge (scalar 1) b) = b := by
  rw [wedge_scalar_left, one_smul]

theorem wedge_one_right {n : Nat} (a : V [⋀^Fin n]→ₗ[R] R) :
    regrade (Nat.add_zero n) (wedge a (scalar 1)) = a := by
  rw [wedge_scalar_right, one_smul]

/-- Degree-zero exterior multiplication is scalar multiplication. -/
theorem wedge_scalars (a b : R) :
    wedge (scalar (V := V) a) (scalar b) = scalar (a * b) := by
  apply AlternatingMap.ext
  intro v
  exact wedge_scalar_left_apply a (scalar b) v

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart39

/-! Part 40: Lee.LinearAlgebra.ChoiceFreeExteriorSign
Source SHA256: af0cac5bed33606abbc68533157d2bd4b7e6b9cce918a67e31c077f864660604
-/
section LeeChoiceFreePart40




/-!
# The sign of a finite block interchange

A permutation interchanging consecutive blocks is constructed by explicit
natural-number arithmetic. Its sign is computed by the already certified
ordered-pair product, giving the factor `(-1)^(m*n)` without a native finite
set enumeration or an assumed parity identity.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Exterior

/-- Move a first block of length `m` past a second block of length `n`. -/
def blockSwapFn (m n : Nat) (i : Fin (m + n)) : Fin (n + m) :=
  if h : i.val < m then ⟨n + i.val, Nat.add_lt_add_left h n⟩
  else ⟨i.val - m, by have hi := i.isLt; omega⟩

theorem blockSwapFn_left {m n : Nat} (i : Fin m) :
    blockSwapFn m n (Fin.castAdd n i) = Fin.natAdd n i := by
  unfold blockSwapFn
  split
  · rfl
  · next h => exact False.elim (h i.isLt)

theorem blockSwapFn_right {m n : Nat} (i : Fin n) :
    blockSwapFn m n (Fin.natAdd m i) = Fin.castAdd m i := by
  have h : ¬ (Fin.natAdd m i).val < m := by change ¬ m + i.val < m; omega
  unfold blockSwapFn
  rw [dif_neg h]
  apply Fin.ext
  exact Nat.add_sub_cancel_left m i.val

/-- The block interchange has an explicitly given inverse. -/
def blockSwap (m n : Nat) : Fin (m + n) ≃ Fin (n + m) where
  toFun := blockSwapFn m n
  invFun := blockSwapFn n m
  left_inv i := by
    induction i using Fin.addCases with
    | left i => rw [blockSwapFn_left, blockSwapFn_right]
    | right i => rw [blockSwapFn_right, blockSwapFn_left]
  right_inv i := by
    induction i using Fin.addCases with
    | left i => rw [blockSwapFn_left, blockSwapFn_right]
    | right i => rw [blockSwapFn_right, blockSwapFn_left]

/-- Equality of finite cardinalities as an actual equivalence. -/
def finDegreeEquiv {m n : Nat} (h : m = n) : Fin m ≃ Fin n where
  toFun := Fin.cast h
  invFun := Fin.cast h.symm
  left_inv _ := rfl
  right_inv _ := rfl

/-- Block interchange viewed as a permutation of the original finite index. -/
def blockRotation (m n : Nat) : Equiv.Perm (Fin (m + n)) :=
  (blockSwap m n).trans (finDegreeEquiv (Nat.add_comm n m))

theorem blockRotation_val {m n : Nat} (i : Fin (m + n)) :
    (blockRotation m n i).val = if i.val < m then n + i.val else i.val - m := by
  change (blockSwapFn m n i).val = _
  unfold blockSwapFn
  split <;> rfl

theorem blockRotation_left {m n : Nat} (i : Fin m) :
    blockRotation m n (Fin.castAdd n i) =
      Fin.cast (Nat.add_comm n m) (Fin.natAdd n i) := by
  change Fin.cast (Nat.add_comm n m) (blockSwapFn m n (Fin.castAdd n i)) = _
  rw [blockSwapFn_left]

theorem blockRotation_right {m n : Nat} (i : Fin n) :
    blockRotation m n (Fin.natAdd m i) =
      Fin.cast (Nat.add_comm n m) (Fin.castAdd m i) := by
  change Fin.cast (Nat.add_comm n m) (blockSwapFn m n (Fin.natAdd m i)) = _
  rw [blockSwapFn_right]

variable {R : Type*} [CommRing R]

/-- A direct list proof of multiplicative flattening. -/
theorem prod_flatMap {A B : Type*} (l : List A) (f : A → List B) (g : B → R) :
    ((l.flatMap f).map g).prod = (l.map (fun a => ((f a).map g).prod)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
      List.prod_cons, ih]

/-- Natural-number functions have the same finite product on the explicit
finite-index list and on the corresponding range. -/
theorem prod_finRange_val (f : Nat → R) (n : Nat) :
    ((List.finRange n).map (fun i => f i.val)).prod = ((List.range n).map f).prod := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ_last, List.map_append, List.map_map, List.prod_append,
      List.map_singleton, List.prod_cons, List.prod_nil, mul_one, List.prod_range_succ]
    change ((List.finRange n).map (fun i => f i.val)).prod * f n = _
    rw [ih]

/-- The product of a negative initial segment and a positive tail. -/
theorem prod_range_initial_sign (k m : Nat) :
    ((List.range k).map (fun j => if j < m then (-1 : R) else 1)).prod =
      (-1 : R) ^ min k m := by
  induction k with
  | zero => simp only [List.range_zero, List.map_nil, List.prod_nil, Nat.zero_min, pow_zero]
  | succ k ih =>
    rw [List.prod_range_succ, ih]
    by_cases h : k < m
    · rw [if_pos h, Nat.min_eq_left (Nat.le_of_lt h),
        Nat.min_eq_left (Nat.succ_le_of_lt h), pow_succ]
    · have hmk : m ≤ k := Nat.le_of_not_lt h
      rw [if_neg h, Nat.min_eq_right hmk,
        Nat.min_eq_right (Nat.le_trans hmk (Nat.le_succ k)), mul_one]

/-- A constant tail after `m` unit factors contributes exactly its length. -/
theorem prod_range_tail (m n : Nat) (c : R) :
    ((List.range (m + n)).map (fun i => if i < m then 1 else c)).prod = c ^ n := by
  induction n with
  | zero =>
    rw [Nat.add_zero, pow_zero]
    have he : (List.range m).map (fun i => if i < m then (1 : R) else c) =
        (List.range m).map (fun _ => (1 : R)) := by
      apply List.map_congr_left
      intro i hi
      exact if_pos (List.mem_range.mp hi)
    rw [he, PermutationSign.list_prod_one]
  | succ n ih =>
    rw [Nat.add_succ, List.prod_range_succ, ih,
      if_neg (by omega : ¬ m + n < m), pow_succ]

/-- A decreasing pair reverses orientation precisely when it crosses the block boundary. -/
theorem blockRotation_factor {m n : Nat} (i : Fin (m + n)) (j : Fin i.val) :
    PermutationSign.factor (R := R) (blockRotation m n) (PermutationSign.pairWith i j) =
      if i.val < m then 1 else if j.val < m then -1 else 1 := by
  change (if (blockRotation m n i).val <
      (blockRotation m n ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩).val then (-1 : R) else 1) = _
  rw [blockRotation_val, blockRotation_val]
  have hj := j.isLt
  have hi := i.isLt
  by_cases him : i.val < m
  · have hjm : j.val < m := Nat.lt_trans hj him
    simp only [him, hjm, ite_true]
    rw [if_neg (by omega : ¬ n + i.val < n + j.val)]
  · by_cases hjm : j.val < m
    · simp only [him, hjm, ite_false, ite_true]
      rw [if_pos (by omega : i.val - m < n + j.val)]
    · simp only [him, hjm, ite_false]
      rw [if_neg (by omega : ¬ i.val - m < j.val - m)]

/-- The sign contribution of one row of ordered pairs. -/
theorem blockRotation_row {m n : Nat} (i : Fin (m + n)) :
    ((List.finRange i.val).map fun j =>
      PermutationSign.factor (R := R) (blockRotation m n) (PermutationSign.pairWith i j)).prod =
      if i.val < m then 1 else (-1 : R) ^ m := by
  have he : (List.finRange i.val).map (fun j =>
      PermutationSign.factor (R := R) (blockRotation m n) (PermutationSign.pairWith i j)) =
      (List.finRange i.val).map (fun j =>
        if i.val < m then (1 : R) else if j.val < m then -1 else 1) := by
    apply List.map_congr_left
    intro j _
    exact blockRotation_factor i j
  rw [he]
  by_cases hi : i.val < m
  · simp only [hi, ite_true]
    exact PermutationSign.list_prod_one _
  · simp only [hi, ite_false]
    rw [prod_finRange_val (fun j => if j < m then (-1 : R) else 1),
      prod_range_initial_sign, Nat.min_eq_right (Nat.le_of_not_lt hi)]

/-- The standard sign of a block interchange, proved from the explicit ordered-pair list. -/
theorem sign_blockRotation (m n : Nat) :
    PermutationSign.sign (R := R) (blockRotation m n) = (-1 : R) ^ (m * n) := by
  unfold PermutationSign.sign PermutationSign.pairs
  rw [prod_flatMap]
  have he : (List.finRange (m + n)).map (fun i =>
      (((List.finRange i.val).map (PermutationSign.pairWith i)).map
        (PermutationSign.factor (R := R) (blockRotation m n))).prod) =
      (List.finRange (m + n)).map (fun i => if i.val < m then (1 : R) else (-1 : R) ^ m) := by
    apply List.map_congr_left
    intro i _
    rw [List.map_map]
    exact blockRotation_row i
  rw [he, prod_finRange_val (fun i => if i < m then (1 : R) else (-1 : R) ^ m),
    prod_range_tail, ← pow_mul]

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart40

/-! Part 41: Lee.LinearAlgebra.ChoiceFreeExteriorCommutativity
Source SHA256: 054f776f81a664da1052e780d3af4c90de42c5f8e3386ff5ff58820d0b068e99
-/
section LeeChoiceFreePart41






/-!
# Graded commutativity of the actual exterior product

The proof uses the explicitly constructed block rotation and its proved sign.
Permutation covariance is established for alternation of a reindexed input,
and equality transport between finite degrees is recorded explicitly.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Exterior

open Function

/-- Right multiplication on permutations, with its explicit inverse. -/
def rightMultiply {n : Nat} (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) where
  toFun σ := σ * τ
  invFun σ := σ * τ⁻¹
  left_inv σ := by
    apply Equiv.ext
    intro x
    exact congrArg σ (τ.right_inv x)
  right_inv σ := by
    apply Equiv.ext
    intro x
    exact congrArg σ (τ.left_inv x)

variable {R V : Type*} [Field R] [AddCommGroup V] [Module R V]

local instance commDirectInv : Inv R := DivisionRing.toDivInvMonoid.toInv

/-- Reindexing a multilinear input before alternation contributes its sign. -/
theorem alternatize_reindex {n : Nat} (τ : Equiv.Perm (Fin n))
    (a : MultilinearMap R (fun _ : Fin n => V) R) :
    Alternation.alternatize (Symmetrization.reindex τ a) =
      PermutationSign.sign (R := R) τ • Alternation.alternatize a := by
  apply MultilinearMap.ext
  intro v
  let f : Equiv.Perm (Fin n) → R := fun σ => PermutationSign.sign (R := R) σ * a (v ∘ σ)
  have ht (σ : Equiv.Perm (Fin n)) :
      PermutationSign.sign (R := R) σ * a ((v ∘ σ) ∘ τ) =
        PermutationSign.sign (R := R) τ * f (rightMultiply τ σ) := by
    change PermutationSign.sign (R := R) σ * a ((v ∘ σ) ∘ τ) =
      PermutationSign.sign (R := R) τ *
        (PermutationSign.sign (R := R) (σ * τ) * a ((v ∘ σ) ∘ τ))
    rw [PermutationSign.sign_mul, ← mul_assoc, mul_left_comm (PermutationSign.sign (R := R) τ),
      PermutationSign.sign_square, mul_one]
  have hm : (Permutations.finPermList n).map
      (fun σ => PermutationSign.sign (R := R) σ * a ((v ∘ σ) ∘ τ)) =
      (Permutations.finPermList n).map
        (fun σ => PermutationSign.sign (R := R) τ • f (rightMultiply τ σ)) := by
    apply List.map_congr_left
    intro σ _
    exact ht σ
  rw [Alternation.alternatize_apply]
  change (n.factorial : R)⁻¹ *
    ((Permutations.finPermList n).map
      (fun σ => PermutationSign.sign (R := R) σ * a ((v ∘ σ) ∘ τ))).sum = _
  rw [hm, Symmetrization.list_sum_smul,
    Symmetrization.sum_reindex (Permutations.finPermList n)
      (Permutations.nodup_finPermList n) (Permutations.mem_finPermList n) (rightMultiply τ)]
  change (n.factorial : R)⁻¹ * (PermutationSign.sign (R := R) τ * _) =
    PermutationSign.sign (R := R) τ * Alternation.alternatize a v
  rw [Alternation.alternatize_apply]
  exact mul_left_comm _ _ _

/-- Equality transport for multilinear maps. -/
def regradeMultilinear {m n : Nat} (h : m = n) (a : MultilinearMap R (fun _ : Fin m => V) R) :
    MultilinearMap R (fun _ : Fin n => V) R := h ▸ a

theorem regradeMultilinear_apply {m n : Nat} (h : m = n)
    (a : MultilinearMap R (fun _ : Fin m => V) R) (v : Fin n → V) :
    regradeMultilinear h a v = a (fun i => v (Fin.cast h i)) := by
  cases h
  rfl

theorem regradeMultilinear_smul {m n : Nat} (h : m = n) (c : R)
    (a : MultilinearMap R (fun _ : Fin m => V) R) :
    regradeMultilinear h (c • a) = c • regradeMultilinear h a := by
  cases h
  rfl

theorem regradeMultilinear_alternatize {m n : Nat} (h : m = n)
    (a : MultilinearMap R (fun _ : Fin m => V) R) :
    regradeMultilinear h (Alternation.alternatize a) =
      Alternation.alternatize (regradeMultilinear h a) := by
  cases h
  rfl

/-- Interchanging the blocks of a tensor swaps its factors. -/
theorem tensor_blockRotation {m n : Nat} (a : MultilinearMap R (fun _ : Fin m => V) R)
    (b : MultilinearMap R (fun _ : Fin n => V) R) :
    Symmetrization.reindex (blockRotation m n) (tensor a b) =
      regradeMultilinear (Nat.add_comm n m) (tensor b a) := by
  apply MultilinearMap.ext
  intro v
  rw [Symmetrization.reindex_apply, tensor_apply, regradeMultilinear_apply, tensor_apply]
  have hl : leftArgs (v ∘ blockRotation m n) =
      rightArgs (fun i => v (Fin.cast (Nat.add_comm n m) i)) := by
    funext i
    exact congrArg v (blockRotation_left i)
  have hr : rightArgs (v ∘ blockRotation m n) =
      leftArgs (fun i => v (Fin.cast (Nat.add_comm n m) i)) := by
    funext i
    exact congrArg v (blockRotation_right i)
  rw [hl, hr, mul_comm]

variable [CharZero R]

/-- Graded commutativity, including its exact transport between `m+n` and `n+m`. -/
theorem wedge_graded_comm {m n : Nat} (a : V [⋀^Fin m]→ₗ[R] R)
    (b : V [⋀^Fin n]→ₗ[R] R) :
    regrade (Nat.add_comm n m) (wedge b a) = (-1 : R) ^ (m * n) • wedge a b := by
  have h := alternatize_reindex (blockRotation m n)
    (tensor a.toMultilinearMap b.toMultilinearMap)
  rw [tensor_blockRotation, ← regradeMultilinear_alternatize, sign_blockRotation] at h
  apply AlternatingMap.ext
  intro v
  rw [regrade_apply, wedge_apply, coefficient_comm n m]
  have hv := congrArg (fun c : MultilinearMap R (fun _ : Fin (m + n) => V) R => c v) h
  rw [regradeMultilinear_apply] at hv
  rw [hv]
  change coefficient m n * ((-1 : R) ^ (m * n) * _) =
    (-1 : R) ^ (m * n) * (coefficient m n * _)
  exact mul_left_comm _ _ _

/-- Exterior square vanishes in every odd degree. -/
theorem wedge_self_eq_zero_of_odd {n : Nat} (hn : Odd n) (a : V [⋀^Fin n]→ₗ[R] R) :
    wedge a a = 0 := by
  have h := wedge_graded_comm a a
  have hs : (-1 : R) ^ (n * n) = -1 := (hn.mul hn).neg_one_pow
  rw [hs] at h
  have he : regrade (Nat.add_comm n n) (wedge a a) = wedge a a := rfl
  rw [he] at h
  apply AlternatingMap.ext
  intro v
  have hv := congrArg (fun b : V [⋀^Fin (n + n)]→ₗ[R] R => b v) h
  change wedge a a v = (-1 : R) * wedge a a v at hv
  rw [neg_one_mul] at hv
  have hz : wedge a a v + wedge a a v = 0 := by
    calc
      wedge a a v + wedge a a v = wedge a a v + (-wedge a a v) := congrArg (fun x => wedge a a v + x) hv
      _ = 0 := add_neg_cancel _
  have hh := Involution.half_double (R := R) (wedge a a v)
  rw [hz, smul_zero] at hh
  exact hh.symm

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart41

/-! Part 42: Lee.LinearAlgebra.ChoiceFreeExteriorAssociativity
Source SHA256: a715d667da3b1c903d2c32507120b1c5a135a639081ae4337f71054a02d2832f
-/
section LeeChoiceFreePart42




/-!
# Associativity of exterior multiplication

Finite permutations are extended by the identity on the second block, and
that extension is proved to preserve the constructed sign. Averaging over
this explicit subgroup proves absorption of partial alternation. Together
with direct block-tensor associativity and normalization cancellation this
proves associativity of the actual exterior multiplication.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Exterior

open Function

/-- Extend an actual finite permutation by the identity on a second block. -/
def extendLeft {m : Nat} (n : Nat) (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + n)) where
  toFun := Fin.addCases (fun i => Fin.castAdd n (σ i)) (Fin.natAdd m)
  invFun := Fin.addCases (fun i => Fin.castAdd n (σ.symm i)) (Fin.natAdd m)
  left_inv k := by
    induction k using Fin.addCases with
    | left i => simp only [Fin.addCases_left, Equiv.symm_apply_apply]
    | right i => simp only [Fin.addCases_right]
  right_inv k := by
    induction k using Fin.addCases with
    | left i => simp only [Fin.addCases_left, Equiv.apply_symm_apply]
    | right i => simp only [Fin.addCases_right]

theorem extendLeft_left {m n : Nat} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    extendLeft n σ (Fin.castAdd n i) = Fin.castAdd n (σ i) := by
  change Fin.addCases (motive := fun _ : Fin (m + n) => Fin (m + n)) (fun k : Fin m => Fin.castAdd n (σ k)) (Fin.natAdd m) (Fin.castAdd n i) = _
  exact Fin.addCases_left i

theorem extendLeft_right {m n : Nat} (σ : Equiv.Perm (Fin m)) (i : Fin n) :
    extendLeft n σ (Fin.natAdd m i) = Fin.natAdd m i := by
  change Fin.addCases (motive := fun _ : Fin (m + n) => Fin (m + n)) (fun k : Fin m => Fin.castAdd n (σ k)) (Fin.natAdd m) (Fin.natAdd m i) = _
  exact Fin.addCases_right i

theorem extendLeft_one (m n : Nat) : extendLeft n (1 : Equiv.Perm (Fin m)) = 1 := by
  apply Equiv.ext
  intro k
  induction k using Fin.addCases with
  | left i => exact extendLeft_left 1 i
  | right i => exact extendLeft_right 1 i

theorem extendLeft_mul {m n : Nat} (σ τ : Equiv.Perm (Fin m)) :
    extendLeft n (σ * τ) = extendLeft n σ * extendLeft n τ := by
  apply Equiv.ext
  intro k
  induction k using Fin.addCases with
  | left i => simp only [Equiv.Perm.mul_apply, extendLeft_left]
  | right i => simp only [Equiv.Perm.mul_apply, extendLeft_right]

theorem extendLeft_swap {m n : Nat} (i j : Fin m) :
    extendLeft n (Permutations.swap i j) =
      Permutations.swap (Fin.castAdd n i) (Fin.castAdd n j) := by
  apply Equiv.ext
  intro k
  induction k using Fin.addCases with
  | left k =>
    rw [extendLeft_left]
    by_cases hki : k = i
    · subst k
      rw [Permutations.swap_apply_left, Permutations.swap_apply_left]
    · by_cases hkj : k = j
      · subst k
        rw [Permutations.swap_apply_right, Permutations.swap_apply_right]
      · have hi : Fin.castAdd n k ≠ Fin.castAdd n i := by
          intro h
          exact hki (Fin.ext (congrArg (fun z : Fin (m + n) => z.val) h))
        have hj : Fin.castAdd n k ≠ Fin.castAdd n j := by
          intro h
          exact hkj (Fin.ext (congrArg (fun z : Fin (m + n) => z.val) h))
        rw [Permutations.swap_apply_of_ne_of_ne hki hkj,
          Permutations.swap_apply_of_ne_of_ne hi hj]
  | right k =>
    rw [extendLeft_right, Permutations.swap_apply_of_ne_of_ne
      (Ne.symm (castAdd_ne_natAdd i k)) (Ne.symm (castAdd_ne_natAdd j k))]

variable {R : Type*} [Field R]

/-- Extension by the identity preserves the explicitly constructed sign. -/
theorem sign_extendLeft {m : Nat} (n : Nat) (σ : Equiv.Perm (Fin m)) :
    PermutationSign.sign (R := R) (extendLeft n σ) = PermutationSign.sign σ := by
  apply Symmetrization.permutation_induction
    (fun τ => PermutationSign.sign (R := R) (extendLeft n τ) = PermutationSign.sign τ) ?_ ?_
    (Permutations.mem_finPermList m σ)
  · rw [extendLeft_one, PermutationSign.sign_one, PermutationSign.sign_one]
  · intro i j τ hτ
    rw [extendLeft_mul, PermutationSign.sign_mul, PermutationSign.sign_mul,
      extendLeft_swap, hτ]
    by_cases hij : i = j
    · subst j
      rw [Symmetrization.swap_self, Symmetrization.swap_self,
        PermutationSign.sign_one, PermutationSign.sign_one]
    · have hcast : Fin.castAdd n i ≠ Fin.castAdd n j := by
        intro h
        exact hij (Fin.ext (congrArg (fun z : Fin (m + n) => z.val) h))
      rw [PermutationSign.sign_swap i j hij, PermutationSign.sign_swap _ _ hcast]

variable {V : Type*} [AddCommGroup V] [Module R V]

local instance assocDirectInv : Inv R := DivisionRing.toDivInvMonoid.toInv

/-- Reindexing the first tensor factor extends to reindexing all arguments. -/
theorem tensor_reindex_left {m n : Nat} (σ : Equiv.Perm (Fin m))
    (a : MultilinearMap R (fun _ : Fin m => V) R) (b : MultilinearMap R (fun _ : Fin n => V) R) :
    tensor (Symmetrization.reindex σ a) b =
      Symmetrization.reindex (extendLeft n σ) (tensor a b) := by
  apply MultilinearMap.ext
  intro v
  rw [tensor_apply, Symmetrization.reindex_apply, Symmetrization.reindex_apply, tensor_apply]
  have hl : leftArgs (v ∘ extendLeft n σ) = leftArgs v ∘ σ := by
    funext i
    exact congrArg v (extendLeft_left σ i)
  have hr : rightArgs (v ∘ extendLeft n σ) = rightArgs v := by
    funext i
    exact congrArg v (extendLeft_right σ i)
  rw [hl, hr]

/-- A fixed second factor followed by alternation is an actual linear map. -/
def tensorAlternatizeLeft {m n : Nat} (b : MultilinearMap R (fun _ : Fin n => V) R) :
    (MultilinearMap R (fun _ : Fin m => V) R) →ₗ[R] (MultilinearMap R (fun _ : Fin (m + n) => V) R) where
  toFun a := Alternation.alternatize (tensor a b)
  map_add' a a' := by rw [tensor_add_left, Alternation.alternatize_add]
  map_smul' c a := by rw [tensor_smul_left, Alternation.alternatize_smul, RingHom.id_apply]

theorem tensorAlternatizeLeft_reindex {m n : Nat} (σ : Equiv.Perm (Fin m))
    (a : MultilinearMap R (fun _ : Fin m => V) R) (b : MultilinearMap R (fun _ : Fin n => V) R) :
    tensorAlternatizeLeft b (Symmetrization.reindex σ a) =
      PermutationSign.sign (R := R) σ • tensorAlternatizeLeft b a := by
  change Alternation.alternatize (tensor (Symmetrization.reindex σ a) b) = _
  rw [tensor_reindex_left, alternatize_reindex, sign_extendLeft]
  rfl

/-- A linear map commutes with the sum of an explicitly supplied list. -/
theorem linearMap_list_sum {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (f : A →ₗ[R] B) (l : List A) :
    f l.sum = (l.map f).sum := by
  induction l with
  | nil => exact f.map_zero
  | cons a l ih => rw [List.sum_cons, f.map_add, List.map_cons, List.sum_cons, ih]

/-- Tensor associativity with its exact finite-degree transport. -/
theorem tensor_assoc {l m n : Nat} (a : MultilinearMap R (fun _ : Fin l => V) R)
    (b : MultilinearMap R (fun _ : Fin m => V) R) (c : MultilinearMap R (fun _ : Fin n => V) R) :
    regradeMultilinear (Nat.add_assoc l m n) (tensor (tensor a b) c) = tensor a (tensor b c) := by
  apply MultilinearMap.ext
  intro v
  rw [regradeMultilinear_apply, tensor_apply, tensor_apply, tensor_apply, tensor_apply]
  have ha : leftArgs (leftArgs (fun i => v (Fin.cast (Nat.add_assoc l m n) i))) =
      leftArgs v := by
    funext i
    rfl
  have hb : rightArgs (leftArgs (fun i => v (Fin.cast (Nat.add_assoc l m n) i))) =
      leftArgs (rightArgs v) := by
    funext i
    rfl
  have hc : rightArgs (fun i => v (Fin.cast (Nat.add_assoc l m n) i)) =
      rightArgs (rightArgs v) := by
    funext i
    apply congrArg v
    apply Fin.ext
    exact Nat.add_assoc l m i.val
  rw [ha, hb, hc, mul_assoc]

variable [CharZero R]

/-- Partial alternation in the first factor is absorbed by full alternation. -/
theorem alternatize_tensor_alternatize_left {m n : Nat}
    (a : MultilinearMap R (fun _ : Fin m => V) R) (b : MultilinearMap R (fun _ : Fin n => V) R) :
    Alternation.alternatize (tensor (Alternation.alternatize a) b) =
      Alternation.alternatize (tensor a b) := by
  let f := tensorAlternatizeLeft (m := m) b
  change f ((m.factorial : R)⁻¹ • ((Permutations.finPermList m).map fun σ =>
    PermutationSign.sign (R := R) σ • Symmetrization.reindex σ a).sum) = f a
  rw [f.map_smul, linearMap_list_sum, List.map_map]
  simp only [Function.comp_def]
  have he : (Permutations.finPermList m).map (fun σ =>
      f (PermutationSign.sign (R := R) σ • Symmetrization.reindex σ a)) =
      (Permutations.finPermList m).map (fun _ => f a) := by
    apply List.map_congr_left
    intro σ _
    rw [f.map_smul]
    change PermutationSign.sign (R := R) σ •
      tensorAlternatizeLeft b (Symmetrization.reindex σ a) = f a
    rw [tensorAlternatizeLeft_reindex, ← mul_smul, PermutationSign.sign_square, one_smul]
  rw [he, Symmetrization.list_sum_const, Permutations.length_finPermList,
    Symmetrization.factorial_cancel]

omit [CharZero R] in
/-- Swapping raw tensor factors after alternation contributes the proved block sign. -/
theorem alternatize_tensor_switch {m n : Nat} (a : MultilinearMap R (fun _ : Fin m => V) R)
    (b : MultilinearMap R (fun _ : Fin n => V) R) :
    regradeMultilinear (Nat.add_comm n m) (Alternation.alternatize (tensor b a)) =
      PermutationSign.sign (R := R) (blockRotation m n) • Alternation.alternatize (tensor a b) := by
  rw [regradeMultilinear_alternatize, ← tensor_blockRotation, alternatize_reindex]

/-- Partial alternation in the second factor is absorbed by full alternation. -/
theorem alternatize_tensor_alternatize_right {m n : Nat}
    (a : MultilinearMap R (fun _ : Fin m => V) R) (b : MultilinearMap R (fun _ : Fin n => V) R) :
    Alternation.alternatize (tensor a (Alternation.alternatize b)) =
      Alternation.alternatize (tensor a b) := by
  have h₁ := alternatize_tensor_switch a (Alternation.alternatize b)
  rw [alternatize_tensor_alternatize_left] at h₁
  have h₂ := alternatize_tensor_switch a b
  have he := h₁.symm.trans h₂
  have hh := congrArg (fun x : MultilinearMap R (fun _ : Fin (m + n) => V) R =>
    PermutationSign.sign (R := R) (blockRotation m n) • x) he
  simpa only [← mul_smul, PermutationSign.sign_square, one_smul] using hh


omit [CharZero R] in
/-- Inverse multiplication with explicit nonzero hypotheses, avoiding the
native DivisionMonoid instance's classical zero case split. -/
theorem inverse_mul_of_ne_zero (a b : R) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have hab : a * b ≠ 0 := by
    intro h
    have hh := congrArg (fun x : R => a⁻¹ * x) h
    rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul, mul_zero] at hh
    exact hb hh
  have hc : (a * b) * (a⁻¹ * b⁻¹) = 1 := by
    rw [mul_mul_mul_comm, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, one_mul]
  calc
    (a * b)⁻¹ = (a * b)⁻¹ * 1 := (mul_one _).symm
    _ = (a * b)⁻¹ * ((a * b) * (a⁻¹ * b⁻¹)) := congrArg _ hc.symm
    _ = a⁻¹ * b⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ hab, one_mul]

/-- The two factorial normalizations in a triple exterior product agree. -/
theorem coefficient_assoc (l m n : Nat) :
    coefficient (R := R) (l + m) n * coefficient l m =
      coefficient l (m + n) * coefficient m n := by
  have hl : (l.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hm : (m.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hn : (n.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hlm : ((l + m).factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l + m))
  have hmn : ((m + n).factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + n))
  unfold coefficient
  rw [Nat.add_assoc l m n,
    inverse_mul_of_ne_zero _ _ hlm hn, inverse_mul_of_ne_zero _ _ hl hm,
    inverse_mul_of_ne_zero _ _ hl hmn, inverse_mul_of_ne_zero _ _ hm hn]
  calc
    ((l + (m + n)).factorial : R) * (((l + m).factorial : R)⁻¹ * (n.factorial : R)⁻¹) *
        (((l + m).factorial : R) * ((l.factorial : R)⁻¹ * (m.factorial : R)⁻¹)) =
      ((l + (m + n)).factorial : R) *
        (((l + m).factorial : R)⁻¹ * ((l + m).factorial : R)) *
        ((l.factorial : R)⁻¹ * (m.factorial : R)⁻¹ * (n.factorial : R)⁻¹) := by ac_rfl
    _ = ((l + (m + n)).factorial : R) *
        ((l.factorial : R)⁻¹ * (m.factorial : R)⁻¹ * (n.factorial : R)⁻¹) := by
      rw [inv_mul_cancel₀ hlm, mul_one]
    _ = ((l + (m + n)).factorial : R) *
        (((m + n).factorial : R)⁻¹ * ((m + n).factorial : R)) *
        ((l.factorial : R)⁻¹ * (m.factorial : R)⁻¹ * (n.factorial : R)⁻¹) := by
      rw [inv_mul_cancel₀ hmn, mul_one]
    _ = _ := by ac_rfl

/-- Associativity of exterior multiplication in all finite degrees, with
explicit transport between the two parenthesizations of the total degree. -/
theorem wedge_assoc {l m n : Nat} (a : V [⋀^Fin l]→ₗ[R] R)
    (b : V [⋀^Fin m]→ₗ[R] R) (c : V [⋀^Fin n]→ₗ[R] R) :
    regrade (Nat.add_assoc l m n) (wedge (wedge a b) c) = wedge a (wedge b c) := by
  have hL : (wedge (wedge a b) c).toMultilinearMap =
      (coefficient (R := R) (l + m) n * coefficient l m) •
        Alternation.alternatize (tensor (tensor a.toMultilinearMap b.toMultilinearMap) c.toMultilinearMap) := by
    change coefficient (l + m) n • Alternation.alternatize
      (tensor (coefficient l m • Alternation.alternatize
        (tensor a.toMultilinearMap b.toMultilinearMap)) c.toMultilinearMap) = _
    rw [tensor_smul_left, Alternation.alternatize_smul,
      alternatize_tensor_alternatize_left, smul_smul]
  have hR : (wedge a (wedge b c)).toMultilinearMap =
      (coefficient (R := R) l (m + n) * coefficient m n) •
        Alternation.alternatize (tensor a.toMultilinearMap (tensor b.toMultilinearMap c.toMultilinearMap)) := by
    change coefficient l (m + n) • Alternation.alternatize
      (tensor a.toMultilinearMap (coefficient m n • Alternation.alternatize
        (tensor b.toMultilinearMap c.toMultilinearMap))) = _
    rw [tensor_smul_right, Alternation.alternatize_smul,
      alternatize_tensor_alternatize_right, smul_smul]
  have ht : regradeMultilinear (Nat.add_assoc l m n) (wedge (wedge a b) c).toMultilinearMap =
      (wedge a (wedge b c)).toMultilinearMap := by
    rw [hL, hR, regradeMultilinear_smul, regradeMultilinear_alternatize,
      tensor_assoc, coefficient_assoc]
  apply AlternatingMap.ext
  intro v
  rw [regrade_apply]
  have hv := congrArg (fun x : MultilinearMap R (fun _ : Fin (l + (m + n)) => V) R => x v) ht
  rw [regradeMultilinear_apply] at hv
  exact hv

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart42

/-! Part 43: Lee.LinearAlgebra.ChoiceFreeExteriorCovectors
Source SHA256: 847099a1c3e61ff5f31daf6a6c97020ee8ff859862a4f40af0424b8995213a4d
-/
section LeeChoiceFreePart43




/-!
# Actual iterated exterior products of covectors

The product is recursively the previously constructed exterior multiplication,
including the empty product. Its evaluation is the complete signed permutation
formula, proved from absorption of partial alternation. No vector-space basis,
finite-dimensionality, or determinant identity is assumed.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Exterior

open Function

variable {R V U : Type*} [Field R]
  [AddCommGroup V] [Module R V] [AddCommGroup U] [Module R U]

local instance covectorDirectInv : Inv R := DivisionRing.toDivInvMonoid.toInv

/-- A covector as a native degree-one alternating map. -/
def ofCovector (f : V →ₗ[R] R) : V [⋀^Fin 1]→ₗ[R] R where
  toFun v := f (v 0)
  map_update_add' v i x y := by
    have hi : i = 0 := Fin.eq_zero i
    subst i
    simp only [update_self, f.map_add]
  map_update_smul' v i c x := by
    have hi : i = 0 := Fin.eq_zero i
    subst i
    simp only [update_self, f.map_smul]
  map_eq_zero_of_eq' _ i j _ hij := False.elim (hij (Subsingleton.elim i j))

@[simp] theorem ofCovector_apply (f : V →ₗ[R] R) (v : Fin 1 → V) :
    ofCovector f v = f (v 0) := rfl

theorem ofCovector_add (f g : V →ₗ[R] R) :
    ofCovector (f + g) = ofCovector f + ofCovector g := by
  apply AlternatingMap.ext
  intro v
  rfl

theorem ofCovector_smul (c : R) (f : V →ₗ[R] R) :
    ofCovector (c • f) = c • ofCovector f := by
  apply AlternatingMap.ext
  intro v
  rfl

theorem ofCovector_zero : ofCovector (0 : V →ₗ[R] R) = 0 := by
  apply AlternatingMap.ext
  intro v
  rfl

/-- The degree-one inclusion as an actual linear map. -/
def ofCovectorLinear : (V →ₗ[R] R) →ₗ[R] (V [⋀^Fin 1]→ₗ[R] R) where
  toFun := ofCovector
  map_add' := ofCovector_add
  map_smul' := ofCovector_smul

theorem ofCovector_injective : Injective (ofCovector (R := R) (V := V)) := by
  intro f g h
  apply LinearMap.ext
  intro v
  exact congrArg (fun a : V [⋀^Fin 1]→ₗ[R] R => a (fun _ => v)) h

theorem pullback_ofCovector (f : V →ₗ[R] R) (F : U →ₗ[R] V) :
    pullback (ofCovector f) F = ofCovector (f.comp F) := by
  apply AlternatingMap.ext
  intro v
  rfl

/-- The ordered finite product, appending its last factor at each step. -/
def finProduct {n : Nat} : (Fin n → R) → R :=
  Nat.rec (motive := fun k => (Fin k → R) → R) (fun _ => 1)
    (fun k previous f => previous (fun i : Fin k => f i.castSucc) * f (Fin.last k)) n

@[simp] theorem finProduct_zero (f : Fin 0 → R) : finProduct f = 1 := rfl

@[simp] theorem finProduct_succ {n : Nat} (f : Fin (n + 1) → R) :
    finProduct f = finProduct (fun i : Fin n => f i.castSucc) * f (Fin.last n) := rfl

/-- The actual block tensor of a finite family of covectors. -/
def tensorCovectors (n : Nat) : (Fin n → V →ₗ[R] R) → (MultilinearMap R (fun _ : Fin n => V) R) :=
  Nat.rec (motive := fun k => (Fin k → V →ₗ[R] R) → (MultilinearMap R (fun _ : Fin k => V) R))
    (fun _ => (scalar 1).toMultilinearMap)
    (fun k previous f => tensor (previous (fun i => f i.castSucc))
      (ofCovector (f (Fin.last k))).toMultilinearMap) n

@[simp] theorem tensorCovectors_succ {n : Nat} (f : Fin (n + 1) → V →ₗ[R] R) :
    tensorCovectors (n + 1) f = tensor (tensorCovectors n (fun i => f i.castSucc))
      (ofCovector (f (Fin.last n))).toMultilinearMap := rfl

theorem tensorCovectors_apply (n : Nat) (f : Fin n → V →ₗ[R] R) (v : Fin n → V) :
    tensorCovectors n f v = finProduct (fun i => f i (v i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tensorCovectors_succ, tensor_apply, ih]
    rfl

theorem pullback_tensorCovectors (n : Nat) (f : Fin n → V →ₗ[R] R) (F : U →ₗ[R] V) :
    Symmetrization.pullback (tensorCovectors n f) F =
      tensorCovectors n (fun i => (f i).comp F) := by
  apply MultilinearMap.ext
  intro v
  rw [Symmetrization.pullback_apply, tensorCovectors_apply, tensorCovectors_apply]
  rfl

variable [CharZero R]

/-- Iterated exterior multiplication, with the scalar one as the empty product. -/
def wedgeCovectors (n : Nat) : (Fin n → V →ₗ[R] R) → (V [⋀^Fin n]→ₗ[R] R) :=
  Nat.rec (motive := fun k => (Fin k → V →ₗ[R] R) → (V [⋀^Fin k]→ₗ[R] R))
    (fun _ => scalar 1)
    (fun k previous f => wedge (previous (fun i => f i.castSucc))
      (ofCovector (f (Fin.last k)))) n

@[simp] theorem wedgeCovectors_zero (f : Fin 0 → V →ₗ[R] R) :
    wedgeCovectors 0 f = scalar 1 := rfl

@[simp] theorem wedgeCovectors_succ {n : Nat} (f : Fin (n + 1) → V →ₗ[R] R) :
    wedgeCovectors (n + 1) f = wedge (wedgeCovectors n (fun i => f i.castSucc))
      (ofCovector (f (Fin.last n))) := rfl

theorem coefficient_succ_factorial (n : Nat) :
    coefficient (R := R) n 1 * (n.factorial : R) = ((n + 1).factorial : R) := by
  unfold coefficient
  rw [Nat.factorial_one, Nat.cast_one, mul_one, mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), mul_one]

/-- Iterated exterior multiplication equals the unnormalized alternation of
the actual covector tensor. The proof uses the already proved absorption law. -/
theorem wedgeCovectors_toMultilinear (n : Nat) (f : Fin n → V →ₗ[R] R) :
    (wedgeCovectors n f).toMultilinearMap =
      (n.factorial : R) • Alternation.alternatize (tensorCovectors n f) := by
  induction n with
  | zero =>
    change (scalar (V := V) (1 : R)).toMultilinearMap =
      (Nat.factorial 0 : R) • Alternation.alternatize (scalar (V := V) (1 : R)).toMultilinearMap
    rw [Alternation.alternatize_of_isAlternating _ (scalar (V := V) (1 : R)).map_eq_zero_of_eq',
      Nat.factorial_zero, Nat.cast_one, one_smul]
  | succ n ih =>
    change coefficient n 1 • Alternation.alternatize
      (tensor (wedgeCovectors n (fun i => f i.castSucc)).toMultilinearMap
        (ofCovector (f (Fin.last n))).toMultilinearMap) = _
    rw [ih, tensor_smul_left, Alternation.alternatize_smul,
      alternatize_tensor_alternatize_left, ← mul_smul, coefficient_succ_factorial]
    rfl

/-- Full signed permutation evaluation of the actual iterated wedge. -/
theorem wedgeCovectors_apply (n : Nat) (f : Fin n → V →ₗ[R] R) (v : Fin n → V) :
    wedgeCovectors n f v = ((Permutations.finPermList n).map fun σ =>
      PermutationSign.sign (R := R) σ * finProduct (fun i => f i (v (σ i)))).sum := by
  change (wedgeCovectors n f).toMultilinearMap v = _
  rw [wedgeCovectors_toMultilinear]
  change (n.factorial : R) * Alternation.alternatize (tensorCovectors n f) v = _
  rw [Alternation.alternatize_apply]
  simp only [smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]
  apply congrArg List.sum
  apply List.map_congr_left
  intro σ _
  rw [tensorCovectors_apply]
  rfl

/-- The Leibniz determinant, using only the certified finite permutation list
and sign. This definition does not invoke Mathlib's native determinant. -/
def signedDeterminant {n : Nat} (A : Fin n → Fin n → R) : R :=
  ((Permutations.finPermList n).map fun σ =>
    PermutationSign.sign (R := R) σ * finProduct (fun i => A i (σ i))).sum

/-- Determinant evaluation of the actual iterated wedge of covectors. -/
theorem wedgeCovectors_eq_signedDeterminant (n : Nat)
    (f : Fin n → V →ₗ[R] R) (v : Fin n → V) :
    wedgeCovectors n f v = signedDeterminant (fun i j => f i (v j)) :=
  wedgeCovectors_apply n f v

theorem pullback_wedgeCovectors (n : Nat) (f : Fin n → V →ₗ[R] R) (F : U →ₗ[R] V) :
    pullback (wedgeCovectors n f) F = wedgeCovectors n (fun i => (f i).comp F) := by
  induction n with
  | zero =>
    apply AlternatingMap.ext
    intro v
    rfl
  | succ n ih =>
    rw [wedgeCovectors_succ, pullback_wedge, ih, pullback_ofCovector]
    rfl

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart43

/-! Part 44: Lee.LinearAlgebra.ChoiceFreeExteriorDeterminant
Source SHA256: 9840c108bac25d8c843cad911c4ee72faf13e1334946484652c31af3cd2a1c4c
-/
section LeeChoiceFreePart44




/-!
# Choice-free finite determinant identities

The certified Leibniz formula is invariant under transpose and has the usual
permutation and alternating-column laws. All products and sums use actual
finite lists. This file does not use native `Matrix.det`.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Exterior

open Function

variable {R : Type*} [Field R]

theorem finProduct_eq_list_prod {n : Nat} (f : Fin n → R) :
    finProduct f = ((List.finRange n).map f).prod := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finProduct_succ, ih, List.finRange_succ_last, List.map_append,
      List.prod_append, List.map_map, List.map_singleton, List.prod_singleton]
    rfl

theorem finProduct_reindex {n : Nat} (σ : Equiv.Perm (Fin n)) (f : Fin n → R) :
    finProduct (fun i => f (σ i)) = finProduct f := by
  rw [finProduct_eq_list_prod, finProduct_eq_list_prod]
  exact PermutationSign.prod_reindex (List.finRange n) (Lee.ChoiceFree.Permutations.finRangeDistinct n)
    (fun i => List.mem_finRange i) σ f

theorem finProduct_mul {n : Nat} (f g : Fin n → R) :
    finProduct (fun i => f i * g i) = finProduct f * finProduct g := by
  rw [finProduct_eq_list_prod, finProduct_eq_list_prod, finProduct_eq_list_prod]
  exact PermutationSign.list_prod_mul (List.finRange n) f g

theorem finProduct_one (n : Nat) : finProduct (fun _ : Fin n => (1 : R)) = 1 := by
  rw [finProduct_eq_list_prod]
  exact PermutationSign.list_prod_one (List.finRange n)

/-- Inversion as an actual equivalence of the finite permutation type. -/
def inversePermutation (n : Nat) : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) where
  toFun := Equiv.symm
  invFun := Equiv.symm
  left_inv _ := rfl
  right_inv _ := rfl

/-- Transposing the matrix preserves the certified signed determinant. -/
theorem signedDeterminant_transpose {n : Nat} (A : Fin n → Fin n → R) :
    signedDeterminant (fun i j => A j i) = signedDeterminant A := by
  let term : Equiv.Perm (Fin n) → R := fun σ =>
    PermutationSign.sign (R := R) σ * finProduct (fun i => A i (σ i))
  have he (σ : Equiv.Perm (Fin n)) :
      PermutationSign.sign (R := R) σ * finProduct (fun i => A (σ i) i) =
        term (inversePermutation n σ) := by
    change PermutationSign.sign (R := R) σ * finProduct (fun i => A (σ i) i) =
      PermutationSign.sign (R := R) σ.symm * finProduct (fun i => A i (σ.symm i))
    rw [PermutationSign.sign_inverse]
    congr 1
    have h := finProduct_reindex σ (fun i => A i (σ.symm i))
    simpa only [Equiv.symm_apply_apply] using h
  unfold signedDeterminant
  have hm : (Permutations.finPermList n).map
      (fun σ => PermutationSign.sign (R := R) σ * finProduct (fun i => A (σ i) i)) =
      (Permutations.finPermList n).map (fun σ => term (inversePermutation n σ)) := by
    apply List.map_congr_left
    intro σ _
    exact he σ
  rw [hm, Symmetrization.sum_reindex (Permutations.finPermList n)
    (Permutations.nodup_finPermList n) (Permutations.mem_finPermList n)
    (inversePermutation n) term]

/-- Coordinate evaluation as an actual linear covector. -/
def coordinateCovector (n : Nat) (i : Fin n) : (Fin n → R) →ₗ[R] R where
  toFun v := v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coordinateCovector_apply {n : Nat} (i : Fin n) (v : Fin n → R) :
    coordinateCovector n i v = v i := rfl

variable [CharZero R]

/-- The determinant as a native alternating map of its columns. -/
def determinantAlternating (n : Nat) : (Fin n → R) [⋀^Fin n]→ₗ[R] R :=
  wedgeCovectors n (coordinateCovector n)

theorem determinantAlternating_apply {n : Nat} (v : Fin n → Fin n → R) :
    determinantAlternating n v = signedDeterminant (fun i j => v j i) := by
  exact wedgeCovectors_eq_signedDeterminant n (coordinateCovector (R := R) n) v

theorem signedDeterminant_eq_alternating {n : Nat} (A : Fin n → Fin n → R) :
    signedDeterminant A = determinantAlternating n (fun j i => A i j) :=
  (determinantAlternating_apply (fun j i => A i j)).symm

/-- Equal distinct columns force the actual signed determinant to vanish. -/
theorem signedDeterminant_eq_zero_of_columns_eq {n : Nat}
    (A : Fin n → Fin n → R) (j k : Fin n) (hjk : j ≠ k)
    (h : ∀ i, A i j = A i k) : signedDeterminant A = 0 := by
  rw [signedDeterminant_eq_alternating]
  exact (determinantAlternating n).map_eq_zero_of_eq' _ j k (funext h) hjk

/-- Equal distinct rows force the actual signed determinant to vanish. -/
theorem signedDeterminant_eq_zero_of_rows_eq {n : Nat}
    (A : Fin n → Fin n → R) (j k : Fin n) (hjk : j ≠ k)
    (h : ∀ i, A j i = A k i) : signedDeterminant A = 0 := by
  rw [← signedDeterminant_transpose A]
  exact signedDeterminant_eq_zero_of_columns_eq _ j k hjk h

/-- The permutation rule in the columns, for the explicit constructed sign. -/
theorem signedDeterminant_permute_columns {n : Nat} (A : Fin n → Fin n → R)
    (σ : Equiv.Perm (Fin n)) :
    signedDeterminant (fun i j => A i (σ j)) =
      PermutationSign.sign (R := R) σ * signedDeterminant A := by
  rw [signedDeterminant_eq_alternating, signedDeterminant_eq_alternating]
  exact Alternation.map_perm_of_isAlternating (determinantAlternating (R := R) n).toMultilinearMap
    (determinantAlternating (R := R) n).map_eq_zero_of_eq' σ (fun j i => A i j)

theorem signedDeterminant_permute_rows {n : Nat} (A : Fin n → Fin n → R)
    (σ : Equiv.Perm (Fin n)) :
    signedDeterminant (fun i j => A (σ i) j) =
      PermutationSign.sign (R := R) σ * signedDeterminant A := by
  rw [← signedDeterminant_transpose (fun i j => A (σ i) j)]
  have h := signedDeterminant_permute_columns (fun i j => A j i) σ
  rw [signedDeterminant_transpose A] at h
  exact h

/-- The book's alternative row/column orientation of the determinant formula. -/
theorem wedgeCovectors_eq_signedDeterminant_transpose
    {V : Type*} [AddCommGroup V] [Module R V]
    (n : Nat) (f : Fin n → V →ₗ[R] R) (v : Fin n → V) :
    wedgeCovectors n f v = signedDeterminant (fun i j => f j (v i)) := by
  rw [signedDeterminant_transpose, wedgeCovectors_eq_signedDeterminant]

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart44

/-! Part 45: Lee.LinearAlgebra.ChoiceFreeExteriorDeterminantLaws
Source SHA256: d08042918800bd6fe757cc6aebb1a4be93f77138ca0b061edd08080186d13dd2
-/
section LeeChoiceFreePart45




/-!
# Normalization and linear-column laws for the explicit determinant

Finite equality tests are used only on the finite index type. The proof of
normalization selects a moved index by an explicit finite induction, and the
sum argument requires no decidable equality on the permutation type.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Exterior

open Function

variable {R : Type*} [Field R]

theorem list_sum_zero_of_values {A M : Type*} [AddCommMonoid M]
    (l : List A) (f : A → M) (h : ∀ a ∈ l, f a = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, h a (List.mem_cons_self ..), zero_add]
    exact ih fun b hb => h b (List.mem_cons_of_mem a hb)

/-- A sum with one potentially nonzero term; no equality decision on `A` is needed. -/
theorem list_sum_single_no_decision {A M : Type*} [AddCommMonoid M]
    (l : List A) (hl : l.Nodup) (a : A) (ha : a ∈ l) (f : A → M)
    (hf : ∀ b ∈ l, b ≠ a → f b = 0) : (l.map f).sum = f a := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil ha)
  | cons b l ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with hab | hal
    · subst b
      have htail : (l.map f).sum = 0 := list_sum_zero_of_values l f (by
        intro c hc
        apply hf c (List.mem_cons_of_mem a hc)
        intro he
        exact (List.nodup_cons.mp hl).1 (he ▸ hc))
      rw [htail, add_zero]
    · have hba : b ≠ a := fun he => (List.nodup_cons.mp hl).1 (he ▸ hal)
      rw [hf b (List.mem_cons_self ..) hba, zero_add]
      exact ih hl.of_cons hal (fun c hc => hf c (List.mem_cons_of_mem b hc))

theorem finProduct_zero_of_eq_zero {n : Nat} (f : Fin n → R)
    (i : Fin n) (hi : f i = 0) : finProduct f = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.lastCases with
    | last => rw [finProduct_succ, hi, mul_zero]
    | cast i => rw [finProduct_succ, ih (fun j => f j.castSucc) i hi, zero_mul]

/-- Finite comparison gives equality or an actual differing coordinate. -/
theorem fin_functions_eq_or_exists_ne {A : Type*} [DecidableEq A]
    {n : Nat} (f g : Fin n → A) : f = g ∨ ∃ i, f i ≠ g i := by
  induction n with
  | zero =>
    left
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rcases ih (fun i => f i.castSucc) (fun i => g i.castSucc) with he | ⟨i, hi⟩
    · by_cases hlast : f (Fin.last n) = g (Fin.last n)
      · left
        funext i
        exact Fin.lastCases hlast (fun j => congrFun he j) i
      · exact Or.inr ⟨Fin.last n, hlast⟩
    · exact Or.inr ⟨i.castSucc, hi⟩

theorem exists_moved_index {n : Nat} (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ 1) :
    ∃ i, σ i ≠ i := by
  rcases fin_functions_eq_or_exists_ne (fun i => σ i) (fun i => i) with h | h
  · exact False.elim (hσ (Equiv.ext (congrFun h)))
  · exact h

/-- Diagonal normalization is proved from the actual full signed sum. -/
theorem signedDeterminant_diagonal {n : Nat} (d : Fin n → R) :
    signedDeterminant (fun i j => if i = j then d i else 0) = finProduct d := by
  let term : Equiv.Perm (Fin n) → R := fun σ =>
    PermutationSign.sign (R := R) σ * finProduct (fun i => if i = σ i then d i else 0)
  have hs : ((Permutations.finPermList n).map term).sum = term 1 :=
    list_sum_single_no_decision (Permutations.finPermList n)
      (Permutations.nodup_finPermList n) 1 (Permutations.mem_finPermList n 1) term (by
        intro σ _ hσ
        obtain ⟨i, hi⟩ := exists_moved_index σ hσ
        have hz : finProduct (fun j => if j = σ j then d j else 0) = 0 :=
          finProduct_zero_of_eq_zero _ i (if_neg (Ne.symm hi))
        change PermutationSign.sign (R := R) σ * _ = 0
        rw [hz, mul_zero])
  change ((Permutations.finPermList n).map term).sum = finProduct d
  rw [hs]
  change PermutationSign.sign (R := R) (1 : Equiv.Perm (Fin n)) *
    finProduct (fun i => if i = i then d i else 0) = finProduct d
  rw [PermutationSign.sign_one, one_mul]
  apply congrArg finProduct
  funext i
  exact if_pos rfl

theorem signedDeterminant_identity (n : Nat) :
    signedDeterminant (fun i j : Fin n => if i = j then (1 : R) else 0) = 1 := by
  rw [signedDeterminant_diagonal, finProduct_one]

/-- Replacing one column with an actual vector. -/
def replaceColumn {n : Nat} (A : Fin n → Fin n → R) (j : Fin n) (v : Fin n → R) :
    Fin n → Fin n → R := fun i k => update (fun k i => A i k) j v k i

omit [Field R] in
theorem replaceColumn_at {n : Nat} (A : Fin n → Fin n → R)
    (j : Fin n) (v : Fin n → R) (i : Fin n) : replaceColumn A j v i j = v i := by
  exact congrArg (fun w : Fin n → R => w i) (update_self j v (fun k i => A i k))

omit [Field R] in
theorem replaceColumn_other {n : Nat} (A : Fin n → Fin n → R)
    (j k : Fin n) (hkj : k ≠ j) (v : Fin n → R) (i : Fin n) :
    replaceColumn A j v i k = A i k := by
  exact congrArg (fun w : Fin n → R => w i) (update_of_ne hkj v (fun k i => A i k))

variable [CharZero R]

theorem signedDeterminant_column_add {n : Nat} (A : Fin n → Fin n → R)
    (j : Fin n) (v w : Fin n → R) :
    signedDeterminant (replaceColumn A j (v + w)) =
      signedDeterminant (replaceColumn A j v) + signedDeterminant (replaceColumn A j w) := by
  rw [signedDeterminant_eq_alternating, signedDeterminant_eq_alternating,
    signedDeterminant_eq_alternating]
  exact (determinantAlternating n).map_update_add (fun j i => A i j) j v w

theorem signedDeterminant_column_smul {n : Nat} (A : Fin n → Fin n → R)
    (j : Fin n) (c : R) (v : Fin n → R) :
    signedDeterminant (replaceColumn A j (c • v)) =
      c * signedDeterminant (replaceColumn A j v) := by
  rw [signedDeterminant_eq_alternating, signedDeterminant_eq_alternating]
  exact (determinantAlternating n).map_update_smul (fun j i => A i j) j c v

theorem signedDeterminant_column_zero {n : Nat} (A : Fin n → Fin n → R)
    (j : Fin n) : signedDeterminant (replaceColumn A j 0) = 0 := by
  have h := signedDeterminant_column_smul A j (0 : R) (0 : Fin n → R)
  simpa only [zero_smul, zero_mul] using h

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart45

/-! Part 46: Lee.LinearAlgebra.ChoiceFreeFiniteCoordinates
Source SHA256: f4d61883ce46fe92c2d3e515354b145a8e5031c5255ab0228202bb4a805cc7b7
-/
section LeeChoiceFreePart46





/-!
# Explicit finite coordinates, multilinear expansion, and dimension vanishing

The coordinate system is an actual linear equivalence with `Fin n → R`.
All sums are finite list sums. No basis is selected from a dimension or
finite-dimensionality assertion. The results below work over semirings and
modules, without characteristic-zero, excluded-middle, or choice hypotheses.
-/

@[expose] public section
set_option autoImplicit false

namespace Lee.ChoiceFree.FiniteCoordinates

open Function

universe u v w

variable {R : Type u} {V : Type v} {W : Type w}
  [Semiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W]

/-- The standard coordinate vector, using the decidable finite index. -/
def standard {n : Nat} (i : Fin n) : Fin n → R :=
  fun j => if i = j then 1 else 0

/-- A finite linear combination with explicitly enumerated indices. -/
def coordinateSum {n : Nat} (e : Fin n → V) (c : Fin n → R) : V :=
  ((List.finRange n).map fun i => c i • e i).sum

theorem list_sum_apply {A B : Type*} [AddCommMonoid B]
    (l : List (A → B)) (a : A) : l.sum a = (l.map fun f => f a).sum := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    change f a + l.sum a = f a + (l.map fun g => g a).sum
    rw [ih]

theorem sum_map_zero {A M : Type*} [AddCommMonoid M]
    (l : List A) (f : A → M) (h : ∀ a ∈ l, f a = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, h a (List.mem_cons_self ..),
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), add_zero]

theorem sum_map_single {A M : Type*} [DecidableEq A] [AddCommMonoid M]
    (l : List A) (hl : l.Nodup) (j : A) (hj : j ∈ l) (f : A → M)
    (h : ∀ i ∈ l, i ≠ j → f i = 0) : (l.map f).sum = f j := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil hj)
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    by_cases haj : a = j
    · subst a
      have hz : (l.map f).sum = 0 := sum_map_zero l f (by
        intro i hi
        apply h i (List.mem_cons_of_mem _ hi)
        intro he
        exact ha (he ▸ hi))
      rw [List.map_cons, List.sum_cons, hz, add_zero]
    · have htail : j ∈ l := (List.mem_cons.mp hj).resolve_left (Ne.symm haj)
      rw [List.map_cons, List.sum_cons, h a (List.mem_cons_self ..) haj, zero_add]
      exact ih hl htail (fun i hi => h i (List.mem_cons_of_mem _ hi))

/-- Every finite coordinate vector is its explicit sum of coordinate vectors. -/
theorem coordinateSum_standard {n : Nat} (c : Fin n → R) :
    coordinateSum (standard (R := R)) c = c := by
  funext j
  change (((List.finRange n).map fun i => c i • standard (R := R) i).sum) j = c j
  rw [list_sum_apply, List.map_map]
  have hs := sum_map_single (List.finRange n) (Lee.ChoiceFree.Permutations.finRangeDistinct n)
    j (List.mem_finRange j) (fun i => (c i • standard (R := R) i) j) (by
      intro i _ hij
      simp only [Pi.smul_apply, standard, if_neg hij, smul_eq_mul, mul_zero])
  change ((List.finRange n).map fun i => (c i • standard (R := R) i) j).sum = c j
  calc
    _ = (c j • standard (R := R) j) j := hs
    _ = c j := by
      change c j * (if j = j then 1 else 0) = c j
      rw [if_pos rfl, mul_one]

theorem linear_map_list_sum {A : Type*} (F : V →ₗ[R] W) (l : List A) (g : A → V) :
    F (l.map g).sum = (l.map fun i => F (g i)).sum := by
  induction l with
  | nil => exact F.map_zero
  | cons i l ih => rw [List.map_cons, List.sum_cons, F.map_add, ih,
      List.map_cons, List.sum_cons]

/-- Basis vectors supplied by the actual inverse of a coordinate equivalence. -/
def basisVector {n : Nat} (E : V ≃ₗ[R] (Fin n → R)) (i : Fin n) : V :=
  E.symm (standard (R := R) i)

/-- The corresponding actual coordinate covector. -/
def coordinate {n : Nat} (E : V ≃ₗ[R] (Fin n → R)) (i : Fin n) : V →ₗ[R] R where
  toFun v := E v i
  map_add' v w := congrArg (fun c : Fin n → R => c i) (E.map_add v w)
  map_smul' c v := congrArg (fun d : Fin n → R => d i) (E.map_smul c v)

@[simp] theorem coordinate_apply {n : Nat} (E : V ≃ₗ[R] (Fin n → R))
    (i : Fin n) (v : V) : coordinate E i v = E v i := rfl

theorem coordinates_basisVector {n : Nat} (E : V ≃ₗ[R] (Fin n → R)) (i : Fin n) :
    E (basisVector E i) = standard (R := R) i := E.apply_symm_apply _

theorem coordinate_basisVector {n : Nat} (E : V ≃ₗ[R] (Fin n → R)) (i j : Fin n) :
    coordinate E i (basisVector E j) = if j = i then 1 else 0 := by
  change E (basisVector E j) i = _
  rw [coordinates_basisVector]
  rfl

theorem coordinateSum_basisVector {n : Nat} (E : V ≃ₗ[R] (Fin n → R)) (c : Fin n → R) :
    coordinateSum (basisVector E) c = E.symm c := by
  have h := linear_map_list_sum E.symm.toLinearMap (List.finRange n)
    (fun i => c i • standard (R := R) i)
  have he : coordinateSum (basisVector E) c =
      E.symm (coordinateSum (standard (R := R)) c) := by
    simpa only [coordinateSum, basisVector, LinearEquiv.coe_coe,
      LinearEquiv.map_smul] using h.symm
  rw [he, coordinateSum_standard]

/-- Reconstruction requires only the given inverse, not a basis selection. -/
theorem reconstruct {n : Nat} (E : V ≃ₗ[R] (Fin n → R)) (v : V) :
    coordinateSum (basisVector E) (E v) = v := by
  rw [coordinateSum_basisVector, E.symm_apply_apply]

theorem coordinateSum_basisVector_injective {n : Nat} (E : V ≃ₗ[R] (Fin n → R)) :
    Function.Injective (coordinateSum (R := R) (basisVector E)) := by
  intro c d h
  rw [coordinateSum_basisVector, coordinateSum_basisVector] at h
  exact E.symm.injective h

/-- A native multilinear map sends a zero argument to zero. This proof uses
the actual finite-index decision instead of the native classical helper. -/
theorem multilinear_update_zero {m : Nat} (a : MultilinearMap R (fun _ : Fin m => V) W)
    (v : Fin m → V) (i : Fin m) : a (update v i 0) = 0 := by
  have h := a.map_update_smul v i (0 : R) (0 : V)
  simpa only [zero_smul] using h

theorem multilinear_update_list_sum {m : Nat} {A : Type*}
    (a : MultilinearMap R (fun _ : Fin m => V) W) (v : Fin m → V) (i : Fin m)
    (l : List A) (g : A → V) :
    a (update v i (l.map g).sum) = (l.map fun j => a (update v i (g j))).sum := by
  induction l with
  | nil => exact multilinear_update_zero a v i
  | cons j l ih => rw [List.map_cons, List.sum_cons, a.map_update_add, ih,
      List.map_cons, List.sum_cons]

theorem multilinear_update_coordinateSum {m n : Nat}
    (a : MultilinearMap R (fun _ : Fin m => V) W) (v : Fin m → V) (i : Fin m)
    (e : Fin n → V) (c : Fin n → R) :
    a (update v i (coordinateSum e c)) =
      ((List.finRange n).map fun j => c j • a (update v i (e j))).sum := by
  rw [coordinateSum, multilinear_update_list_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  exact a.map_update_smul v i (c j) (e j)

/-- The explicit nested finite-coordinate expansion. It uses no function-space
enumeration: one finite list sum is taken for each listed argument slot. -/
def expand {m n : Nat} (f : (Fin m → V) → W) (e : Fin n → V)
    (c : Fin m → Fin n → R) : List (Fin m) → (Fin m → V) → W :=
  List.rec (fun v => f v) (fun i _ ih v =>
    ((List.finRange n).map fun j => c i j • ih (update v i (e j))).sum)

omit [AddCommMonoid V] [Module R V] in
@[simp] theorem expand_nil {m n : Nat} (f : (Fin m → V) → W) (e : Fin n → V)
    (c : Fin m → Fin n → R) (v : Fin m → V) : expand f e c [] v = f v := rfl

omit [AddCommMonoid V] [Module R V] in
theorem expand_cons {m n : Nat} (f : (Fin m → V) → W) (e : Fin n → V)
    (c : Fin m → Fin n → R) (i : Fin m) (l : List (Fin m)) (v : Fin m → V) :
    expand f e c (i :: l) v = ((List.finRange n).map fun j =>
      c i j • expand f e c l (update v i (e j))).sum := rfl

/-- Expansion along distinct argument slots follows directly from multilinearity. -/
theorem expand_eq {m n : Nat} (a : MultilinearMap R (fun _ : Fin m => V) W)
    (e : Fin n → V) (c : Fin m → Fin n → R) (l : List (Fin m))
    (hl : l.Nodup) (v : Fin m → V)
    (hv : ∀ i ∈ l, coordinateSum e (c i) = v i) : expand a e c l v = a v := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    have he : expand a e c (i :: l) v =
        ((List.finRange n).map fun j => c i j • a (update v i (e j))).sum := by
      rw [expand_cons]
      apply congrArg List.sum
      apply List.map_congr_left
      intro j _
      rw [ih hl]
      intro k hk
      have hki : k ≠ i := by
        intro he
        exact hi (he ▸ hk)
      rw [update_of_ne hki]
      exact hv k (List.mem_cons_of_mem _ hk)
    rw [he, ← multilinear_update_coordinateSum, hv i (List.mem_cons_self ..),
      Alternation.update_same]

/-- Full finite-coordinate expansion of a multilinear map. -/
theorem multilinear_expansion {m n : Nat} (E : V ≃ₗ[R] (Fin n → R))
    (a : MultilinearMap R (fun _ : Fin m => V) W) (v : Fin m → V) :
    a v = expand a (basisVector E) (fun i => E (v i)) (List.finRange m) v := by
  symm
  apply expand_eq a _ _ _ (Lee.ChoiceFree.Permutations.finRangeDistinct m)
  intro i _
  exact reconstruct E (v i)

omit [AddCommMonoid V] [Module R V] in
/-- A finite-coordinate expansion depends only on the values at tuples of
frame vectors. Finite existential witnesses are assembled constructively. -/
theorem expand_congr {m n : Nat} (f g : (Fin m → V) → W)
    (e : Fin n → V) (c : Fin m → Fin n → R)
    (hfg : ∀ j : Fin m → Fin n, f (fun i => e (j i)) = g (fun i => e (j i)))
    (l : List (Fin m)) (v : Fin m → V)
    (hv : ∀ i, i ∉ l → ∃ j, v i = e j) : expand f e c l v = expand g e c l v := by
  induction l generalizing v with
  | nil =>
    obtain ⟨j, hj⟩ := Lee.Constructive.ChoiceBoundary.exists_fin_witnesses
      (fun _ : Fin m => Fin n) (fun i j => v i = e j)
      (fun i => hv i (List.not_mem_nil (a := i)))
    have he : v = fun i => e (j i) := funext hj
    change f v = g v
    rw [he]
    exact hfg j
  | cons i l ih =>
    rw [expand_cons, expand_cons]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    rw [ih]
    intro k hk
    by_cases hki : k = i
    · subst k
      exact ⟨j, update_self ..⟩
    · obtain ⟨q, hq⟩ := hv k (by
        intro h
        exact (List.mem_cons.mp h).elim hki hk)
      exact ⟨q, (update_of_ne hki _ _).trans hq⟩

/-- Native multilinear maps are determined by values on the supplied finite
coordinate vectors. No choice of a vector-space basis occurs. -/
theorem multilinear_ext {m n : Nat} (E : V ≃ₗ[R] (Fin n → R))
    (a b : MultilinearMap R (fun _ : Fin m => V) W)
    (h : ∀ j : Fin m → Fin n,
      a (fun i => basisVector E (j i)) = b (fun i => basisVector E (j i))) : a = b := by
  apply MultilinearMap.ext
  intro v
  rw [multilinear_expansion E a v, multilinear_expansion E b v]
  apply expand_congr a b _ _ h
  intro i hi
  exact False.elim (hi (List.mem_finRange i))

theorem multilinear_eq_zero {m n : Nat} (E : V ≃ₗ[R] (Fin n → R))
    (a : MultilinearMap R (fun _ : Fin m => V) W)
    (h : ∀ j : Fin m → Fin n, a (fun i => basisVector E (j i)) = 0) : a = 0 :=
  multilinear_ext E a 0 h

theorem alternating_ext {m n : Nat} (E : V ≃ₗ[R] (Fin n → R))
    (a b : V [⋀^Fin m]→ₗ[R] W)
    (h : ∀ j : Fin m → Fin n,
      a (fun i => basisVector E (j i)) = b (fun i => basisVector E (j i))) : a = b := by
  have he := multilinear_ext E a.toMultilinearMap b.toMultilinearMap h
  apply AlternatingMap.ext
  intro v
  exact congrArg (fun f : MultilinearMap R (fun _ : Fin m => V) W => f v) he

theorem alternating_eq_zero {m n : Nat} (E : V ≃ₗ[R] (Fin n → R))
    (a : V [⋀^Fin m]→ₗ[R] W)
    (h : ∀ j : Fin m → Fin n, a (fun i => basisVector E (j i)) = 0) : a = 0 :=
  alternating_ext E a 0 h

/-- The finite list cardinality bound, proved by splitting at a witnessed
member. No decision procedure for the element type is needed. -/
theorem nodup_length_le_of_subset {A : Type*} {l₁ l₂ : List A}
    (h₁ : l₁.Nodup) (hsub : l₁ ⊆ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp h₁
    have hamem : a ∈ l₂ := hsub (List.mem_cons_self ..)
    obtain ⟨pre, post, he⟩ := List.append_of_mem hamem
    subst l₂
    have htsub : t ⊆ pre ++ post := by
      intro x hx
      have hxa : x ≠ a := fun h => ha (h ▸ hx)
      rcases List.mem_append.mp (hsub (List.mem_cons_of_mem _ hx)) with hp | hpost
      · exact List.mem_append.mpr (Or.inl hp)
      · rcases List.mem_cons.mp hpost with heq | hp
        · exact False.elim (hxa heq)
        · exact List.mem_append.mpr (Or.inr hp)
    have hih := ih ht htsub
    simp only [List.length_append, List.length_cons] at hih ⊢
    omega

/-- The finite pigeonhole principle, using only concrete finite decisions. -/
theorem duplicate_of_lt {m n : Nat} (h : n < m) (f : Fin m → Fin n) :
    ∃ i j : Fin m, i ≠ j ∧ f i = f j := by
  let : Decidable (∃ i j : Fin m, i ≠ j ∧ f i = f j) := inferInstance
  by_cases hex : ∃ i j : Fin m, i ≠ j ∧ f i = f j
  · exact hex
  · have hinj : Function.Injective f := by
      intro i j hij
      by_cases he : i = j
      · exact he
      · exact False.elim (hex ⟨i, j, he, hij⟩)
    have hn := nodup_length_le_of_subset
      ((Lee.ChoiceFree.Permutations.finRangeDistinct m).map hinj)
      (l₂ := List.finRange n) (fun j _ => List.mem_finRange j)
    simp only [List.length_map, List.length_finRange] at hn
    omega

/-- Alternating maps vanish above the dimension of an actual finite coordinate
system. The proof holds for semirings and arbitrary output modules. -/
theorem alternating_eq_zero_of_degree_gt {m n : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (h : n < m) (a : V [⋀^Fin m]→ₗ[R] W) : a = 0 := by
  apply alternating_eq_zero E a
  intro j
  obtain ⟨i, k, hik, he⟩ := duplicate_of_lt h j
  exact a.map_eq_zero_of_eq' (fun q => basisVector E (j q)) i k
    (congrArg (basisVector E) he) hik

end Lee.ChoiceFree.FiniteCoordinates
end -- Close the original anonymous public section.
end LeeChoiceFreePart46

/-! Part 47: Lee.LinearAlgebra.ChoiceFreeExteriorCoordinates
Source SHA256: d4ffa13ffe3a2a572055c18ff0e7967a4d4366dbbdabe676a24bba74448d4988
-/
section LeeChoiceFreePart47





/-!
# Coordinate multicovectors and the basis wedge formula

An actual linear coordinate map, even without invertibility, defines coordinate
multicovectors by pulling back the normalized determinant form. The wedge formula
is proved for these actual maps. A supplied coordinate equivalence additionally
gives their Kronecker evaluation and nonzero normalization on distinct indices.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Exterior

open Function

variable {R V U : Type*} [Field R] [CharZero R]
  [AddCommGroup V] [Module R V] [AddCommGroup U] [Module R U]

/-- Restriction of an actual coordinate map to a specified multi-index. -/
def selectedCoordinates {N k : Nat} (F : V →ₗ[R] (Fin N → R))
    (I : Fin k → Fin N) : V →ₗ[R] (Fin k → R) where
  toFun v i := F v (I i)
  map_add' v w := by
    funext i
    exact congrFun (F.map_add v w) (I i)
  map_smul' c v := by
    funext i
    exact congrFun (F.map_smul c v) (I i)

omit [CharZero R] in
@[simp] theorem selectedCoordinates_apply {N k : Nat} (F : V →ₗ[R] (Fin N → R))
    (I : Fin k → Fin N) (v : V) (i : Fin k) : selectedCoordinates F I v i = F v (I i) := rfl

/-- The coordinate multicovector, defined by pulling back the determinant alternating map. -/
def coordinateMulticovector {N k : Nat} (F : V →ₗ[R] (Fin N → R))
    (I : Fin k → Fin N) : V [⋀^Fin k]→ₗ[R] R :=
  pullback (determinantAlternating k) (selectedCoordinates F I)

theorem coordinateMulticovector_apply {N k : Nat} (F : V →ₗ[R] (Fin N → R))
    (I : Fin k → Fin N) (v : Fin k → V) :
    coordinateMulticovector F I v = signedDeterminant (fun i j => F (v j) (I i)) := by
  rw [coordinateMulticovector, pullback_apply, determinantAlternating_apply]
  rfl

/-- Lee's coordinate wedge identity, proved even for a noninvertible coordinate map. -/
theorem wedgeCovectors_coordinates {N k : Nat} (F : V →ₗ[R] (Fin N → R))
    (I : Fin k → Fin N) :
    wedgeCovectors k (fun i => (coordinateCovector N (I i)).comp F) =
      coordinateMulticovector F I := by
  apply AlternatingMap.ext
  intro v
  rw [wedgeCovectors_eq_signedDeterminant, coordinateMulticovector_apply]
  rfl

/-- The same identity for the actual dual covectors of a supplied coordinate equivalence. -/
theorem wedgeCovectors_basis_coordinates {N k : Nat} (E : V ≃ₗ[R] (Fin N → R))
    (I : Fin k → Fin N) :
    wedgeCovectors k (fun i => FiniteCoordinates.coordinate E (I i)) =
      coordinateMulticovector E.toLinearMap I := by
  apply AlternatingMap.ext
  intro v
  rw [wedgeCovectors_eq_signedDeterminant, coordinateMulticovector_apply]
  rfl

theorem coordinateMulticovector_permute {N k : Nat} (F : V →ₗ[R] (Fin N → R))
    (I : Fin k → Fin N) (σ : Equiv.Perm (Fin k)) :
    coordinateMulticovector F (I ∘ σ) =
      PermutationSign.sign (R := R) σ • coordinateMulticovector F I := by
  apply AlternatingMap.ext
  intro v
  change coordinateMulticovector F (I ∘ σ) v =
    PermutationSign.sign (R := R) σ * coordinateMulticovector F I v
  rw [coordinateMulticovector_apply, coordinateMulticovector_apply]
  exact signedDeterminant_permute_rows (fun i j => F (v j) (I i)) σ

theorem coordinateMulticovector_eq_zero_of_repeated_index {N k : Nat}
    (F : V →ₗ[R] (Fin N → R)) (I : Fin k → Fin N)
    (i j : Fin k) (hij : i ≠ j) (h : I i = I j) : coordinateMulticovector F I = 0 := by
  apply AlternatingMap.ext
  intro v
  rw [coordinateMulticovector_apply]
  exact signedDeterminant_eq_zero_of_rows_eq _ i j hij (fun l => congrArg (F (v l)) h)

/-- Evaluation on any tuple of the supplied basis vectors is the Kronecker minor. -/
theorem coordinateMulticovector_basis_apply {N k : Nat}
    (E : V ≃ₗ[R] (Fin N → R)) (I J : Fin k → Fin N) :
    coordinateMulticovector E.toLinearMap I (fun j => FiniteCoordinates.basisVector E (J j)) =
      signedDeterminant (fun i j => if J j = I i then (1 : R) else 0) := by
  rw [coordinateMulticovector_apply]
  congr 1
  funext i j
  change E (FiniteCoordinates.basisVector E (J j)) (I i) = _
  rw [FiniteCoordinates.coordinates_basisVector]
  rfl

/-- Distinct selected basis coordinates give unit evaluation in the same order. -/
theorem coordinateMulticovector_basis_self {N k : Nat}
    (E : V ≃ₗ[R] (Fin N → R)) (I : Fin k → Fin N) (hI : Injective I) :
    coordinateMulticovector E.toLinearMap I (fun j => FiniteCoordinates.basisVector E (I j)) = 1 := by
  rw [coordinateMulticovector_basis_apply]
  have hm : (fun i j : Fin k => if I j = I i then (1 : R) else 0) =
      (fun i j : Fin k => if i = j then (1 : R) else 0) := by
    funext i j
    by_cases h : i = j
    · subst j
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg (fun he => h (hI he).symm), if_neg h]
  rw [hm, signedDeterminant_identity]

theorem coordinateMulticovector_ne_zero_of_injective {N k : Nat}
    (E : V ≃ₗ[R] (Fin N → R)) (I : Fin k → Fin N) (hI : Injective I) :
    coordinateMulticovector E.toLinearMap I ≠ 0 := by
  intro h
  have he := coordinateMulticovector_basis_self E I hI
  rw [h] at he
  exact zero_ne_one he

/-- The repeated-index vanishing also follows in every degree exceeding the coordinate count. -/
theorem coordinateMulticovector_eq_zero_of_degree_gt {N k : Nat}
    (F : V →ₗ[R] (Fin N → R)) (I : Fin k → Fin N) (h : N < k) :
    coordinateMulticovector F I = 0 := by
  obtain ⟨i, j, hij, he⟩ := FiniteCoordinates.duplicate_of_lt h I
  exact coordinateMulticovector_eq_zero_of_repeated_index F I i j hij he

theorem pullback_coordinateMulticovector {N k : Nat} (F : V →ₗ[R] (Fin N → R))
    (I : Fin k → Fin N) (G : U →ₗ[R] V) :
    pullback (coordinateMulticovector F I) G = coordinateMulticovector (F.comp G) I := by
  apply AlternatingMap.ext
  intro v
  rw [pullback_apply, coordinateMulticovector_apply, coordinateMulticovector_apply]
  rfl

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart47

/-! Part 48: Lee.LinearAlgebra.ChoiceFreeInterior
Source SHA256: 837b1d1b076576ea9c50f391e70470e316a98cf319ee25a2967a2c5cee5bf0d7
-/
section LeeChoiceFreePart48




/-!
# Choice-free interior multiplication

Insertion in the first argument is constructed directly as an actual native
alternating map. The construction, its bilinearity, square-zero law, and the
additive anticommutation law work over a commutative semiring and arbitrary
modules, without a characteristic assumption or selected vector-space basis.
Only the signed version of anticommutation needs additive inverses in the
codomain. Domain pullback is constructed directly, and contraction commutes
with this pullback and native linear postcomposition.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Exterior

open Function

theorem interior_cons_update {V : Type*} {n : Nat}
    [DecidableEq (Fin n)] [DecidableEq (Fin (n + 1))]
    (x : V) (v : Fin n → V) (i : Fin n) (y : V) :
    (Fin.cons x (update v i y) : Fin (n + 1) → V) =
      update (Fin.cons x v : Fin (n + 1) → V) i.succ y := by
  funext k
  cases k using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero, update_of_ne (Ne.symm (Fin.succ_ne_zero i))]
  | succ k =>
    by_cases h : k = i
    · subst k
      simp only [Fin.cons_succ, update_self]
    · have hs : k.succ ≠ i.succ := fun he => h (Fin.succ_injective _ he)
      simp only [Fin.cons_succ, update_of_ne h, update_of_ne hs]

variable {R V W U Z : Type*} [CommSemiring R]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
  [AddCommMonoid U] [Module R U] [AddCommMonoid Z] [Module R Z]

/-- Interior multiplication inserts its vector in the first argument. -/
def interior {n : Nat} (x : V) (a : V [⋀^Fin (n + 1)]→ₗ[R] W) :
    V [⋀^Fin n]→ₗ[R] W where
  toFun v := a (Fin.cons x v)
  map_update_add' v i y z := by
    rw [interior_cons_update, interior_cons_update, interior_cons_update, a.map_update_add]
  map_update_smul' v i c y := by
    rw [interior_cons_update, interior_cons_update, a.map_update_smul]
  map_eq_zero_of_eq' v i j hij hne :=
    a.map_eq_zero_of_eq' (Fin.cons x v) i.succ j.succ
      (by simpa only [Fin.cons_succ] using hij)
      (fun h => hne (Fin.succ_injective _ h))

@[simp] theorem interior_apply {n : Nat} (x : V)
    (a : V [⋀^Fin (n + 1)]→ₗ[R] W) (v : Fin n → V) :
    interior x a v = a (Fin.cons x v) := rfl

theorem interior_add_form {n : Nat} (x : V)
    (a b : V [⋀^Fin (n + 1)]→ₗ[R] W) :
    interior x (a + b) = interior x a + interior x b := rfl

theorem interior_smul_form {n : Nat} (c : R) (x : V)
    (a : V [⋀^Fin (n + 1)]→ₗ[R] W) :
    interior x (c • a) = c • interior x a := rfl

theorem interior_zero_form {n : Nat} (x : V) :
    interior x (0 : V [⋀^Fin (n + 1)]→ₗ[R] W) = 0 := rfl

theorem interior_add_vector {n : Nat} (x y : V)
    (a : V [⋀^Fin (n + 1)]→ₗ[R] W) :
    interior (x + y) a = interior x a + interior y a := by
  apply AlternatingMap.ext
  intro v
  exact a.toMultilinearMap.cons_add v x y

theorem interior_smul_vector {n : Nat} (c : R) (x : V)
    (a : V [⋀^Fin (n + 1)]→ₗ[R] W) :
    interior (c • x) a = c • interior x a := by
  apply AlternatingMap.ext
  intro v
  exact a.toMultilinearMap.cons_smul v c x

theorem interior_zero_vector {n : Nat} (a : V [⋀^Fin (n + 1)]→ₗ[R] W) :
    interior (0 : V) a = 0 := by
  have h := interior_smul_vector (0 : R) (0 : V) a
  simpa only [zero_smul] using h

/-- Contraction by a fixed vector as a native linear map on forms. -/
def interiorLinear (n : Nat) (x : V) :
    (V [⋀^Fin (n + 1)]→ₗ[R] W) →ₗ[R] (V [⋀^Fin n]→ₗ[R] W) where
  toFun := interior x
  map_add' := interior_add_form x
  map_smul' c a := interior_smul_form c x a

/-- Interior multiplication is bilinear in the vector and the form. -/
def interiorBilinear (n : Nat) : V →ₗ[R]
    (V [⋀^Fin (n + 1)]→ₗ[R] W) →ₗ[R] (V [⋀^Fin n]→ₗ[R] W) where
  toFun := interiorLinear n
  map_add' x y := by
    apply LinearMap.ext
    exact interior_add_vector x y
  map_smul' c x := by
    apply LinearMap.ext
    exact interior_smul_vector c x

/-- Repeated insertion of one vector vanishes in every characteristic. -/
theorem interior_sq_zero {n : Nat} (x : V)
    (a : V [⋀^Fin (n + 2)]→ₗ[R] W) : interior x (interior x a) = 0 := by
  apply AlternatingMap.ext
  intro v
  exact a.map_eq_zero_of_eq' (Fin.cons x (Fin.cons x v)) 0 (Fin.succ 0)
    rfl (Ne.symm (Fin.succ_ne_zero (0 : Fin (n + 1))))

/-- The additive anticommutator vanishes even without additive inverses. -/
theorem interior_anticommutator {n : Nat} (x y : V)
    (a : V [⋀^Fin (n + 2)]→ₗ[R] W) :
    interior x (interior y a) + interior y (interior x a) = 0 := by
  have h := interior_sq_zero (x + y) a
  simpa only [interior_add_vector, interior_add_form, interior_sq_zero,
    zero_add, add_zero, add_comm] using h

omit [CommSemiring R] [AddCommMonoid V] [Module R V] [AddCommMonoid U] [Module R U] in
theorem interior_map_update {n : Nat} [DecidableEq (Fin n)]
    (F : U → V) (v : Fin n → U) (i : Fin n) (x : U) :
    (fun j => F (update v i x j)) = update (fun j => F (v j)) i (F x) := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [update_self]
  · simp only [update_of_ne h]

/-- Pullback of a module-valued alternating map, constructed without a global
decidable-equality instance for an arbitrary index type. -/
def pullbackAlternating {n : Nat} (a : V [⋀^Fin n]→ₗ[R] W) (F : U →ₗ[R] V) :
    U [⋀^Fin n]→ₗ[R] W where
  toFun v := a (fun i => F (v i))
  map_update_add' v i x y := by
    change a (fun j => F (update v i (x + y) j)) =
      a (fun j => F (update v i x j)) + a (fun j => F (update v i y j))
    rw [interior_map_update, interior_map_update, interior_map_update,
      F.map_add, a.map_update_add]
  map_update_smul' v i c x := by
    change a (fun j => F (update v i (c • x) j)) =
      c • a (fun j => F (update v i x j))
    rw [interior_map_update, interior_map_update, F.map_smul, a.map_update_smul]
  map_eq_zero_of_eq' v i j h hij :=
    a.map_eq_zero_of_eq' (fun k => F (v k)) i j (congrArg F h) hij

@[simp] theorem pullbackAlternating_apply {n : Nat}
    (a : V [⋀^Fin n]→ₗ[R] W) (F : U →ₗ[R] V) (v : Fin n → U) :
    pullbackAlternating a F v = a (fun i => F (v i)) := rfl

/-- Domain pullback commutes with contraction when the vector is mapped too. -/
theorem interior_pullbackAlternating {n : Nat} (F : U →ₗ[R] V) (x : U)
    (a : V [⋀^Fin (n + 1)]→ₗ[R] W) :
    interior x (pullbackAlternating a F) = pullbackAlternating (interior (F x) a) F := by
  apply AlternatingMap.ext
  intro v
  change a (fun i => F ((Fin.cons x v : Fin (n + 1) → U) i)) =
    a (Fin.cons (F x) (fun i => F (v i)))
  apply congrArg a
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rfl

/-- A linear map on the values commutes with contraction. -/
theorem interior_compAlternatingMap {n : Nat} (F : W →ₗ[R] Z) (x : V)
    (a : V [⋀^Fin (n + 1)]→ₗ[R] W) :
    interior x (F.compAlternatingMap a) = F.compAlternatingMap (interior x a) := by
  apply AlternatingMap.ext
  intro v
  rfl

/-- All first contractions determine a positive-degree form. -/
theorem ext_of_interior_eq {n : Nat} (a b : V [⋀^Fin (n + 1)]→ₗ[R] W)
    (h : ∀ x, interior x a = interior x b) : a = b := by
  apply AlternatingMap.ext
  intro v
  have he := congrArg (fun c : V [⋀^Fin n]→ₗ[R] W => c (Fin.tail v)) (h (v 0))
  simpa only [interior_apply, Fin.cons_self_tail] using he

theorem eq_zero_of_interior_eq_zero {n : Nat} (a : V [⋀^Fin (n + 1)]→ₗ[R] W)
    (h : ∀ x, interior x a = 0) : a = 0 :=
  ext_of_interior_eq a 0 h

theorem eq_zero_iff_interiors_eq_zero {n : Nat}
    (a : V [⋀^Fin (n + 1)]→ₗ[R] W) : a = 0 ↔ ∀ x, interior x a = 0 := by
  constructor
  · intro h x
    rw [h, interior_zero_form]
  · exact eq_zero_of_interior_eq_zero a

/-- Contraction of a one-form is its evaluation, viewed in degree zero. -/
theorem interior_one_apply (x : V) (a : V [⋀^Fin 1]→ₗ[R] W)
    (v : Fin 0 → V) : interior x a v = a (fun _ => x) := by
  apply congrArg a
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  rfl

section AdditiveInverses
variable {W' : Type*} [AddCommGroup W'] [Module R W']

theorem interior_neg_form {n : Nat} (x : V)
    (a : V [⋀^Fin (n + 1)]→ₗ[R] W') :
    interior x (-a) = -interior x a := rfl

theorem interior_sub_form {n : Nat} (x : V)
    (a b : V [⋀^Fin (n + 1)]→ₗ[R] W') :
    interior x (a - b) = interior x a - interior x b := rfl

/-- Signed anticommutation needs only additive inverses in the values. -/
theorem interior_anticomm {n : Nat} (x y : V)
    (a : V [⋀^Fin (n + 2)]→ₗ[R] W') :
    interior x (interior y a) = -interior y (interior x a) :=
  eq_neg_of_add_eq_zero_left (interior_anticommutator x y a)

end AdditiveInverses

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart48

/-! Part 49: Lee.LinearAlgebra.ChoiceFreeInteriorAlternation
Source SHA256: f1725bab0b3a890b1b2ebb701a67272dd5628f5c382c794af3ef547d49698125
-/
section LeeChoiceFreePart49





/-!
# Alternation with a distinguished first argument

Finite permutations are extended by fixing the first position. Their signs
are proved unchanged. Averaging over the remaining positions is compatible
with insertion, and full alternation absorbs this partial alternation.
All finite permutations and averages are the actual previously constructed
choice-free operations.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Exterior

open Function

/-- Extend a finite permutation while fixing the distinguished first slot. -/
def extendTail {n : Nat} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun i => (σ i).succ)
  invFun := Fin.cases 0 (fun i => (σ.symm i).succ)
  left_inv i := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      simp only [Fin.cases_succ, Equiv.symm_apply_apply]
  right_inv i := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      simp only [Fin.cases_succ, Equiv.apply_symm_apply]

@[simp] theorem extendTail_zero {n : Nat} (σ : Equiv.Perm (Fin n)) :
    extendTail σ 0 = 0 := rfl

@[simp] theorem extendTail_succ {n : Nat} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    extendTail σ i.succ = (σ i).succ := rfl

theorem extendTail_one (n : Nat) : extendTail (1 : Equiv.Perm (Fin n)) = 1 := by
  apply Equiv.ext
  intro i
  cases i using Fin.cases <;> rfl

theorem extendTail_mul {n : Nat} (σ τ : Equiv.Perm (Fin n)) :
    extendTail (σ * τ) = extendTail σ * extendTail τ := by
  apply Equiv.ext
  intro i
  cases i using Fin.cases <;> rfl

theorem extendTail_swap {n : Nat} (i j : Fin n) :
    extendTail (Permutations.swap i j) = Permutations.swap i.succ j.succ := by
  apply Equiv.ext
  intro k
  cases k using Fin.cases with
  | zero =>
    rw [extendTail_zero, Permutations.swap_apply_of_ne_of_ne
      (Ne.symm (Fin.succ_ne_zero i)) (Ne.symm (Fin.succ_ne_zero j))]
  | succ k =>
    rw [extendTail_succ]
    by_cases hki : k = i
    · subst k
      rw [Permutations.swap_apply_left, Permutations.swap_apply_left]
    · by_cases hkj : k = j
      · subst k
        rw [Permutations.swap_apply_right, Permutations.swap_apply_right]
      · rw [Permutations.swap_apply_of_ne_of_ne hki hkj,
          Permutations.swap_apply_of_ne_of_ne
            (fun he => hki (Fin.succ_injective _ he))
            (fun he => hkj (Fin.succ_injective _ he))]

variable {R : Type*} [Field R]

theorem sign_extendTail {n : Nat} (σ : Equiv.Perm (Fin n)) :
    PermutationSign.sign (R := R) (extendTail σ) = PermutationSign.sign σ := by
  apply Symmetrization.permutation_induction
    (fun τ => PermutationSign.sign (R := R) (extendTail τ) = PermutationSign.sign τ) ?_ ?_
    (Permutations.mem_finPermList n σ)
  · rw [extendTail_one, PermutationSign.sign_one, PermutationSign.sign_one]
  · intro i j τ hτ
    rw [extendTail_mul, PermutationSign.sign_mul, PermutationSign.sign_mul,
      extendTail_swap, hτ]
    by_cases hij : i = j
    · subst j
      rw [Symmetrization.swap_self, Symmetrization.swap_self,
        PermutationSign.sign_one, PermutationSign.sign_one]
    · rw [PermutationSign.sign_swap i j hij,
        PermutationSign.sign_swap i.succ j.succ (fun he => hij (Fin.succ_injective _ he))]

variable {V : Type*} [AddCommGroup V] [Module R V]

local instance interiorAverageInv : Inv R := DivisionRing.toDivInvMonoid.toInv

/-- Insertion into a multilinear input before any alternation. -/
def interiorMultilinear {n : Nat} (x : V) (a : MultilinearMap R (fun _ : Fin (n + 1) => V) R) :
    MultilinearMap R (fun _ : Fin n => V) R where
  toFun v := a (Fin.cons x v)
  map_update_add' v i y z := by
    rw [interior_cons_update, interior_cons_update, interior_cons_update, a.map_update_add]
  map_update_smul' v i c y := by
    rw [interior_cons_update, interior_cons_update, a.map_update_smul]

@[simp] theorem interiorMultilinear_apply {n : Nat} (x : V)
    (a : MultilinearMap R (fun _ : Fin (n + 1) => V) R) (v : Fin n → V) :
    interiorMultilinear x a v = a (Fin.cons x v) := rfl

theorem interiorMultilinear_add {n : Nat} (x : V)
    (a b : MultilinearMap R (fun _ : Fin (n + 1) => V) R) :
    interiorMultilinear x (a + b) = interiorMultilinear x a + interiorMultilinear x b := rfl

theorem interiorMultilinear_smul {n : Nat} (c : R) (x : V)
    (a : MultilinearMap R (fun _ : Fin (n + 1) => V) R) :
    interiorMultilinear x (c • a) = c • interiorMultilinear x a := rfl

theorem interiorMultilinear_toMultilinearMap {n : Nat} (x : V)
    (a : V [⋀^Fin (n + 1)]→ₗ[R] R) :
    interiorMultilinear x a.toMultilinearMap = (interior x a).toMultilinearMap := rfl

omit [Field R] [AddCommGroup V] [Module R V] in
theorem cons_comp_extendTail {n : Nat} (x : V) (v : Fin n → V)
    (σ : Equiv.Perm (Fin n)) :
    (Fin.cons x v : Fin (n + 1) → V) ∘ extendTail σ = Fin.cons x (v ∘ σ) := by
  funext i
  cases i using Fin.cases <;> rfl

/-- Average over the tail positions only, leaving the first position fixed. -/
def alternatizeTail {n : Nat} (a : MultilinearMap R (fun _ : Fin (n + 1) => V) R) :
    MultilinearMap R (fun _ : Fin (n + 1) => V) R :=
  (n.factorial : R)⁻¹ • ((Permutations.finPermList n).map fun σ =>
    PermutationSign.sign (R := R) σ • Symmetrization.reindex (extendTail σ) a).sum

theorem alternatizeTail_apply {n : Nat} (a : MultilinearMap R (fun _ : Fin (n + 1) => V) R)
    (v : Fin (n + 1) → V) :
    alternatizeTail a v = (n.factorial : R)⁻¹ *
      ((Permutations.finPermList n).map fun σ =>
        PermutationSign.sign (R := R) σ * a (v ∘ extendTail σ)).sum := by
  change (n.factorial : R)⁻¹ *
    (((Permutations.finPermList n).map fun σ =>
      PermutationSign.sign (R := R) σ • Symmetrization.reindex (extendTail σ) a).sum v) = _
  rw [Symmetrization.list_sum_apply, List.map_map]
  rfl

/-- Inserting a first vector converts tail alternation into ordinary alternation. -/
theorem interiorMultilinear_alternatizeTail {n : Nat} (x : V)
    (a : MultilinearMap R (fun _ : Fin (n + 1) => V) R) :
    interiorMultilinear x (alternatizeTail a) =
      Alternation.alternatize (interiorMultilinear x a) := by
  apply MultilinearMap.ext
  intro v
  rw [interiorMultilinear_apply, alternatizeTail_apply, Alternation.alternatize_apply]
  change (n.factorial : R)⁻¹ * _ = (n.factorial : R)⁻¹ * _
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro σ _
  rw [cons_comp_extendTail]
  rfl

variable [CharZero R]

/-- Full alternation absorbs the actual average fixing the first argument. -/
theorem alternatize_alternatizeTail {n : Nat}
    (a : MultilinearMap R (fun _ : Fin (n + 1) => V) R) :
    Alternation.alternatize (alternatizeTail a) = Alternation.alternatize a := by
  let A : (MultilinearMap R (fun _ : Fin (n + 1) => V) R) →ₗ[R] (MultilinearMap R (fun _ : Fin (n + 1) => V) R) := {
    toFun := Alternation.alternatize
    map_add' := Alternation.alternatize_add
    map_smul' := Alternation.alternatize_smul }
  change A ((n.factorial : R)⁻¹ • ((Permutations.finPermList n).map fun σ =>
    PermutationSign.sign (R := R) σ • Symmetrization.reindex (extendTail σ) a).sum) = A a
  rw [A.map_smul, linearMap_list_sum, List.map_map]
  simp only [Function.comp_def]
  have he : (Permutations.finPermList n).map (fun σ =>
      A (PermutationSign.sign (R := R) σ • Symmetrization.reindex (extendTail σ) a)) =
      (Permutations.finPermList n).map (fun _ => A a) := by
    apply List.map_congr_left
    intro σ _
    rw [A.map_smul]
    change PermutationSign.sign (R := R) σ •
      Alternation.alternatize (Symmetrization.reindex (extendTail σ) a) = A a
    rw [alternatize_reindex, sign_extendTail, ← mul_smul,
      PermutationSign.sign_square, one_smul]
    rfl
  rw [he, Symmetrization.list_sum_const, Permutations.length_finPermList,
    Symmetrization.factorial_cancel]

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart49

/-! Part 50: Lee.LinearAlgebra.ChoiceFreeInteriorUncurry
Source SHA256: 600ea451f1daa12c452f0d6b4b183dbda0a7051bb3dd3139e9ef5bc596e3743e
-/
section LeeChoiceFreePart50




/-!
# Choice-free uncurrying and the diagonal test

A linear family of multilinear maps is uncurried by a direct finite-coordinate
construction. For a linear family of alternating maps, the uncurried map is
alternating exactly when its first two equal arguments force zero. This supplies
the finite-coordinate algebra needed for exterior derivations.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Exterior

open Function

theorem interior_tail_update_zero {V : Type*} {n : Nat}
    [DecidableEq (Fin (n + 1))] (v : Fin (n + 1) → V) (x : V) :
    Fin.tail (update v 0 x) = Fin.tail v := by
  funext i
  exact update_of_ne (Fin.succ_ne_zero i) x v

theorem interior_tail_update_succ {V : Type*} {n : Nat}
    [DecidableEq (Fin (n + 1))] [DecidableEq (Fin n)]
    (v : Fin (n + 1) → V) (i : Fin n) (x : V) :
    Fin.tail (update v i.succ x) = update (Fin.tail v) i x := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [Fin.tail, update_self]
  · have hs : j.succ ≠ i.succ := fun he => h (Fin.succ_injective _ he)
    simp only [Fin.tail, update_of_ne h, update_of_ne hs]

variable {R V : Type*} [Field R] [AddCommGroup V] [Module R V]

/-- Uncurry the distinguished first input, by actual finite-coordinate updates. -/
def uncurryFirst {n : Nat} (F : V →ₗ[R] (MultilinearMap R (fun _ : Fin n => V) R)) :
    MultilinearMap R (fun _ : Fin (n + 1) => V) R where
  toFun v := F (v 0) (Fin.tail v)
  map_update_add' v i x y := by
    cases i using Fin.cases with
    | zero =>
      simp only [update_self, interior_tail_update_zero, F.map_add,
        add_apply]
    | succ i =>
      simp only [update_of_ne (Ne.symm (Fin.succ_ne_zero i)),
        interior_tail_update_succ, MultilinearMap.map_update_add]
  map_update_smul' v i c x := by
    cases i using Fin.cases with
    | zero =>
      simp only [update_self, interior_tail_update_zero, F.map_smul,
        smul_apply]
    | succ i =>
      simp only [update_of_ne (Ne.symm (Fin.succ_ne_zero i)),
        interior_tail_update_succ, MultilinearMap.map_update_smul]

@[simp] theorem uncurryFirst_apply {n : Nat}
    (F : V →ₗ[R] (MultilinearMap R (fun _ : Fin n => V) R)) (v : Fin (n + 1) → V) :
    uncurryFirst F v = F (v 0) (Fin.tail v) := rfl

theorem interiorMultilinear_uncurryFirst {n : Nat}
    (F : V →ₗ[R] (MultilinearMap R (fun _ : Fin n => V) R)) (x : V) :
    interiorMultilinear x (uncurryFirst F) = F x := by
  apply MultilinearMap.ext
  intro v
  rw [interiorMultilinear_apply, uncurryFirst_apply, Fin.cons_zero, Fin.tail_cons]

/-- Uncurry a linear family of alternating maps, initially as a multilinear map. -/
def uncurryAlternatingInput {n : Nat} (F : V →ₗ[R] (V [⋀^Fin n]→ₗ[R] R)) :
    MultilinearMap R (fun _ : Fin (n + 1) => V) R :=
  uncurryFirst {
    toFun x := (F x).toMultilinearMap
    map_add' x y := congrArg AlternatingMap.toMultilinearMap (F.map_add x y)
    map_smul' c x := congrArg AlternatingMap.toMultilinearMap (F.map_smul c x) }

@[simp] theorem uncurryAlternatingInput_apply {n : Nat}
    (F : V →ₗ[R] (V [⋀^Fin n]→ₗ[R] R)) (v : Fin (n + 1) → V) :
    uncurryAlternatingInput F v = F (v 0) (Fin.tail v) := rfl

theorem interiorMultilinear_uncurryAlternatingInput {n : Nat}
    (F : V →ₗ[R] (V [⋀^Fin n]→ₗ[R] R)) (x : V) :
    interiorMultilinear x (uncurryAlternatingInput F) = (F x).toMultilinearMap :=
  interiorMultilinear_uncurryFirst _ x

/-- If first insertion of `x` is zero, every tuple containing `x` is killed. -/
theorem eq_zero_of_interior_eq_zero_at {n : Nat} (x : V)
    (a : V [⋀^Fin (n + 1)]→ₗ[R] R) (ha : interior x a = 0)
    (v : Fin (n + 1) → V) (i : Fin (n + 1)) (hi : v i = x) : a v = 0 := by
  have hfirst (w : Fin (n + 1) → V) (hw : w 0 = x) : a w = 0 := by
    have h := congrArg (fun b : V [⋀^Fin n]→ₗ[R] R => b (Fin.tail w)) ha
    change a (Fin.cons x (Fin.tail w)) = 0 at h
    rw [← hw, Fin.cons_self_tail] at h
    exact h
  by_cases h : i = 0
  · subst i
    exact hfirst v hi
  · have hz := hfirst (v ∘ Permutations.swap 0 i) (by
      rw [Function.comp_apply, Permutations.swap_apply_left]
      exact hi)
    have hs := Alternation.skew_of_alternating a.toMultilinearMap
      a.map_eq_zero_of_eq' 0 i (Ne.symm h) v
    change a (v ∘ Permutations.swap 0 i) = -a v at hs
    rw [hz] at hs
    exact neg_eq_zero.mp hs.symm

/-- A first-diagonal test for uncurrying a linear family of alternating maps. -/
theorem uncurryAlternatingInput_isAlternating {n : Nat}
    (F : V →ₗ[R] (V [⋀^Fin (n + 1)]→ₗ[R] R))
    (hF : ∀ x, interior x (F x) = 0) :
    Alternation.IsAlternating (uncurryAlternatingInput F) := by
  intro v i j hij hne
  change F (v 0) (Fin.tail v) = 0
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact False.elim (hne rfl)
    | succ j =>
      exact eq_zero_of_interior_eq_zero_at (v 0) (F (v 0)) (hF (v 0))
        (Fin.tail v) j hij.symm
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      exact eq_zero_of_interior_eq_zero_at (v 0) (F (v 0)) (hF (v 0))
        (Fin.tail v) i hij
    | succ j =>
      exact (F (v 0)).map_eq_zero_of_eq' (Fin.tail v) i j hij
        (fun he => hne (congrArg Fin.succ he))

/-- The diagonal test packages the uncurried map as an actual alternating map. -/
def uncurryAlternating {n : Nat}
    (F : V →ₗ[R] (V [⋀^Fin (n + 1)]→ₗ[R] R))
    (hF : ∀ x, interior x (F x) = 0) : V [⋀^Fin (n + 2)]→ₗ[R] R :=
  Alternation.nativeOfAlternating (uncurryAlternatingInput F)
    (uncurryAlternatingInput_isAlternating F hF)

theorem interior_uncurryAlternating {n : Nat}
    (F : V →ₗ[R] (V [⋀^Fin (n + 1)]→ₗ[R] R))
    (hF : ∀ x, interior x (F x) = 0) (x : V) :
    interior x (uncurryAlternating F hF) = F x := by
  apply AlternatingMap.ext
  intro v
  change F ((Fin.cons x v : Fin (n + 2) → V) 0)
    (Fin.tail (Fin.cons x v : Fin (n + 2) → V)) = F x v
  rw [Fin.cons_zero, Fin.tail_cons]

/-- The same diagonal condition is necessary for an alternating uncurrying. -/
theorem uncurryAlternatingInput_isAlternating_iff {n : Nat}
    (F : V →ₗ[R] (V [⋀^Fin (n + 1)]→ₗ[R] R)) :
    Alternation.IsAlternating (uncurryAlternatingInput F) ↔
      ∀ x, interior x (F x) = 0 := by
  constructor
  · intro hF x
    apply AlternatingMap.ext
    intro v
    change F x (Fin.cons x v) = 0
    have h := hF (Fin.cons x (Fin.cons x v)) 0 (Fin.succ 0)
      rfl (Ne.symm (Fin.succ_ne_zero (0 : Fin (n + 1))))
    change F ((Fin.cons x (Fin.cons x v) : Fin (n + 2) → V) 0)
      (Fin.tail (Fin.cons x (Fin.cons x v) : Fin (n + 2) → V)) = 0 at h
    simpa only [Fin.cons_zero, Fin.tail_cons] using h
  · exact uncurryAlternatingInput_isAlternating F

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart50

/-! Part 51: Lee.LinearAlgebra.ChoiceFreeInteriorCurrying
Source SHA256: 7baefdf3e67b018615c6fbf79a6728902f4470008fa38b5ddf1422e90619581a
-/
section LeeChoiceFreePart51




/-!
# Explicit currying equivalence for alternating forms

Alternating `(n+2)`-forms are explicitly linearly equivalent to linear families
of alternating `(n+1)`-forms satisfying the first-diagonal condition
`i_x (F x) = 0`. Both directions are constructed. No basis, dimension, sign
normalization, or choice principle is used, and the result holds in every
characteristic.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Exterior

variable {R V : Type*} [Field R] [AddCommGroup V] [Module R V]

/-- The actual linear family of first contractions of a form. -/
def interiorFamily {n : Nat} (a : V [⋀^Fin (n + 1)]→ₗ[R] R) :
    V →ₗ[R] (V [⋀^Fin n]→ₗ[R] R) where
  toFun x := interior x a
  map_add' x y := interior_add_vector x y a
  map_smul' c x := interior_smul_vector c x a

@[simp] theorem interiorFamily_apply {n : Nat}
    (a : V [⋀^Fin (n + 1)]→ₗ[R] R) (x : V) :
    interiorFamily a x = interior x a := rfl

theorem interiorFamily_add {n : Nat} (a b : V [⋀^Fin (n + 1)]→ₗ[R] R) :
    interiorFamily (a + b) = interiorFamily a + interiorFamily b := rfl

theorem interiorFamily_smul {n : Nat} (c : R) (a : V [⋀^Fin (n + 1)]→ₗ[R] R) :
    interiorFamily (c • a) = c • interiorFamily a := rfl

theorem uncurryAlternatingInput_interiorFamily {n : Nat}
    (a : V [⋀^Fin (n + 1)]→ₗ[R] R) :
    uncurryAlternatingInput (interiorFamily a) = a.toMultilinearMap := by
  apply MultilinearMap.ext
  intro v
  change a (Fin.cons (v 0) (Fin.tail v)) = a v
  rw [Fin.cons_self_tail]

/-- The submodule of linear alternating-valued families satisfying the diagonal test. -/
def diagonalFamilies (n : Nat) : Submodule R (V →ₗ[R] (V [⋀^Fin (n + 1)]→ₗ[R] R)) where
  carrier := { F | ∀ x, interior x (F x) = 0 }
  zero_mem' x := rfl
  add_mem' hF hG x := by
    change interior x (_ + _) = 0
    rw [interior_add_form, hF x, hG x, zero_add]
  smul_mem' c F hF x := by
    change interior x (c • F x) = 0
    rw [interior_smul_form, hF x, smul_zero]

theorem mem_diagonalFamilies (n : Nat)
    (F : V →ₗ[R] (V [⋀^Fin (n + 1)]→ₗ[R] R)) :
    F ∈ diagonalFamilies (R := R) (V := V) n ↔ ∀ x, interior x (F x) = 0 := Iff.rfl

/-- Every alternating form has a diagonal-vanishing family of first contractions. -/
theorem interiorFamily_mem_diagonalFamilies {n : Nat}
    (a : V [⋀^Fin (n + 2)]→ₗ[R] R) :
    interiorFamily a ∈ diagonalFamilies (R := R) (V := V) n :=
  fun x => interior_sq_zero x a

/-- The constructed uncurrying is the inverse of the actual first-contraction family. -/
theorem uncurryAlternating_interiorFamily {n : Nat}
    (a : V [⋀^Fin (n + 2)]→ₗ[R] R) :
    uncurryAlternating (interiorFamily a) (fun x => interior_sq_zero x a) = a := by
  apply AlternatingMap.ext
  intro v
  change a (Fin.cons (v 0) (Fin.tail v)) = a v
  rw [Fin.cons_self_tail]

/-- Explicit linear equivalence between forms and diagonal-vanishing linear families. -/
def interiorCurryingEquiv (n : Nat) :
    (V [⋀^Fin (n + 2)]→ₗ[R] R) ≃ₗ[R] diagonalFamilies (R := R) (V := V) n where
  toFun a := ⟨interiorFamily a, interiorFamily_mem_diagonalFamilies a⟩
  invFun F := uncurryAlternating F.val F.property
  left_inv a := uncurryAlternating_interiorFamily a
  right_inv F := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact interior_uncurryAlternating F.val F.property x
  map_add' a b := by
    apply Subtype.ext
    exact interiorFamily_add a b
  map_smul' c a := by
    apply Subtype.ext
    exact interiorFamily_smul c a

@[simp] theorem interiorCurryingEquiv_apply (n : Nat)
    (a : V [⋀^Fin (n + 2)]→ₗ[R] R) (x : V) :
    (interiorCurryingEquiv (R := R) (V := V) n a).val x = interior x a := rfl

@[simp] theorem interiorCurryingEquiv_symm_apply (n : Nat)
    (F : diagonalFamilies (R := R) (V := V) n) (v : Fin (n + 2) → V) :
    (interiorCurryingEquiv (R := R) (V := V) n).symm F v = F.val (v 0) (Fin.tail v) := rfl

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart51

/-! Part 52: Lee.LinearAlgebra.ChoiceFreeInteriorDegree
Source SHA256: 5d4b2e269737bf63324f98da2b0a1efbb883269616a72b72de604dde0a6d2512
-/
section LeeChoiceFreePart52




/-!
# Interior multiplication including degree zero

The degree-zero convention is explicit: contraction of a zero-form is zero.
Natural-number truncated subtraction is used only in the output degree. This
extends bilinearity, square-zero, anticommutation, and naturality uniformly to
all nonnegative degrees, including the boundary cases in Lee's Lemma 14.13(a).
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Exterior

variable {R V W U Z : Type*} [CommSemiring R]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
  [AddCommMonoid U] [Module R U] [AddCommMonoid Z] [Module R Z]

/-- Interior multiplication in every degree, zero on degree-zero forms. -/
def interiorDegree (n : Nat) (x : V) :
    (V [⋀^Fin n]→ₗ[R] W) → (V [⋀^Fin (n - 1)]→ₗ[R] W) :=
  match n with
  | 0 => fun _ => 0
  | n + 1 => interior (n := n) x

@[simp] theorem interiorDegree_zero (x : V) (a : V [⋀^Fin 0]→ₗ[R] W) :
    interiorDegree 0 x a = 0 := rfl

@[simp] theorem interiorDegree_succ (n : Nat) (x : V)
    (a : V [⋀^Fin (n + 1)]→ₗ[R] W) :
    interiorDegree (n + 1) x a = interior x a := rfl

theorem interiorDegree_add_form (n : Nat) (x : V)
    (a b : V [⋀^Fin n]→ₗ[R] W) :
    interiorDegree n x (a + b) = interiorDegree n x a + interiorDegree n x b := by
  cases n with
  | zero => exact (zero_add _).symm
  | succ n => exact interior_add_form x a b

theorem interiorDegree_smul_form (n : Nat) (c : R) (x : V)
    (a : V [⋀^Fin n]→ₗ[R] W) :
    interiorDegree n x (c • a) = c • interiorDegree n x a := by
  cases n with
  | zero => exact (smul_zero c).symm
  | succ n => exact interior_smul_form c x a

theorem interiorDegree_zero_form (n : Nat) (x : V) :
    interiorDegree n x (0 : V [⋀^Fin n]→ₗ[R] W) = 0 := by
  cases n <;> rfl

theorem interiorDegree_add_vector (n : Nat) (x y : V)
    (a : V [⋀^Fin n]→ₗ[R] W) :
    interiorDegree n (x + y) a = interiorDegree n x a + interiorDegree n y a := by
  cases n with
  | zero => exact (zero_add _).symm
  | succ n => exact interior_add_vector x y a

theorem interiorDegree_smul_vector (n : Nat) (c : R) (x : V)
    (a : V [⋀^Fin n]→ₗ[R] W) :
    interiorDegree n (c • x) a = c • interiorDegree n x a := by
  cases n with
  | zero => exact (smul_zero c).symm
  | succ n => exact interior_smul_vector c x a

theorem interiorDegree_zero_vector (n : Nat) (a : V [⋀^Fin n]→ₗ[R] W) :
    interiorDegree n (0 : V) a = 0 := by
  cases n with
  | zero => rfl
  | succ n => exact interior_zero_vector a

/-- The native linear contraction operator, with the zero-degree convention. -/
def interiorDegreeLinear (n : Nat) (x : V) :
    (V [⋀^Fin n]→ₗ[R] W) →ₗ[R] (V [⋀^Fin (n - 1)]→ₗ[R] W) where
  toFun := interiorDegree n x
  map_add' := interiorDegree_add_form n x
  map_smul' c a := interiorDegree_smul_form n c x a

/-- The native bilinear contraction operator in every nonnegative degree. -/
def interiorDegreeBilinear (n : Nat) : V →ₗ[R]
    (V [⋀^Fin n]→ₗ[R] W) →ₗ[R] (V [⋀^Fin (n - 1)]→ₗ[R] W) where
  toFun := interiorDegreeLinear n
  map_add' x y := by
    apply LinearMap.ext
    exact interiorDegree_add_vector n x y
  map_smul' c x := by
    apply LinearMap.ext
    exact interiorDegree_smul_vector n c x

/-- Square-zero with degree-zero and degree-one cases included. -/
theorem interiorDegree_sq_zero (n : Nat) (x : V) (a : V [⋀^Fin n]→ₗ[R] W) :
    interiorDegree (n - 1) x (interiorDegree n x a) = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n => exact interior_sq_zero x a

theorem interiorDegree_anticommutator (n : Nat) (x y : V)
    (a : V [⋀^Fin n]→ₗ[R] W) :
    interiorDegree (n - 1) x (interiorDegree n y a) +
      interiorDegree (n - 1) y (interiorDegree n x a) = 0 := by
  cases n with
  | zero => exact zero_add _
  | succ n =>
    cases n with
    | zero => exact zero_add _
    | succ n => exact interior_anticommutator x y a

theorem interiorDegree_pullbackAlternating (n : Nat) (F : U →ₗ[R] V) (x : U)
    (a : V [⋀^Fin n]→ₗ[R] W) :
    interiorDegree n x (pullbackAlternating a F) =
      pullbackAlternating (interiorDegree n (F x) a) F := by
  cases n with
  | zero => rfl
  | succ n => exact interior_pullbackAlternating F x a

theorem interiorDegree_compAlternatingMap (n : Nat) (F : W →ₗ[R] Z) (x : V)
    (a : V [⋀^Fin n]→ₗ[R] W) :
    interiorDegree n x (F.compAlternatingMap a) =
      F.compAlternatingMap (interiorDegree n x a) := by
  cases n with
  | zero =>
    apply AlternatingMap.ext
    intro v
    exact F.map_zero.symm
  | succ n => exact interior_compAlternatingMap F x a

section AdditiveInverses
variable {W' : Type*} [AddCommGroup W'] [Module R W']

theorem interiorDegree_anticomm (n : Nat) (x y : V)
    (a : V [⋀^Fin n]→ₗ[R] W') :
    interiorDegree (n - 1) x (interiorDegree n y a) =
      -interiorDegree (n - 1) y (interiorDegree n x a) :=
  eq_neg_of_add_eq_zero_left (interiorDegree_anticommutator n x y a)

end AdditiveInverses

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart52

/-! Part 53: Lee.LinearAlgebra.ChoiceFreeInteriorExterior
Source SHA256: c30b50701696e0c0ac784b5a8113020d13d38c40a11d5d378e478ad99c989d0d
-/
section LeeChoiceFreePart53





/-!
# Interior multiplication and exterior-product normalization

The scalar laws and pullback law refer to the actual exterior-product interface.
For a positive-degree first factor, uncurrying the family `(i_x a) ∧ b` is
identified with the normalized tail alternation of the original block tensor.
Full alternation therefore has an explicit factorial normalization. These
identities are proved in arbitrary vector spaces without a selected basis.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Exterior

open Function

variable {R V U : Type*} [Field R] [AddCommGroup V] [Module R V]
  [AddCommGroup U] [Module R U]

/-- The module-valued pullback specializes to the earlier scalar pullback. -/
theorem pullbackAlternating_eq_pullback {n : Nat}
    (a : V [⋀^Fin n]→ₗ[R] R) (F : U →ₗ[R] V) :
    pullbackAlternating a F = pullback a F := by
  apply AlternatingMap.ext
  intro v
  rfl

theorem interior_pullback {n : Nat} (F : U →ₗ[R] V) (x : U)
    (a : V [⋀^Fin (n + 1)]→ₗ[R] R) :
    interior x (pullback a F) = pullback (interior (F x) a) F := by
  rw [← pullbackAlternating_eq_pullback, ← pullbackAlternating_eq_pullback]
  exact interior_pullbackAlternating F x a

/-- Insertion into a transported tensor separates the first block directly. -/
theorem interiorMultilinear_tensor {m n : Nat} (x : V)
    (a : MultilinearMap R (fun _ : Fin (m + 1) => V) R) (b : MultilinearMap R (fun _ : Fin n => V) R) :
    interiorMultilinear x
      (regradeMultilinear (Nat.add_right_comm m 1 n) (tensor a b)) =
        tensor (interiorMultilinear x a) b := by
  apply MultilinearMap.ext
  intro v
  rw [interiorMultilinear_apply, regradeMultilinear_apply, tensor_apply, tensor_apply,
    interiorMultilinear_apply]
  have hl : leftArgs (fun i => (Fin.cons x v : Fin (m + n + 1) → V)
      (Fin.cast (Nat.add_right_comm m 1 n) i)) = Fin.cons x (leftArgs v) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => rfl
  have hr : rightArgs (fun i => (Fin.cons x v : Fin (m + n + 1) → V)
      (Fin.cast (Nat.add_right_comm m 1 n) i)) = rightArgs v := by
    funext i
    change (Fin.cons x v : Fin (m + n + 1) → V)
      (Fin.cast (Nat.add_right_comm m 1 n) (Fin.natAdd (m + 1) i)) =
      v (Fin.natAdd m i)
    have he : Fin.cast (Nat.add_right_comm m 1 n) (Fin.natAdd (m + 1) i) =
        (Fin.natAdd m i).succ := by
      apply Fin.ext
      change m + 1 + i.val = m + i.val + 1
      omega
    rw [he, Fin.cons_succ]
  rw [hl, hr]

variable [CharZero R]

theorem interior_wedge_scalar_left {n : Nat} (c : R) (x : V)
    (a : V [⋀^Fin (n + 1)]→ₗ[R] R) :
    interior x (regrade (Nat.zero_add (n + 1)) (wedge (scalar c) a)) =
      c • interior x a := by
  rw [wedge_scalar_left, interior_smul_form]

theorem interior_wedge_scalar_right {n : Nat} (c : R) (x : V)
    (a : V [⋀^Fin (n + 1)]→ₗ[R] R) :
    interior x (regrade (Nat.add_zero (n + 1)) (wedge a (scalar c))) =
      c • interior x a := by
  rw [wedge_scalar_right, interior_smul_form]

/-- The first-factor term in the exterior derivation rule is linear in its vector. -/
def interiorWedgeLeftFamily {m n : Nat}
    (a : V [⋀^Fin (m + 1)]→ₗ[R] R) (b : V [⋀^Fin n]→ₗ[R] R) :
    V →ₗ[R] (V [⋀^Fin (m + n)]→ₗ[R] R) where
  toFun x := wedge (interior x a) b
  map_add' x y := by rw [interior_add_vector, wedge_add_left]
  map_smul' c x := by rw [interior_smul_vector, wedge_smul_left, RingHom.id_apply]

@[simp] theorem interiorWedgeLeftFamily_apply {m n : Nat}
    (a : V [⋀^Fin (m + 1)]→ₗ[R] R) (b : V [⋀^Fin n]→ₗ[R] R) (x : V) :
    interiorWedgeLeftFamily a b x = wedge (interior x a) b := rfl

/-- Uncurrying the first-factor term is exactly a normalized tail average. -/
theorem uncurry_interiorWedgeLeftFamily {m n : Nat}
    (a : V [⋀^Fin (m + 1)]→ₗ[R] R) (b : V [⋀^Fin n]→ₗ[R] R) :
    uncurryAlternatingInput (interiorWedgeLeftFamily a b) =
      coefficient (R := R) m n • alternatizeTail
        (regradeMultilinear (Nat.add_right_comm m 1 n)
          (tensor a.toMultilinearMap b.toMultilinearMap)) := by
  apply MultilinearMap.ext
  intro v
  have h := congrArg (fun c : MultilinearMap R (fun _ : Fin (m + n) => V) R => c (Fin.tail v))
    (interiorMultilinear_alternatizeTail (v 0)
      (regradeMultilinear (Nat.add_right_comm m 1 n)
        (tensor a.toMultilinearMap b.toMultilinearMap)))
  rw [interiorMultilinear_apply, Fin.cons_self_tail, interiorMultilinear_tensor,
    interiorMultilinear_toMultilinearMap] at h
  change wedge (interior (v 0) a) b (Fin.tail v) =
    coefficient m n * alternatizeTail
      (regradeMultilinear (Nat.add_right_comm m 1 n)
        (tensor a.toMultilinearMap b.toMultilinearMap)) v
  rw [wedge_apply, h]

/-- Full alternation of the first-factor term has the explicit lower factorial coefficient. -/
theorem alternatize_uncurry_interiorWedgeLeftFamily {m n : Nat}
    (a : V [⋀^Fin (m + 1)]→ₗ[R] R) (b : V [⋀^Fin n]→ₗ[R] R) :
    Alternation.alternatize (uncurryAlternatingInput (interiorWedgeLeftFamily a b)) =
      coefficient (R := R) m n •
        regradeMultilinear (Nat.add_right_comm m 1 n)
          (Alternation.alternatize (tensor a.toMultilinearMap b.toMultilinearMap)) := by
  rw [uncurry_interiorWedgeLeftFamily, Alternation.alternatize_smul,
    alternatize_alternatizeTail, ← regradeMultilinear_alternatize]

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart53

/-! Part 54: Lee.LinearAlgebra.ChoiceFreeInteriorNormalization
Source SHA256: 714a1a697589331f5639b5dfc2c3b97843e311b742d70b86128cbe56e6ac0aec
-/
section LeeChoiceFreePart54





/-! # Normalization of the two terms in the exterior derivation rule -/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Exterior

variable {R V : Type*} [Field R] [AddCommGroup V] [Module R V]

local instance interiorNormalizationInv : Inv R := DivisionRing.toDivInvMonoid.toInv

theorem regrade_toMultilinearMap {m n : Nat} (h : m = n)
    (a : V [⋀^Fin m]→ₗ[R] R) :
    (regrade h a).toMultilinearMap = regradeMultilinear h a.toMultilinearMap := by
  cases h
  rfl

theorem regradeMultilinear_injective {m n : Nat} (h : m = n) :
    Function.Injective (regradeMultilinear (R := R) (V := V) h) := by
  cases h
  intro a b hab
  exact hab

theorem regradeMultilinear_trans {l m n : Nat} (h : l = m) (k : m = n)
    (a : MultilinearMap R (fun _ : Fin l => V) R) :
    regradeMultilinear k (regradeMultilinear h a) = regradeMultilinear (h.trans k) a := by
  cases h
  cases k
  rfl

theorem interior_regrade {m n : Nat} (h : m = n) (x : V)
    (a : V [⋀^Fin (m + 1)]→ₗ[R] R) :
    interior x (regrade (congrArg (fun k => k + 1) h) a) = regrade h (interior x a) := by
  cases h
  rfl

/-- Transport a linear family along an actual equality of its value degrees. -/
def regradeFamily {m n : Nat} (h : m = n)
    (F : V →ₗ[R] (V [⋀^Fin m]→ₗ[R] R)) : V →ₗ[R] (V [⋀^Fin n]→ₗ[R] R) where
  toFun x := regrade h (F x)
  map_add' x y := by rw [F.map_add, regrade_add]
  map_smul' c x := by rw [F.map_smul, regrade_smul, RingHom.id_apply]

theorem uncurryAlternatingInput_regradeFamily {m n : Nat} (h : m = n)
    (F : V →ₗ[R] (V [⋀^Fin m]→ₗ[R] R)) :
    uncurryAlternatingInput (regradeFamily h F) =
      regradeMultilinear (congrArg (fun k => k + 1) h) (uncurryAlternatingInput F) := by
  cases h
  rfl

theorem uncurryAlternatingInput_add {n : Nat}
    (F G : V →ₗ[R] (V [⋀^Fin n]→ₗ[R] R)) :
    uncurryAlternatingInput (F + G) = uncurryAlternatingInput F + uncurryAlternatingInput G := rfl

theorem uncurryAlternatingInput_smul {n : Nat} (c : R)
    (F : V →ₗ[R] (V [⋀^Fin n]→ₗ[R] R)) :
    uncurryAlternatingInput (c • F) = c • uncurryAlternatingInput F := rfl

theorem sign_product_neighbor (m n : Nat) :
    (-1 : R) ^ (m * n) * (-1 : R) ^ (m * (n + 1)) = (-1 : R) ^ m := by
  rw [Nat.mul_add, Nat.mul_one, pow_add, ← mul_assoc, ← mul_pow,
    neg_mul_neg, one_mul, one_pow, one_mul]

variable [CharZero R]

/-- The first normalization step, with only explicit nonzero factorial inverses. -/
theorem coefficient_first_step (m n : Nat) :
    ((m + n + 1 : Nat) : R) * coefficient (R := R) m n =
      ((m + 1 : Nat) : R) * coefficient (R := R) (m + 1) n := by
  have hp : ((m + 1 : Nat) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hd : (m.factorial : R) * (n.factorial : R) ≠ 0 := by
    have h : ((m.factorial * n.factorial : Nat) : R) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero m) (Nat.factorial_ne_zero n))
    simpa only [Nat.cast_mul] using h
  unfold coefficient
  rw [Nat.add_right_comm m 1 n, Nat.factorial_succ, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_mul,
    mul_assoc ((m + 1 : Nat) : R) (m.factorial : R) (n.factorial : R),
    inverse_mul_of_ne_zero _ _ hp hd]
  calc
    ((m + n + 1 : Nat) : R) * (( (m + n).factorial : R) *
        ((m.factorial : R) * (n.factorial : R))⁻¹) =
      (((m + 1 : Nat) : R) * ((m + 1 : Nat) : R)⁻¹) *
        (((m + n + 1 : Nat) : R) * ((m + n).factorial : R) *
          ((m.factorial : R) * (n.factorial : R))⁻¹) := by
        rw [mul_inv_cancel₀ hp, one_mul, mul_assoc]
    _ = _ := by simp only [mul_assoc, mul_left_comm, mul_comm]

/-- Multiplying full alternation of the first-factor term by the total degree
gives the first degree times the actual exterior product. -/
theorem normalize_interiorWedgeLeftFamily {m n : Nat}
    (a : V [⋀^Fin (m + 1)]→ₗ[R] R) (b : V [⋀^Fin n]→ₗ[R] R) :
    ((m + n + 1 : Nat) : R) •
        Alternation.alternatize (uncurryAlternatingInput (interiorWedgeLeftFamily a b)) =
      ((m + 1 : Nat) : R) •
        (regrade (Nat.add_right_comm m 1 n) (wedge a b)).toMultilinearMap := by
  rw [alternatize_uncurry_interiorWedgeLeftFamily, regrade_toMultilinearMap]
  let t : MultilinearMap R (fun _ : Fin ((m + 1) + n) => V) R :=
    tensor a.toMultilinearMap b.toMultilinearMap
  change ((m + n + 1 : Nat) : R) •
      (coefficient m n • regradeMultilinear (Nat.add_right_comm m 1 n)
        (Alternation.alternatize t)) =
    ((m + 1 : Nat) : R) • regradeMultilinear (Nat.add_right_comm m 1 n)
      (coefficient (m + 1) n • Alternation.alternatize t)
  rw [regradeMultilinear_smul, ← mul_smul, ← mul_smul, coefficient_first_step]

/-- The second-factor term is an actual linear family of alternating maps. -/
def interiorWedgeRightFamily {m n : Nat}
    (a : V [⋀^Fin m]→ₗ[R] R) (b : V [⋀^Fin (n + 1)]→ₗ[R] R) :
    V →ₗ[R] (V [⋀^Fin (m + n)]→ₗ[R] R) where
  toFun x := wedge a (interior x b)
  map_add' x y := by rw [interior_add_vector, wedge_add_right]
  map_smul' c x := by rw [interior_smul_vector, wedge_smul_right, RingHom.id_apply]

theorem interiorWedgeRightFamily_switch {m n : Nat}
    (a : V [⋀^Fin m]→ₗ[R] R) (b : V [⋀^Fin (n + 1)]→ₗ[R] R) :
    regradeFamily (Nat.add_comm m n) (interiorWedgeRightFamily a b) =
      (-1 : R) ^ (m * n) • interiorWedgeLeftFamily b a := by
  apply LinearMap.ext
  intro x
  change regrade (Nat.add_comm m n) (wedge a (interior x b)) =
    (-1 : R) ^ (m * n) • wedge (interior x b) a
  simpa only [Nat.mul_comm] using wedge_graded_comm (interior x b) a

/-- Full alternation of the second-factor term has the complementary degree,
and the sign determined by moving its distinguished input through the first block. -/
theorem normalize_interiorWedgeRightFamily {m n : Nat}
    (a : V [⋀^Fin m]→ₗ[R] R) (b : V [⋀^Fin (n + 1)]→ₗ[R] R) :
    ((m + n + 1 : Nat) : R) •
        Alternation.alternatize (uncurryAlternatingInput (interiorWedgeRightFamily a b)) =
      ((n + 1 : Nat) : R) • ((-1 : R) ^ m • (wedge a b).toMultilinearMap) := by
  let h : m + n = n + m := Nat.add_comm m n
  let H : (m + n) + 1 = (n + m) + 1 := congrArg (fun k => k + 1) h
  apply regradeMultilinear_injective H
  rw [regradeMultilinear_smul, regradeMultilinear_alternatize,
    ← uncurryAlternatingInput_regradeFamily h (interiorWedgeRightFamily a b),
    interiorWedgeRightFamily_switch, uncurryAlternatingInput_smul,
    Alternation.alternatize_smul, smul_comm ((m + n + 1 : Nat) : R),
    regradeMultilinear_smul, regradeMultilinear_smul]
  have he : ((m + n + 1 : Nat) : R) = ((n + m + 1 : Nat) : R) := congrArg Nat.cast H
  rw [he, normalize_interiorWedgeLeftFamily]
  have hs : (regrade (Nat.add_right_comm n 1 m) (wedge b a)).toMultilinearMap =
      (-1 : R) ^ (m * (n + 1)) •
        regradeMultilinear H (wedge a b).toMultilinearMap := by
    have hh := congrArg (regrade H) (wedge_graded_comm a b)
    rw [regrade_smul, regrade_trans] at hh
    have hc : (Nat.add_comm (n + 1) m).trans H = Nat.add_right_comm n 1 m := rfl
    rw [hc] at hh
    have hm := congrArg AlternatingMap.toMultilinearMap hh
    change (regrade (Nat.add_right_comm n 1 m) (wedge (m := n + 1) (n := m) b a)).toMultilinearMap =
      (-1 : R) ^ (m * (n + 1)) •
        (regrade H (wedge (m := m) (n := n + 1) a b)).toMultilinearMap at hm
    rw [regrade_toMultilinearMap H] at hm
    exact hm
  rw [hs, smul_comm ((-1 : R) ^ (m * n)) ((n + 1 : Nat) : R),
    ← mul_smul ((-1 : R) ^ (m * n)) ((-1 : R) ^ (m * (n + 1))),
    sign_product_neighbor]

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart54

/-! Part 55: Lee.LinearAlgebra.ChoiceFreeInteriorDerivation
Source SHA256: d405261e55ef664ee5bdcb78f67e3762bd831d40b7fcd6774459fa35f79c7175
-/
section LeeChoiceFreePart55




/-! # The uncurried candidate exterior derivation -/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Exterior

variable {R V : Type*} [Field R] [AddCommGroup V] [Module R V] [CharZero R]

local instance interiorDerivationInv : Inv R := DivisionRing.toDivInvMonoid.toInv

/-- The two actual terms in the positive-degree exterior derivation rule. -/
def interiorDerivationFamily {m n : Nat}
    (a : V [⋀^Fin (m + 1)]→ₗ[R] R) (b : V [⋀^Fin (n + 1)]→ₗ[R] R) :
    V →ₗ[R] (V [⋀^Fin (m + n + 1)]→ₗ[R] R) :=
  interiorWedgeLeftFamily a b + (-1 : R) ^ (m + 1) •
    regradeFamily (Nat.add_right_comm m 1 n) (interiorWedgeRightFamily a b)

@[simp] theorem interiorDerivationFamily_apply {m n : Nat}
    (a : V [⋀^Fin (m + 1)]→ₗ[R] R) (b : V [⋀^Fin (n + 1)]→ₗ[R] R) (x : V) :
    interiorDerivationFamily a b x = wedge (interior x a) b +
      (-1 : R) ^ (m + 1) • regrade (Nat.add_right_comm m 1 n) (wedge a (interior x b)) := rfl

/-- The full alternating part of the uncurried candidate is the actual wedge. -/
theorem alternatize_uncurry_interiorDerivationFamily {m n : Nat}
    (a : V [⋀^Fin (m + 1)]→ₗ[R] R) (b : V [⋀^Fin (n + 1)]→ₗ[R] R) :
    Alternation.alternatize (uncurryAlternatingInput (interiorDerivationFamily a b)) =
      (regrade (congrArg (fun k => k + 1) (Nat.add_right_comm m 1 n))
        (wedge (m := m + 1) (n := n + 1) a b)).toMultilinearMap := by
  let H : (m + 1 + n) + 1 = (m + n + 1) + 1 :=
    congrArg (fun k => k + 1) (Nat.add_right_comm m 1 n)
  let t : MultilinearMap R (fun _ : Fin (m + n + 2) => V) R :=
    (regrade H (wedge (m := m + 1) (n := n + 1) a b)).toMultilinearMap
  let s : R := (-1 : R) ^ (m + 1)
  have hL : ((m + n + 2 : Nat) : R) •
      Alternation.alternatize (uncurryAlternatingInput (interiorWedgeLeftFamily a b)) =
        ((m + 1 : Nat) : R) • t := normalize_interiorWedgeLeftFamily a b
  have hR := congrArg (regradeMultilinear H) (normalize_interiorWedgeRightFamily a b)
  rw [regradeMultilinear_smul, regradeMultilinear_smul, regradeMultilinear_smul] at hR
  have hN : (((m + 1) + n + 1 : Nat) : R) = ((m + n + 2 : Nat) : R) :=
    congrArg Nat.cast H
  rw [hN] at hR
  have ht : regradeMultilinear H (wedge (m := m + 1) (n := n + 1) a b).toMultilinearMap = t :=
    (regrade_toMultilinearMap H (wedge (m := m + 1) (n := n + 1) a b)).symm
  rw [ht] at hR
  have hs : s * s = 1 := by
    change (-1 : R) ^ (m + 1) * (-1 : R) ^ (m + 1) = 1
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have hPQ : ((m + 1 : Nat) : R) + ((n + 1 : Nat) : R) = ((m + n + 2 : Nat) : R) := by
    rw [← Nat.cast_add]
    apply congrArg Nat.cast
    omega
  have htotal : ((m + n + 2 : Nat) : R) •
      Alternation.alternatize (uncurryAlternatingInput (interiorDerivationFamily a b)) =
        ((m + n + 2 : Nat) : R) • t := by
    rw [interiorDerivationFamily, uncurryAlternatingInput_add,
      uncurryAlternatingInput_smul, uncurryAlternatingInput_regradeFamily,
      Alternation.alternatize_add, Alternation.alternatize_smul,
      ← regradeMultilinear_alternatize, smul_add]
    change ((m + n + 2 : Nat) : R) •
        Alternation.alternatize (uncurryAlternatingInput (interiorWedgeLeftFamily a b)) +
      ((m + n + 2 : Nat) : R) • (s • regradeMultilinear H
        (Alternation.alternatize (uncurryAlternatingInput (interiorWedgeRightFamily a b)))) = _
    rw [smul_comm ((m + n + 2 : Nat) : R) s, hL, hR]
    change ((m + 1 : Nat) : R) • t + s • (((n + 1 : Nat) : R) • (s • t)) = _
    rw [smul_comm s ((n + 1 : Nat) : R), ← mul_smul s s, hs, one_smul,
      ← add_smul, hPQ]
  have hne : ((m + n + 2 : Nat) : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m + n + 1))
  have hc := congrArg (fun u : MultilinearMap R (fun _ : Fin (m + n + 2) => V) R =>
    ((m + n + 2 : Nat) : R)⁻¹ • u) htotal
  rw [← mul_smul, ← mul_smul, inv_mul_cancel₀ hne, one_smul, one_smul] at hc
  exact hc

/-- Once the diagonal condition is established, normalization proves the actual
interior-wedge identity; the condition is discharged by degree induction later. -/
theorem interior_wedge_of_diagonal {m n : Nat}
    (a : V [⋀^Fin (m + 1)]→ₗ[R] R) (b : V [⋀^Fin (n + 1)]→ₗ[R] R)
    (hD : ∀ x, interior x (interiorDerivationFamily a b x) = 0) (x : V) :
    interior x (regrade (congrArg (fun k => k + 1) (Nat.add_right_comm m 1 n))
      (wedge (m := m + 1) (n := n + 1) a b)) = interiorDerivationFamily a b x := by
  have h := alternatize_uncurry_interiorDerivationFamily a b
  rw [Alternation.alternatize_of_isAlternating _
    (uncurryAlternatingInput_isAlternating (interiorDerivationFamily a b) hD)] at h
  apply AlternatingMap.ext
  intro v
  have he := congrArg (fun c : MultilinearMap R (fun _ : Fin (m + n + 2) => V) R => c (Fin.cons x v)) h
  change interiorDerivationFamily a b ((Fin.cons x v : Fin (m + n + 2) → V) 0)
    (Fin.tail (Fin.cons x v : Fin (m + n + 2) → V)) = _ at he
  rw [Fin.cons_zero, Fin.tail_cons] at he
  exact he.symm

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart55

/-! Part 56: Lee.LinearAlgebra.ChoiceFreeInteriorScalarCases
Source SHA256: 1bf1f920b3d68e7e75fbbe0f3d17d15e6973871843d424ad1d758f84c8d77c3d
-/
section LeeChoiceFreePart56




/-!
# Scalar boundary cases for the interior-product derivation

Every zero-form is its actual scalar value. The two boundary identities below
use the already proved scalar exterior-product laws, with only the exact
degree transport needed by the induction on the two positive input degrees.
-/

@[expose] public section
set_option autoImplicit false

namespace Lee.ChoiceFree.Exterior

variable {R V : Type*} [Field R] [AddCommGroup V] [Module R V]

/-- A zero-form is its scalar value on the unique empty argument tuple. -/
theorem zeroForm_eq_scalar (a : V [⋀^Fin 0]→ₗ[R] R) :
    a = scalar (a Fin.elim0) := by
  apply AlternatingMap.ext
  intro v
  change a v = a Fin.elim0
  apply congrArg a
  funext i
  exact Fin.elim0 i

variable [CharZero R]

/-- The first scalar boundary in the contraction derivation induction. -/
theorem interior_wedge_first_degree_one {n : Nat} (x : V)
    (a : V [⋀^Fin 1]→ₗ[R] R) (b : V [⋀^Fin (n + 1)]→ₗ[R] R) :
    interior (n := 0 + n) x (wedge (m := 0) (n := n + 1) (interior x a) b) =
      wedge (m := 0) (n := n) (interior x a) (interior x b) := by
  rw [zeroForm_eq_scalar (interior x a)]
  apply AlternatingMap.ext
  intro v
  have h : rightArgs (m := 0) (n := n + 1) (Fin.cons x v) =
      Fin.cons x (rightArgs (m := 0) (n := n) v) := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [interior_apply, wedge_scalar_left_apply (n := n + 1),
    wedge_scalar_left_apply (n := n), h]
  rfl

/-- The last scalar boundary, with the exact native degree transport. -/
theorem interior_wedge_last_degree_one {m : Nat} (x : V)
    (a : V [⋀^Fin (m + 1)]→ₗ[R] R) (b : V [⋀^Fin 1]→ₗ[R] R) :
    interior x (regrade (Nat.add_right_comm m 1 0) (wedge a (interior x b))) =
      wedge (interior x a) (interior x b) := by
  rw [zeroForm_eq_scalar (interior x b)]
  apply AlternatingMap.ext
  intro v
  rw [interior_apply, regrade_apply, wedge_scalar_right_apply,
    wedge_scalar_right_apply, interior_apply]
  congr 1

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart56

/-! Part 57: Lee.LinearAlgebra.ChoiceFreeInteriorLeibniz
Source SHA256: a031844132220d78443a679f37a06e253576ec258f3b7e1951d81ab33c57f0a7
-/
section LeeChoiceFreePart57





/-!
# The full graded Leibniz rule for interior multiplication

The proof is by strong induction on total degree. The two lower-degree
interior-wedge rules and square-zero make the candidate linear family vanish
on its first diagonal. The explicit diagonal currying criterion makes its
uncurrying alternating. The proved normalization then identifies it with the
actual exterior product. No finite-dimensionality or decomposable-form
spanning theorem is assumed.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Exterior

variable {R V : Type*} [Field R] [AddCommGroup V] [Module R V] [CharZero R]

omit [CharZero R] in
theorem interior_regrade_injective {m n : Nat} (h : m = n) :
    Function.Injective (regrade (R := R) (V := V) h) := by
  cases h
  intro a b hab
  exact hab

omit [CharZero R] in
theorem interior_regrade_zero {m n : Nat} (h : m = n) :
    regrade (R := R) (V := V) h (0 : V [⋀^Fin m]→ₗ[R] R) = 0 := by
  cases h
  rfl

/-- The actual interior-wedge identity at two positive input degrees. -/
def InteriorWedgeRule (m n : Nat) : Prop :=
  ∀ (x : V) (a : V [⋀^Fin (m + 1)]→ₗ[R] R) (b : V [⋀^Fin (n + 1)]→ₗ[R] R),
    interior x (regrade (congrArg (fun k => k + 1) (Nat.add_right_comm m 1 n))
      (wedge (m := m + 1) (n := n + 1) a b)) = interiorDerivationFamily a b x

/-- The lower-degree rule simplifies a contraction of the first-factor term. -/
theorem interior_wedge_repeat_left {m n : Nat}
    (h : InteriorWedgeRule (R := R) (V := V) m n) (x : V)
    (a : V [⋀^Fin (m + 2)]→ₗ[R] R) (b : V [⋀^Fin (n + 1)]→ₗ[R] R) :
    interior (n := (m + 1) + n) x
      (wedge (m := m + 1) (n := n + 1) (interior x a) b) =
      (-1 : R) ^ (m + 1) • wedge (interior x a) (interior x b) := by
  apply interior_regrade_injective (Nat.add_right_comm m 1 n)
  rw [← interior_regrade (Nat.add_right_comm m 1 n) x
    (wedge (m := m + 1) (n := n + 1) (interior x a) b)]
  rw [h x (interior x a) b, interiorDerivationFamily_apply,
    interior_sq_zero, wedge_zero_left, zero_add, regrade_smul]

/-- The other lower-degree rule simplifies a contraction of the second-factor term. -/
theorem interior_wedge_repeat_right {m n : Nat}
    (h : InteriorWedgeRule (R := R) (V := V) m n) (x : V)
    (a : V [⋀^Fin (m + 1)]→ₗ[R] R) (b : V [⋀^Fin (n + 2)]→ₗ[R] R) :
    interior x (regrade (Nat.add_right_comm m 1 (n + 1))
      (wedge (m := m + 1) (n := n + 1) a (interior x b))) =
        wedge (interior x a) (interior x b) := by
  have hh := h x a (interior x b)
  rw [interiorDerivationFamily_apply, interior_sq_zero, wedge_zero_right,
    interior_regrade_zero, smul_zero, add_zero] at hh
  exact hh

/-- Strong induction discharges every lower-degree premise in the derivation rule. -/
theorem interior_wedge_rule (m n : Nat) : InteriorWedgeRule (R := R) (V := V) m n := by
  have H : ∀ k : Nat, ∀ m n : Nat, m + n = k →
      InteriorWedgeRule (R := R) (V := V) m n := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro m n hsum x a b
      apply interior_wedge_of_diagonal a b ?_ x
      intro y
      rw [interiorDerivationFamily_apply, interior_add_form, interior_smul_form]
      have hL : interior (n := m + n) y
          (wedge (m := m) (n := n + 1) (interior y a) b) =
          (-1 : R) ^ m • wedge (interior y a) (interior y b) := by
        cases m with
        | zero =>
          simpa only [pow_zero, one_smul] using interior_wedge_first_degree_one y a b
        | succ m =>
          exact interior_wedge_repeat_left
            (ih (m + n) (by omega) m n rfl) y a b
      have hR : interior y (regrade (Nat.add_right_comm m 1 n)
          (wedge (m := m + 1) (n := n) a (interior y b))) =
            wedge (interior y a) (interior y b) := by
        cases n with
        | zero => exact interior_wedge_last_degree_one y a b
        | succ n =>
          exact interior_wedge_repeat_right
            (ih (m + n) (by omega) m n rfl) y a b
      rw [hL, hR, pow_succ, mul_neg_one, ← add_smul, add_neg_cancel, zero_smul]
  exact H (m + n) m n rfl

/-- Interior multiplication is a graded derivation of the actual exterior product.
The degree transports are explicit; the scalar boundary cases are proved separately. -/
theorem interior_wedge {m n : Nat} (x : V)
    (a : V [⋀^Fin (m + 1)]→ₗ[R] R) (b : V [⋀^Fin (n + 1)]→ₗ[R] R) :
    interior x (regrade (congrArg (fun k => k + 1) (Nat.add_right_comm m 1 n))
      (wedge (m := m + 1) (n := n + 1) a b)) =
        wedge (interior x a) b + (-1 : R) ^ (m + 1) •
          regrade (Nat.add_right_comm m 1 n)
            (wedge (m := m + 1) (n := n) a (interior x b)) :=
  interior_wedge_rule (R := R) (V := V) m n x a b

/-- The degree-zero first-factor boundary for arbitrary actual zero-forms. -/
theorem interior_wedge_zero_left {n : Nat} (x : V)
    (a : V [⋀^Fin 0]→ₗ[R] R) (b : V [⋀^Fin (n + 1)]→ₗ[R] R) :
    interior (n := n) x (regrade (Nat.zero_add (n + 1))
      (wedge (m := 0) (n := n + 1) a b)) =
        regrade (Nat.zero_add n) (wedge (m := 0) (n := n) a (interior x b)) := by
  rw [zeroForm_eq_scalar a, interior_wedge_scalar_left, wedge_scalar_left]

/-- The degree-zero second-factor boundary for arbitrary actual zero-forms. -/
theorem interior_wedge_zero_right {n : Nat} (x : V)
    (a : V [⋀^Fin (n + 1)]→ₗ[R] R) (b : V [⋀^Fin 0]→ₗ[R] R) :
    interior (n := n) x (regrade (Nat.add_zero (n + 1))
      (wedge (m := n + 1) (n := 0) a b)) =
        regrade (Nat.add_zero n) (wedge (m := n) (n := 0) (interior x a) b) := by
  rw [zeroForm_eq_scalar b, interior_wedge_scalar_right, wedge_scalar_right]

/-- The remaining scalar-scalar boundary uses the explicit zero-degree convention. -/
theorem interior_wedge_zero_zero (x : V)
    (a b : V [⋀^Fin 0]→ₗ[R] R) :
    interiorDegree 0 x (wedge (m := 0) (n := 0) a b) = 0 := rfl

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart57

