module

public import PhiMeans.ChoiceFreeCore
public import Mathlib.Algebra.Field.MinimalAxioms
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Constructive fractions

Unreduced integer fractions with positive denominators give a concrete base for
bracketed cuts. Arithmetic descends by cross multiplication, and Boolean
comparisons give the quotient the decidable order of an ordered field.
-/

namespace PhiMeans.ChoiceFree

structure Fraction where
  num : Int
  den : Int
  den_pos : 0 < den

namespace Fraction

def Rel (a b : Fraction) : Prop := a.num * b.den = b.num * a.den

def crossLE (a b : Fraction) : Prop := a.num * b.den ≤ b.num * a.den

theorem eqv : Equivalence Rel where
  refl a := rfl
  symm h := Eq.symm h
  trans {a b c} hab hbc := by
    change a.num * b.den = b.num * a.den at hab
    change b.num * c.den = c.num * b.den at hbc
    change a.num * c.den = c.num * a.den
    apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt b.den_pos)
    calc
      (a.num * c.den) * b.den = (a.num * b.den) * c.den := by ring
      _ = (b.num * c.den) * a.den := by rw [hab]; ring
      _ = (c.num * a.den) * b.den := by rw [hbc]; ring

def setoid : Setoid Fraction := ⟨Rel, eqv⟩

def zero : Fraction := ⟨0, 1, by decide⟩

def add (a b : Fraction) : Fraction :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def neg (a : Fraction) : Fraction := ⟨-a.num, a.den, a.den_pos⟩

theorem add_comm (a b : Fraction) : Rel (a.add b) (b.add a) := by
  change (a.num * b.den + b.num * a.den) * (b.den * a.den) =
    (b.num * a.den + a.num * b.den) * (a.den * b.den)
  ring

theorem add_assoc (a b c : Fraction) : Rel ((a.add b).add c) (a.add (b.add c)) := by
  change ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) *
      (a.den * (b.den * c.den)) =
    (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) *
      ((a.den * b.den) * c.den)
  ring

theorem add_zero (a : Fraction) : Rel (a.add zero) a := by
  change (a.num * 1 + 0 * a.den) * a.den = a.num * (a.den * 1)
  ring

theorem zero_add (a : Fraction) : Rel (zero.add a) a :=
  eqv.trans (add_comm _ _) (add_zero _)

theorem neg_add_cancel (a : Fraction) : Rel (a.neg.add a) zero := by
  change ((-a.num) * a.den + a.num * a.den) * 1 = 0 * (a.den * a.den)
  ring

theorem neg_congr {a b : Fraction} (h : Rel a b) : Rel a.neg b.neg := by
  change (-a.num) * b.den = (-b.num) * a.den
  change a.num * b.den = b.num * a.den at h
  simp only [Int.neg_mul, h]

theorem add_congr_left {a a' : Fraction} (h : Rel a a') (b : Fraction) :
    Rel (a.add b) (a'.add b) := by
  change (a.num * b.den + b.num * a.den) * (a'.den * b.den) =
    (a'.num * b.den + b.num * a'.den) * (a.den * b.den)
  calc
    _ = (a.num * a'.den) * b.den ^ 2 + b.num * a.den * a'.den * b.den := by ring
    _ = (a'.num * a.den) * b.den ^ 2 + b.num * a.den * a'.den * b.den := by rw [h]
    _ = _ := by ring

theorem add_congr {a a' b b' : Fraction} (ha : Rel a a') (hb : Rel b b') :
    Rel (a.add b) (a'.add b') :=
  eqv.trans (add_congr_left ha b)
    (eqv.trans (add_comm a' b) (eqv.trans (add_congr_left hb a') (add_comm b' a')))

theorem crossLE_congr_left {a a' b : Fraction} (h : Rel a a')
    (h₁ : crossLE a b) : crossLE a' b := by
  change a'.num * b.den ≤ b.num * a'.den
  apply Int.le_of_mul_le_mul_right _ a.den_pos
  calc
    _ = (a.num * b.den) * a'.den := by
      calc
        _ = (a'.num * a.den) * b.den := by ring
        _ = (a.num * a'.den) * b.den := by rw [h]
        _ = _ := by ring
    _ ≤ (b.num * a.den) * a'.den := Int.mul_le_mul_of_nonneg_right h₁ (Int.le_of_lt a'.den_pos)
    _ = _ := by ring

theorem crossLE_congr_right {a b b' : Fraction} (h : Rel b b')
    (h₁ : crossLE a b) : crossLE a b' := by
  change a.num * b'.den ≤ b'.num * a.den
  apply Int.le_of_mul_le_mul_right _ b.den_pos
  calc
    _ = (a.num * b.den) * b'.den := by ring
    _ ≤ (b.num * a.den) * b'.den := Int.mul_le_mul_of_nonneg_right h₁ (Int.le_of_lt b'.den_pos)
    _ = (b.num * b'.den) * a.den := by ring
    _ = (b'.num * b.den) * a.den := by rw [h]
    _ = _ := by ring

theorem crossLE_congr {a a' b b' : Fraction} (ha : Rel a a') (hb : Rel b b') :
    crossLE a b ↔ crossLE a' b' :=
  ⟨fun h => crossLE_congr_right hb (crossLE_congr_left ha h),
    fun h => crossLE_congr_right (eqv.symm hb) (crossLE_congr_left (eqv.symm ha) h)⟩

theorem crossLE_refl (a : Fraction) : crossLE a a := Int.le_refl _

theorem crossLE_trans {a b c : Fraction} (hab : crossLE a b) (hbc : crossLE b c) :
    crossLE a c := by
  change a.num * c.den ≤ c.num * a.den
  apply Int.le_of_mul_le_mul_right _ b.den_pos
  calc
    _ = (a.num * b.den) * c.den := by ring
    _ ≤ (b.num * a.den) * c.den := Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt c.den_pos)
    _ = (b.num * c.den) * a.den := by ring
    _ ≤ (c.num * b.den) * a.den := Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt a.den_pos)
    _ = _ := by ring

theorem crossLE_antisymm {a b : Fraction} (h₁ : crossLE a b) (h₂ : crossLE b a) : Rel a b :=
  Int.le_antisymm h₁ h₂

theorem crossLE_total (a b : Fraction) : crossLE a b ∨ crossLE b a := Int.le_total ..

theorem add_crossLE_left {a b : Fraction} (h : crossLE a b) (c : Fraction) :
    crossLE (a.add c) (b.add c) := by
  change (a.num * c.den + c.num * a.den) * (b.den * c.den) ≤
    (b.num * c.den + c.num * b.den) * (a.den * c.den)
  have h' := Int.mul_le_mul_of_nonneg_right h
    (Int.le_of_lt (Int.mul_pos c.den_pos c.den_pos))
  change (a.num * b.den) * (c.den * c.den) ≤ (b.num * a.den) * (c.den * c.den) at h'
  calc
    _ = (a.num * b.den) * (c.den * c.den) + c.num * a.den * b.den * c.den := by ring
    _ ≤ (b.num * a.den) * (c.den * c.den) + c.num * a.den * b.den * c.den :=
      Int.add_le_add_right h' _
    _ = _ := by ring

def midpoint (a b : Fraction) : Fraction :=
  ⟨a.num * b.den + b.num * a.den, 2 * a.den * b.den,
    Int.mul_pos (Int.mul_pos (by decide) a.den_pos) b.den_pos⟩

theorem midpoint_cross_left {a b : Fraction} (h : a.num * b.den < b.num * a.den) :
    a.num * (a.midpoint b).den < (a.midpoint b).num * a.den := by
  change a.num * (2 * a.den * b.den) < (a.num*b.den + b.num*a.den) * a.den
  calc
    _ = (a.num*b.den + a.num*b.den) * a.den := by ring
    _ < _ := Int.mul_lt_mul_of_pos_right (Int.add_lt_add_left h _) a.den_pos

theorem midpoint_cross_right {a b : Fraction} (h : a.num * b.den < b.num * a.den) :
    (a.midpoint b).num * b.den < b.num * (a.midpoint b).den := by
  change (a.num*b.den + b.num*a.den) * b.den < b.num * (2 * a.den * b.den)
  calc
    _ < (b.num*a.den + b.num*a.den) * b.den :=
      Int.mul_lt_mul_of_pos_right (Int.add_lt_add_right h _) b.den_pos
    _ = _ := by ring

def one : Fraction := ⟨1, 1, by decide⟩

def mul (a b : Fraction) : Fraction :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def inv (a : Fraction) : Fraction :=
  if hz : a.num = 0 then zero
  else if hp : 0 < a.num then ⟨a.den, a.num, hp⟩
  else ⟨-a.den, -a.num, Int.neg_pos.mpr (by omega)⟩

theorem mul_comm (a b : Fraction) : Rel (a.mul b) (b.mul a) := by
  change (a.num * b.num) * (b.den * a.den) = (b.num * a.num) * (a.den * b.den)
  ring

theorem mul_assoc (a b c : Fraction) : Rel ((a.mul b).mul c) (a.mul (b.mul c)) := by
  change (a.num * b.num * c.num) * (a.den * (b.den * c.den)) =
    (a.num * (b.num * c.num)) * (a.den * b.den * c.den)
  ring

theorem one_mul (a : Fraction) : Rel (one.mul a) a := by
  change (1 * a.num) * a.den = a.num * (1 * a.den)
  ring

theorem mul_add (a b c : Fraction) : Rel (a.mul (b.add c)) ((a.mul b).add (a.mul c)) := by
  change (a.num * (b.num * c.den + c.num * b.den)) *
      ((a.den * b.den) * (a.den * c.den)) =
    (a.num * b.num * (a.den * c.den) + a.num * c.num * (a.den * b.den)) *
      (a.den * (b.den * c.den))
  ring

theorem mul_congr_left {a a' : Fraction} (h : Rel a a') (b : Fraction) :
    Rel (a.mul b) (a'.mul b) := by
  change (a.num * b.num) * (a'.den * b.den) = (a'.num * b.num) * (a.den * b.den)
  calc
    _ = (a.num * a'.den) * (b.num * b.den) := by ring
    _ = (a'.num * a.den) * (b.num * b.den) := by rw [h]
    _ = _ := by ring

theorem mul_congr {a a' b b' : Fraction} (ha : Rel a a') (hb : Rel b b') :
    Rel (a.mul b) (a'.mul b') :=
  eqv.trans (mul_congr_left ha b)
    (eqv.trans (mul_comm a' b) (eqv.trans (mul_congr_left hb a') (mul_comm b' a')))

theorem num_zero_of_rel {a b : Fraction} (hab : Rel a b) (ha : a.num = 0) : b.num = 0 := by
  change a.num * b.den = b.num * a.den at hab
  apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt a.den_pos)
  rw [← hab, ha, Int.zero_mul, Int.zero_mul]

theorem num_pos_of_rel {a b : Fraction} (hab : Rel a b) (ha : 0 < a.num) : 0 < b.num := by
  change a.num * b.den = b.num * a.den at hab
  have hp := Int.mul_pos ha b.den_pos
  rw [hab, Int.mul_comm] at hp
  exact Int.pos_of_mul_pos_right hp a.den_pos

theorem inv_congr {a b : Fraction} (hab : Rel a b) : Rel a.inv b.inv := by
  change a.num * b.den = b.num * a.den at hab
  by_cases haz : a.num = 0
  · have hbz := num_zero_of_rel hab haz
    rw [inv, dif_pos haz, inv, dif_pos hbz]
    exact eqv.refl _
  have hbz : b.num ≠ 0 := fun h => haz (num_zero_of_rel (eqv.symm hab) h)
  by_cases hap : 0 < a.num
  · have hbp := num_pos_of_rel hab hap
    rw [inv, dif_neg haz, dif_pos hap, inv, dif_neg hbz, dif_pos hbp]
    change a.den * b.num = b.den * a.num
    calc
      _ = b.num * a.den := Int.mul_comm ..
      _ = a.num * b.den := hab.symm
      _ = _ := Int.mul_comm ..
  · have hbp : ¬ 0 < b.num := fun h => hap (num_pos_of_rel (eqv.symm hab) h)
    rw [inv, dif_neg haz, dif_neg hap, inv, dif_neg hbz, dif_neg hbp]
    change (-a.den) * (-b.num) = (-b.den) * (-a.num)
    calc
      _ = b.num * a.den := by ring
      _ = a.num * b.den := hab.symm
      _ = _ := by ring

theorem mul_inv_cancel (a : Fraction) (ha : a.num ≠ 0) : Rel (a.mul a.inv) one := by
  by_cases hp : 0 < a.num
  · rw [inv, dif_neg ha, dif_pos hp]
    change (a.num * a.den) * 1 = 1 * (a.den * a.num)
    ring
  · rw [inv, dif_neg ha, dif_neg hp]
    change (a.num * -a.den) * 1 = 1 * (a.den * -a.num)
    ring

theorem mul_crossLT_left {a b : Fraction} (h : a.num * b.den < b.num * a.den)
    (c : Fraction) (hc : 0 < c.num) :
    (a.mul c).num * (b.mul c).den < (b.mul c).num * (a.mul c).den := by
  change (a.num * c.num) * (b.den * c.den) < (b.num * c.num) * (a.den * c.den)
  have hc' := Int.mul_pos hc c.den_pos
  calc
    _ = (a.num * b.den) * (c.num * c.den) := by ring
    _ < (b.num * a.den) * (c.num * c.den) := Int.mul_lt_mul_of_pos_right h hc'
    _ = _ := by ring

end Fraction

/-- Integer fractions with positive denominators, quotiented by cross multiplication. -/
def ConstructiveRational : Type := Quotient Fraction.setoid

namespace ConstructiveRational

def mk (a : Fraction) : ConstructiveRational := Quotient.mk _ a

instance : Zero ConstructiveRational := ⟨mk Fraction.zero⟩

instance : Add ConstructiveRational := ⟨fun a b =>
  Quotient.liftOn₂ a b (fun x y => mk (x.add y))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound (Fraction.add_congr h₁ h₂))⟩

instance : Neg ConstructiveRational := ⟨fun a =>
  Quotient.liftOn a (fun x => mk x.neg) (fun _ _ h => Quotient.sound (Fraction.neg_congr h))⟩

instance : One ConstructiveRational := ⟨mk Fraction.one⟩

instance : Mul ConstructiveRational := ⟨fun a b =>
  Quotient.liftOn₂ a b (fun x y => mk (x.mul y))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound (Fraction.mul_congr h₁ h₂))⟩

instance : Inv ConstructiveRational := ⟨fun a =>
  Quotient.liftOn a (fun x => mk x.inv) (fun _ _ h => Quotient.sound (Fraction.inv_congr h))⟩

theorem one_ne_zero : (1 : ConstructiveRational) ≠ 0 := fun h =>
  (by decide : (1 : Int) ≠ 0) (Quotient.exact h)

instance : Field ConstructiveRational :=
  Field.ofMinimalAxioms _
    (fun a b c => Quotient.inductionOn₃ a b c fun x y z =>
      Quotient.sound (Fraction.add_assoc x y z))
    (fun a => Quotient.inductionOn a fun x => Quotient.sound (Fraction.zero_add x))
    (fun a => Quotient.inductionOn a fun x => Quotient.sound (Fraction.neg_add_cancel x))
    (fun a b c => Quotient.inductionOn₃ a b c fun x y z =>
      Quotient.sound (Fraction.mul_assoc x y z))
    (fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound (Fraction.mul_comm x y))
    (fun a => Quotient.inductionOn a fun x => Quotient.sound (Fraction.one_mul x))
    (fun a => Quotient.inductionOn a fun x hx => Quotient.sound <|
      Fraction.mul_inv_cancel x fun h => hx (Quotient.sound (by
        change x.num * 1 = 0 * x.den
        rw [h, Int.zero_mul, Int.zero_mul])))
    (Quotient.sound (Fraction.eqv.refl _))
    (fun a b c => Quotient.inductionOn₃ a b c fun x y z =>
      Quotient.sound (Fraction.mul_add x y z))
    ⟨1, 0, one_ne_zero⟩

def ble (a b : ConstructiveRational) : Bool :=
  Quotient.liftOn₂ a b (fun x y => decide (x.num * y.den ≤ y.num * x.den)) (by
    intro x y x' y' hx hy
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_iff]
    exact Fraction.crossLE_congr hx hy)

instance : LE ConstructiveRational := ⟨fun a b => ble a b = true⟩
instance : DecidableLE ConstructiveRational := fun a b => inferInstanceAs (Decidable (ble a b = true))

theorem mk_le_mk {a b : Fraction} : mk a ≤ mk b ↔ a.crossLE b :=
  decide_eq_true_iff

theorem le_antisymm {a b : ConstructiveRational} (h₁ : a ≤ b) (h₂ : b ≤ a) : a = b := by
  revert h₁ h₂
  refine Quotient.inductionOn₂ a b ?_
  intro x y hxy hyx
  exact Quotient.sound (Fraction.crossLE_antisymm (mk_le_mk.mp hxy) (mk_le_mk.mp hyx))

instance : DecidableEq ConstructiveRational := fun a b =>
  if h₁ : a ≤ b then
    if h₂ : b ≤ a then isTrue (le_antisymm h₁ h₂)
    else isFalse (fun h => h₂ (h.symm ▸ h₁))
  else isFalse (fun h => h₁ (h ▸ show a ≤ a from Quotient.inductionOn a
    fun x => mk_le_mk.mpr (Fraction.crossLE_refl x)))

instance : LT ConstructiveRational := ⟨fun a b => a ≤ b ∧ ¬ b ≤ a⟩
instance : DecidableLT ConstructiveRational := fun a b => inferInstanceAs (Decidable (a ≤ b ∧ ¬ b ≤ a))

instance : LinearOrder ConstructiveRational where
  le_refl a := Quotient.inductionOn a fun x => mk_le_mk.mpr (Fraction.crossLE_refl x)
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ h₁ h₂ =>
    mk_le_mk.mpr (Fraction.crossLE_trans (mk_le_mk.mp h₁) (mk_le_mk.mp h₂))
  le_antisymm _ _ := le_antisymm
  le_total a b := Quotient.inductionOn₂ a b fun x y =>
    (Fraction.crossLE_total x y).imp mk_le_mk.mpr mk_le_mk.mpr
  lt_iff_le_not_ge _ _ := Iff.rfl
  toDecidableLE := inferInstance
  toDecidableEq := inferInstance
  toDecidableLT := inferInstance

instance : IsOrderedAddMonoid ConstructiveRational where
  add_le_add_left a b h c := by
    revert h
    refine Quotient.inductionOn₃ a b c ?_
    intro x y z hxy
    exact mk_le_mk.mpr (Fraction.add_crossLE_left (mk_le_mk.mp hxy) z)

instance : IsOrderedCancelAddMonoid ConstructiveRational where
  le_of_add_le_add_left a b c h := by
    have hc := IsOrderedAddMonoid.add_le_add_right _ _ h (-a)
    simpa only [← _root_.add_assoc, neg_add_cancel, zero_add] using hc

theorem mk_lt_mk {a b : Fraction} : mk a < mk b ↔ a.num * b.den < b.num * a.den :=
  ⟨fun h => Int.lt_of_not_ge (fun h' => h.2 (mk_le_mk.mpr h')),
    fun h => ⟨mk_le_mk.mpr (Int.le_of_lt h), fun h' => (Int.not_le.mpr h) (mk_le_mk.mp h')⟩⟩

theorem mul_lt_mul_right_of_pos
    {a b c : ConstructiveRational} (hc : 0 < c) (hab : a < b) : a * c < b * c := by
  revert hc hab
  refine Quotient.inductionOn₃ a b c ?_
  intro x y z hz hxy
  have hz' := mk_lt_mk.mp hz
  change 0 * z.den < z.num * 1 at hz'
  rw [Int.zero_mul, Int.mul_one] at hz'
  exact mk_lt_mk.mpr (Fraction.mul_crossLT_left (mk_lt_mk.mp hxy) z hz')

instance : IsStrictOrderedRing ConstructiveRational where
  zero_le_one := mk_le_mk.mpr (by decide : (0 : Int) ≤ 1)
  mul_lt_mul_of_pos_left c hc a b hab := by
    rw [show c * a = a * c from _root_.mul_comm .., show c * b = b * c from _root_.mul_comm ..]
    exact mul_lt_mul_right_of_pos hc hab
  mul_lt_mul_of_pos_right _ hc _ _ hab := mul_lt_mul_right_of_pos hc hab

theorem natCast_eq_mk (n : ℕ) :
    (n : ConstructiveRational) = mk ⟨(n : Int), 1, by decide⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.cast_succ, ih]
    apply Quotient.sound
    change ((n : Int) * 1 + 1 * 1) * 1 = ((n + 1 : Nat) : Int) * (1 * 1)
    rw [Int.natCast_succ]
    ring

instance : Archimedean ConstructiveRational where
  arch a {b} hb := by
    revert hb
    refine Quotient.inductionOn₂ a b ?_
    intro x y hy
    have hy' := mk_lt_mk.mp hy
    change 0 * y.den < y.num * 1 at hy'
    rw [Int.zero_mul, Int.mul_one] at hy'
    let n := (x.num * y.den).natAbs
    refine ⟨n, ?_⟩
    change mk x ≤ n • mk y
    rw [nsmul_eq_mul, natCast_eq_mk]
    apply mk_le_mk.mpr
    change (x.num * (1 * y.den)) ≤ (((n : Int) * y.num) * x.den)
    rw [Int.one_mul]
    have hn : x.num * y.den ≤ (n : Int) := by
      change x.num * y.den ≤ ((x.num * y.den).natAbs : Int)
      omega
    have hn0 : (0 : Int) ≤ n := Int.natCast_nonneg _
    have hy1 : (1 : Int) ≤ y.num := by omega
    have hx1 : (1 : Int) ≤ x.den := by have := x.den_pos; omega
    calc
      _ ≤ ((n : Int) * 1) * 1 := by rw [Int.mul_one, Int.mul_one]; exact hn
      _ ≤ ((n : Int) * y.num) * 1 :=
        Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hy1 hn0) (by decide)
      _ ≤ _ := Int.mul_le_mul_of_nonneg_left hx1 (Int.mul_nonneg hn0 (Int.le_of_lt hy'))

instance : DenselyOrdered ConstructiveRational where
  dense a b := by
    refine Quotient.inductionOn₂ a b ?_
    intro x y hxy
    have hcross : x.num*y.den < y.num*x.den :=
      Int.lt_of_not_ge (fun h => hxy.2 (mk_le_mk.mpr h))
    have hx := Fraction.midpoint_cross_left hcross
    have hy := Fraction.midpoint_cross_right hcross
    exact ⟨mk (x.midpoint y), ⟨mk_le_mk.mpr (Int.le_of_lt hx),
      fun h => (Int.not_le.mpr hx) (mk_le_mk.mp h)⟩,
      ⟨mk_le_mk.mpr (Int.le_of_lt hy), fun h => (Int.not_le.mpr hy) (mk_le_mk.mp h)⟩⟩

/-- The fraction given by an integer numerator and a positive integer denominator. -/
def fraction (n d : Int) (hd : 0 < d) : ConstructiveRational := mk ⟨n, d, hd⟩

/-- The concrete dense base for the constructive cut completion contains positive elements. -/
theorem zero_lt_fraction_one : (0 : ConstructiveRational) < fraction 1 1 (by decide) := by
  constructor
  · apply mk_le_mk.mpr
    change (0 : Int) ≤ 1
    decide
  · intro h
    have hh := mk_le_mk.mp h
    change (1 : Int) ≤ 0 at hh
    exact (by decide : ¬ (1 : Int) ≤ 0) hh

end ConstructiveRational

/-- Bracketed reals over the concrete rational ordered field. -/
abbrev CutReal := BracketedReal ConstructiveRational

section FinitePowerLoss

variable {X Q : Type*} [CommSemiring Q]

/-- Scaling all distances by the same factor scales a finite natural-power objective by its power. -/
theorem weightedLoss_rescale_pow (dist : X → X → Q) (p : ℕ) (s : Q)
    (atoms : List (X × Q)) (x : X) :
    weightedLoss (fun x y => s * dist x y) (· ^ p) atoms x =
      s ^ p * weightedLoss dist (· ^ p) atoms x := by
  induction atoms with
  | nil => exact (mul_zero _).symm
  | cons atom atoms ih =>
    rcases atom with ⟨y, w⟩
    change w * (s * dist x y) ^ p +
      weightedLoss (fun x y => s * dist x y) (· ^ p) atoms x =
      s ^ p * (w * (dist x y) ^ p + weightedLoss dist (· ^ p) atoms x)
    rw [mul_pow, ih, mul_add, ← _root_.mul_assoc, _root_.mul_comm w (s ^ p), _root_.mul_assoc]

variable [LinearOrder Q] [IsStrictOrderedRing Q]

/-- Finite natural-power minimizers are invariant under a positive rescaling of distances. -/
theorem isListMinimizer_rescale_pow (dist : X → X → Q) (p : ℕ) {s : Q} (hs : 0 < s)
    (atoms : List (X × Q)) (candidates : List X) (x : X) :
    IsListMinimizer (weightedLoss (fun x y => s * dist x y) (· ^ p) atoms) candidates x ↔
      IsListMinimizer (weightedLoss dist (· ^ p) atoms) candidates x := by
  have hp : 0 < s ^ p := pow_pos hs p
  constructor
  · intro ⟨hx, hmin⟩
    refine ⟨hx, fun y hy => le_of_not_gt (fun h => ?_)⟩
    have h' := hmin y hy
    rw [weightedLoss_rescale_pow, weightedLoss_rescale_pow] at h'
    exact (not_lt_of_ge h') (mul_lt_mul_of_pos_left h hp)
  · intro ⟨hx, hmin⟩
    refine ⟨hx, fun y hy => ?_⟩
    rw [weightedLoss_rescale_pow, weightedLoss_rescale_pow]
    have hxy := hmin y hy
    by_cases hyx : weightedLoss dist (· ^ p) atoms y ≤ weightedLoss dist (· ^ p) atoms x
    · rw [le_antisymm hxy hyx]
    · have hlt : weightedLoss dist (· ^ p) atoms x < weightedLoss dist (· ^ p) atoms y :=
        (lt_iff_le_not_ge).mpr ⟨hxy, hyx⟩
      exact (mul_lt_mul_of_pos_left hlt hp).le

end FinitePowerLoss

section TwoPointQuadratic

variable {Q : Type*} [Field Q] [LinearOrder Q] [IsStrictOrderedRing Q]

/-- The weighted squared loss for two points at coordinates (0) and (L). -/
def twoPointQuadratic (w L t : Q) : Q := w * t ^ 2 + (1 - w) * (L - t) ^ 2

/-- At every other point the quadratic objective is strictly larger than at its barycenter. -/
theorem twoPointQuadratic_lt (w L : Q) {t : Q} (ht : t ≠ (1 - w) * L) :
    twoPointQuadratic w L ((1 - w) * L) < twoPointQuadratic w L t := by
  let : IsOrderedCancelAddMonoid Q := IsStrictOrderedRing.toIsOrderedCancelAddMonoid
  let : IsOrderedAddMonoid Q := IsOrderedCancelAddMonoid.toIsOrderedAddMonoid
  let : AddLeftStrictMono Q :=
    ⟨fun a b c h => (lt_iff_le_not_ge).mpr
      ⟨IsOrderedAddMonoid.add_le_add_right b c h.le a, fun hc =>
        (not_le_of_gt h) (IsOrderedCancelAddMonoid.le_of_add_le_add_left a c b hc)⟩⟩
  let d := t - (1 - w) * L
  have hd : d ≠ 0 := sub_ne_zero.mpr ht
  have hs : 0 < d ^ 2 := by
    by_cases h : 0 < d
    · exact pow_pos h _
    · have hle : d ≤ 0 := le_of_not_gt h
      have hlt : d < 0 := (lt_iff_le_not_ge).mpr ⟨hle, fun hr => hd (le_antisymm hle hr)⟩
      have hpos : 0 < (-d) ^ 2 := pow_pos (neg_pos.mpr hlt) _
      rw [neg_sq] at hpos
      exact hpos
  have heq : twoPointQuadratic w L t = twoPointQuadratic w L ((1 - w) * L) + d ^ 2 := by
    dsimp [twoPointQuadratic, d]
    ring
  rw [heq]
  exact lt_add_of_pos_right _ hs

omit [LinearOrder Q] [IsStrictOrderedRing Q] in
/-- The normalized coordinate of the quadratic mean is independent of the positive scale. -/
theorem twoPointQuadratic_barycenter_div (w : Q) {L : Q} (hL : L ≠ 0) :
    ((1 - w) * L) / L = 1 - w :=
  mul_div_cancel_right₀ _ hL

end TwoPointQuadratic

end PhiMeans.ChoiceFree
