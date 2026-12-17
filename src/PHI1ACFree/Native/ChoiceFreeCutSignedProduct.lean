module

public import PHI1ACFree.Native.ChoiceFreeCutLattice
public import PHI1ACFree.Native.ChoiceFreeCutMultiplication
public import Mathlib.Tactic.Abel

@[expose] public section

/-! # Signed multiplication of bracketed cuts -/

namespace PhiMeans.ChoiceFree.BracketedReal

variable {Q : Type*} [Field Q] [LinearOrder Q] [IsStrictOrderedRing Q] [DenselyOrdered Q]

-- The strict order already provides the additive order, so no general ordered-ring
-- fallback is needed here.
private local instance (priority := 2000) orderedAddMonoidOfStrictOrder : IsOrderedAddMonoid Q :=
  (IsStrictOrderedRing.toIsOrderedCancelAddMonoid (R := Q)).toIsOrderedAddMonoid

-- Use direct cancellation by translation in the ordered additive groups.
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

private abbrev NonnegativeCut (Q : Type*) [Field Q] [LinearOrder Q] [IsStrictOrderedRing Q]
    [DenselyOrdered Q] := {x : BracketedReal Q // 0 ≤ x}

private def asPositive (x : BracketedReal Q) : NonnegativeCut Q :=
  ⟨posPart x, posPart_nonneg x⟩

private def addPositive (a b : NonnegativeCut Q) : NonnegativeCut Q :=
  ⟨a.val + b.val, BracketedReal.add_nonneg a.property b.property⟩

private def productPositive (a b : NonnegativeCut Q) : BracketedReal Q :=
  mulNonneg a.val b.val a.property b.property

private theorem productPositive_comm (a b : NonnegativeCut Q) :
    productPositive a b = productPositive b a :=
  mulNonneg_comm _ _ _ _

private theorem productPositive_add (a b c : NonnegativeCut Q) :
    productPositive (addPositive a b) c = productPositive a c + productPositive b c :=
  add_mulNonneg _ _ _ _ _ _

private theorem asPositive_sub (x : BracketedReal Q) :
    (asPositive x).val - (asPositive (-x)).val = x := by
  simpa only [asPositive, sub_eq_add_neg] using posPart_add_neg_posPart_neg x

private def extendPositive (f : NonnegativeCut Q → BracketedReal Q) (x : BracketedReal Q) :
    BracketedReal Q :=
  f (asPositive x) - f (asPositive (-x))

/-- The extension of an additive map on the nonnegative cuts can be evaluated on any
nonnegative decomposition of its argument. -/
private theorem extendPositive_sub (f : NonnegativeCut Q → BracketedReal Q)
    (hf : ∀ a b, f (addPositive a b) = f a + f b) (a b : NonnegativeCut Q) :
    extendPositive f (a.val - b.val) = f a - f b := by
  let x := a.val - b.val
  have he : addPositive (asPositive x) b = addPositive a (asPositive (-x)) := by
    apply Subtype.ext
    change (asPositive x).val + b.val = a.val + (asPositive (-x)).val
    exact sub_eq_sub_iff_add_eq_add.mp (asPositive_sub x)
  have he' := congrArg f he
  rw [hf, hf] at he'
  exact sub_eq_sub_iff_add_eq_add.mpr he'

private theorem extendPositive_add (f : NonnegativeCut Q → BracketedReal Q)
    (hf : ∀ a b, f (addPositive a b) = f a + f b) (x y : BracketedReal Q) :
    extendPositive f (x + y) = extendPositive f x + extendPositive f y := by
  let a := asPositive x
  let b := asPositive (-x)
  let c := asPositive y
  let d := asPositive (-y)
  calc
    extendPositive f (x + y) = extendPositive f ((a.val - b.val) + (c.val - d.val)) :=
      congrArg (extendPositive f) (congrArg₂ (· + ·) (asPositive_sub x).symm (asPositive_sub y).symm)
    _ = extendPositive f ((addPositive a c).val - (addPositive b d).val) := by
      congr 1
      change (a.val - b.val) + (c.val - d.val) = (a.val + c.val) - (b.val + d.val)
      abel
    _ = f (addPositive a c) - f (addPositive b d) := extendPositive_sub f hf _ _
    _ = extendPositive f x + extendPositive f y := by
      change f (addPositive a c) - f (addPositive b d) = (f a - f b) + (f c - f d)
      rw [hf, hf]
      abel

private def productAgainst (y : BracketedReal Q) (a : NonnegativeCut Q) : BracketedReal Q :=
  productPositive a (asPositive y) - productPositive a (asPositive (-y))

private theorem productAgainst_add (y : BracketedReal Q) (a b : NonnegativeCut Q) :
    productAgainst y (addPositive a b) = productAgainst y a + productAgainst y b := by
  unfold productAgainst
  rw [productPositive_add, productPositive_add]
  abel

/-- Multiply signed cuts by expanding their positive and negative parts. -/
def signedMul (x y : BracketedReal Q) : BracketedReal Q :=
  extendPositive (productAgainst y) x

instance : Mul (BracketedReal Q) := ⟨signedMul⟩

theorem signedMul_eq_mulNonneg {x y : BracketedReal Q} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y = mulNonneg x y hx hy := by
  have hpx : asPositive x = ⟨x, hx⟩ := Subtype.ext (posPart_of_nonneg hx)
  have hpy : asPositive y = ⟨y, hy⟩ := Subtype.ext (posPart_of_nonneg hy)
  have hnx : asPositive (-x) = ⟨0, _root_.le_refl 0⟩ :=
    Subtype.ext (posPart_of_nonpos (neg_nonpos.mpr hx))
  have hny : asPositive (-y) = ⟨0, _root_.le_refl 0⟩ :=
    Subtype.ext (posPart_of_nonpos (neg_nonpos.mpr hy))
  change productPositive (asPositive x) (asPositive y) -
    productPositive (asPositive x) (asPositive (-y)) -
      (productPositive (asPositive (-x)) (asPositive y) -
        productPositive (asPositive (-x)) (asPositive (-y))) = _
  rw [hpx, hpy, hnx, hny, productPositive_comm (⟨0, _⟩ : NonnegativeCut Q) ⟨y, hy⟩]
  simp only [productPositive, mulNonneg_zero, sub_zero, sub_self]

theorem signedMul_comm (x y : BracketedReal Q) : x * y = y * x := by
  change productPositive (asPositive x) (asPositive y) -
    productPositive (asPositive x) (asPositive (-y)) -
      (productPositive (asPositive (-x)) (asPositive y) -
        productPositive (asPositive (-x)) (asPositive (-y))) =
    productPositive (asPositive y) (asPositive x) -
      productPositive (asPositive y) (asPositive (-x)) -
        (productPositive (asPositive (-y)) (asPositive x) -
          productPositive (asPositive (-y)) (asPositive (-x)))
  rw [productPositive_comm (asPositive x) (asPositive y),
    productPositive_comm (asPositive x) (asPositive (-y)),
    productPositive_comm (asPositive (-x)) (asPositive y),
    productPositive_comm (asPositive (-x)) (asPositive (-y))]
  abel

theorem add_signedMul (x y z : BracketedReal Q) : (x + y) * z = x * z + y * z :=
  extendPositive_add (productAgainst z) (productAgainst_add z) x y

theorem signedMul_add (x y z : BracketedReal Q) : x * (y + z) = x * y + x * z := by
  rw [signedMul_comm x (y + z), add_signedMul, signedMul_comm y x, signedMul_comm z x]

theorem signedMul_zero (x : BracketedReal Q) : x * (0 : BracketedReal Q) = 0 := by
  have h := signedMul_add x 0 0
  rw [BracketedReal.zero_add] at h
  have h' := congrArg (fun z => z - x * 0) h
  simpa only [sub_self, add_sub_cancel_right] using h'.symm

theorem zero_signedMul (x : BracketedReal Q) : (0 : BracketedReal Q) * x = 0 :=
  (signedMul_comm 0 x).trans (signedMul_zero x)

theorem neg_signedMul (x y : BracketedReal Q) : (-x) * y = -(x * y) := by
  have h : x * y + (-x) * y = 0 := by
    rw [← add_signedMul, BracketedReal.add_neg, zero_signedMul]
  have h' := congrArg (fun z => -(x * y) + z) h
  simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add, _root_.add_zero] using h'

theorem sub_signedMul (x y z : BracketedReal Q) : (x - y) * z = x * z - y * z := by
  rw [sub_eq_add_neg, add_signedMul, neg_signedMul, sub_eq_add_neg]

theorem signedMul_sub (x y z : BracketedReal Q) : x * (y - z) = x * y - x * z := by
  rw [signedMul_comm x (y - z), sub_signedMul, signedMul_comm y x, signedMul_comm z x]

private theorem ofBase_sub (a b : Q) : ofBase (a - b) = ofBase a - ofBase b := by
  rw [sub_eq_add_neg, ofBase_add, ofBase_neg, sub_eq_add_neg]

private theorem ofBase_mul_of_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ofBase (a * b) = ofBase a * ofBase b :=
  (mulNonneg_ofBase ha hb).symm.trans
    (signedMul_eq_mulNonneg (ofBase_le_iff.mpr ha) (ofBase_le_iff.mpr hb)).symm

omit [DenselyOrdered Q] in
private theorem scalar_posPart_sub (a : Q) : max a 0 - max (-a) 0 = a := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]

/-- The embedding of the ordered base field preserves signed multiplication. -/
theorem ofBase_mul (a b : Q) : ofBase (a * b) = ofBase a * ofBase b := by
  let p := max a 0
  let n := max (-a) 0
  let q := max b 0
  let m := max (-b) 0
  have hap : p - n = a := scalar_posPart_sub a
  have hbq : q - m = b := scalar_posPart_sub b
  have hp : 0 ≤ p := le_max_right _ _
  have hn : 0 ≤ n := le_max_right _ _
  have hq : 0 ≤ q := le_max_right _ _
  have hm : 0 ≤ m := le_max_right _ _
  calc
    ofBase (a * b) = ofBase ((p - n) * (q - m)) := by rw [hap, hbq]
    _ = ofBase ((p * q - p * m) - (n * q - n * m)) := by rw [sub_mul, mul_sub, mul_sub]
    _ = ofBase a * ofBase b := by
      rw [ofBase_sub, ofBase_sub, ofBase_sub,
        ofBase_mul_of_nonneg hp hq, ofBase_mul_of_nonneg hp hm,
        ofBase_mul_of_nonneg hn hq, ofBase_mul_of_nonneg hn hm,
        ← signedMul_sub, ← signedMul_sub, ← sub_signedMul, ← ofBase_sub, ← ofBase_sub, hap, hbq]

private def mulOnLeft (x : BracketedReal Q) : BracketedReal Q →+ BracketedReal Q where
  toFun y := x * y
  map_zero' := signedMul_zero x
  map_add' := signedMul_add x

private def mulOnRight (y : BracketedReal Q) : BracketedReal Q →+ BracketedReal Q where
  toFun x := x * y
  map_zero' := zero_signedMul y
  map_add' x z := add_signedMul x z y

private theorem mapCut_sub (f : BracketedReal Q →+ BracketedReal Q)
    (a b : BracketedReal Q) : f (a - b) = f a - f b := by
  have he : f b + f (-b) = 0 := by
    rw [← f.map_add, BracketedReal.add_neg, f.map_zero]
  have h := congrArg (fun z => -(f b) + z) he
  have hn : f (-b) = -(f b) := by
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add, _root_.add_zero] using h
  simp only [sub_eq_add_neg, f.map_add, hn]

private theorem eq_of_eq_on_nonnegative {f g : BracketedReal Q →+ BracketedReal Q}
    (h : ∀ a, 0 ≤ a → f a = g a) (x : BracketedReal Q) : f x = g x := by
  rw [← asPositive_sub x, mapCut_sub, mapCut_sub, h _ (asPositive x).property,
    h _ (asPositive (-x)).property]

private theorem signedMul_assoc_nonnegative {x y z : BracketedReal Q}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : (x * y) * z = x * (y * z) := by
  have h : mulNonneg x y hx hy * z = x * mulNonneg y z hy hz :=
    (signedMul_eq_mulNonneg (mulNonneg_nonneg x y hx hy) hz).trans
      ((mulNonneg_assoc x y z hx hy hz).trans
        (signedMul_eq_mulNonneg hx (mulNonneg_nonneg y z hy hz)).symm)
  rwa [← signedMul_eq_mulNonneg hx hy, ← signedMul_eq_mulNonneg hy hz] at h

theorem signedMul_assoc (x y z : BracketedReal Q) : (x * y) * z = x * (y * z) := by
  have h₁ (x y z : BracketedReal Q) (hy : 0 ≤ y) (hz : 0 ≤ z) :
      (x * y) * z = x * (y * z) :=
    eq_of_eq_on_nonnegative (f := (mulOnRight z).comp (mulOnRight y)) (g := mulOnRight (y * z))
      (fun a ha => signedMul_assoc_nonnegative ha hy hz) x
  have h₂ (x y z : BracketedReal Q) (hz : 0 ≤ z) : (x * y) * z = x * (y * z) :=
    eq_of_eq_on_nonnegative (f := (mulOnRight z).comp (mulOnLeft x))
      (g := (mulOnLeft x).comp (mulOnRight z)) (fun b hb => h₁ x b z hb hz) y
  exact eq_of_eq_on_nonnegative (f := mulOnLeft (x * y))
    (g := (mulOnLeft x).comp (mulOnLeft y)) (fun c hc => h₂ x y c hc) z

theorem signedMul_one (x : BracketedReal Q) : x * ofBase 1 = x := by
  refine eq_of_eq_on_nonnegative (f := mulOnRight (ofBase (1 : Q)))
    (g := AddMonoidHom.id (BracketedReal Q)) ?_ x
  intro a ha
  change a * ofBase 1 = a
  exact (signedMul_eq_mulNonneg ha (ofBase_le_iff.mpr zero_le_one)).trans (mulNonneg_one a ha)

theorem one_signedMul (x : BracketedReal Q) : ofBase 1 * x = x :=
  (signedMul_comm _ _).trans (signedMul_one x)

end PhiMeans.ChoiceFree.BracketedReal
