module

public import PHI1ACFree.Native.ChoiceFreeInverseCutExtension
public import PHI1ACFree.Native.ChoiceFreeCutPowerRigidity
@[expose] public section

/-! # The cut extension of the exponential law -/

namespace PhiMeans.ChoiceFree.BracketedReal

variable {Q : Type*} [Field Q] [LinearOrder Q] [IsStrictOrderedRing Q] [DenselyOrdered Q]

attribute [local instance 2000] orderedRingOfStrictLinearOrder

private local instance (priority := 2000) : Nontrivial Q := IsStrictOrderedRing.toNontrivial

private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h

private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right {a b c} h := by
    rw [_root_.add_comm b a, _root_.add_comm c a] at h
    exact IsOrderedCancelAddMonoid.le_of_add_le_add_left a b c h

private theorem extendMonotone_nonnegative {f : Q → BracketedReal Q} (hm : Monotone f)
    (hu : HasSmallBaseOscillation f) (hn : ∀ a, 0 ≤ f a) (x : BracketedReal Q) :
    0 ≤ extendMonotone f hm hu x := by
  obtain ⟨a, _, ha, _, _⟩ := x.bracket (show (0 : Q) < 1 from zero_lt_one)
  exact (hn a).trans (le_extendMonotone_of_lower f hm hu ha)

private theorem mul_corner_le {a b c d e R : BracketedReal Q}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hab : b ≤ a + e) (hcd : d ≤ c + e) (har : a ≤ R) (hdr : d ≤ R) :
    b * d ≤ a * c + (R * e + e * R) := by
  calc
    b * d ≤ (a + e) * d :=
      mul_le_mul_of_nonnegative hb hd hab (BracketedReal.le_refl _)
    _ = a * d + e * d := add_mul _ _ _
    _ ≤ a * (c + e) + e * R := BracketedReal.add_le_add
      (mul_le_mul_of_nonnegative ha hd (BracketedReal.le_refl _) hcd)
      (mul_le_mul_of_nonnegative he hd (BracketedReal.le_refl _) hdr)
    _ = a * c + (a * e + e * R) := by rw [mul_add, BracketedReal.add_assoc]
    _ ≤ a * c + (R * e + e * R) := BracketedReal.add_le_add (BracketedReal.le_refl _)
      (BracketedReal.add_le_add
        (mul_le_mul_of_nonnegative ha he har (BracketedReal.le_refl _)) (BracketedReal.le_refl _))

/-- The exponential addition law passes from the rational images to all cuts. -/
theorem extendMonotone_add_eq_mul {f : Q → BracketedReal Q}
    (hm : Monotone f) (hu : HasSmallBaseOscillation f)
    (hn : ∀ a, 0 ≤ f a) (hadd : ∀ a b, f (a + b) = f a * f b)
    (x y : BracketedReal Q) :
    extendMonotone f hm hu (x + y) = extendMonotone f hm hu x * extendMonotone f hm hu y := by
  let F := extendMonotone f hm hu
  have hnon (z : BracketedReal Q) : 0 ≤ F z := extendMonotone_nonnegative hm hu hn z
  have hl {z : BracketedReal Q} {a : Q} (ha : z.lower a) : f a ≤ F z :=
    le_extendMonotone_of_lower f hm hu ha
  have hh {z : BracketedReal Q} {a : Q} (ha : ¬ z.lower a) : F z ≤ f a :=
    extendMonotone_le_of_not_lower f hm hu ha
  change F (x + y) = F x * F y
  apply BracketedReal.le_antisymm
  · intro q hq
    obtain ⟨t, htx, hft⟩ := (extendMonotone_lower_iff f hm hu (x + y) q).mp hq
    obtain ⟨a, b, ha, hb, ht⟩ := add_lower.mp htx
    have h : f t ≤ F x * F y := calc
      _ ≤ f (a + b) := hm ht.le
      _ = f a * f b := hadd a b
      _ ≤ _ := mul_le_mul_of_nonnegative (hn a) (hn b) (hl ha) (hl hb)
    exact h _ hft
  · apply le_of_forall_le_add_ofBase
    intro ε hε
    have hone : (0 : Q) < 1 := zero_lt_one
    obtain ⟨A, B, hA, hB, _⟩ := x.bracket hone
    obtain ⟨C, D, hC, hD, _⟩ := y.bracket hone
    obtain ⟨_, U, _, hU, _⟩ := (f B).bracket hone
    obtain ⟨_, V, _, hV, _⟩ := (f D).bracket hone
    let R := max 1 (max U V)
    have hR : 0 < R := hone.trans_le (le_max_left _ _)
    have hRB : f B ≤ ofBase R := (le_ofBase_of_not_lower hU).trans
      (ofBase_le_iff.mpr ((le_max_left U V).trans (le_max_right 1 _)))
    have hRD : f D ≤ ofBase R := (le_ofBase_of_not_lower hV).trans
      (ofBase_le_iff.mpr ((le_max_right U V).trans (le_max_right 1 _)))
    let η := fieldRatio ε (R + R)
    have h2R : 0 < R + R := add_pos hR hR
    have hη : 0 < η := fieldRatio_pos hε h2R
    obtain ⟨δx, hδx, hoscx⟩ := hu A B η hη
    obtain ⟨δy, hδy, hoscy⟩ := hu C D η hη
    obtain ⟨a, b, haA, hbB, hax, hbx, hx⟩ := x.exists_bracket_between hA hB hδx
    obtain ⟨c, d, hcC, hdD, hcy, hdy, hy⟩ := y.exists_bracket_between hC hD hδy
    have hab := (x.lt_of_lower_of_not_lower hax hbx).le
    have hcd := (y.lt_of_lower_of_not_lower hcy hdy).le
    have hlow : f a * f c ≤ F (x + y) := by
      rw [← hadd]
      apply hl
      obtain ⟨a', ha', hax'⟩ := x.rounded hax
      exact add_lower.mpr ⟨a', c, hax', hcy, add_lt_add_left ha' c⟩
    have hcorner := mul_corner_le (hn a) (hn b) (hn d)
      (ofBase_le_iff.mpr hη.le) (hoscx haA hbB hab hx) (hoscy hcC hdD hcd hy)
      ((hm (hab.trans hbB)).trans hRB) ((hm hdD).trans hRD)
    have herror : ofBase R * ofBase η + ofBase η * ofBase R = ofBase ε := by
      rw [← ofBase_mul, ← ofBase_mul, ← ofBase_add]
      congr 1
      rw [mul_comm R η, ← mul_add, fieldRatio_mul_cancel _ _ h2R.ne']
    rw [herror] at hcorner
    exact (mul_le_mul_of_nonnegative (hnon x) (hnon y) (hh hbx) (hh hdy)).trans
      (hcorner.trans (BracketedReal.add_le_add hlow (BracketedReal.le_refl _)))

end PhiMeans.ChoiceFree.BracketedReal

namespace PhiMeans.ChoiceFree

open BracketedReal

/-- An increasing rational exponential with small oscillation and cofinal
positive image determines exponential coordinates on all cuts. -/
def cutExponentialOfBase {f : ConstructiveRational → CutReal}
    (hm : Monotone f) (hu : HasSmallBaseOscillation f)
    (hstrict : ∀ {a b}, a < b → Separated (f a) (f b))
    (hp : ∀ a, HasPositiveLowerBound (f a))
    (hadd : ∀ a b, f (a + b) = f a * f b)
    (hbr : ∀ y : PositiveCut, IsBracketedByImage f y.1) : CutExponential where
  equiv :=
    { toFun := fun x => ⟨extendMonotone f hm hu x, by
        obtain ⟨a, _, ha, _, _⟩ := x.bracket (by decide : (0 : ConstructiveRational) < 1)
        obtain ⟨q, hq, hfa⟩ := hp a
        exact ⟨q, hq, le_extendMonotone_of_lower f hm hu ha _ hfa⟩⟩
      invFun := fun y => inverseMonotone f hm hu hstrict y.1 (hbr y)
      left_inv := fun x => inverseMonotone_extendMonotone f hm hu hstrict x _
      right_inv := fun y => Subtype.ext (extendMonotone_inverseMonotone f hm hu hstrict y.1 _) }
  monotone_exp := fun h => extendMonotone_mono f hm hu h
  monotone_log := fun {s t} h => inverseMonotone_mono f hm hu hstrict (hbr s) (hbr t) h
  map_add := fun x y => Subtype.ext (extendMonotone_add_eq_mul hm hu (fun a => (hp a).nonneg) hadd x y)

end PhiMeans.ChoiceFree
