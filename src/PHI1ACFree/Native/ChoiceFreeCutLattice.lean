module

public import PhiMeans.ChoiceFreeCore
public import Mathlib.Order.Bounds.Defs

@[expose] public section

/-! # Binary suprema and positive parts of bracketed cuts -/

namespace PhiMeans.ChoiceFree.BracketedReal

variable {Q : Type*} [AddCommGroup Q] [LinearOrder Q] [IsOrderedAddMonoid Q] [DenselyOrdered Q]

-- Cancel by translation so that the order lemmas do not introduce Choice.
private local instance (priority := 2000) addLeftReflectLE_of_orderedGroup : AddLeftReflectLE Q where
  le_of_add_le_add_left {a _ _} h := by
    have h' := IsOrderedAddMonoid.add_le_add_right _ _ h (-a)
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using h'

private local instance (priority := 2000) addRightReflectLE_of_orderedGroup : AddRightReflectLE Q where
  le_of_add_le_add_right {b _ _} h := by
    have h' := IsOrderedAddMonoid.add_le_add_left _ _ h (-b)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using h'

/-- The least upper bound of two cuts is the union of their lower cuts. -/
def sup (x y : BracketedReal Q) : BracketedReal Q where
  lower q := x.lower q ∨ y.lower q
  downward hab h := h.imp (x.downward hab) (y.downward hab)
  rounded := by
    rintro a (ha | ha)
    · obtain ⟨b, hab, hb⟩ := x.rounded ha
      exact ⟨b, hab, Or.inl hb⟩
    · obtain ⟨b, hab, hb⟩ := y.rounded ha
      exact ⟨b, hab, Or.inr hb⟩
  bracket {ε} hε := by
    obtain ⟨lx, ux, hlx, hux, hx⟩ := x.bracket hε
    obtain ⟨ly, uy, hly, huy, hy⟩ := y.bracket hε
    refine ⟨max lx ly, max ux uy, ?_, ?_, ?_⟩
    · rcases le_total lx ly with h | h
      · rw [max_eq_right h]
        exact Or.inr hly
      · rw [max_eq_left h]
        exact Or.inl hlx
    · exact fun h => h.elim
        (fun hx => hux (x.downward (le_max_left _ _) hx))
        (fun hy => huy (y.downward (le_max_right _ _) hy))
    · rcases le_total ux uy with h | h
      · rw [max_eq_right h]
        exact (sub_le_sub le_rfl (le_max_right lx ly)).trans_lt hy
      · rw [max_eq_left h]
        exact (sub_le_sub le_rfl (le_max_left lx ly)).trans_lt hx

/-- The join-semilattice order agrees with the existing inclusion order. -/
instance : SemilatticeSup (BracketedReal Q) where
  le x y := ∀ q : Q, x.lower q → y.lower q
  le_refl := BracketedReal.le_refl
  le_trans _ _ _ := BracketedReal.le_trans
  le_antisymm _ _ := BracketedReal.le_antisymm
  sup := sup
  le_sup_left _ _ _ := Or.inl
  le_sup_right _ _ _ := Or.inr
  sup_le _ _ _ hx hy q h := h.elim (hx q) (hy q)

@[simp]
theorem sup_lower (x y : BracketedReal Q) (q : Q) :
    (x ⊔ y).lower q ↔ x.lower q ∨ y.lower q :=
  Iff.rfl

theorem isLUB_pair (x y : BracketedReal Q) : IsLUB ({x, y} : Set (BracketedReal Q)) (x ⊔ y) := by
  refine ⟨?_, ?_⟩
  · intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact le_sup_left
    · rcases Set.mem_singleton_iff.mp hz with rfl
      exact le_sup_right
  · intro z hz
    exact sup_le (hz (Set.mem_insert _ _)) (hz (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

theorem sup_ofBase (a b : Q) : (ofBase a ⊔ ofBase b) = ofBase (max a b) := by
  apply ext
  intro q
  change q < a ∨ q < b ↔ q < max a b
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    exact ⟨fun hq => hq.elim (fun hqa => hqa.trans_le h) id, Or.inr⟩
  · rw [max_eq_left h]
    exact ⟨fun hq => hq.elim id (fun hqb => hqb.trans_le h), Or.inl⟩

/-- The positive part is the least nonnegative cut above the given cut. -/
def posPart (x : BracketedReal Q) : BracketedReal Q := x ⊔ 0

@[simp]
theorem posPart_lower (x : BracketedReal Q) (q : Q) :
    (posPart x).lower q ↔ x.lower q ∨ q < 0 :=
  Iff.rfl

theorem posPart_nonneg (x : BracketedReal Q) : 0 ≤ posPart x := le_sup_right

theorem le_posPart (x : BracketedReal Q) : x ≤ posPart x := le_sup_left

theorem posPart_le_iff {x y : BracketedReal Q} : posPart x ≤ y ↔ x ≤ y ∧ 0 ≤ y :=
  sup_le_iff

theorem posPart_mono : Monotone (posPart (Q := Q)) := by
  intro x y h
  exact sup_le (BracketedReal.le_trans h (le_posPart y)) (posPart_nonneg y)

theorem posPart_of_nonneg {x : BracketedReal Q} (hx : 0 ≤ x) : posPart x = x :=
  sup_eq_left.mpr hx

theorem posPart_of_nonpos {x : BracketedReal Q} (hx : x ≤ 0) : posPart x = 0 :=
  sup_eq_right.mpr hx

@[simp]
theorem posPart_idem (x : BracketedReal Q) : posPart (posPart x) = posPart x :=
  posPart_of_nonneg (posPart_nonneg x)

theorem posPart_ofBase (a : Q) : posPart (ofBase a) = ofBase (max a 0) :=
  sup_ofBase a 0

/-- Translation preserves the supremum of two cuts. -/
theorem add_sup (x y z : BracketedReal Q) : x + (y ⊔ z) = (x + y) ⊔ (x + z) := by
  apply ext
  intro q
  constructor
  · rintro ⟨a, b, ha, hb | hb, hq⟩
    · exact Or.inl ⟨a, b, ha, hb, hq⟩
    · exact Or.inr ⟨a, b, ha, hb, hq⟩
  · rintro (⟨a, b, ha, Hb, hq⟩ | ⟨a, b, ha, Hb, hq⟩)
    · exact ⟨a, b, ha, Or.inl Hb, hq⟩
    · exact ⟨a, b, ha, Or.inr Hb, hq⟩

/-- A cut is the difference of the positive parts of itself and its negative. -/
theorem posPart_add_neg_posPart_neg (x : BracketedReal Q) :
    posPart x + -(posPart (-x)) = x := by
  have h : x + posPart (-x) = posPart x := by
    unfold posPart
    rw [add_sup, BracketedReal.add_neg, BracketedReal.add_zero, sup_comm]
  rw [← h, BracketedReal.add_assoc, BracketedReal.add_neg, BracketedReal.add_zero]

end PhiMeans.ChoiceFree.BracketedReal
