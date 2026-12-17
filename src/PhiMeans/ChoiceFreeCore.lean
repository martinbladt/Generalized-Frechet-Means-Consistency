module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.Group.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

/-! # Constructive cut completion and finite objectives

A rounded lower cut over an explicitly provided dense ordered additive group
admits arbitrarily fine brackets. Addition and inversion use the witnesses
locally inside proofs. A family supremum is the union of lower cuts when the
family supplies arbitrarily fine brackets for that union.

The constructions work with supplied scalar operations and order. To audit a
concrete instantiation one must also audit its scalar implementation.
-/

namespace PhiMeans.ChoiceFree

/- Cancellation follows directly by adding the inverse to both sides.  This
   also gives the ordered-group tactics and lemmas a constructive instance. -/
private local instance (priority := 2000) addLeftReflectLE_of_orderedGroup
    {Q : Type*} [AddCommGroup Q] [Preorder Q] [IsOrderedAddMonoid Q] : AddLeftReflectLE Q where
  le_of_add_le_add_left {a _ _} h := by
    have h' := IsOrderedAddMonoid.add_le_add_right _ _ h (-a)
    simpa only [← _root_.add_assoc, neg_add_cancel, zero_add] using h'

private local instance (priority := 2000) addRightReflectLE_of_orderedGroup
    {Q : Type*} [AddCommGroup Q] [Preorder Q] [IsOrderedAddMonoid Q] : AddRightReflectLE Q where
  le_of_add_le_add_right {b _ _} h := by
    have h' := IsOrderedAddMonoid.add_le_add_left _ _ h (-b)
    simpa only [_root_.add_assoc, add_neg_cancel, add_zero] using h'

/-- A rounded lower cut with arbitrarily fine brackets over a base scalar group. -/
structure BracketedReal (Q : Type*) [Zero Q] [Sub Q] [LE Q] [LT Q] where
  lower : Q → Prop
  downward : ∀ {a b : Q}, a ≤ b → lower b → lower a
  rounded : ∀ {a : Q}, lower a → ∃ b : Q, a < b ∧ lower b
  bracket : ∀ {ε : Q}, 0 < ε → ∃ l u : Q, lower l ∧ ¬ lower u ∧ u - l < ε

namespace BracketedReal

variable {Q : Type*} [AddCommGroup Q] [LinearOrder Q] [IsOrderedAddMonoid Q] [DenselyOrdered Q]

@[ext]
theorem ext {x y : BracketedReal Q} (h : ∀ q : Q, x.lower q ↔ y.lower q) : x = y := by
  have hl : x.lower = y.lower := funext fun q => propext (h q)
  cases x
  cases y
  cases hl
  rfl

/-- A lower witness is strictly below any point outside the lower cut. -/
theorem lt_of_lower_of_not_lower (x : BracketedReal Q) {l u : Q}
    (hl : x.lower l) (hu : ¬ x.lower u) : l < u :=
  lt_of_not_ge fun hul => hu (x.downward hul hl)

/-- Locatedness follows from arbitrarily fine brackets. -/
theorem located (x : BracketedReal Q) {a b : Q} (h : a < b) : x.lower a ∨ ¬ x.lower b := by
  obtain ⟨l, u, hl, hu, hg⟩ := x.bracket (sub_pos.mpr h)
  if ha : a ≤ l then
    exact Or.inl (x.downward ha hl)
  else
    have hl' : l < a := lt_of_not_ge ha
    have hu' : u < (b - a) + l := (sub_lt_iff_lt_add).mp hg
    have hub : u < b := hu'.trans (by
      simpa only [sub_add_cancel] using add_lt_add_right hl' (b - a))
    exact Or.inr fun hb => hu (x.downward hub.le hb)

/-- Inclusion of lower cuts gives the weak order. -/
instance : LE (BracketedReal Q) := ⟨fun x y => ∀ q : Q, x.lower q → y.lower q⟩

theorem le_def {x y : BracketedReal Q} : x ≤ y ↔ ∀ q : Q, x.lower q → y.lower q := Iff.rfl

theorem le_refl (x : BracketedReal Q) : x ≤ x := fun _ h => h

theorem le_trans {x y z : BracketedReal Q} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z :=
  fun q h => hyz q (hxy q h)

theorem le_antisymm {x y : BracketedReal Q} (hxy : x ≤ y) (hyx : y ≤ x) : x = y :=
  ext fun q => ⟨hxy q, hyx q⟩

/-- Weak order of bracketed cuts is stable even when comparisons are undecidable. -/
theorem le_of_not_not_le {x y : BracketedReal Q} (h : ¬¬ (x ≤ y)) : x ≤ y := by
  intro q hq
  obtain ⟨r, hqr, hr⟩ := x.rounded hq
  exact (y.located hqr).elim id (fun hn => (h (fun hh => hn (hh _ hr))).elim)

/-- Equality of bracketed cuts is stable even when equality is undecidable. -/
theorem eq_of_not_not_eq (x y : BracketedReal Q) (h : ¬¬ (x = y)) : x = y :=
  BracketedReal.le_antisymm
    (le_of_not_not_le (fun hn => h (fun he => hn (fun _ hq => he ▸ hq))))
    (le_of_not_not_le (fun hn => h (fun he => hn (fun _ hq => he.symm ▸ hq))))

/-- Embed a base scalar as its strict lower cut. -/
def ofBase (r : Q) : BracketedReal Q where
  lower q := q < r
  downward hab hb := lt_of_le_of_lt hab hb
  rounded ha := exists_between ha
  bracket {ε} hε := by
    obtain ⟨l, hl, hl'⟩ := exists_between (sub_lt_self r hε)
    exact ⟨l, r, hl', lt_irrefl _, (sub_lt_comm.mp hl)⟩

@[simp]
theorem ofBase_lower (r q : Q) : (ofBase r).lower q ↔ q < r := Iff.rfl

theorem ofBase_le_iff {a b : Q} : ofBase a ≤ ofBase b ↔ a ≤ b := by
  constructor
  · intro h
    apply le_of_not_gt
    intro hba
    exact (lt_irrefl b) (h b hba)
  · intro hab q hq
    exact lt_of_lt_of_le hq hab

theorem ofBase_injective : Function.Injective (ofBase (Q := Q)) := by
  intro a b h
  exact _root_.le_antisymm (ofBase_le_iff.mp (h.symm ▸ le_refl (ofBase b)))
    (ofBase_le_iff.mp (h ▸ le_refl (ofBase a)))

theorem ofBase_le_of_lower {x : BracketedReal Q} {q : Q} (h : x.lower q) : ofBase q ≤ x :=
  fun _ ha => x.downward ha.le h

theorem le_ofBase_of_not_lower {x : BracketedReal Q} {q : Q} (h : ¬ x.lower q) : x ≤ ofBase q :=
  fun _ ha => x.lt_of_lower_of_not_lower ha h

private theorem exists_small_step {ε : Q} (hε : 0 < ε) : ∃ δ > 0, δ + δ ≤ ε := by
  obtain ⟨d, hd, hd'⟩ := exists_between hε
  let δ := min d (ε - d)
  refine ⟨δ, lt_min hd (sub_pos.mpr hd'), ?_⟩
  simpa only [add_sub_cancel] using _root_.add_le_add (min_le_left d (ε - d)) (min_le_right d (ε - d))

/-- The sum cut is generated by sums of lower witnesses. -/
def add (x y : BracketedReal Q) : BracketedReal Q where
  lower q := ∃ a b : Q, x.lower a ∧ y.lower b ∧ q < a + b
  downward hab := by
    rintro ⟨a, b, ha, hb, h⟩
    exact ⟨a, b, ha, hb, lt_of_le_of_lt hab h⟩
  rounded := by
    rintro q ⟨a, b, ha, hb, h⟩
    obtain ⟨u, hqu, hu⟩ := exists_between h
    exact ⟨u, hqu, a, b, ha, hb, hu⟩
  bracket {ε} hε := by
    obtain ⟨δ, hδ, hδ'⟩ := exists_small_step hε
    obtain ⟨lx, ux, hlx, hux, hgx⟩ := x.bracket hδ
    obtain ⟨ly, uy, hly, huy, hgy⟩ := y.bracket hδ
    obtain ⟨ax, hax, hax'⟩ := x.rounded hlx
    refine ⟨lx + ly, ux + uy, ⟨ax, ly, hax', hly, add_lt_add_left hax ly⟩, ?_, ?_⟩
    · rintro ⟨a, b, ha, hb, hab⟩
      exact (lt_irrefl (ux + uy)) (hab.trans
        (add_lt_add (x.lt_of_lower_of_not_lower ha hux) (y.lt_of_lower_of_not_lower hb huy)))
    · rw [add_sub_add_comm]
      exact (add_lt_add hgx hgy).trans_le hδ'

instance : Add (BracketedReal Q) := ⟨add⟩

theorem add_lower {x y : BracketedReal Q} {q : Q} :
    (x + y).lower q ↔ ∃ a b : Q, x.lower a ∧ y.lower b ∧ q < a + b :=
  Iff.rfl

private theorem add_lower_eq {x y : BracketedReal Q} {q : Q} :
    (x + y).lower q ↔ ∃ a b : Q, x.lower a ∧ y.lower b ∧ q = a + b := by
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    exact ⟨a, q - a, ha, y.downward ((sub_lt_iff_lt_add').mpr h).le hb, (add_sub_cancel ..).symm⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    obtain ⟨a', haa', ha'⟩ := x.rounded ha
    exact ⟨a', b, ha', hb, add_lt_add_left haa' b⟩

theorem add_comm (x y : BracketedReal Q) : x + y = y + x := by
  apply ext
  intro q
  constructor <;> rintro ⟨a, b, ha, hb, h⟩ <;>
    exact ⟨b, a, hb, ha, by simpa only [_root_.add_comm b a] using h⟩

theorem add_assoc (x y z : BracketedReal Q) : (x + y) + z = x + (y + z) := by
  apply ext
  intro q
  constructor
  · intro h
    obtain ⟨ab, c, hab, hc, hq⟩ := add_lower_eq.mp h
    obtain ⟨a, b, ha, hb, hab'⟩ := add_lower_eq.mp hab
    exact add_lower_eq.mpr ⟨a, b + c, ha, add_lower_eq.mpr ⟨b, c, hb, hc, rfl⟩,
      by rw [hq, hab', _root_.add_assoc]⟩
  · intro h
    obtain ⟨a, bc, ha, hbc, hq⟩ := add_lower_eq.mp h
    obtain ⟨b, c, hb, hc, hbc'⟩ := add_lower_eq.mp hbc
    exact add_lower_eq.mpr ⟨a + b, c, add_lower_eq.mpr ⟨a, b, ha, hb, rfl⟩, hc,
      by rw [hq, hbc', _root_.add_assoc]⟩

theorem add_le_add {x y z w : BracketedReal Q} (h₁ : x ≤ z) (h₂ : y ≤ w) :
    x + y ≤ z + w := by
  rintro q ⟨a, b, ha, hb, h⟩
  exact ⟨a, b, h₁ a ha, h₂ b hb, h⟩

/-- Reflect upper witnesses to negate a cut. -/
def neg (x : BracketedReal Q) : BracketedReal Q where
  lower q := ∃ u : Q, ¬ x.lower u ∧ q < -u
  downward hab := by
    rintro ⟨u, hu, h⟩
    exact ⟨u, hu, lt_of_le_of_lt hab h⟩
  rounded := by
    rintro q ⟨u, hu, h⟩
    obtain ⟨b, hqb, hb⟩ := exists_between h
    exact ⟨b, hqb, u, hu, hb⟩
  bracket {ε} hε := by
    obtain ⟨l, u, hl, hu, hg⟩ := x.bracket hε
    have hgap : -l - ε < -u := by
      apply sub_lt_comm.mp
      simpa only [neg_sub_neg] using hg
    obtain ⟨a, ha, ha'⟩ := exists_between hgap
    refine ⟨a, -l, ⟨u, hu, ha'⟩, ?_, sub_lt_comm.mp ha⟩
    rintro ⟨b, hb, h⟩
    exact hb (x.downward (neg_lt_neg_iff.mp h).le hl)

instance : Neg (BracketedReal Q) := ⟨neg⟩
instance : Zero (BracketedReal Q) := ⟨ofBase 0⟩

theorem neg_lower {x : BracketedReal Q} {q : Q} :
    (-x).lower q ↔ ∃ u : Q, ¬ x.lower u ∧ q < -u :=
  Iff.rfl

theorem add_zero (x : BracketedReal Q) : x + 0 = x := by
  apply ext
  intro q
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    have hb' : b < 0 := hb
    have hab : a + b ≤ a := by
      simpa only [_root_.add_zero] using add_le_add_right hb'.le a
    exact x.downward (h.trans_le hab).le ha
  · intro h
    obtain ⟨a, hqa, ha⟩ := x.rounded h
    obtain ⟨b, hb, hb'⟩ := exists_between (sub_neg.mpr hqa)
    exact ⟨a, b, ha, hb', (sub_lt_iff_lt_add').mp hb⟩

theorem zero_add (x : BracketedReal Q) : 0 + x = x :=
  (add_comm 0 x).trans (add_zero x)

theorem add_neg (x : BracketedReal Q) : x + -x = 0 := by
  apply ext
  intro q
  constructor
  · rintro ⟨a, b, ha, ⟨u, hu, hb⟩, h⟩
    change q < 0
    have hneg : a + -u < 0 := by
      simpa only [sub_eq_add_neg] using sub_neg.mpr (x.lt_of_lower_of_not_lower ha hu)
    exact h.trans ((add_lt_add_right hb a).trans hneg)
  · intro h
    have hq : q < 0 := h
    obtain ⟨l, u, hl, hu, hg⟩ := x.bracket (neg_pos.mpr hq)
    have hgap : q - l < -u := by
      apply (sub_lt_iff_lt_add).mpr
      have hqu : q < l - u := by
        simpa only [neg_sub, neg_neg] using (neg_lt_neg_iff.mpr hg)
      simpa only [sub_eq_add_neg, _root_.add_comm l (-u)] using hqu
    obtain ⟨b, hb, hb'⟩ := exists_between hgap
    exact ⟨l, b, hl, ⟨u, hu, hb'⟩, (sub_lt_iff_lt_add').mp hb⟩

theorem neg_add (x : BracketedReal Q) : -x + x = 0 :=
  (add_comm (-x) x).trans (add_neg x)

instance : AddCommGroup (BracketedReal Q) where
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_comm := add_comm
  neg_add_cancel := neg_add
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : PartialOrder (BracketedReal Q) where
  le_refl := le_refl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ := le_antisymm

instance : IsOrderedAddMonoid (BracketedReal Q) where
  add_le_add_left _ _ h z := add_le_add h (le_refl z)
  add_le_add_right _ _ h z := add_le_add (le_refl z) h

theorem ofBase_add (a b : Q) : ofBase (a + b) = ofBase a + ofBase b := by
  apply ext
  intro q
  constructor
  · intro h
    have hq : q < a + b := h
    obtain ⟨l, hl, hl'⟩ := exists_between ((sub_lt_iff_lt_add).mpr hq)
    obtain ⟨u, hu, hu'⟩ := exists_between ((sub_lt_iff_lt_add').mpr ((sub_lt_iff_lt_add).mp hl))
    exact ⟨l, u, hl', hu', (sub_lt_iff_lt_add').mp hu⟩
  · rintro ⟨a', b', ha, hb, h⟩
    change q < a + b
    exact h.trans (add_lt_add (show a' < a from ha) (show b' < b from hb))

theorem ofBase_neg (r : Q) : ofBase (-r) = -ofBase r := by
  apply ext
  intro q
  constructor
  · intro h
    exact ⟨r, lt_irrefl _, h⟩
  · rintro ⟨u, hu, h⟩
    have hru : r ≤ u := le_of_not_gt hu
    exact h.trans_le (neg_le_neg_iff.mpr hru)

/-- Supremum of a family with arbitrarily fine brackets for its union of lower cuts.
Each lower witness belongs to one family member, and each upper witness bounds all of them. -/
def supOfBrackets (F : BracketedReal Q → Prop)
    (hF : ∀ ε : Q, 0 < ε → ∃ (l u : Q) (x : BracketedReal Q), F x ∧ x.lower l ∧
      (∀ y : BracketedReal Q, F y → ¬ y.lower u) ∧ u - l < ε) :
    BracketedReal Q where
  lower q := ∃ x : BracketedReal Q, F x ∧ x.lower q
  downward hab := by
    rintro ⟨x, hx, hb⟩
    exact ⟨x, hx, x.downward hab hb⟩
  rounded := by
    rintro a ⟨x, hx, ha⟩
    obtain ⟨b, hab, hb⟩ := x.rounded ha
    exact ⟨b, hab, x, hx, hb⟩
  bracket {ε} hε := by
    obtain ⟨l, u, x, hx, hl, hu, hg⟩ := hF ε hε
    exact ⟨l, u, ⟨x, hx, hl⟩, fun ⟨y, hy, huy⟩ => hu y hy huy, hg⟩

theorem supOfBrackets_isLeastUpperBound {F : BracketedReal Q → Prop}
    (hF : ∀ ε : Q, 0 < ε → ∃ (l u : Q) (x : BracketedReal Q), F x ∧ x.lower l ∧
      (∀ y : BracketedReal Q, F y → ¬ y.lower u) ∧ u - l < ε) :
    (∀ x, F x → x ≤ supOfBrackets F hF) ∧
      ∀ y, (∀ x, F x → x ≤ y) → supOfBrackets F hF ≤ y := by
  exact ⟨fun x hx q hq => ⟨x, hx, hq⟩, fun y hy q ⟨x, hx, hq⟩ => hy x hx q hq⟩

/-- A Cauchy sequence with values in the base group, expressed by two ordered tail bounds. -/
def IsBaseCauchy (f : ℕ → Q) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, f m < f n + ε

/-- Convergence to a bracketed cut in terms of the base-group distances to the terms. -/
def BaseConvergesTo (f : ℕ → Q) (x : BracketedReal Q) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ofBase (f n - ε) ≤ x ∧ x ≤ ofBase (f n + ε)

/-- Translation by a base element shifts the lower cut by that same element. -/
theorem add_ofBase_lower {x : BracketedReal Q} {a q : Q} :
    (x + ofBase a).lower q ↔ x.lower (q - a) := by
  constructor
  · rintro ⟨l, r, hl, hr, hq⟩
    exact x.downward ((sub_lt_iff_lt_add).mpr (hq.trans (add_lt_add_right hr l))).le hl
  · intro hq
    obtain ⟨l, hql, hl⟩ := x.rounded hq
    have hla : q - l < a := (sub_lt_iff_lt_add').mpr ((sub_lt_iff_lt_add).mp hql)
    obtain ⟨r, hrq, hra⟩ := exists_between hla
    exact ⟨l, r, hl, hra, (sub_lt_iff_lt_add').mp hrq⟩

/-- A Cauchy test for cut-valued sequences that uses positive tolerances in the base group. -/
def IsCutCauchy (f : ℕ → BracketedReal Q) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, f m ≤ f n + ofBase ε

/-- The order bounds for convergence to a cut, expressed in the base group. -/
def CutConvergesTo (f : ℕ → BracketedReal Q) (x : BracketedReal Q) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, f n ≤ x + ofBase ε ∧ x ≤ f n + ofBase ε

/-- The limit cut of a cut-valued Cauchy sequence, using eventual lower bounds. -/
def limitOfCutCauchy (f : ℕ → BracketedReal Q) (hf : IsCutCauchy f) : BracketedReal Q where
  lower q := ∃ r : Q, q < r ∧ ∃ N : ℕ, ∀ n ≥ N, (f n).lower r
  downward hab := by
    rintro ⟨r, hr, hN⟩
    exact ⟨r, hab.trans_lt hr, hN⟩
  rounded := by
    rintro q ⟨r, hr, hN⟩
    obtain ⟨s, hqs, hsr⟩ := exists_between hr
    exact ⟨s, hqs, r, hsr, hN⟩
  bracket {ε} hε := by
    obtain ⟨η, hη, hηε⟩ := exists_between hε
    obtain ⟨ζ, hζ, hζη⟩ := exists_small_step hη
    obtain ⟨δ, hδ, hδζ⟩ := exists_small_step hζ
    obtain ⟨N, hN⟩ := hf δ hδ
    obtain ⟨l, u, hl, hu, hg⟩ := (f N).bracket hδ
    refine ⟨l - δ - δ, u + δ, ⟨l - δ, sub_lt_self _ hδ, N,
      fun n hn => add_ofBase_lower.mp (hN N le_rfl n hn l hl)⟩, ?_, ?_⟩
    · rintro ⟨r, hur, M, hM⟩
      let k := max N M
      have hkN : N ≤ k := le_max_left ..
      have hkM : M ≤ k := le_max_right ..
      have hk := add_ofBase_lower.mp (hN k hkN N le_rfl r (hM k hkM))
      exact hu ((f N).downward ((lt_sub_iff_add_lt).mpr hur).le hk)
    · calc
        _ = (u - l) + (δ + δ + δ) := by abel
        _ < δ + (δ + δ + δ) := add_lt_add_left hg _
        _ = (δ + δ) + (δ + δ) := by ac_rfl
        _ ≤ ζ + ζ := _root_.add_le_add hδζ hδζ
        _ ≤ η := hζη
        _ < ε := hηε

theorem limitOfCutCauchy_converges {f : ℕ → BracketedReal Q} (hf : IsCutCauchy f) :
    CutConvergesTo f (limitOfCutCauchy f hf) := by
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  obtain ⟨N, hN⟩ := hf δ hδ
  refine ⟨N, fun n hn => ⟨?_, ?_⟩⟩
  · intro q hq
    apply add_ofBase_lower.mpr
    exact ⟨q - δ, sub_lt_sub_left hδε _, N,
      fun m hm => add_ofBase_lower.mp (hN n hn m hm q hq)⟩
  · rintro q ⟨r, hqr, M, hM⟩
    let k := max N M
    have hkN : N ≤ k := le_max_left ..
    have hkM : M ≤ k := le_max_right ..
    have hr := add_ofBase_lower.mp (hN k hkN n hn r (hM k hkM))
    apply add_ofBase_lower.mpr
    have hqr' : q - ε ≤ r - δ :=
      (sub_le_sub_left hδε.le q).trans (sub_le_sub_right hqr.le δ)
    exact (f n).downward hqr' hr

private theorem le_of_cutConvergesTo {f : ℕ → BracketedReal Q} {x y : BracketedReal Q}
    (hx : CutConvergesTo f x) (hy : CutConvergesTo f y) : x ≤ y := by
  intro q hq
  obtain ⟨r, hqr, hr⟩ := x.rounded hq
  obtain ⟨ε, hε, hεr⟩ := exists_small_step (sub_pos.mpr hqr)
  obtain ⟨N, hN⟩ := hx ε hε
  obtain ⟨M, hM⟩ := hy ε hε
  let n := max N M
  have hnN : N ≤ n := le_max_left ..
  have hnM : M ≤ n := le_max_right ..
  have hnr := add_ofBase_lower.mp ((hN n hnN).2 r hr)
  have hyr := add_ofBase_lower.mp ((hM n hnM).1 (r - ε) hnr)
  have hqr' : q ≤ r - ε - ε := by
    rw [le_sub_iff_add_le, le_sub_iff_add_le]
    calc
      _ = ε + ε + q := by ac_rfl
      _ ≤ r - q + q := add_le_add_left hεr q
      _ = r := sub_add_cancel ..
  exact y.downward hqr' hyr

theorem CutConvergesTo.unique {f : ℕ → BracketedReal Q} {x y : BracketedReal Q}
    (hx : CutConvergesTo f x) (hy : CutConvergesTo f y) : x = y :=
  le_antisymm (le_of_cutConvergesTo hx hy) (le_of_cutConvergesTo hy hx)

theorem CutConvergesTo.isCutCauchy {f : ℕ → BracketedReal Q} {x : BracketedReal Q}
    (hx : CutConvergesTo f x) : IsCutCauchy f := by
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := exists_small_step hε
  obtain ⟨N, hN⟩ := hx δ hδ
  refine ⟨N, fun m hm n hn => ?_⟩
  calc
    f m ≤ x + ofBase δ := (hN m hm).1
    _ ≤ f n + ofBase δ + ofBase δ := add_le_add_left (hN n hn).2 _
    _ = f n + ofBase (δ + δ) := by rw [_root_.add_assoc, ofBase_add]
    _ ≤ f n + ofBase ε := add_le_add_right (ofBase_le_iff.mpr hδε) _

/-- Every cut-valued Cauchy sequence converges to a unique cut. -/
theorem isCutCauchy_iff_existsUnique_limit (f : ℕ → BracketedReal Q) :
    IsCutCauchy f ↔ ∃! x : BracketedReal Q, CutConvergesTo f x := by
  constructor
  · exact fun hf => ⟨limitOfCutCauchy f hf, limitOfCutCauchy_converges hf,
      fun _ h => h.unique (limitOfCutCauchy_converges hf)⟩
  · rintro ⟨x, hx, _⟩
    exact hx.isCutCauchy

/-- Cut-valued convergence restricts to the same convergence of embedded base sequences. -/
theorem cutConvergesTo_ofBase_iff {f : ℕ → Q} {x : BracketedReal Q} :
    CutConvergesTo (fun n => ofBase (f n)) x ↔ BaseConvergesTo f x := by
  constructor
  · intro hx ε hε
    obtain ⟨N, hN⟩ := hx ε hε
    refine ⟨N, fun n hn => ⟨?_, ?_⟩⟩
    · intro q hq
      have hq' : q + ε < f n := (lt_sub_iff_add_lt).mp hq
      have h := add_ofBase_lower.mp ((hN n hn).1 (q + ε) hq')
      simpa only [add_sub_cancel_right] using h
    · simpa only [← ofBase_add] using (hN n hn).2
  · intro hx ε hε
    obtain ⟨N, hN⟩ := hx ε hε
    refine ⟨N, fun n hn => ⟨?_, ?_⟩⟩
    · have h := add_le_add_left (hN n hn).1 (ofBase ε)
      simpa only [← ofBase_add, sub_add_cancel] using h
    · simpa only [← ofBase_add] using (hN n hn).2

/-- Embedding in bracketed cuts preserves and reflects the Cauchy property. -/
theorem isCutCauchy_ofBase_iff {f : ℕ → Q} :
    IsCutCauchy (fun n => ofBase (f n)) ↔ IsBaseCauchy f := by
  constructor
  · intro hf ε hε
    obtain ⟨δ, hδ, hδε⟩ := exists_between hε
    obtain ⟨N, hN⟩ := hf δ hδ
    refine ⟨N, fun m hm n hn => ?_⟩
    have hc : ofBase (f m) ≤ ofBase (f n + δ) := by
      simpa only [← ofBase_add] using hN m hm n hn
    exact (ofBase_le_iff.mp hc).trans_lt (add_lt_add_right hδε _)
  · intro hf ε hε
    obtain ⟨N, hN⟩ := hf ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [← ofBase_add]
    exact ofBase_le_iff.mpr (hN m hm n hn).le

/-- The limit cut of a base-valued Cauchy sequence, through the embedding of the base group. -/
def limitOfBaseCauchy (f : ℕ → Q) (hf : IsBaseCauchy f) : BracketedReal Q :=
  limitOfCutCauchy (fun n => ofBase (f n)) (isCutCauchy_ofBase_iff.mpr hf)

theorem limitOfBaseCauchy_converges {f : ℕ → Q} (hf : IsBaseCauchy f) :
    BaseConvergesTo f (limitOfBaseCauchy f hf) :=
  cutConvergesTo_ofBase_iff.mp (limitOfCutCauchy_converges (isCutCauchy_ofBase_iff.mpr hf))

theorem BaseConvergesTo.unique {f : ℕ → Q} {x y : BracketedReal Q}
    (hx : BaseConvergesTo f x) (hy : BaseConvergesTo f y) : x = y :=
  (cutConvergesTo_ofBase_iff.mpr hx).unique (cutConvergesTo_ofBase_iff.mpr hy)

theorem BaseConvergesTo.isBaseCauchy {f : ℕ → Q} {x : BracketedReal Q}
    (hx : BaseConvergesTo f x) : IsBaseCauchy f :=
  isCutCauchy_ofBase_iff.mp (cutConvergesTo_ofBase_iff.mpr hx).isCutCauchy

/-- Base-valued Cauchy sequences have exactly one bracketed limit. -/
theorem isBaseCauchy_iff_existsUnique_limit (f : ℕ → Q) :
    IsBaseCauchy f ↔ ∃! x : BracketedReal Q, BaseConvergesTo f x := by
  constructor
  · exact fun hf => ⟨limitOfBaseCauchy f hf, limitOfBaseCauchy_converges hf,
      fun _ h => h.unique (limitOfBaseCauchy_converges hf)⟩
  · rintro ⟨x, hx, _⟩
    exact hx.isBaseCauchy

end BracketedReal

section FiniteObjectives

/-- Scalar-valued distance data with its elementary axioms. -/
structure DistanceData (Q X : Type*) [Zero Q] [Add Q] [LE Q] where
  dist : X → X → Q
  nonnegative : ∀ x y, 0 ≤ dist x y
  eq_zero_iff : ∀ x y, dist x y = 0 ↔ x = y
  symmetric : ∀ x y, dist x y = dist y x
  triangle : ∀ x y z, dist x z ≤ dist x y + dist y z

/-- The discrete metric computed using an explicit decision procedure for equality. -/
def discreteDistanceData (X : Type*) [DecidableEq X] : DistanceData ℕ X where
  dist x y := if x = y then 0 else 1
  nonnegative _ _ := Nat.zero_le _
  eq_zero_iff x y := by
    by_cases h : x = y
    · simp [h]
    · simp [h]
  symmetric x y := by
    by_cases h : x = y
    · simp [h]
    · simp [h, Ne.symm h]
  triangle x y z := by
    by_cases h₁ : x = y
    · simp [h₁]
    · by_cases h₂ : x = z
      · simp [h₂]
      · simp [h₁, h₂]

/-- The finite weighted objective. Repetitions in the list count with their weights. -/
def weightedLoss {X Q : Type*} [Zero Q] [Add Q] [Mul Q]
    (dist : X → X → Q) (φ : Q → Q) (atoms : List (X × Q)) (x : X) : Q :=
  (atoms.map fun (y, w) => w * φ (dist x y)).sum

/-- A candidate minimizes an objective over the given list. -/
def IsListMinimizer {X Q : Type*} [LE Q] (f : X → Q) (A : List X) (x : X) : Prop :=
  x ∈ A ∧ ∀ y ∈ A, f x ≤ f y

/-- A constructive finite version of isometry equivariance of the objective. -/
theorem weightedLoss_map_preserving {X Y Q : Type*} [Zero Q] [Add Q] [Mul Q]
    {dx : X → X → Q} {dy : Y → Y → Q} (T : X → Y) (hT : ∀ x y, dy (T x) (T y) = dx x y)
    (φ : Q → Q) (atoms : List (X × Q)) (x : X) :
    weightedLoss dy φ (atoms.map fun (y, w) => (T y, w)) (T x) = weightedLoss dx φ atoms x := by
  induction atoms with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨y, w⟩
    change w * φ (dy (T x) (T y)) + weightedLoss dy φ
      (tail.map fun (y, w) => (T y, w)) (T x) =
      w * φ (dx x y) + weightedLoss dx φ tail x
    rw [hT, ih]

/-- The finite minimizer relation transports along a distance-preserving equivalence. -/
theorem isListMinimizer_map_preserving {X Y Q : Type*} [Zero Q] [Add Q] [Mul Q] [LE Q]
    {dx : X → X → Q} {dy : Y → Y → Q} (T : X ≃ Y) (hT : ∀ x y, dy (T x) (T y) = dx x y)
    (φ : Q → Q) (atoms : List (X × Q)) (A : List X) (x : X) :
    IsListMinimizer (weightedLoss dy φ (atoms.map fun (y, w) => (T y, w))) (A.map T) (T x) ↔
      IsListMinimizer (weightedLoss dx φ atoms) A x := by
  unfold IsListMinimizer
  constructor
  · intro ⟨hx, hmin⟩
    obtain ⟨x', hx', hxx'⟩ := List.mem_map.mp hx
    refine ⟨T.injective hxx' ▸ hx', fun y hy => ?_⟩
    have h := hmin (T y) (List.mem_map.mpr ⟨y, hy, rfl⟩)
    rwa [weightedLoss_map_preserving T hT, weightedLoss_map_preserving T hT] at h
  · intro ⟨hx, hmin⟩
    refine ⟨List.mem_map.mpr ⟨x, hx, rfl⟩, fun y hy => ?_⟩
    obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
    rw [weightedLoss_map_preserving T hT, weightedLoss_map_preserving T hT]
    exact hmin y' hy'

/-- Compute a minimum over a list with a specified first candidate. Ties keep the earlier point. -/
def bestCandidate {X Q : Type*} [LE Q] [DecidableLE Q] (f : X → Q) (first : X) :
    List X → X
  | [] => first
  | x :: xs =>
      let candidate := bestCandidate f x xs
      if f first ≤ f candidate then first else candidate
termination_by structural xs => xs

theorem bestCandidate_spec {X Q : Type*} [LinearOrder Q] (f : X → Q) (x : X) (xs : List X) :
    IsListMinimizer f (x :: xs) (bestCandidate f x xs) := by
  induction xs generalizing x with
  | nil =>
    rw [bestCandidate]
    refine ⟨List.mem_cons_self, fun y hy => ?_⟩
    have h : y = x := List.mem_singleton.mp hy
    subst y
    exact _root_.le_refl _
  | cons y ys ih =>
    let b := bestCandidate f y ys
    have hb : IsListMinimizer f (y :: ys) b := ih y
    rw [bestCandidate]
    change IsListMinimizer f (x :: y :: ys) (if f x ≤ f b then x else b)
    split
    · rename_i h
      refine ⟨List.mem_cons_self, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact _root_.le_refl _
      · exact h.trans (hb.2 z hz)
    · rename_i h
      refine ⟨List.mem_cons_of_mem _ hb.1, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact le_of_not_ge h
      · exact hb.2 z hz

section FiniteSeparation

variable {X Q : Type*} [AddCommGroup Q] [LinearOrder Q] [IsOrderedAddMonoid Q]

/-- Every finite list has a positive gap below all values strictly above a specified value. -/
theorem exists_positive_listGap (f : X → Q) (a : Q) (A : List X) {δ : Q} (hδ : 0 < δ) :
    ∃ Δ > 0, ∀ x ∈ A, a < f x → a + Δ ≤ f x := by
  induction A with
  | nil => exact ⟨δ, hδ, fun _ hx => (List.not_mem_nil hx).elim⟩
  | cons x xs ih =>
    obtain ⟨Δ, hΔ, hgap⟩ := ih
    if h : a < f x then
      refine ⟨min Δ (f x - a), lt_min hΔ (sub_pos.mpr h), ?_⟩
      intro y hy hlay
      rcases List.mem_cons.mp hy with rfl | hy
      · have hb := add_le_add_right (min_le_right Δ (f y - a)) a
        simpa only [add_sub_cancel] using hb
      · exact (add_le_add_right (min_le_left Δ (f x - a)) a).trans (hgap y hy hlay)
    else
      refine ⟨Δ, hΔ, fun y hy hlay => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (h hlay).elim
      · exact hgap y hy hlay

/-- The finite perturbation step of the deterministic argmin lemma. -/
theorem isListMinimizer_of_uniform_close {f g : X → Q} {A : List X} {z x : X} {δ : Q}
    (hz : IsListMinimizer f A z) (hx : IsListMinimizer g A x)
    (hgap : f z < f x → f z + (δ + δ) ≤ f x)
    (hg : g z < f z + δ) (hf : f x < g x + δ) : IsListMinimizer f A x := by
  refine ⟨hx.1, fun y hy => ?_⟩
  have h₀ : f z ≤ f x := hz.2 x hx.1
  have h₁ : g x < f z + δ := (hx.2 z hz.1).trans_lt hg
  have he : f x ≤ f z := by
    apply le_of_not_gt
    intro hlt
    apply (not_lt_of_ge (hgap hlt))
    have h' := hf.trans (add_lt_add_left h₁ δ)
    simpa only [_root_.add_assoc] using h'
  exact he.trans (hz.2 y hy)

/-- For a fixed finite candidate list, uniform convergence eventually puts every
empirical minimizer in the population minimizer set. The bounds on each side are
the two inequalities implied by absolute error below `ε`. -/
theorem eventually_isListMinimizer_subset [DenselyOrdered Q] (f : X → Q) (g : ℕ → X → Q)
    (A : List X) {δ₀ : Q} (hδ₀ : 0 < δ₀)
    (hUniform : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ A,
      g n x < f x + ε ∧ f x < g n x + ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x, IsListMinimizer (g n) A x → IsListMinimizer f A x := by
  cases A with
  | nil => exact ⟨0, fun _ _ _ hx => (List.not_mem_nil hx.1).elim⟩
  | cons a xs =>
    let z := bestCandidate f a xs
    have hz : IsListMinimizer f (a :: xs) z := bestCandidate_spec f a xs
    obtain ⟨Δ, hΔ, hgap⟩ := exists_positive_listGap f (f z) (a :: xs) hδ₀
    obtain ⟨δ, hδ, hδΔ⟩ := BracketedReal.exists_small_step hΔ
    obtain ⟨N, hN⟩ := hUniform δ hδ
    refine ⟨N, fun n hn x hx => ?_⟩
    exact isListMinimizer_of_uniform_close hz hx
      (fun h => (add_le_add_right hδΔ (f z)).trans (hgap x hx.1 h))
      (hN n hn z hz.1).1 (hN n hn x hx.1).2

end FiniteSeparation

end FiniteObjectives

end PhiMeans.ChoiceFree
