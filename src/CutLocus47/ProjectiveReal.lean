module
public import PHI1Paper.CutSupremum
public import CutLocus47.ProjectiveScalar

@[expose] public noncomputable section

/-! Concrete scalars for the three projective families.

Use the bracketed cuts of the Lee / PHI1 development, over its own
quotient of positive-denominator integer fractions. The only logical
parameter of this specialization is propositional excluded middle.
It is never eliminated into a decision procedure. -/

namespace CutLocus47.ProjectiveNoChoice.RealModel

open PhiMeans.ChoiceFree
open PHI1ACFree.CutScalars
local notation "C" => CutReal
local notation "Q" => ConstructiveRational

theorem embed_strict {a b : Q} (h : a < b) :
    BracketedReal.ofBase a < BracketedReal.ofBase b :=
  lt_of_le_of_ne (BracketedReal.ofBase_le_iff.mpr h.le)
    (fun e => h.ne (BracketedReal.ofBase_injective e))

private theorem two_pos_int47 : (0 : Int)<2 := by decide

def midpoint : C := BracketedReal.ofBase (ConstructiveRational.fraction 1 2 (by decide))

theorem middle : (0 : C) < midpoint ∧ midpoint < 1 :=
  ⟨embed_strict (by decide : (0:Q) < ConstructiveRational.fraction 1 2 two_pos_int47),
   embed_strict (by decide : ConstructiveRational.fraction 1 2 two_pos_int47 < (1:Q))⟩

theorem split : ∃ c : C, 0 < c ∧ c < 1 := ⟨midpoint,middle⟩

theorem cut_cancel (x y z : C) (h : x+y ≤ x+z) : y ≤ z := by
  have hh := IsOrderedAddMonoid.add_le_add_right _ _ h (-x)
  simpa only [← add_assoc,neg_add_cancel,zero_add] using hh

theorem cut_strict {x y : C} (h : x < y) : 0 < y-x := by
  have hh := IsOrderedAddMonoid.add_le_add_left _ _ h.le (-x)
  rw [add_neg_cancel,← sub_eq_add_neg] at hh
  exact lt_of_le_of_ne hh (fun e => h.ne (sub_eq_zero.mp e.symm).symm)

theorem cut_lt {x y : C} (h : 0 < y-x) : x < y := by
  have hh := IsOrderedAddMonoid.add_le_add_left _ _ h.le x
  rw [zero_add,sub_add_cancel] at hh
  exact lt_of_le_of_ne hh (fun e => h.ne (sub_eq_zero.mpr e.symm).symm)

variable (em : ∀ p : Prop, p ∨ ¬ p)

include em
theorem compare_cut (a b : C) : a ≤ b ∨ b ≤ a := by
  rcases em (a ≤ b) with h|h
  · exact .inl h
  · exact .inr (le_of_not_reverse_le h)

@[reducible] def order : ScalarOrder C where
  __ := (inferInstance : SemilatticeSup C)
  inf x y := -(-x ⊔ -y)
  inf_le_left x y := (neg_le_neg_iff.mpr le_sup_left).trans_eq (neg_neg x)
  inf_le_right x y := (neg_le_neg_iff.mpr le_sup_right).trans_eq (neg_neg y)
  le_inf x y z h k := by
    have hh := sup_le (neg_le_neg_iff.mpr h) (neg_le_neg_iff.mpr k)
    exact (neg_neg x).symm.trans_le (neg_le_neg_iff.mpr hh)
  cases x y := by
    rcases em (x = y) with h|h
    · exact .inr (.inl h)
    rcases compare_cut em x y with hxy|hyx
    · exact .inl (lt_of_le_of_ne hxy h)
    · exact .inr (.inr (lt_of_le_of_ne hyx (Ne.symm h)))

theorem cut_mul_mono {a b c : C} (ha : 0 < a) (hbc : b < c) : a*b < a*c := by
  have hh := product_positive em a _ ha (cut_strict hbc)
  rw [mul_sub] at hh
  exact cut_lt hh

theorem strict : IsStrictOrderedRing C where
  toIsOrderedCancelAddMonoid := {
    toIsOrderedAddMonoid := inferInstance
    le_of_add_le_add_left := cut_cancel }
  zero_le_one := middle.1.le.trans middle.2.le
  exists_pair_ne := ⟨_,_,middle.1.ne⟩
  mul_lt_mul_of_pos_left := fun _ h _ _ k => cut_mul_mono em h k
  mul_lt_mul_of_pos_right := fun x h y z k => by
    rw [mul_comm y,mul_comm z]
    exact cut_mul_mono em h k

/-- A nonempty bounded family is kept intact. Other inputs have
the singleton zero as a harmless default, specified inside Prop. -/
def Good (F : Set C) : Prop := (∃ x, x ∈ F) ∧ (∃ b, ∀ x ∈ F, x ≤ b)

def guard (F : Set C) (x : C) : Prop := (Good F ∧ x ∈ F) ∨ (¬Good F ∧ x = 0)

theorem guard_valid (F : Set C) : Good {x | guard F x} := by
  rcases em (Good F) with h|h
  · obtain ⟨x,hx⟩ := h.1
    obtain ⟨b,hb⟩ := h.2
    exact ⟨⟨x,.inl ⟨h,hx⟩⟩,b,fun y hy => Or.elim hy (fun k => hb _ k.2)
      (fun k => False.elim (k.1 h))⟩
  · refine ⟨⟨0,.inr ⟨h,rfl⟩⟩,0,?_⟩
    rintro y (⟨hg,_⟩|⟨_,rfl⟩)
    · exact False.elim (h hg)
    · exact le_rfl

def supremum (F : Set C) : C :=
  cutSupOfBoundedEM em (guard F) (guard_valid em F).1 (guard_valid em F).2

@[reducible] def supSet : SupSet C := ⟨supremum em⟩

theorem sup_spec (F : Set C) (hg : Good F) :
    (∀ x ∈ F, x ≤ supremum em F) ∧ ∀ b, (∀ x ∈ F, x ≤ b) → supremum em F ≤ b := by
  have hh := cutSupOfBoundedEM_spec em (guard F) (guard_valid em F).1 (guard_valid em F).2
  refine ⟨fun x hx => hh.1 x (.inl ⟨hg,hx⟩),fun b hb => hh.2 b ?_⟩
  rintro x (⟨_,h⟩|⟨hn,_⟩)
  · exact hb x h
  · exact False.elim (hn hg)

theorem complete :
    letI := order em
    letI := supSet em
    Scalar.Complete C := by
  let := order em
  let := supSet em
  constructor
  · intro F hb x hx
    exact (sup_spec em F ⟨⟨x,hx⟩,hb⟩).1 x hx
  · intro F hx b hb
    exact (sup_spec em F ⟨hx,⟨b,hb⟩⟩).2 b hb


/-- Exact union of the lower predicates for each inhabited bounded family.
This is stronger in formulation than just specifying upper and least laws. -/
def ExactUnions : Prop := ∀ F : Set C, Good F →
    ∃ z : C, ∀ q : Q, z.lower q ↔ ∃ x ∈ F, x.lower q

omit em in
theorem logic_of_unions (h : ExactUnions) : ∀ p : Prop, p ∨ ¬p := by
  intro p
  let F : Set C := {x | x = 0 ∨ (p ∧ x = 1)}
  have hF : Good F := by
    refine ⟨⟨0,.inl rfl⟩,1,?_⟩
    rintro x (rfl | ⟨_,rfl⟩)
    · exact middle.1.le.trans middle.2.le
    · exact le_rfl
  obtain ⟨z,hz⟩ := h F hF
  let b := ConstructiveRational.fraction 1 2 (by decide)
  rcases z.located (by decide : (0:Q) < ConstructiveRational.fraction 1 2 two_pos_int47) with hl|hu
  · obtain ⟨x,hx,h0⟩ := (hz 0).mp hl
    rcases hx with rfl|hp
    · exact False.elim ((lt_irrefl (0:Q)) h0)
    · exact .inl hp.1
  · exact .inr (fun hp => hu ((hz b).mpr ⟨1,.inr ⟨hp,rfl⟩,
      (by decide : ConstructiveRational.fraction 1 2 two_pos_int47 < (1:Q))⟩))

theorem exact_unions : ExactUnions :=
  fun F h => ⟨cutSupOfBoundedEM em (fun x => x ∈ F) h.1 h.2,fun _ => Iff.rfl⟩

omit em in
theorem unions_iff_em : ExactUnions ↔ ∀ p : Prop, p ∨ ¬p :=
  ⟨logic_of_unions,exact_unions⟩
end CutLocus47.ProjectiveNoChoice.RealModel
