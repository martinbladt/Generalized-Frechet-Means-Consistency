module

public import PHI1ACFree.Native.ChoiceFreeSummableBounds
public import PHI1ACFree.CutScalars

@[expose] public section

namespace PhiMeans.ChoiceFree

open Set BracketedReal

local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := PHI1ACFree.CutScalars.orderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h

private theorem finite_crossing (em : ∀ P : Prop, P ∨ ¬ P) (P : ℕ → Prop)
    (h0 : P 0) (n : ℕ) : ¬ P (n+1) → ∃ i, i ≤ n ∧ P i ∧ ¬ P (i+1) := by
  induction n with
  | zero => exact fun h => ⟨0,le_rfl,h0,h⟩
  | succ n ih =>
    intro h
    rcases em (P (n+1)) with hn | hn
    · exact ⟨n+1,le_rfl,hn,h⟩
    · obtain ⟨i,hi,hP,hN⟩ := ih hn
      exact ⟨i,hi.trans (Nat.le_succ n),hP,hN⟩

theorem cutBoundedFamilyBracketsOfEM (em : ∀ P : Prop, P ∨ ¬ P)
    (F : C → Prop) (hne : ∃ x, F x) (hb : ∃ B : C, ∀ x, F x → x ≤ B) :
    ∀ ε : Q, 0 < ε → ∃ (l u : Q) (x : C), F x ∧ x.lower l ∧
      (∀ y : C, F y → ¬ y.lower u) ∧ u-l < ε := by
  intro ε hε
  obtain ⟨a,ha⟩ := hne
  obtain ⟨B,hB⟩ := hb
  obtain ⟨l,_,hl,_,_⟩ := a.bracket (by decide : (0 : Q) < 1)
  obtain ⟨_,u,_,hu,_⟩ := B.bracket (by decide : (0 : Q) < 1)
  have hUpper : ∀ x, F x → ¬ x.lower u := fun x hx h => hu (hB x hx _ h)
  have hPos : 0 < u-l := sub_pos.mpr (a.lt_of_lower_of_not_lower hl (hUpper a ha))
  obtain ⟨n,hn⟩ := exists_mul_natReciprocal_lt (u-l) hε
  let δ := (u-l)*natReciprocal n
  let g (i : ℕ) := l+(i : Q)*δ
  have hδ : δ < ε := hn n le_rfl
  have hend : g (n+1) = u := by
    dsimp [g,δ]
    calc
      _ = l+(u-l)*(natReciprocal n*((n+1 : ℕ) : Q)) := by ring
      _ = u := by rw [natReciprocal_mul_cast,mul_one]; ring
  have hstart : g 0 = l := by simp [g]
  let P (i : ℕ) : Prop := ∃ x, F x ∧ x.lower (g i)
  have h0 : P 0 := ⟨a,ha,by rwa [hstart]⟩
  have hN : ¬ P (n+1) := by
    rintro ⟨x,hx,hlo⟩
    rw [hend] at hlo
    exact hUpper x hx hlo
  obtain ⟨i,_,hi,hni⟩ := finite_crossing em P h0 n hN
  obtain ⟨x,hx,hlo⟩ := hi
  refine ⟨g i,g (i+1),x,hx,hlo,fun y hy h => hni ⟨y,hy,h⟩,?_⟩
  have he : g (i+1)-g i = δ := by
    dsimp [g]
    rw [Nat.cast_succ]
    ring
  rwa [he]

/-- Classical Dedekind supremum, with EM explicit and no selected witnesses. -/
def cutSupOfBoundedEM (em : ∀ P : Prop, P ∨ ¬ P) (F : C → Prop)
    (hne : ∃ x, F x) (hb : ∃ B : C, ∀ x, F x → x ≤ B) : C :=
  supOfBrackets F (cutBoundedFamilyBracketsOfEM em F hne hb)

theorem cutSupOfBoundedEM_spec (em : ∀ P : Prop, P ∨ ¬ P) (F : C → Prop)
    (hne : ∃ x, F x) (hb : ∃ B : C, ∀ x, F x → x ≤ B) :
    (∀ x, F x → x ≤ cutSupOfBoundedEM em F hne hb) ∧
      ∀ y, (∀ x, F x → x ≤ y) → cutSupOfBoundedEM em F hne hb ≤ y :=
  supOfBrackets_isLeastUpperBound (cutBoundedFamilyBracketsOfEM em F hne hb)

end PhiMeans.ChoiceFree
