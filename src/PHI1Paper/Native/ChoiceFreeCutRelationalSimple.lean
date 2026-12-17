module

public import PHI1Paper.Native.ChoiceFreeIndependentIntegrableProducts
@[expose] public section

/-! # Realization of finite partitions by lower cuts

Candidate continuation: no compiler available in the authoring environment.
The numerical value is defined by its lower predicate, not by choosing a cell.
Propositional excluded middle is used only in proof fields.
-/
namespace PhiMeans.ChoiceFree

open Set BracketedReal FiniteMeasurablePartition

local notation "C" => CutReal
local notation "Q" => ConstructiveRational
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

/-- Realize a uniquely specified cut without eliminating an existence proof into data. -/
def cutOfUniqueValue (P : C → Prop) (h : ∃! x, P x) : C where
  lower q := ∃ x : C, P x ∧ x.lower q
  downward hab := by
    rintro ⟨x,hx,hb⟩
    exact ⟨x,hx,x.downward hab hb⟩
  rounded := by
    rintro a ⟨x,hx,ha⟩
    obtain ⟨b,hab,hb⟩ := x.rounded ha
    exact ⟨b,hab,x,hx,hb⟩
  bracket {ε} hε := by
    obtain ⟨x,hx,huniq⟩ := h
    obtain ⟨l,u,hl,hu,hlu⟩ := x.bracket hε
    refine ⟨l,u,⟨x,hx,hl⟩,?_,hlu⟩
    rintro ⟨y,hy,hyu⟩
    exact hu (huniq y hy ▸ hyu)

theorem cutOfUniqueValue_eq (P : C → Prop) (h : ∃! x, P x) {x : C} (hx : P x) :
    cutOfUniqueValue P h = x := by
  apply BracketedReal.ext
  intro q
  change (∃ y : C, P y ∧ y.lower q) ↔ x.lower q
  constructor
  · rintro ⟨y,hy,hyq⟩
    exact h.unique hy hx ▸ hyq
  · exact fun hq => ⟨x,hx,hq⟩

variable {X : Type*} [MeasurableSpace X] {n : ℕ}

namespace CutSimpleFunction

theorem partitionValue_unique (P : FiniteMeasurablePartition X n)
    (a : Fin n → C) (x : X) : ∃! y : C, ∃ i, x ∈ P.cell i ∧ y = a i := by
  obtain ⟨i,hi⟩ := P.covers x
  refine ⟨a i,⟨i,hi,rfl⟩,?_⟩
  rintro y ⟨j,hj,rfl⟩
  by_cases hji : j = i
  · rw [hji]
  · exact (P.disjoint_cells hji x hj hi).elim

/-- An actual cut-valued simple function, with no membership decision procedure. -/
def ofRelationalPartition (P : FiniteMeasurablePartition X n) (a : Fin n → C)
    (stable : ∀ i x, ¬¬ (x ∈ P.cell i) → x ∈ P.cell i) : CutSimpleFunction X where
  count := n
  partition := P
  coeff := a
  toFun x := cutOfUniqueValue (fun y => ∃ i, x ∈ P.cell i ∧ y = a i)
    (partitionValue_unique P a x)
  represents i x hx := cutOfUniqueValue_eq _ _ ⟨i,hx,rfl⟩
  stable_cell := stable

/-- A two-cell partition formed using only a proposition-level dichotomy. -/
def relationalIndicatorPartition (em : ∀ P : Prop, P ∨ ¬ P)
    (E : Set X) (hE : MeasurableSet E) : FiniteMeasurablePartition X 2 where
  cell i := if i = 0 then E else Eᶜ
  measurable_cell i := by
    by_cases hi : i = 0
    · simpa only [if_pos hi] using hE
    · simpa only [if_neg hi] using hE.compl
  disjoint_cells := by
    intro i j hij x hx hy
    by_cases hi : i = 0
    · have hj : j ≠ 0 := fun h => hij (hi.trans h.symm)
      rw [if_pos hi] at hx
      rw [if_neg hj] at hy
      exact hy hx
    · by_cases hj : j = 0
      · rw [if_neg hi] at hx
        rw [if_pos hj] at hy
        exact hx hy
      · apply hij
        apply Fin.ext
        have hi' : i.val ≠ 0 := fun h => hi (Fin.ext h)
        have hj' : j.val ≠ 0 := fun h => hj (Fin.ext h)
        have hi₂ := i.isLt
        have hj₂ := j.isLt
        omega
  covers := by
    intro x
    rcases em (x ∈ E) with hx | hx
    · exact ⟨0,hx⟩
    · exact ⟨1,hx⟩

/-- Event indicators now exist without a data-valued event decision. -/
def relationalIndicator (em : ∀ P : Prop, P ∨ ¬ P)
    (E : Set X) (hE : MeasurableSet E) (c : C) : CutSimpleFunction X :=
  ofRelationalPartition (relationalIndicatorPartition em E hE)
    (fun i => if i = 0 then c else 0) (fun i x h => by
      rcases em (x ∈ (relationalIndicatorPartition em E hE).cell i) with hx | hx
      · exact hx
      · exact (h hx).elim)

theorem relationalIndicator_mem (em : ∀ P : Prop, P ∨ ¬ P)
    (E : Set X) (hE : MeasurableSet E) (c : C) {x : X} (hx : x ∈ E) :
    (relationalIndicator em E hE c).toFun x = c :=
  by
    let S := relationalIndicator em E hE c
    let i : Fin S.count := ⟨0, by change 0 < 2; decide⟩
    have hcell : x ∈ S.partition.cell i := by
      change x ∈ E
      exact hx
    have hcoeff : S.coeff i = c := rfl
    exact (S.represents i x hcell).trans hcoeff

theorem relationalIndicator_not_mem (em : ∀ P : Prop, P ∨ ¬ P)
    (E : Set X) (hE : MeasurableSet E) (c : C) {x : X} (hx : x ∉ E) :
    (relationalIndicator em E hE c).toFun x = 0 :=
  by
    let S := relationalIndicator em E hE c
    let i : Fin S.count := ⟨1, by change 1 < 2; decide⟩
    have hcell : x ∈ S.partition.cell i := by
      change x ∈ Eᶜ
      exact hx
    have hcoeff : S.coeff i = 0 := rfl
    exact (S.represents i x hcell).trans hcoeff

theorem relationalIndicator_integral (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (E : Set X) (hE : MeasurableSet E) (c : C) :
    (relationalIndicator em E hE c).integral μ = c * μ.value E hE := by
  change c * μ.value E hE + (0 * μ.value Eᶜ hE.compl + 0) = _
  rw [zero_mul, _root_.add_zero, _root_.add_zero]

end CutSimpleFunction
end PhiMeans.ChoiceFree
