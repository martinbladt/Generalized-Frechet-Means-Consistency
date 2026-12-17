module
public import PHI1Paper.LengthConverse
@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral
open PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2500) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2500) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2500) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2500) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H

namespace CountableCharts
open LengthConverse IntegralDomination
variable {X : Type u} {d : DistanceData C X} (em : ∀ P : Prop, P ∨ ¬P)

/-- A numbered local basis. No center or point is supplied for any member. -/
structure Basis (d : DistanceData C X) (U : ℕ → Set X) : Prop where
  opens : ∀ i, IsCutOpenIn d univ (U i)
  refines : ∀ x : X, ∀ r : Q, 0<r → ∃ i, x∈U i ∧ ∀ y∈U i, d.dist x y≤q r

variable {U : ℕ → Set X}

def stage (U : ℕ → Set X) (K : Set X) : ℕ → Set X :=
  Nat.rec K (fun i A => {x | x∈A ∧ ((∃ y∈A, y∉U i) → x∉U i)})

def Last (U : ℕ → Set X) (K : Set X) (x : X) := ∀ n, x∈stage U K n

theorem shrink {K : Set X} {i j : ℕ} (h : i≤j) : stage U K j ⊆ stage U K i := by
  induction h with
  | refl => exact fun _ a => a
  | step _ ih => exact fun _ a => ih a.1

include em in
theorem survives {K : Set X} (e : K.Nonempty) (i : ℕ) : (stage U K i).Nonempty := by
  induction i with
  | zero => exact e
  | succ i ih =>
    rcases em (∃ x∈stage U K i, x∉U i) with yes|no
    · obtain ⟨x,h,t⟩ := yes
      exact ⟨x,h,fun _ => t⟩
    obtain ⟨x,h⟩ := ih
    exact ⟨x,h,fun a => (no a).elim⟩

include em in
theorem excluded_open (h : Basis d U) (K : Set X) (i : ℕ) :
    IsCutOpenIn d K (stage U K i)ᶜ := by
  induction i with
  | zero => exact fun _ hx no => (no hx).elim
  | succ i ih =>
    intro x hx no
    rcases em (x∈stage U K i) with a|a
    · have l : x∈U i := (em (x∈U i)).elim id (fun e => (no ⟨a,fun _ => e⟩).elim)
      have p : ∃ y∈stage U K i, y∉U i :=
        (em _).elim id (fun c => (no ⟨a,fun k => (c k).elim⟩).elim)
      obtain ⟨r,pr,b⟩ := h.opens i x trivial l
      exact ⟨r,pr,fun y _ t g => g.2 p (b y trivial t)⟩
    obtain ⟨r,pr,b⟩ := ih x hx a
    exact ⟨r,pr,fun y hy t g => b y hy t g.1⟩

theorem bounded_indices (I : List (ULift.{u} ℕ)) :
    ∃ n : ℕ, ∀ i∈I, i.down ≤ n := by
  induction I with
  | nil => exact ⟨0,fun _ t => (List.not_mem_nil t).elim⟩
  | cons i l ih =>
    obtain ⟨n,k⟩ := ih
    refine ⟨max i.down n,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|e
    · exact le_max_left _ _
    exact (k j e).trans (le_max_right _ _)

include em in
theorem compact_last (h : Basis d U) {K : Set X} (e : K.Nonempty)
    (k : HasFiniteCutOpenSubcovers.{u,u} d K) : ∃ x, Last U K x := by
  rcases em (∃ x, Last U K x) with a|a
  · exact a
  exfalso
  let A (i : ULift.{u} ℕ) := (stage U K i.down)ᶜ
  have cover : ∀ x∈K, ∃ i, x∈A i := by
    intro x _
    rcases em (∃ i, x∈A i) with b|b
    · exact b
    apply False.elim
    apply a
    exact ⟨x,fun n => (em _).elim id (fun c => (b ⟨⟨n⟩,c⟩).elim)⟩
  obtain ⟨I,w⟩ := k _ A (fun i => excluded_open em h K i.down) cover
  obtain ⟨n,hn⟩ := bounded_indices I
  obtain ⟨x,hx⟩ := survives (U:=U) em e n
  obtain ⟨i,hi,t⟩ := w x (shrink (Nat.zero_le n) hx)
  exact t (shrink (hn i hi) hx)

theorem last_unique (h : Basis d U) {K : Set X} {x y : X}
    (a : Last U K x) (b : Last U K y) : x=y := by
  apply (d.eq_zero_iff x y).mp
  apply BracketedReal.le_antisymm _ (d.nonnegative _ _)
  apply cut_le_zero_of_not_hasPositiveLowerBound
  rintro ⟨r,pr,l⟩
  obtain ⟨i,xi,u⟩ := h.refines x r pr
  have yi : y∉U i := fun t => lt_irrefl r (u y t r l)
  exact (a (i+1)).2 ⟨y,b i,yi⟩ xi

end CountableCharts

end PhiMeans.ChoiceFree.PHI1
