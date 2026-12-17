module

public import PHI1ACFree.Native.ChoiceFreeRational
public import PHI1Paper.Native.ChoiceFreeSquareIndexing
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-! # Explicit rational tuple enumerations -/

namespace PhiMeans.ChoiceFree.SquareIndexing

local notation "Q" => ConstructiveRational

/-- Combine two enumerations by the square indexing of pairs. -/
def productAt {A B : Type*} (f : ℕ → A) (g : ℕ → B) (n : ℕ) : A × B :=
  (f (SquareIndexing.pairAt n).1,g (SquareIndexing.pairAt n).2)

theorem productAt_surjective {A B : Type*} {f : ℕ → A} {g : ℕ → B}
    (hf : Function.Surjective f) (hg : Function.Surjective g) : Function.Surjective (productAt f g) := by
  rintro ⟨a,b⟩
  obtain ⟨i,rfl⟩ := hf a
  obtain ⟨j,rfl⟩ := hg b
  obtain ⟨n,hn⟩ := SquareIndexing.pairAt_surjective (i,j)
  exact ⟨n,by simp only [productAt,hn]⟩

private def integerAt (n : ℕ) : ℤ :=
  if (SquareIndexing.pairAt n).1 = 0 then Int.ofNat (SquareIndexing.pairAt n).2
  else Int.negSucc (SquareIndexing.pairAt n).2

private theorem integerAt_surjective : Function.Surjective integerAt := by
  intro k
  cases k with
  | ofNat n =>
    obtain ⟨i,hi⟩ := SquareIndexing.pairAt_surjective (0,n)
    exact ⟨i,by simp only [integerAt,hi,ite_true]⟩
  | negSucc n =>
    obtain ⟨i,hi⟩ := SquareIndexing.pairAt_surjective (1,n)
    exact ⟨i,by simp only [integerAt,hi,Nat.one_ne_zero,ite_false]⟩

private def denominatorAt (n : ℕ) : ℤ := Int.ofNat (n+1)

private theorem denominatorAt_positive (n : ℕ) : 0 < denominatorAt n :=
  Int.ofNat_lt.mpr (Nat.succ_pos n)

private def rationalFromIndices (t : ℕ × ℕ) : Q := ConstructiveRational.fraction
  (integerAt t.1) (denominatorAt t.2) (denominatorAt_positive t.2)

/-- The cut rational of the given index, in a fixed surjective enumeration. -/
def rationalAt (n : ℕ) : Q := rationalFromIndices (SquareIndexing.pairAt n)

theorem rationalAt_surjective : Function.Surjective rationalAt := by
  intro a
  refine Quotient.inductionOn a ?_
  rintro ⟨r,s,hs⟩
  cases s with
  | ofNat m =>
    cases m with
    | zero => exact (Int.lt_irrefl _ hs).elim
    | succ m =>
      obtain ⟨i,hi⟩ := integerAt_surjective r
      obtain ⟨n,hn⟩ := SquareIndexing.pairAt_surjective (i,m)
      refine ⟨n,?_⟩
      rw [rationalAt,hn]
      change ConstructiveRational.fraction (integerAt i) (denominatorAt m) _ = _
      rw [hi]
      rfl
  | negSucc m => exact ((Int.not_lt_of_ge (Int.negSucc_lt_zero m).le) hs).elim

/-- Enumerate positive rationals by replacing nonpositive entries with one. -/
def positiveRationalAt (n : ℕ) : {r : Q // 0 < r} :=
  if h : 0 < rationalAt n then ⟨rationalAt n,h⟩ else ⟨1,by decide⟩

theorem positiveRationalAt_surjective : Function.Surjective positiveRationalAt := by
  rintro ⟨r,hr⟩
  obtain ⟨n,hn⟩ := rationalAt_surjective r
  exact ⟨n,by simp only [positiveRationalAt,hn,dif_pos hr]⟩

/-- Enumerate finite tuples by successively pairing their coordinate indices. -/
def functionAt {A : Type*} (f : ℕ → A) : (n : ℕ) → ℕ → Fin n → A
  | 0, _ => Fin.elim0
  | n+1, k => Fin.cons (f (pairAt k).1) (functionAt f n (pairAt k).2)

theorem functionAt_surjective {A : Type*} {f : ℕ → A} (hf : Function.Surjective f) (n : ℕ) :
    Function.Surjective (functionAt f n) := by
  induction n with
  | zero =>
    intro u
    exact ⟨0,funext fun j => Fin.elim0 j⟩
  | succ n ih =>
    intro u
    obtain ⟨a,ha⟩ := hf (u 0)
    obtain ⟨b,hb⟩ := ih (Fin.tail u)
    obtain ⟨k,hk⟩ := pairAt_surjective (a,b)
    refine ⟨k,?_⟩
    rw [functionAt,hk,ha,hb]
    funext j
    cases j using Fin.cases with
    | zero => exact Fin.cons_zero _ _
    | succ j => exact Fin.cons_succ _ _ _

end PhiMeans.ChoiceFree.SquareIndexing
