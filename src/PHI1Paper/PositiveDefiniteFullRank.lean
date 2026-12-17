module

public import PHI1Paper.SharpGramFactor

@[expose] public section

/-! # Full algebraic row rank of a strictly positive finite quadratic form

The lower bound uses the given finite row list. A missing row index gives
the unit coefficient minus its proposed row combination, a nonzero vector
with zero quadratic form. The finite cardinality argument deletes the last
input and its image by explicit natural-number formulas. It uses neither
finite-set deduplication nor a chosen right inverse of a surjection.
-/

namespace PHI1Paper.PositiveDefiniteFullRank

open PhiMeans.ChoiceFree
open PHI1Choice.FiniteGram
open PHI1ACFree.PSDGram
open PHI1Equivariance.PermutationRepresentation
open PHI1Paper.FiniteCoordinateSpan
open PHI1Paper.SharpGramFactor

local instance : IsOrderedRing CutReal := PHI1ACFree.CutScalars.orderedRing

theorem finite_surjection_dimension_bound {r m : ℕ}
    (p : Fin r → Fin m) (hp : Function.Surjective p) : m ≤ r := by
  induction r generalizing m with
  | zero =>
    cases m with
    | zero => exact Nat.le_refl 0
    | succ m =>
      obtain ⟨j,_⟩ := hp ⟨0,Nat.zero_lt_succ m⟩
      exact False.elim (Nat.not_lt_zero _ j.isLt)
  | succ r ih =>
    cases m with
    | zero => exact Nat.zero_le _
    | succ m =>
      cases m with
      | zero => exact Nat.succ_le_succ (Nat.zero_le r)
      | succ m =>
        let last : Fin (r+1) := ⟨r,Nat.lt_succ_self r⟩
        let v : ℕ := (p last).val
        let q : Fin r → Fin (m+1) := fun j =>
          let x := p ⟨j.val,Nat.lt_trans j.isLt (Nat.lt_succ_self r)⟩
          ⟨if x.val < v then x.val else x.val-1,by
            have hx := x.isLt
            have hv : v < m+2 := (p last).isLt
            split <;> omega⟩
        have hq : Function.Surjective q := by
          intro y
          let z : Fin (m+2) := ⟨if y.val < v then y.val else y.val+1,by
            have hy := y.isLt
            split <;> omega⟩
          have hz : z.val ≠ v := by
            change (if y.val < v then y.val else y.val+1) ≠ v
            split <;> omega
          obtain ⟨x,hx⟩ := hp z
          have hxl : x.val < r := by
            have hxr := x.isLt
            by_cases h : x.val < r
            · exact h
            · have he : x=last := Fin.ext (by dsimp [last]; omega)
              have heq : z.val=v := by rw [← hx,he]
              exact False.elim (hz heq)
          let j : Fin r := ⟨x.val,hxl⟩
          refine ⟨j,Fin.ext ?_⟩
          have hcast : (⟨j.val,Nat.lt_trans j.isLt (Nat.lt_succ_self r)⟩ : Fin (r+1))=x := rfl
          change (if (p _).val < v then (p _).val else (p _).val-1)=y.val
          rw [hcast,hx]
          dsimp [z]
          by_cases h : y.val < v
          · simp only [if_pos h]
          · simp only [if_neg h,if_neg (show ¬y.val+1 < v by omega),Nat.add_sub_cancel]
        exact Nat.succ_le_succ (ih q hq)

theorem positiveDefinite_spanningRows_surjective
    (em : ∀ P : Prop, P ∨ ¬P) {m r : ℕ}
    (M : Fin m → Fin m → CutReal)
    (hpos : ∀ a : Fin m → CutReal, a ≠ 0 → 0 < form M a a)
    (p : Fin r → Fin m) (c : Fin m → Fin r → CutReal)
    (hc : ∀ i, combine (fun t => M (p t)) (c i)=M i) :
    Function.Surjective p := by
  intro i
  rcases em (∃ j : Fin r, p j=i) with hi | hi
  · exact hi
  · have hnot (j : Fin r) : p j ≠ i := fun h => hi ⟨j,h⟩
    let b : Fin m → CutReal := combine (fun t => unitCoefficient (p t)) (c i)
    let a : Fin m → CutReal := unitCoefficient i-b
    have hbi : b i=0 := by
      change combine (fun t => unitCoefficient (p t)) (c i) i=0
      rw [combine_apply]
      have hzero : (fun t : Fin r => (unitCoefficient (p t) : Fin m → CutReal) i)=0 := by
        funext t
        exact if_neg (Ne.symm (hnot t))
      rw [hzero,dot_comm,dot_zero_left]
    have hai : a i=1 := by
      change (unitCoefficient i : Fin m → CutReal) i-b i=1
      rw [hbi]
      simp only [unitCoefficient,ite_true,sub_zero]
    have ha : a ≠ 0 := by
      intro hz
      have h : (1 : CutReal)=0 := by
        calc
          (1 : CutReal)=a i := hai.symm
          _ = 0 := congrFun hz i
      exact ConstructiveRational.one_ne_zero (BracketedReal.ofBase_injective h)
    have hba : form M b a=form M (unitCoefficient i) a := by
      change form M (combine (fun t => unitCoefficient (p t)) (c i)) a=_
      rw [PHI1ACFree.PSDCoordinates.form_combine_left]
      have hu (j : Fin m) : form M (unitCoefficient j) a=dot (M j) a := by
        rw [form,combine_unit]
      calc
        dot (c i) (fun t => form M (unitCoefficient (p t)) a) =
            dot (c i) (fun t => dot (M (p t)) a) := by
          apply congrArg (dot (c i))
          funext t
          exact hu (p t)
        _ = dot (combine (fun t => M (p t)) (c i)) a := (dot_combine_left _ _ _).symm
        _ = dot (M i) a := by rw [hc]
        _ = form M (unitCoefficient i) a := (hu i).symm
    have hz : form M a a=0 := by
      change form M (unitCoefficient i-b) a=0
      rw [form_sub_left,hba,sub_self]
    have h := hpos a ha
    rw [hz] at h
    exact False.elim (lt_irrefl (0 : CutReal) h)

theorem positiveDefinite_hasRank
    (em : ∀ P : Prop, P ∨ ¬P) {m : ℕ}
    (M : Fin m → Fin m → CutReal)
    (hpos : ∀ a : Fin m → CutReal, a ≠ 0 → 0 < form M a a) :
    HasRank M m := by
  constructor
  · exact ⟨m,Nat.le_refl m,(fun i => i),(fun i => unitCoefficient i),
      fun i => combine_unit M i⟩
  · intro k hk hbound
    obtain ⟨r,hr,p,c,hc⟩ := hbound
    have hmr := finite_surjection_dimension_bound p
      (positiveDefinite_spanningRows_surjective em M hpos p c hc)
    exact Nat.not_le_of_lt hk (Nat.le_trans hmr hr)

theorem positiveDefinite_rankAtMost_iff
    (em : ∀ P : Prop, P ∨ ¬P) {m d : ℕ}
    (M : Fin m → Fin m → CutReal)
    (hpos : ∀ a : Fin m → CutReal, a ≠ 0 → 0 < form M a a) :
    RankAtMost M d ↔ m ≤ d :=
  rankAtMost_iff_of_hasRank M (positiveDefinite_hasRank em M hpos)

theorem positiveDefinite_factor_dimension_iff
    (em : ∀ P : Prop, P ∨ ¬P) {m d : ℕ}
    (M : Fin m → Fin m → CutReal) (hs : Symmetric M)
    (hpos : ∀ a : Fin m → CutReal, a ≠ 0 → 0 < form M a a) :
    (∃ v : Fin m → Fin d → CutReal, ∀ i j, gram v i j=M i j) ↔ m ≤ d := by
  have hpsd : PositiveSemidefinite M := by
    refine ⟨hs,?_⟩
    intro a
    rcases em (a=0) with ha | ha
    · rw [ha,form_zero_left]
    · exact le_of_lt (hpos a ha)
  exact factor_iff_rank_le em M hpsd (positiveDefinite_hasRank em M hpos)

end PHI1Paper.PositiveDefiniteFullRank
