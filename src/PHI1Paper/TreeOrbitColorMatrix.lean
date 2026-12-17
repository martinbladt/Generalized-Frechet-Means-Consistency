module

public import PHI1Paper.FiniteOrbitColors
public import PHI1Paper.TreeFreePairClosure

@[expose] public section

/-! # Literal cut-valued orbit colours for the free tree Gram entries

The integer colour table is transported through the native rational and cut
injections.  Its exact stabilizer is preserved, and every compatible entry
is zero.  The matrix itself is constructed from the subgroup.
-/

namespace PHI1Paper.TreeOrbitColorMatrix

open PhiMeans.ChoiceFree PHI1ACFree BracketedReal
open PHI1Choice.FiniteGram PSDGram GeneralTreeGram ProperTreeSymmetry
open TreeEquivariantExistence TreeFreePairClosure

local instance (priority := 3000) leafGroup (n : ℕ) : Group (Equiv.Perm (Fin n)) :=
  leafPermutationGroup n

def integerCut (k : ℕ) : CutReal := ofBase (k : ConstructiveRational)

theorem integerCut_injective : Function.Injective integerCut := by
  intro a b hab
  have hq : (a : ConstructiveRational)=(b : ConstructiveRational) :=
    ofBase_injective hab
  rw [ConstructiveRational.natCast_eq_mk,ConstructiveRational.natCast_eq_mk] at hq
  have hh := Quotient.exact hq
  change (a : Int)*1=(b : Int)*1 at hh
  rw [Int.mul_one,Int.mul_one] at hh
  exact Int.ofNat_inj.mp hh

theorem integerCut_zero : integerCut 0=0 := rfl

theorem exists_orbit_colour_matrix
    (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ}
    (H : Subgroup (Equiv.Perm (Fin n))) :
    ∃ B : ProperMatrix n, Symmetric B ∧
      (∀ i j, ClusterHeights.Compat (ProperTreeCoordinates.cluster i)
        (ProperTreeCoordinates.cluster j) → B i j=0) ∧
      TreeGramStabilizers.stabilizer B=orbitClosure H := by
  obtain ⟨C,hCs,hC0,hCG⟩ := FiniteOrbitColors.exists_symmetric_colour_matrix
    em (@Free n) free_symmetric free_action_iff H
  let B : ProperMatrix n := fun i j => integerCut (C i j)
  refine ⟨B,fun i j => congrArg integerCut (hCs i j),?_,?_⟩
  · intro i j hij
    change integerCut (C i j)=0
    rw [hC0 i j (fun hf => hf hij)]
    rfl
  · have hstab : TreeGramStabilizers.stabilizer B=
        FiniteGramStabilizer.stabilizer (G := Equiv.Perm (Fin n)) C := by
      apply Subgroup.ext
      intro σ
      constructor
      · intro h i j
        exact integerCut_injective (h i j)
      · intro h i j
        exact congrArg integerCut (h i j)
    exact hstab.trans hCG

end PHI1Paper.TreeOrbitColorMatrix
