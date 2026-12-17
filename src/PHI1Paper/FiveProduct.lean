module
public import PHI1Paper.FiveRationalData

@[expose] public section
namespace PHI1Paper.DyadicFive
open PhiMeans.ChoiceFree PHI1ACFree CompactAnalysis
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open ProperTreeCoordinates GeneralTreeGram SharpGramFactor FiniteOrthogonalCongruence
open MaskAlgebra ClusterHeights NormalizedCompletion ProperTreeSymmetry
open TreeEquivariantExistence TreeExactGroupRealization TreeGramStabilizers
open MaskPermutations SupportedClosure
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 5500000
private local instance : IsOrderedRing CutReal := CutScalars.orderedRing
local notation "C" => CutReal
variable (em : ∀ P : Prop, P ∨ ¬P)
attribute [local instance 3500] PHI1Paper.SupportedClosure.leafGroup
attribute [local instance 4000] Quartic.allDec Quartic.exDec

def product (i j : I) :=
  finSum (fun k : I => lowNum i k * (diagNum k : Int) * lowNum j k)

def entry (i j : I) :=
  (gden : Int) * product i j = ((lden : Int)*lden*dden)*gramNum i j

instance (i j : I) : Decidable (entry i j) := by unfold entry; infer_instance

theorem block0 : ∀ j, entry 0 j := by decide +kernel
theorem block1 : ∀ j, entry 1 j := by decide +kernel
theorem block2 : ∀ j, entry 2 j := by decide +kernel
theorem block3 : ∀ j, entry 3 j := by decide +kernel
theorem block4 : ∀ j, entry 4 j := by decide +kernel
theorem block5 : ∀ j, entry 5 j := by decide +kernel
theorem block6 : ∀ j, entry 6 j := by decide +kernel
theorem block7 : ∀ j, entry 7 j := by decide +kernel
theorem block8 : ∀ j, entry 8 j := by decide +kernel
theorem block9 : ∀ j, entry 9 j := by decide +kernel
theorem block10 : ∀ j, entry 10 j := by decide +kernel
theorem block11 : ∀ j, entry 11 j := by decide +kernel
theorem block12 : ∀ j, entry 12 j := by decide +kernel
theorem block13 : ∀ j, entry 13 j := by decide +kernel
theorem block14 : ∀ j, entry 14 j := by decide +kernel
theorem block15 : ∀ j, entry 15 j := by decide +kernel
theorem block16 : ∀ j, entry 16 j := by decide +kernel
theorem block17 : ∀ j, entry 17 j := by decide +kernel
theorem block18 : ∀ j, entry 18 j := by decide +kernel
theorem block19 : ∀ j, entry 19 j := by decide +kernel
theorem block20 : ∀ j, entry 20 j := by decide +kernel
theorem block21 : ∀ j, entry 21 j := by decide +kernel
theorem block22 : ∀ j, entry 22 j := by decide +kernel
theorem block23 : ∀ j, entry 23 j := by decide +kernel
theorem block24 : ∀ j, entry 24 j := by decide +kernel

theorem factorization : ∀ i j, entry i j := by
  intro i
  have v : ∀ k : I, k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 ∨ k=24 := by decide +kernel
  rcases v i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24

end PHI1Paper.DyadicFive
