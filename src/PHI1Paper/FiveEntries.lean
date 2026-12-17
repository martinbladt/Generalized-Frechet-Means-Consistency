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

def pairs (i : I) := (card (label i)).choose 2
def den (i j : I) := Nat.choose 5 2 * denominator (label i) * denominator (label j)
def baseNum (i j : I) := gramNum i j - (gden/16384 : ℕ) * colour i j

/-- 160 times the numerator before division by the two ray denominators.
The exponent uses the smaller cluster size minus one. -/
def jointNum (i j : I) : Int :=
  let a := card (label i)
  let b := card (label j)
  let c := (bits i &&& bits j)
  let m := (List.range 5).countP c.testBit
  let t := min a b - 1
  5*(m:Int)*(16*(t:Int)-(2^t-2^(m-1))) - 16*(pairs i:Int)*pairs j

theorem dyadic : gden / 16384 * 16384=gden := by decide +kernel

theorem formula : ∀ i j, (160:Int)*denominator (label i)*denominator (label j)*baseNum i j =
    (gden:Int)*jointNum i j := by decide +kernel

theorem nested : ∀ i j, Below (label i) (label j) →
    (den i j:Int)*gramNum i j=(gden:Int)*((Nat.choose 5 2:Int)*pairs i-(pairs i:Int)*pairs j) := by
  decide +kernel

theorem apart : ∀ i j, ClusterHeights.Disjoint (label i) (label j) →
    (den i j:Int)*gramNum i j=(gden:Int)*(-(pairs i:Int)*pairs j) := by
  unfold ClusterHeights.Disjoint Member
  decide +kernel

theorem symmetric : ∀ i j, gramNum i j=gramNum j i := by decide +kernel

def matrix : ProperMatrix 5 := fun i j => natInverse gden * (gramNum (row i) (row j) : C)
def reference (i j : I) := natInverse gden * (baseNum i j : C)
def delta := natInverse (2^14)

theorem scale (i j : I) : (gden:C)*matrix (index i) (index j)=(gramNum i j:C) := by
  rw [matrix,row_index,row_index,←mul_assoc,natInverse_cancel gpos,one_mul]

theorem perturbed (i j : I) :
    matrix (index i) (index j)=reference i j + delta*(colour i j:C) := by
  apply nat_left_cancel gpos
  have v : (gden:C)*delta=((gden/16384 : ℕ):C) := by
    have e : ((gden/16384 : ℕ):C)*(↑(2^14:ℕ):C)=(gden:C) := by
      rw [←Nat.cast_mul]
      exact congrArg Nat.cast dyadic
    unfold delta
    exact (congrArg (fun z : C => z*natInverse (2^14)) e.symm).trans (by
      rw [mul_assoc,natInverse_cancel (by decide : 0<(2^14:ℕ)),mul_one])
  rw [scale,mul_add,reference,←mul_assoc,natInverse_cancel gpos,one_mul,←mul_assoc,v,baseNum,
    Int.cast_sub,Int.cast_mul,Int.cast_natCast,sub_add_cancel]

theorem compatible : CompatibleEntries matrix := by
  have eq (i j : I) (e : (den i j:C)*(gramNum i j:C)=
      (gden:C)*((den i j:C)*completion (label i) (label j))) :
      matrix (index i) (index j)=completion (label i) (label j) := by
    have r : 0<den i j := Nat.mul_pos (Nat.mul_pos (by decide : 0<Nat.choose 5 2)
      (denominator_positive (cluster_proper _))) (denominator_positive (cluster_proper _))
    rw [←scale,mul_left_comm] at e
    exact nat_left_cancel r (nat_left_cancel gpos e)
  have nest (i j : I) (f : Below (label i) (label j)) :
      matrix (index i) (index j)=completion (label i) (label j) := by
    apply eq
    have e := congrArg (Int.cast : Int → C) (nested i j f)
    simp only [Int.cast_mul,Int.cast_sub,Int.cast_natCast,pairs] at e
    rw [den,Nat.cast_mul,Nat.cast_mul] at e ⊢
    unfold label
    rw [nested_entry_cleared (by decide : 2≤5) (cluster_proper _) (cluster_proper _) f]
    exact e
  intro i j h
  obtain ⟨i,rfl⟩ := rayOrder.surjective i
  obtain ⟨j,rfl⟩ := rayOrder.surjective j
  change Compat (label i) (label j) at h
  change matrix (index i) (index j)=completion (label i) (label j)
  rcases h with d|a|b
  · apply eq
    have e := congrArg (Int.cast : Int → C) (apart i j d)
    simp only [Int.cast_mul,Int.cast_neg,Int.cast_natCast,pairs] at e
    rw [den,Nat.cast_mul,Nat.cast_mul] at e ⊢
    unfold label
    rw [disjoint_entry_cleared (by decide : 2≤5) (cluster_proper _) (cluster_proper _)
      (fun k h => d k h.1 h.2)]
    exact e
  · exact nest _ _ a
  rw [completion_symmetric,←nest j i b]
  unfold matrix
  rw [symmetric]

end PHI1Paper.DyadicFive
