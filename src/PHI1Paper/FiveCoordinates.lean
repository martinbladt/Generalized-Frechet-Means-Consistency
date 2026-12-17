module
public import PHI1Paper.FiveProduct
public import PHI1Paper.FiveEntries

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

open BracketedReal

def L (i k : I) := natInverse lden * (lowNum i k : C)
def D (k : I) := natInverse dden * (diagNum k : C)

theorem posD (k : I) : 0<D k := by
  have p := Quartic.castPos (Int.ofNat_lt.mpr (pos_diag k))
  change 0<((diagNum k : Int):C) at p
  rw [Int.cast_natCast] at p
  have h := natInverse_positive dpos
  have q : 0≤D k := mul_nonneg h.le p.le
  apply lt_of_le_of_ne q
  intro e
  have a : (dden:C)*D k=(diagNum k:C) := by
    rw [D,←mul_assoc,natInverse_cancel dpos,one_mul]
  rw [←e,mul_zero] at a
  exact p.ne a

def root (k : I) := cutSqrt (D k) (posD k).le

theorem square (k : I) : root k * root k=D k := cutSqrt_mul_self (posD k).le
theorem root_pos (k : I) : 0<root k := by
  apply lt_of_le_of_ne (cutSqrt_nonnegative (posD k).le)
  intro e
  have h := square k
  change 0=root k at e
  rw [←e,zero_mul] at h
  exact (posD k).ne h

def rays (j : J) (k : I) := L (row j) k * root k

theorem unit_diag (i : I) : L i i=1 := by
  unfold L
  rw [diag_one]
  change natInverse lden * ((lden : Int):C)=1
  rw [Int.cast_natCast,mul_comm,natInverse_cancel lpos]

theorem triangle (i k : I) (h : i<k) : L i k=0 := by
  rw [L,lower _ _ h,Int.cast_zero,mul_zero]

theorem int_sum {n : ℕ} (f : Fin n → Int) :
    (↑(finSum f):C)=finSum (fun i => (f i:C)) := by
  induction n with
  | zero => rw [finSum,finSum,Int.cast_zero]
  | succ n ih =>
    rw [finSum,finSum,Int.cast_add,ih]

theorem cancel_three {a b c : ℕ} (p : 0<a) (q : 0<b) (r : 0<c)
    (x y : C) (h : (a:C)*x=((b:C)*b*c)*y) :
    natInverse a*y=(natInverse b*natInverse b*natInverse c)*x := by
  apply nat_left_cancel p
  rw [←mul_assoc,natInverse_cancel p,one_mul,mul_left_comm,h]
  calc
    _ = ((b:C)*natInverse b)*((b:C)*natInverse b)*((c:C)*natInverse c)*y := by
      rw [natInverse_cancel q,natInverse_cancel r];ring
    _ = _ := by ring

theorem ldl (i j : I) : matrix (index i) (index j) =
    finSum (fun k => L i k*D k*L j k) := by
  have t := congrArg (Int.cast : Int → C) (show (gden:Int)*product i j=
      ((lden:Int)*lden*dden)*gramNum i j from factorization i j)
  simp only [Int.cast_mul,Int.cast_natCast] at t
  rw [matrix,row_index,row_index,cancel_three gpos lpos dpos _ _ t,product,int_sum,←finSum_mul_left]
  apply congrArg finSum
  funext k
  simp only [Int.cast_mul,Int.cast_natCast,L,D]
  ring

theorem rowGram : gram rays=matrix := by
  funext i j
  rw [←index_row i,←index_row j,ldl,gram,IndexedCompletion.dot_eq_finSum]
  apply congrArg finSum
  funext k
  rw [rays,rays,row_index,row_index,←square]
  ring

end PHI1Paper.DyadicFive
