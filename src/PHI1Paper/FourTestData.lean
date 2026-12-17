module
public import PHI1Paper.FourSeparation

@[expose] public section
namespace PHI1Paper.Quartic
open PhiMeans.ChoiceFree PHI1ACFree CompactAnalysis
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open ProperTreeCoordinates GeneralTreeGram SharpGramFactor FiniteOrthogonalCongruence
open MaskAlgebra ClusterHeights BranchRestriction LinkParity NormalizedCompletion
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000
local instance : IsOrderedRing CutReal := CutScalars.orderedRing
local notation "C" => CutReal
variable (em : ∀ P : Prop, P ∨ ¬P)
def c (i : I) : ℕ := (card (cluster (ix i))).choose 2
def den (i j : I) := Nat.choose 4 2 * denominator (cluster (ix i)) * denominator (cluster (ix j))
def src (i j : I) := completion (cluster (ix i)) (cluster (ix j))
def Matches (D : ℕ) (g : I → I → A) : Prop :=
  (∀ i j, Below (cluster (ix i)) (cluster (ix j)) →
    times ⟨0,(0,0)⟩ (num (den i j)) (g i j) =
      num ((D:Int)*((Nat.choose 4 2:Int)*c i-(c i:Int)*c j))) ∧
  ∀ i j, ClusterHeights.Disjoint (cluster (ix i)) (cluster (ix j)) →
    times ⟨0,(0,0)⟩ (num (den i j)) (g i j) =
      num ((D:Int)*(-(c i:Int)*c j))

structure Data where
  t : Tower
  D : ℕ
  w : Fin 4 → A
  v : I → Fin 4 → A
  g : I → I → A

def total (f : Fin 4 → A) : A := plus (f 0) (plus (f 1) (plus (f 2) (f 3)))
def products (a : Data) (i j : I) :=
  total (fun k => times a.t (a.w k) (times a.t (a.v i k) (a.v j k)))
def test (a : Data) (i : I) (p : Fin 4 → Int) :=
  total (fun k => times a.t (a.v i k) (num (p k)))

structure Checked (a : Data) : Prop where
  rad : 0<a.t.d
  second : pos a.t.d a.t.e=true
  scale : 0<a.D
  weights : ∀ k, positive a.t (a.w k)=true
  gram : ∀ i j, products a i j=a.g i j
  compat : Matches a.D a.g

variable {t : Tower}
theorem scale_eval (z : Roots t) (m : ℕ) (p : A) :
    ev z (times ⟨0,(0,0)⟩ (num m) p)=(m:C)*ev z p := by
  have e : times ⟨0,(0,0)⟩ (num m) p=times t (num m) p := by
    simp only [times,mul,add,num,zero_mul,mul_zero,add_zero]
  rw [e,et,en,Int.cast_natCast]

theorem match_ok (a : Data) (z : Roots a.t) (d : 0<a.D) (m : Matches a.D a.g) (v : Family 4 4)
    (h : ∀ i j, (a.D:C)*gram v (ix i) (ix j)=ev z (a.g i j)) :
    CompatibleEntries (gram v) := by
  have aux (i j : I) (e : ev z (times ⟨0,(0,0)⟩ (num (den i j)) (a.g i j)) =
      (a.D:C)*((den i j:C)*src i j)) (d : 0<a.D) : gram v (ix i) (ix j)=src i j := by
    rw [scale_eval,←h,mul_left_comm] at e
    have r : 0<den i j := Nat.mul_pos (Nat.mul_pos (by decide : 0<Nat.choose 4 2)
      (denominator_positive (cluster_proper _))) (denominator_positive (cluster_proper _))
    exact nat_left_cancel r (nat_left_cancel d e)
  intro i j hij
  change gram v (ix (atI i)) (ix (atI j))=src (atI i) (atI j)
  have nest (i j : I) (f : Below (cluster (ix i)) (cluster (ix j))) :
      gram v (ix i) (ix j)=src i j := by
    apply aux i j _ d
    rw [m.1 i j f,en]
    simp only [Int.cast_mul,Int.cast_sub,Int.cast_natCast,den,Nat.cast_mul,src,c]
    rw [nested_entry_cleared (by decide : 2≤4) (cluster_proper _) (cluster_proper _) f]
  rcases hij with r|r|r
  · apply aux _ _ _ d
    rw [m.2 (atI i) (atI j) r,en]
    simp only [Int.cast_mul,Int.cast_neg,Int.cast_natCast,den,Nat.cast_mul,src,c]
    have rr : ClusterHeights.Disjoint (cluster (ix (atI i))) (cluster (ix (atI j))) := r
    rw [disjoint_entry_cleared (by decide : 2≤4) (cluster_proper _) (cluster_proper _)
      (fun k h => rr k h.1 h.2)]
  · exact nest _ _ r
  · rw [gram,dot_comm,src,completion_symmetric]
    exact nest _ _ r

end PHI1Paper.Quartic
