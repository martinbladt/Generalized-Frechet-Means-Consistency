module
public import PHI1Paper.FourSupportTest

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

include em in
theorem no_positive {k : ℕ} {b : Fin k → I → Bool} {v : Family 4 4}
    (h : Covers b) (s : Signs v b) (a d : Idx → C)
    (ha : Admissible (n:=4) a) (hd : Admissible (n:=4) d)
    (eq : combine v a=combine v d) (ex : ∃ i : I, d (ix i)<a (ix i)) : False := by
  let P (i : I) := d (ix i)<a (ix i)
  let N (i : I) := a (ix i)<d (ix i)
  have compat (x y : Idx → C) (hx : Admissible (n:=4) x) (hy : Admissible (n:=4) y) :
      ∀ i j, y (ix i)<x (ix i) → y (ix j)<x (ix j) → Rel i j :=
    fun i j u w => hx.2 _ _ ((hy.1 _).trans_lt u).ne' ((hy.1 _).trans_lt w).ne'
  obtain ⟨f,p,l,r⟩ := fit em P (compat a d ha hd) ex
  have aux : ∃ g, Apart f g ∧ ∀ i, N i → InF i g := by
    rcases em (∃ i, N i) with hn|hn
    · obtain ⟨g,q,x,y⟩ := fit em N (compat d a hd ha) hn
      have nn (i : I) (hi : P i) (w : InF i g) : False := by
        rcases w with rfl|rfl
        · exact (lt_asymm hi x)
        · exact (lt_asymm hi y)
      exact ⟨g,⟨nn _ l,nn _ r⟩,q⟩
    obtain ⟨g,u⟩ := extra f
    exact ⟨g,u,fun i t => (hn ⟨i,t⟩).elim⟩
  obtain ⟨g,dj,q⟩ := aux
  obtain ⟨u,up,un⟩ := separate em b v h s f g dj
  let w (i : Idx) := (a i-d i)*dot (v i) u
  have zero : finSum w=0 := by
    have t := dot_combine_left v (a-d) u
    rw [combine_sub,eq,sub_self,dot_zero_left,IndexedCompletion.dot_eq_finSum] at t
    exact t.symm
  have wp (i : I) (t : P i) : 0<w (ix i) :=
    CutScalars.product_positive em _ _ (difference.mpr t) (up _ (p _ t))
  have wnn (i : Idx) : 0≤w i := by
    rcases em (a i=d i) with e|e
    · unfold w;rw [e,sub_self,zero_mul]
    rcases cut_le_total_of_em em (d i) (a i) with z|z
    · exact (wp (atI i) (lt_of_le_of_ne z (Ne.symm e))).le
    have t := lt_of_le_of_ne z e
    have m : dot (v i) u<0 := un (atI i) (q _ t)
    rw [show w i=(d i-a i)*(-dot (v i) u) by unfold w;ring]
    exact mul_nonneg (difference.mpr t).le (neg_pos.mpr m).le
  exact (wp _ l).ne' (TreeAtoms.Partial.zero_terms_of_finSum w wnn zero _)

include em in
theorem separated {k : ℕ} {b : Fin k → I → Bool} {v : Family 4 4}
    (h : Covers b) (s : Signs v b) : NoCompatibleCollisions (gram v) := by
  intro a d ha hd e
  have eq := (CutEuclideanGram.coordinate_collision_iff (gram v) v (fun _ _ => rfl) a d).mpr e
  funext i
  rcases em (a i=d i) with t|t
  · exact t
  rcases cut_le_total_of_em em (d i) (a i) with z|z
  · exact (no_positive em h s a d ha hd eq ⟨atI i,lt_of_le_of_ne z (Ne.symm t)⟩).elim
  exact (no_positive em h s d a hd ha eq.symm ⟨atI i,lt_of_le_of_ne z t⟩).elim

end PHI1Paper.Quartic
