module
public import PHI1Paper.KleinPairs

@[expose] public section
namespace PHI1Paper.LinkParity
open PhiMeans.ChoiceFree PHI1ACFree CompactAnalysis
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open ProperTreeCoordinates GeneralTreeGram SharpGramFactor FiniteOrthogonalCongruence
open MaskAlgebra ClusterHeights BranchRestriction
set_option autoImplicit false
local instance : IsOrderedRing CutReal := CutScalars.orderedRing
local notation "C" => CutReal
variable (em : ∀ P : Prop, P ∨ ¬P)

open ProperTreeSymmetry TreeEquivariantExistence
attribute [local instance 3000] branchGroup
variable {d : ℕ} (v : Family 4 d)
def KleinInvariant (M : ProperMatrix 4) := ∀ i, PSDPermutations.Invariant M (indexPermutation (double i))

theorem kill (h : KleinInvariant (gram v)) {i j : Fin 3} (ne : i≠j)
    {k : Idx 4} (fixed : indexPermutation (double i) k=k) : dot (v k) (dif v j)=0 := by
  have e := h i k (left j)
  rw [fixed,flip_left ne] at e
  rw [dif,dot_sub_right_pi]
  exact sub_eq_zero.mpr e.symm

theorem dif_ortho (h : KleinInvariant (gram v)) {i j : Fin 3} (ne : i≠j) :
    dot (dif v i) (dif v j) = 0 := by
  change dot (v (left i)-v (right i)) (dif v j)=0
  rw [dot_sub_left_pi,kill v h ne (fixed_left i),kill v h ne (fixed_right i),sub_self]

theorem total_ortho (h : KleinInvariant (gram v)) (j i : Fin 3) :
    dot (total v i) (dif v j) = 0 := by
  by_cases e : i=j
  · subst j
    obtain ⟨k,nk⟩ := (by decide : ∀ i : Fin 3, ∃ k, k≠i) i
    have t := h k (left i) (left i)
    rw [flip_left nk] at t
    unfold gram at t
    rw [total,dif,dot_add_left,dot_sub_right_pi,dot_sub_right_pi,t,dot_comm (v (right i)) (v (left i))]
    ring
  · rw [total,dot_add_left,kill v h e (fixed_left i),kill v h e (fixed_right i),add_zero]

theorem transfer_lines {m r q : ℕ} (w : Fin m → Coordinates r) (u : Fin m → Coordinates q)
    (e : gram u=gram w) (i j : Fin m) (x y : C) (eq : x • u i=y • u j) :
    x • w i=y • w j := by
  have f (i j : Fin m) : dot (u i) (u j)=dot (w i) (w j) := congrFun (congrFun e i) j
  apply sub_eq_zero.mp
  apply (CutEuclideanGram.dot_self_zero_iff _).mp
  have h := (CutEuclideanGram.dot_self_zero_iff _).mpr (sub_eq_zero.mpr eq)
  simp only [dot_sub_left_pi,dot_sub_right_pi,dot_smul_left,dot_smul_right,f] at h ⊢
  exact h

include em in
theorem no_klein (w : Family 4 4) (h : NoCompatibleCollisions (gram w))
    (g : KleinInvariant (gram w)) : False := by
  obtain ⟨u,e⟩ := strip_three em (d:=1) (total w) (dif w 0) (dif w 1) (dif w 2)
    (dif_nz w h _) (dif_nz w h _) (dif_nz w h _) (dif_ortho w g (by decide))
    (dif_ortho w g (by decide)) (dif_ortho w g (by decide))
    (total_ortho w g _) (total_ortho w g _) (total_ortho w g _)
  apply line_obstruction em u
  · intro i hi
    apply total_nz w h i
    apply (CutEuclideanGram.dot_self_zero_iff _).mp
    have hh : dot (u i) (u i) = dot (total w i) (total w i) := congrFun (congrFun e i) i
    rw [←hh]
    exact (CutEuclideanGram.dot_self_zero_iff _).mpr hi
  · intro i j ne x y hx hy he
    exact total_separated w h i j ne x y hx hy (transfer_lines _ _ e i j x y he)

include em in
theorem klein_lower (G : Subgroup (P 4)) (g : ∀ i, double i ∈ G) (r : ℕ)
    (f : ProjectiveGroupFeasible em (by decide : 2≤4) G r) : 5≤r := by
  by_cases u : r≤4
  · obtain ⟨M,hM⟩ := feasible_mono em _ G u f
    obtain ⟨p,t,_,h,s⟩ := (projective_equivariant_realization_iff em _ _ _).mp hM
    obtain ⟨w,hw⟩ := exists_factor_of_rank_bound em M p t
    have e : gram w = M := funext fun i => funext (hw i)
    have a : KleinInvariant M := fun i => s ⟨_,g i⟩
    rw [←e] at h a
    exact (no_klein em w h a).elim
  · exact Nat.lt_of_not_ge u

end PHI1Paper.LinkParity
