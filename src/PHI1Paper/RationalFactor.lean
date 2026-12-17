module
public import PHI1Paper.QuadraticCoordinates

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

open AlgebraicSelection ConeRankShift
variable {m q : ℕ}

include em in
theorem reduce_axis (w : Fin m → Coordinates (q+1)) (a : Coordinates (q+1)) (ha : a ≠ 0)
    (h : ∀ i, dot (w i) a=0) :
    ∃ u : Fin m → Coordinates q, gram u=gram w := by
  let f : Fin (m+1) → Coordinates (q+1) := Fin.cases a w
  have r : RankAtMost (gram f) (q+1) :=
    ((factor_iff_positiveSemidefinite_rank_bound em _ (d:=q+1)).mp ⟨f,fun _ _ => rfl⟩).2
  unfold f at r
  rw [gram_add w a h] at r
  have hr := rankAtMost_of_adjoin_rankAtMost em _ (self_pos ha).ne' _ r
  obtain ⟨v,hv⟩ := exists_factor_of_rank_bound em _
    (CutEuclideanGram.positiveSemidefinite_of_factor _ w (fun _ _ => rfl)) hr
  exact ⟨v,funext (fun i => funext (hv i))⟩

include em in
/-- No coordinate field selection is needed. After each pivot, the
residual Gram matrix is rational. Each new coordinate has rational square. -/
theorem rational_squares (v : Fin m → Coordinates q) (h : RatGram (gram v)) :
    ∃ u : Fin m → Coordinates q, gram u=gram v ∧ ∀ i j, RatCut (u i j * u i j) := by
  induction q with
  | zero => exact ⟨v,rfl,fun _ j => Fin.elim0 j⟩
  | succ q ih =>
    rcases em (∃ k, v k≠0) with ⟨k,hk⟩|hn
    · obtain ⟨s,t,hs,ht⟩ := CutRoots.positive_square_root_inverse em _ (self_pos hk)
      have ident : t*t*dot (v k) (v k) = 1 := by
        rw [←hs]
        calc
          _ = (t*s)*(t*s) := by ring
          _ = _ := by rw [ht,one_mul]
      have rt : RatCut (t*t) := RatCut.inv (h k k) ident
      let a (i : Fin m) := gram v i k
      let w (i : Fin m) := v i - (t*t*a i) • v k
      have ort (i : Fin m) : dot (w i) (v k)=0 := by
        dsimp only [w]
        rw [dot_sub_left_pi,dot_smul_left,mul_right_comm (t*t) (a i),ident,one_mul]
        exact sub_self _
      have e (i j : Fin m) : gram w i j=gram v i j-t*t*a i*a j := by
        change dot (w i) (v j - (t*t*a j) • v k)=_
        rw [dot_sub_right_pi,dot_smul_right,ort,mul_zero,sub_zero]
        dsimp only [w]
        rw [dot_sub_left_pi,dot_smul_left,dot_comm (v k) (v j)]
        rfl
      obtain ⟨b,hb⟩ := reduce_axis em w _ hk ort
      have rat : RatGram (gram b) := by
        rw [hb]
        intro i j
        rw [e]
        exact (h i j).sub ((rt.mul (h i k)).mul (h j k))
      obtain ⟨u,hu,rat'⟩ := ih b rat
      let f (i : Fin m) : Coordinates (q+1) := Fin.cases (t*a i) (u i)
      refine ⟨f,?_,?_⟩
      · funext i j
        change t*a i*(t*a j) + gram u i j = gram v i j
        rw [hu,hb,e]
        ring
      · intro i j
        refine Fin.cases ?_ (fun r => rat' i r) j
        change RatCut (t*a i * (t*a i))
        rw [show t*a i * (t*a i)=t*t*a i*a i by ring]
        exact (rt.mul (h i k)).mul (h i k)
    · refine ⟨v,rfl,?_⟩
      intro i j
      rcases em (v i=0) with e|e
      · rw [e,Pi.zero_apply,mul_zero];exact rat_zero
      · exact (hn ⟨i,e⟩).elim

include em in
theorem rational_algebraic_factor (M : Fin m → Fin m → C) (p : PositiveSemidefinite M)
    (r : RankAtMost M q) (h : RatGram M) :
    ∃ u : Fin m → Coordinates q, gram u=M ∧ All (All Algebraic) u := by
  obtain ⟨v,hv⟩ := exists_factor_of_rank_bound em M p r
  have e : gram v=M := funext (fun i => funext (hv i))
  obtain ⟨u,hu,a⟩ := rational_squares em v (e.symm ▸ h)
  exact ⟨u,hu.trans e,fun i j => quadratic_root (a i j)⟩

end PHI1Paper.LinkParity
