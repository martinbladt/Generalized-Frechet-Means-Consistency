module
public import PHI1Paper.FixedProjection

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

open ConeRankShift
variable {m n q d : ℕ}

theorem self_pos {a : Coordinates q} (h : a≠0) : 0<dot a a :=
  lt_of_le_of_ne (CutEuclideanGram.dot_self_nonnegative a)
    (fun e => h ((CutEuclideanGram.dot_self_zero_iff _).mp e.symm))

theorem gram_add (w : Fin m → Coordinates q) (a : Coordinates q) (h : ∀ i, dot (w i) a=0) :
    gram (Fin.cases a w : Fin (m+1) → Coordinates q) = adjoinScalar (dot a a) (gram w) := by
  funext i j
  refine Fin.cases ?_ (fun x => ?_) i
  · refine Fin.cases ?_ (fun y => ?_) j
    · rfl
    · exact (dot_comm a (w y)).trans (h y)
  · refine Fin.cases ?_ (fun y => ?_) j
    · exact h x
    · rfl

include em in
theorem strip_three (w : Fin m → Coordinates (d+3)) (a b c : Coordinates (d+3))
    (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (ba : dot b a=0) (ca : dot c a=0) (cb : dot c b=0)
    (wa : ∀ i, dot (w i) a=0) (wb : ∀ i, dot (w i) b=0) (wc : ∀ i, dot (w i) c=0) :
    ∃ u : Fin m → Coordinates d, gram u=gram w := by
  let x : Fin (m+1) → Coordinates (d+3) := Fin.cases c w
  let y : Fin (m+2) → Coordinates (d+3) := Fin.cases b x
  let z : Fin (m+3) → Coordinates (d+3) := Fin.cases a y
  have xb : ∀ i, dot (x i) b=0 := fun i => Fin.cases cb wb i
  have xa : ∀ i, dot (x i) a=0 := fun i => Fin.cases ca wa i
  have ya : ∀ i, dot (y i) a=0 := fun i => Fin.cases ba xa i
  have hr : RankAtMost (gram z) (d+3) :=
    ((factor_iff_positiveSemidefinite_rank_bound em _ (d:=d+3)).mp ⟨z,fun _ _ => rfl⟩).2
  unfold z at hr
  rw [gram_add y a ya] at hr
  have ry := rankAtMost_of_adjoin_rankAtMost em _ (self_pos ha).ne' _ hr
  unfold y at ry
  rw [gram_add x b xb] at ry
  have rx := rankAtMost_of_adjoin_rankAtMost em _ (self_pos hb).ne' _ ry
  unfold x at rx
  rw [gram_add w c wc] at rx
  have rw' := rankAtMost_of_adjoin_rankAtMost em _ (self_pos hc).ne' _ rx
  obtain ⟨u,hu⟩ := exists_factor_of_rank_bound em _
    (CutEuclideanGram.positiveSemidefinite_of_factor _ w (fun _ _ => rfl)) rw'
  exact ⟨u,funext (fun i => funext (hu i))⟩

open ProperTreeSymmetry
variable (σ : P n) (v : Family n q)
def delta (i : Idx n) : Coordinates q := v i - v (indexPermutation σ i)

theorem fixed_delta (g : PSDPermutations.Invariant (gram v) (indexPermutation σ))
    {i : Idx n} (hi : indexPermutation σ i=i) (j : Idx n) : dot (v i) (delta σ v j)=0 := by
  have e := g i j
  rw [hi] at e
  rw [delta,dot_sub_right_pi]
  exact sub_eq_zero.mpr e.symm

theorem delta_ne (h : NoCompatibleCollisions (gram v)) {i : Idx n}
    (hi : indexPermutation σ i≠i) : delta σ v i ≠ 0 := by
  intro e
  have he : v i = v (indexPermutation σ i) := sub_eq_zero.mp e
  apply pos_distinct h hi.symm CutAtomCompletion.one_positive CutAtomCompletion.one_positive
  rw [he]

structure Step (σ : P n) (i j : Idx n) : Prop where
  adj : Compat (cluster i) (cluster j)
  ne : j≠i
  far : j≠indexPermutation σ i
  moved : j≠indexPermutation σ j

theorem two_delta (h : NoCompatibleCollisions (gram v)) {i j : Idx n} (s : Step σ i j)
    {x y : C} (hx : 0≤x) (hy : 0<y) :
    x • delta σ v i + y • delta σ v j ≠ 0 := by
  intro e
  have rel : x • v i+y • v j = x • v (indexPermutation σ i)+y • v (indexPermutation σ j) := by
    apply sub_eq_zero.mp
    refine Eq.trans ?_ e
    funext l
    simp only [delta,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have c : Compat (cluster (indexPermutation σ i)) (cluster (indexPermutation σ j)) := by
    rw [cluster_indexPermutation,cluster_indexPermutation]
    exact CanonicalTreeSymmetry.compat_relabel σ s.adj
  have he := congrFun (nc_eq h (pair_adm s.adj hx hy.le) (pair_adm c hx hy.le)
    (by rw [pair_sum,pair_sum,rel])) j
  rw [pair_flip,pair_first s.ne,pair_other s.far s.moved] at he
  exact hy.ne' he

end PHI1Paper.LinkParity
