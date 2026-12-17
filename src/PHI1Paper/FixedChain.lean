module
public import PHI1Paper.FixedRank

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

open ProperTreeSymmetry
variable {k n q d : ℕ} (σ : P n) (v : Family n q)

structure Chain (σ : P n) where
  i : Idx n
  j : Idx n
  l : Idx n
  moved : indexPermutation σ i ≠ i
  twice : indexPermutation σ (indexPermutation σ i) = i
  one : Step σ i j
  two : Step σ j l
  three : Step σ l (indexPermutation σ i)

def FixedNormal (σ : P n) (v : Family n q) (a : Coordinates q) : Prop :=
  ∀ i, indexPermutation σ i = i → dot (v i) a = 0

include em in
theorem two_normals (h : NoCompatibleCollisions (gram v))
    (g : PSDPermutations.Invariant (gram v) (indexPermutation σ)) (F : Chain σ) :
    ∃ a b, a≠0 ∧ b≠0 ∧ dot b a=0 ∧ FixedNormal σ v a ∧ FixedNormal σ v b := by
  let a := delta σ v F.i
  have ha := delta_ne σ v h F.moved
  have fa : FixedNormal σ v a := fun _ hi => fixed_delta σ v g hi _
  refine ⟨a,?_⟩
  let z := fun i => dot (delta σ v i) a
  let R := ∃ b : Coordinates q, a≠0 ∧ b≠0 ∧ dot b a=0 ∧ FixedNormal σ v a ∧ FixedNormal σ v b
  rcases em R with r|no
  · exact r
  have advance {i j : Idx n} (s : Step σ i j) (hi : 0 < z i) : 0 < z j := by
    rcases em (0<z j) with p|p
    · exact p
    have le : z j ≤ 0 := by
      rcases cut_le_total_of_em em (z j) 0 with l|l
      · exact l
      rcases em (z j=0) with t|t
      · exact t.le
      · exact (p (lt_of_le_of_ne l (Ne.symm t))).elim
    apply False.elim
    apply no
    refine ⟨(-z j) • delta σ v i + z i • delta σ v j,ha,
      two_delta σ v h s (neg_nonneg.mpr le) hi,?_,fa,?_⟩
    · rw [dot_add_left,dot_smul_left,dot_smul_left]
      change -z j*z i+z i*z j=0
      ring
    · intro l hl
      rw [dot_comm,dot_add_left,dot_smul_left,dot_smul_left,dot_comm _ (v l),dot_comm _ (v l),
        fixed_delta σ v g hl,fixed_delta σ v g hl,mul_zero,mul_zero,zero_add]
  have t : 0 < z F.i := self_pos ha
  have t' := advance F.three (advance F.two (advance F.one t))
  have e : z (indexPermutation σ F.i) = -z F.i := by
    unfold z delta
    rw [F.twice,dot_sub_left_pi,dot_sub_left_pi,neg_sub]
  rw [e] at t'
  exact (not_lt_of_ge t.le (neg_pos.mp t')).elim

include em in
theorem compress_fixed (w : Family n (d+3)) (h : NoCompatibleCollisions (gram w))
    (g : PSDPermutations.Invariant (gram w) (indexPermutation σ)) (F : Chain σ)
    (S : FixedLink.Subfan k n)
    (r : indexPermutation σ S.r = S.r) (f : ∀ i, indexPermutation σ (S.f i) = S.f i) :
    ∃ u : Family k d, NoCompatibleCollisions (gram u) := by
  obtain ⟨a,b,ha,hb,ba,fa,fb⟩ := two_normals em σ w h g F
  have normal {x : Coordinates (d+3)} (hx : FixedNormal σ w x) (i : Idx k) :
      dot (FixedLink.project S w i) x=0 := by
    rw [FixedLink.project,dot_sub_left_pi,dot_smul_left,dot_smul_left,
      hx _ (f i),hx _ r,mul_zero,mul_zero,sub_self]
  obtain ⟨u,e⟩ := strip_three em (FixedLink.project S w) a b (w S.r) ha hb
    (ray_ne_zero w h S.r) ba (fa _ r) (fb _ r) (normal fa) (normal fb) (FixedLink.orthogonal S w)
  exact ⟨u,by rw [e];exact FixedLink.preserves em S w h⟩

end PHI1Paper.LinkParity
