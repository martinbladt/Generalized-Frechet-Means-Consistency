module
public import PHI1Paper.FourLabels
public import PHI1Paper.RadicalAlgebraic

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
open TreeEquivariantExistence TreeExactGroupRealization TreeGramStabilizers ProperTreeSymmetry
open FinitePartialPermutation
attribute [local instance 3000] branchGroup
attribute [local instance 4000] allDec exDec
local notation "hn" => (by decide : 2≤4)
open AlgebraicSelection UniformAlgebraicTrees

def AlgebraicFound (m : Mask4) : Prop :=
  ∃ v : Family 4 4, All (All Algebraic) v ∧ CompatibleEntries (gram v) ∧
    NoCompatibleCollisions (gram v) ∧ ∀ s, s ∈ stabilizer (gram v) ↔ m (code4 s)=true

include em in
theorem reconstruct (a : Data) (h : Checked a) (z : Roots a.t) :
    ∃ v : Family 4 4, All (All Algebraic) v ∧ Realizes a z v := by
  have aux (j : Fin 4) : ∃ u : C × C, (a.D:C)*(u.1*u.1)=ev z (a.w j) ∧ u.1*u.2=1 := by
    have m := positive_ok em z _ (h.weights j)
    have m' := CutScalars.product_positive em _ _ (natInverse_positive h.scale) m
    obtain ⟨s,r,hs,sr⟩ := CutRoots.positive_square_root_inverse em _ m'
    refine ⟨(s,r),?_,(mul_comm s r).trans sr⟩
    change (a.D:C)*(s*s)=_
    rw [hs,←mul_assoc,natInverse_cancel h.scale,one_mul]
  obtain ⟨u,hu⟩ := finite_choices _ aux
  let v : Family 4 4 := fun i j => (u j).1*ev z (a.v (atI i) j)
  have prod (i j : I) (w : Fin 4) : (a.D:C)*(v (ix i) w * v (ix j) w) =
      ev z (times a.t (a.w w) (times a.t (a.v i w) (a.v j w))) := by
    rw [et,et,←(hu w).1]
    change (a.D:C)*((u w).1*ev z (a.v i w)*((u w).1*ev z (a.v j w)))=_
    ring
  have real : Realizes a z v := by
    intro i j
    rw [gram,dot4,←h.gram i j,products,total,ep,ep,ep,←prod,←prod,←prod,←prod]
    ring
  refine ⟨v,?_,real⟩
  intro i j
  exact from_radicals z a.D h.scale _ _ (prod (atI i) (atI i) j)

include em in
theorem algebraic_found (a : Data) (h : Checked a) (vld : Validated a)
    (m : Mask4) (ht : Scanned (CheckSym a m)) : AlgebraicFound m := by
  obtain ⟨z,w,hw,hc,n⟩ := vld
  obtain ⟨v,hv,e⟩ := reconstruct em a h z
  have eq : gram w=gram v := by
    funext i j
    exact nat_left_cancel h.scale ((hw (atI i) (atI j)).trans (e (atI i) (atI j)).symm)
  rw [eq] at hc n
  refine ⟨v,hv,hc,n,?_⟩
  intro s
  have scan := scanned ht s
  rw [mem_stabilizer_iff]
  unfold CheckSym at scan
  split at scan
  next hx =>
    refine ⟨fun _ => hx,fun _ i j => ?_⟩
    apply nat_left_cancel h.scale
    exact (e (act s (atI i)) (act s (atI j))).trans
      ((congrArg (ev z) (scan (atI i) (atI j))).trans (e (atI i) (atI j)).symm)
  next hx =>
    refine ⟨fun g => ?_,fun f => (hx f).elim⟩
    obtain ⟨i,j,u⟩ := scan
    have y := positive_ok em z _ u
    have l : gram v (ix (act s i)) (ix (act s j))=gram v (ix i) (ix j) := g (ix i) (ix j)
    rw [es,←e,←e,l,sub_self] at y
    exact (lt_irrefl _ y).elim

theorem move_alg {ρ : P 4} {p q : Mask4} (h : AlgebraicFound p)
    (map : Maps ρ p q) : AlgebraicFound q := by
  obtain ⟨v,a,c,n,e⟩ := h
  refine ⟨shifted v ρ,fun i => a (indexPermutation ρ.symm i),shift_entries ρ c,shift_nc ρ n,?_⟩
  intro s
  change s ∈ stabilizer (relabelMatrix (gram v) ρ) ↔ _
  rw [mem_relabel_stabilizer_iff,e]
  change p (code4 ((ρ.trans s).trans ρ.symm))=true ↔ _
  rw [scanned map s]

theorem select_alg {m : Mask4} (f : AlgebraicFound m) (G : Subgroup (P 4))
    (h : ∀ s, s∈G ↔ m (code4 s)=true) : Available G 4 := by
  obtain ⟨v,a,c,n,s⟩ := f
  exact ⟨v,a,c,n,Subgroup.ext (fun {g} => (s g).trans (h g).symm)⟩

end PHI1Paper.Quartic
