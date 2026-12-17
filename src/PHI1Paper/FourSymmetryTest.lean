module
public import PHI1Paper.FourFromData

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

/-- A labelled subgroup specified by the images of the four leaves. -/
abbrev Mask4 := T4 → Bool
def unit4 (x : T4) : Bool := decide (x=code4 (Equiv.refl _))
def half4 (i : Fin 3) (x : T4) : Bool := unit4 x || decide (x=code4 (double i))
def third4 (i : Fin 4) (x : T4) : Bool :=
  unit4 x || (decide (x=code4 (third i)) || decide (x=code4 (third i).symm))
def quarter4 (i : Fin 3) (x : T4) : Bool :=
  half4 i x || (decide (x=code4 (quarter i)) || decide (x=code4 (quarter i).symm))

def Scanned (R : P 4 → Prop) :=
  R (Equiv.refl _) ∧ (∀ i, R (double i)) ∧ (∀ i, R (third i) ∧ R (third i).symm) ∧
  (∀ i, R (quarter i) ∧ R (quarter i).symm) ∧ ∀ i j, R (swap i j)

theorem scanned {R : P 4 → Prop} (h : Scanned R) (s : P 4) : R s := by
  rcases leaf_cases s with rfl|⟨i,rfl⟩|⟨i,rfl|rfl⟩|⟨i,rfl|rfl⟩|⟨i,j,_,rfl⟩
  · exact h.1
  · exact h.2.1 _
  · exact (h.2.2.1 _).1
  · exact (h.2.2.1 _).2
  · exact (h.2.2.2.1 _).1
  · exact (h.2.2.2.1 _).2
  · exact h.2.2.2.2 _ _

def act (s : P 4) (i : I) : I := atI (indexPermutation s (ix i))
def CheckSym (a : Data) (m : Mask4) (s : P 4) : Prop :=
  if m (code4 s) then ∀ i j, a.g (act s i) (act s j) = a.g i j
  else ∃ i j, positive a.t (minus (a.g (act s i) (act s j)) (a.g i j))=true

instance (a : Data) (m : Mask4) (s : P 4) : Decidable (CheckSym a m s) := by
  unfold CheckSym; infer_instance

def Found (m : Mask4) : Prop :=
  ∃ v : Family 4 4, CompatibleEntries (gram v) ∧ NoCompatibleCollisions (gram v) ∧
    ∀ s, s ∈ stabilizer (gram v) ↔ m (code4 s)=true

include em in
theorem found (a : Data) (h : Checked a) (vld : Validated a)
    (m : Mask4) (ht : Scanned (CheckSym a m)) : Found m := by
  obtain ⟨z,v,e,hc,n⟩ := vld
  refine ⟨v,hc,n,?_⟩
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

theorem exact_of_found {m : Mask4} (f : Found m) (G : Subgroup (P 4))
    (h : ∀ s, s∈G ↔ m (code4 s)=true) :
    ExactProjectiveRealization em hn G 4 := by
  obtain ⟨v,c,n,s⟩ := f
  exact (UniformAlgebraicTrees.projective_system em hn G).mpr
    ⟨v,c,n,Subgroup.ext (fun {g} => (s g).trans (h g).symm)⟩

theorem occurs {m : Mask4} (f : Found m) :
    ∃ G : Subgroup (P 4), (∀ s, s∈G ↔ m (code4 s)=true) ∧
      ExactProjectiveRealization em hn G 4 := by
  obtain ⟨v,c,n,s⟩ := f
  exact ⟨stabilizer (gram v),s,(UniformAlgebraicTrees.projective_system em hn _).mpr
    ⟨v,c,n,rfl⟩⟩

end PHI1Paper.Quartic
