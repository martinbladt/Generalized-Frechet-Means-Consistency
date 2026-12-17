module
public import PHI1Paper.FourAttained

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

/-- Inclusion maximality within a collection of actual leaf subgroups. -/
def MaximalIn (E : Subgroup (P 4) → Prop) (G : Subgroup (P 4)) :=
  E G ∧ ∀ H, E H → (∀ s, s∈G → s∈H) → H=G
def CyclicTop (G : Subgroup (P 4)) :=
  (∃ i, ∀ s, s∈G ↔ s=Equiv.refl _ ∨ s=third i ∨ s=(third i).symm) ∨
  (∃ i, ∀ s, s∈G ↔ s=Equiv.refl _ ∨ s=double i ∨ s=quarter i ∨ s=(quarter i).symm)
variable (G : Subgroup (P 4))

theorem maximal_projective :
    MaximalIn (fun H => ExactProjectiveRealization em hn H 4) G ↔ CyclicTop G := by
  constructor
  · rintro ⟨e,m⟩
    have step (i) (sub : ∀ s, s∈G → s=Equiv.refl _ ∨ s=double i) : CyclicTop G := by
      obtain ⟨H,u,v⟩ := occurs em (quarter_occurs em i)
      have spec (s) := (u s).trans (quarter_iff s i)
      have eq := m H v (fun s w => (spec s).mpr ((sub s w).imp id Or.inl))
      exact Or.inr ⟨i,eq ▸ spec⟩
    rcases (frontier_iff em G).1.mp e with h|⟨i,h⟩|t|t
    · exact step 0 (fun s v => .inl ((h s).mp v))
    · exact step i (fun s v => (h s).mp v)
    · exact Or.inl t
    · exact Or.inr t
  · intro top
    have g : Candidate G := Or.inr (Or.inr top)
    refine ⟨attained em G g,?_⟩
    intro H a l
    obtain ⟨M,r,_⟩ := a
    have no : ¬Forbidden H := fun v =>
      (by decide : ¬5≤4) (forbidden_lower em H 4 v ⟨M,r⟩)
    apply Subgroup.ext
    intro s
    refine ⟨fun u => ?_, l s⟩
    rcases top with ⟨i,p⟩|⟨i,p⟩
    · have m := l _ ((p (third i)).mpr (.inr (.inl rfl)))
      have nd : ¬∃ j, double j∈H := fun ⟨j,v⟩ => no_both no v m
      apply (p s).mpr
      rcases without_double no nd u with v|⟨j,v⟩
      · exact Or.inl v
      have e := unique_third nd (mem_branch H u v) m
      subst j
      exact Or.inr v
    · have m := l _ ((p (double i)).mpr (.inr (.inl rfl)))
      exact (p s).mpr (with_double no m u)

theorem maximal_cone :
    MaximalIn (fun H => ExactConeRealization em hn H 5) G ↔ CyclicTop G := by
  have e : (fun H => ExactConeRealization em hn H 5) =
      (fun H => ExactProjectiveRealization em hn H 4) :=
    funext fun H => propext (exact_shift em H 4)
  rw [e]
  exact maximal_projective em G

/-- Complete four-leaf frontier for projective and cone embeddings. -/
theorem complete_frontier (r : ℕ) :
    ((Realizable 4 r ↔ 4≤r) ∧ (ConeRealizable 4 r ↔ 5≤r)) ∧
    ((ExactProjectiveRealization em hn G 4 ↔ Candidate G) ∧
     (ExactConeRealization em hn G 5 ↔ Candidate G)) ∧
    ((ProjectiveGroupFeasible em hn G r ↔ (Candidate G ∧ 4≤r) ∨ 5≤r) ∧
     (ConeGroupFeasible em hn G r ↔ (Candidate G ∧ 5≤r) ∨ 6≤r)) ∧
    (MaximalIn (fun H => ExactProjectiveRealization em hn H 4) G ↔ CyclicTop G) ∧
    (MaximalIn (fun H => ExactConeRealization em hn H 5) G ↔ CyclicTop G) :=
  ⟨minimum_four em r,frontier_iff em G,prescribed_four em G r,
    maximal_projective em G,maximal_cone em G⟩

end PHI1Paper.Quartic
