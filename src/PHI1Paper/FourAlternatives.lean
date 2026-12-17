module
public import PHI1Paper.FourList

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

open FinitePartialPermutation
attribute [local instance 3000] branchGroup
variable (G : Subgroup (P 4))

def Forbidden : Prop := (∃ a b, a≠b ∧ swap a b ∈ G) ∨ ∀ i, double i ∈ G

/-- All labelled candidate groups, with both orientations included. -/
def Candidate : Prop :=
  (∀ s, s ∈ G ↔ s=Equiv.refl _) ∨
  (∃ i, ∀ s, s ∈ G ↔ s=Equiv.refl _ ∨ s=double i) ∨
  (∃ i, ∀ s, s ∈ G ↔ s=Equiv.refl _ ∨ s=third i ∨ s=(third i).symm) ∨
  (∃ i, ∀ s, s ∈ G ↔ s=Equiv.refl _ ∨ s=double i ∨ s=quarter i ∨ s=(quarter i).symm)

theorem mem_inv {s : P 4} (h : s∈G) : s.symm ∈ G := G.inv_mem h
theorem mem_comp {s t : P 4} (h : s∈G) (k : t∈G) : s.trans t ∈ G := G.mul_mem k h

theorem mem_branch {s t : P 4} (h : s∈G) (e : s=t ∨ s=t.symm) : t∈G := by
  rcases e with rfl|rfl
  · exact h
  · exact mem_inv G h

variable {G}
theorem at_most_one (no : ¬Forbidden G) {i j : Fin 3} (hi : double i ∈ G)
    (hj : double j ∈ G) : i=j := by
  by_cases e : i=j
  · exact e
  apply False.elim
  apply no
  right
  intro k
  rcases two_doubles i j e k with rfl|rfl|t
  · exact hi
  · exact hj
  rw [equal_of_code t]
  exact mem_comp G hi hj

theorem no_both (no : ¬Forbidden G) {i : Fin 3} {j : Fin 4}
    (hi : double i ∈ G) (hj : third j ∈ G) : False := by
  obtain ⟨k,nk,e⟩ := third_moves j i
  have hm := mem_comp G (mem_comp G (mem_inv G hj) hi) hj
  rw [equal_of_code e] at hm
  exact nk (at_most_one no hm hi)

theorem square_mem {i : Fin 3} (h : quarter i ∈ G) : double i ∈ G := by
  rw [←square_quarter]
  exact mem_comp G h h

theorem with_double (no : ¬Forbidden G) {i : Fin 3} (hi : double i ∈ G) {s : P 4} (h : s∈G) :
    s=Equiv.refl _ ∨ s=double i ∨ s=quarter i ∨ s=(quarter i).symm := by
  rcases leaf_cases s with t|⟨j,rfl⟩|⟨j,e⟩|⟨j,e⟩|⟨a,b,n,rfl⟩
  · exact .inl t
  · exact .inr (.inl (congrArg double (at_most_one no h hi)))
  · exact (no_both no hi (mem_branch G h e)).elim
  · have f := at_most_one no (square_mem (mem_branch G h e)) hi
    subst j
    exact .inr (.inr e)
  · exact (no (.inl ⟨a,b,n,h⟩)).elim

theorem without_double (no : ¬Forbidden G) (nd : ¬∃ i, double i∈G)
    {s : P 4} (h : s∈G) : s=Equiv.refl _ ∨ ∃ i, s=third i ∨ s=(third i).symm := by
  rcases leaf_cases s with t|⟨j,rfl⟩|⟨j,e⟩|⟨j,e⟩|⟨a,b,n,rfl⟩
  · exact .inl t
  · exact (nd ⟨j,h⟩).elim
  · exact .inr ⟨j,e⟩
  · exact (nd ⟨j,square_mem (mem_branch G h e)⟩).elim
  · exact (no (.inl ⟨a,b,n,h⟩)).elim

theorem unique_third (nd : ¬∃ i, double i∈G) {i j : L}
    (hi : third i ∈ G) (hj : third j ∈ G) : i=j := by
  by_cases e : i=j
  · exact e
  obtain ⟨k,v⟩ := third_product i j e
  apply False.elim
  apply nd
  refine ⟨k,?_⟩
  rcases v with f|f
  · rw [←equal_of_code f];exact mem_comp G hi hj
  · rw [←equal_of_code f];exact mem_comp G hi (mem_inv G hj)

include em in
theorem candidates_of_no_obstruction (no : ¬Forbidden G) : Candidate G := by
  rcases em (∃ i, double i∈G) with ⟨i,hi⟩|nd
  · rcases em (quarter i∈G) with h|h
    · refine .inr (.inr (.inr ⟨i,fun s => ⟨with_double no hi,?_⟩⟩))
      rintro (rfl|rfl|rfl|rfl)
      · exact G.one_mem
      · exact hi
      · exact h
      · exact mem_inv G h
    · refine .inr (.inl ⟨i,fun s => ⟨?_,?_⟩⟩)
      · intro g
        rcases with_double no hi g with e|e|e
        · exact .inl e
        · exact .inr e
        · exact (h (mem_branch G g e)).elim
      · rintro (rfl|rfl)
        · exact G.one_mem
        · exact hi
  · rcases em (∃ i, third i∈G) with ⟨i,hi⟩|nt
    · refine .inr (.inr (.inl ⟨i,fun s => ⟨?_,?_⟩⟩))
      · intro h
        rcases without_double no nd h with e|⟨j,e⟩
        · exact .inl e
        have := unique_third nd (mem_branch G h e) hi
        subst j
        exact .inr e
      · rintro (rfl|rfl|rfl)
        · exact G.one_mem
        · exact hi
        · exact mem_inv G hi
    · refine .inl fun s => ⟨?_,fun e => e.symm ▸ G.one_mem⟩
      intro h
      rcases without_double no nd h with e|⟨i,e⟩
      · exact e
      exact (nt ⟨i,mem_branch G h e⟩).elim

end PHI1Paper.LinkParity
