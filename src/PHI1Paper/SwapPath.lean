module
public import PHI1Paper.Cherry
public import PHI1Paper.FixedChain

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

open ProperTreeSymmetry MaskPermutations
variable {n : ℕ}
set_option maxRecDepth 4000
local instance decMaskChain (m : ℕ) : DecidableEq (Mask m) := MaskPermutations.maskDecidableEq m
theorem of_masks (σ : P n) (A B D : Mask n) (pa : Proper A) (pb : Proper B) (pd : Proper D)
    (m : relabel σ A ≠ A) (t : relabel σ (relabel σ A) = A)
    (h : ∀ i j : Idx n, (cluster i=A ∧ cluster j=B) ∨ (cluster i=B ∧ cluster j=D) ∨
      (cluster i=D ∧ cluster j=relabel σ A) → Step σ i j) : Nonempty (Chain σ) := by
  let a := clusterIndex A pa
  let b := clusterIndex B pb
  let f := clusterIndex D pd
  have ha : cluster a = A := cluster_clusterIndex _ _
  have hb : cluster b = B := cluster_clusterIndex _ _
  have hf : cluster f = D := cluster_clusterIndex _ _
  have g : cluster (indexPermutation σ a) = relabel σ A := by rw [cluster_indexPermutation,ha]
  refine ⟨⟨a,b,f,?_,?_,h _ _ (.inl ⟨ha,hb⟩),h _ _ (.inr (.inl ⟨hb,hf⟩)),
    h _ _ (.inr (.inr ⟨hf,g⟩))⟩⟩
  · intro e
    rw [e,ha] at g
    exact m g.symm
  · apply cluster_injective
    rw [cluster_indexPermutation,g,t,ha]

theorem masked_step {i j : Idx n} {σ : P n} {A B : Mask n}
    (a : cluster i=A) (b : cluster j=B)
    (p : Compat A B ∧ B≠A ∧ B≠relabel σ A ∧ B≠relabel σ B) : Step σ i j := by
  constructor
  · rw [a,b]; exact p.1
  · intro e; exact p.2.1 (by rw [←a,←b,e])
  · intro e; exact p.2.2.1 (by rw [←a,←b,e,cluster_indexPermutation])
  · intro e; exact p.2.2.2 (by rw [←b,←cluster_indexPermutation σ j,←e])

theorem ne_bit (k : ℕ) (i : Fin k) {a b : Mask k} (p : bit a i ≠ bit b i) : a ≠ b :=
  fun e => p (congrArg (fun m => bit m i) e)

theorem path4 : Nonempty (Chain (exchange 2)) := by
  apply of_masks (exchange 2) (true,false,true,false,PUnit.unit) (false,true,false,true,PUnit.unit) (false,true,true,true,PUnit.unit)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  intro i j h
  rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> apply masked_step a b <;>
    unfold Compat ClusterHeights.Disjoint Member <;> repeat' first | apply And.intro | decide
  all_goals first | (apply ne_bit 4 0; decide) | (apply ne_bit 4 2; decide)

theorem path5 : Nonempty (Chain (exchange 3)) := by
  apply of_masks (exchange 3) (true,false,true,false,false,PUnit.unit) (false,true,false,true,false,PUnit.unit) (false,true,true,true,false,PUnit.unit)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  intro i j h
  rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> apply masked_step a b <;>
    unfold Compat ClusterHeights.Disjoint Member <;> repeat' first | apply And.intro | decide
  all_goals first | (apply ne_bit 5 0; decide) | (apply ne_bit 5 2; decide)

end PHI1Paper.LinkParity
