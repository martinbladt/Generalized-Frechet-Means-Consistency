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

open ProperTreeSymmetry MaskPermutations FinitePartialPermutation
variable {m : ℕ}
def dup (A : Mask (m+1)) : Mask (m+2) := (A.1,A)
def rootPair (m : ℕ) : Mask (m+2) := (true,true,empty m)
def exchange (m : ℕ) : P (m+2) := swap 0 1

theorem dup_proper (A : Mask (m+1)) (p : Proper A) : Proper (dup A) := by
  have q : card (dup A) = (if A.1 then 1 else 0) + card A := rfl
  rw [Proper,q]
  have t : (if A.1 then 1 else 0) ≤ (1 : ℕ) := by
    cases e : A.1 <;> decide
  constructor
  · exact Nat.le_trans p.1 (Nat.le_add_left _ _)
  · rw [Nat.add_comm]
    have h := Nat.add_lt_add_of_lt_of_le p.2 t
    exact h

theorem dup_compat {A B : Mask (m+1)} (h : Compat A B) : Compat (dup A) (dup B) := by
  rcases h with h|h|h
  · left
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h 0
    · exact h j
  · exact .inr (.inl ⟨h.1,h⟩)
  · exact .inr (.inr ⟨h.1,h⟩)

theorem empty_false (m : ℕ) (i : Fin m) : bit (empty m) i=false := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih => exact Fin.cases rfl ih i

theorem dup_root (A : Mask (m+1)) : Compat (dup A) (rootPair m) := by
  cases e : A.1 with
  | true => exact .inr (.inr ⟨fun _ => e,fun _ => e,empty_below _⟩)
  | false =>
    left
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro h; exact Bool.noConfusion (e.symm.trans (show A.1=true from h))
    refine Fin.cases ?_ (fun k => ?_) j
    · intro h; exact Bool.noConfusion (e.symm.trans (show A.1=true from h))
    · intro _ h
      exact Bool.noConfusion ((empty_false m k).symm.trans (show bit (empty m) k=true from h))

theorem pair_proper (h : 2 ≤ m+1) : Proper (rootPair m) := by
  have e : card (rootPair m) = 1+(1+card (empty m)) := rfl
  rw [Proper,e,card_empty]
  exact ⟨Nat.le_refl 2,Nat.lt_succ_of_le h⟩

theorem dup_ne (A : Mask (m+1)) (p : Proper A) : dup A ≠ rootPair m := by
  intro e
  have f : A = (true,empty m) := congrArg (@Prod.snd Bool (Mask (m+1))) e
  have z : card A = 1+card (empty m) := by rw [f];rfl
  have := p.1
  rw [z,card_empty] at this
  omega

def cherry (h : 2 ≤ m+1) : FixedLink.Subfan (m+1) (m+2) where
  f i := clusterIndex (dup (cluster i)) (dup_proper _ (cluster_proper i))
  r := clusterIndex (rootPair m) (pair_proper h)
  inj := by
    intro i j e
    have t := congrArg cluster e
    rw [cluster_clusterIndex,cluster_clusterIndex] at t
    exact cluster_injective (congrArg (@Prod.snd Bool (Mask (m+1))) t)
  avoid := by
    intro i e
    have t := congrArg cluster e
    rw [cluster_clusterIndex,cluster_clusterIndex] at t
    exact dup_ne _ (cluster_proper i) t
  compat := by
    intro i j c
    rw [cluster_clusterIndex,cluster_clusterIndex]
    exact dup_compat c
  root := by
    intro i
    rw [cluster_clusterIndex,cluster_clusterIndex]
    exact dup_root _

theorem fixed_pair {i : Idx (m+2)} (eq : bit (cluster i) 0=bit (cluster i) 1) :
    indexPermutation (exchange m) i = i := by
  apply cluster_injective
  rw [cluster_indexPermutation]
  apply ext_bits
  intro j
  rw [bit_relabel]
  change bit _ (swapValue 0 1 j)=_
  by_cases h : j=0
  · rw [h,swapValue,if_pos rfl];exact eq.symm
  by_cases e : j=1
  · rw [swapValue,if_neg h,if_pos e,e];exact eq
  rw [swapValue,if_neg h,if_neg e]

theorem cherry_fixed (h : 2 ≤ m+1) :
    indexPermutation (exchange m) (cherry h).r = (cherry h).r ∧
    ∀ i, indexPermutation (exchange m) ((cherry h).f i) = (cherry h).f i := by
  constructor
  · apply fixed_pair
    dsimp only [cherry]
    rw [cluster_clusterIndex]
    rfl
  · intro i
    apply fixed_pair
    dsimp only [cherry]
    rw [cluster_clusterIndex]
    rfl

end PHI1Paper.LinkParity
