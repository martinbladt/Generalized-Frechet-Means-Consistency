module

public import PHI1Paper.TreeBalancedCollision
public import PHI1Paper.StructuredGramRigidity

@[expose] public section

/-! # Literal complete-graph structure of fully symmetric pair-ray matrices -/

namespace PHI1Paper.TreePairStructuredMatrix

open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra SourceEuclidean NormalizedCompletion
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open ProperTreeCoordinates GeneralTreeGram TreePairOrbits TreePairGramSource
open TreeBalancedCollision TreePairIncidence FiniteOrthogonalCongruence
open StructuredGramBounds StructuredGramRigidity

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

def CommonPairOverlap {n q : ℕ} (hn : 3≤n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal) (b : CutReal) : Prop :=
  ∀ (x y z : Fin n) (hxy : x≠y) (hxz : x≠z) (hyz : y≠z),
    dot (pairVector hn v x y hxy) (pairVector hn v x z hxz)=b

theorem exists_common_pair_overlap {n q : ℕ} (hn : 3≤n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hInv : ∀ σ : Equiv.Perm (Fin n), PSDPermutations.Invariant (gram v)
      (ProperTreeSymmetry.indexPermutation σ)) :
    ∃ b : CutReal, CommonPairOverlap hn v b := by
  let x : Fin n := ⟨0,by omega⟩
  let y : Fin n := ⟨1,by omega⟩
  let z : Fin n := ⟨2,by omega⟩
  have hxy : x≠y := by intro h; have := congrArg Fin.val h; dsimp [x,y] at this; omega
  have hxz : x≠z := by intro h; have := congrArg Fin.val h; dsimp [x,z] at this; omega
  have hyz : y≠z := by intro h; have := congrArg Fin.val h; dsimp [y,z] at this; omega
  refine ⟨dot (pairVector hn v x y hxy) (pairVector hn v x z hxz),?_⟩
  intro a b c hab hac hbc
  exact pairVector_overlap hn v hInv a b c x y z hab hac hbc hxy hxz hyz

theorem indexed_pair_structured {n q : ℕ} (hn : 3≤n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hv : CompatibleEntries (gram v)) (b : CutReal) (hb : CommonPairOverlap hn v b) :
    ∀ i j : PairIndex n, gram (indexedPairVectors hn v) i j=
      structured incidence (1-2*(b+natInverse (n.choose 2)))
        (b+natInverse (n.choose 2)) (-natInverse (n.choose 2)) i j := by
  intro i j
  let a := (pairAt i).1
  let c := (pairAt j).1
  let x := (pairAt i).2
  let y := (pairAt j).2
  have hax : a<x := pairAt_lt i
  have hcy : c<y := pairAt_lt j
  have haxne : a≠x := ne_of_lt hax
  have hcyne : c≠y := ne_of_lt hcy
  by_cases hij : i=j
  · subst j
    change dot (pairVector hn v a x haxne) (pairVector hn v a x haxne)=_
    rw [pairVector_diagonal hn v hv a x haxne]
    have hinc : dot (incidence i) (incidence i)=2 := by
      rw [incidence_dot_four_deltas]
      change (if a=a then (1 : CutReal) else 0)+(if a=x then 1 else 0)+
        (if x=a then 1 else 0)+(if x=x then 1 else 0)=2
      rw [if_pos rfl,if_neg haxne,if_neg (Ne.symm haxne),if_pos rfl]
      ring
    unfold structured
    rw [if_pos rfl,hinc]
    ring
  · have hident : ¬(a=c ∧ x=y) := by
      rintro ⟨ha,hx⟩
      exact hij (pairAt_injective (Prod.ext ha hx))
    change dot (pairVector hn v a x haxne) (pairVector hn v c y hcyne)=_
    unfold structured
    rw [if_neg hij,mul_zero,zero_add]
    rw [incidence_dot_four_deltas]
    change dot (pairVector hn v a x haxne) (pairVector hn v c y hcyne)=
      (b+natInverse (n.choose 2))*
        ((if a=c then 1 else 0)+(if a=y then 1 else 0)+
         (if x=c then 1 else 0)+(if x=y then 1 else 0))+-natInverse (n.choose 2)
    by_cases hac : a=c
    · have hxy : x≠y := fun h => hident ⟨hac,h⟩
      have hay : a≠y := fun h => hcyne (hac.symm.trans h)
      have hxc : x≠c := fun h => haxne (hac.trans h.symm)
      have hd : dot (pairVector hn v a x haxne) (pairVector hn v c y hcyne)=b := by
        rw [pairVector_congr hn v c y a y hcyne hay hac.symm rfl]
        exact hb a x y haxne hay hxy
      rw [hd,if_pos hac,if_neg hay,if_neg hxc,if_neg hxy]
      ring
    · by_cases hay : a=y
      · have hxc : x≠c := by intro h; have hh := congrArg Fin.val h; have hy := congrArg Fin.val hay; omega
        have hxy : x≠y := fun h => haxne (hay.trans h.symm)
        have hd : dot (pairVector hn v a x haxne) (pairVector hn v c y hcyne)=b := by
          rw [pairVector_comm hn v c y hcyne]
          rw [pairVector_congr hn v y c a c (Ne.symm hcyne) hac hay.symm rfl]
          exact hb a x c haxne hac hxc
        rw [hd,if_neg hac,if_pos hay,if_neg hxc,if_neg hxy]
        ring
      · by_cases hxc : x=c
        · have hxy : x≠y := fun h => hcyne (hxc.symm.trans h)
          have hd : dot (pairVector hn v a x haxne) (pairVector hn v c y hcyne)=b := by
            rw [pairVector_comm hn v a x haxne]
            rw [pairVector_congr hn v c y x y hcyne hxy hxc.symm rfl]
            exact hb x a y (Ne.symm haxne) hxy hay
          rw [hd,if_neg hac,if_neg hay,if_pos hxc,if_neg hxy]
          ring
        · by_cases hxy : x=y
          · have hd : dot (pairVector hn v a x haxne) (pairVector hn v c y hcyne)=b := by
              rw [pairVector_comm hn v a x haxne,pairVector_comm hn v c y hcyne]
              rw [pairVector_congr hn v y c x c (Ne.symm hcyne) hxc hxy.symm rfl]
              exact hb x a c (Ne.symm haxne) hxc hac
            rw [hd,if_neg hac,if_neg hay,if_neg hxc,if_pos hxy]
            ring
          · rw [pairVector_disjoint hn v hv a x c y haxne hcyne hac hay hxc hxy,
              if_neg hac,if_neg hay,if_neg hxc,if_neg hxy]
            ring

theorem indexed_pair_row_sum {n q : ℕ} (hn : 3≤n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hv : CompatibleEntries (gram v)) (b : CutReal) (hb : CommonPairOverlap hn v b)
    (i : PairIndex n) :
    dot (gram (indexedPairVectors hn v) i) (fun _ => 1)=
      (2*((n-2 : ℕ) : CutReal))*(b+natInverse (n.choose 2)) := by
  have hm : gram (indexedPairVectors hn v)=
      structured incidence (1-2*(b+natInverse (n.choose 2)))
        (b+natInverse (n.choose 2)) (-natInverse (n.choose 2)) :=
    funext (fun i => funext (indexed_pair_structured hn v hv b hb i))
  rw [hm,structured_row_dot,all_incidence_sum,dot_constant_right,
    incidence_coordinate_sum,TreePairIncidence.finSum_one,upperPairs_length]
  have hN : 0<n.choose 2 := Nat.choose_pos (by omega)
  have hcancel : natInverse (n.choose 2)*(n.choose 2 : CutReal)=1 := by
    rw [mul_comm,natInverse_cancel hN]
  have hnat : (n-1 : ℕ)=n-2+1 := by omega
  rw [hnat,Nat.cast_add,Nat.cast_one]
  calc
    _ = 2*((n-2 : ℕ) : CutReal)*(b+natInverse (n.choose 2))+
        (1-natInverse (n.choose 2)*(n.choose 2 : CutReal)) := by ring
    _ = _ := by rw [hcancel,sub_self,add_zero]

theorem overlap_shift_nonnegative (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 3≤n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (hv : CompatibleEntries (gram v)) (b : CutReal) (hb : CommonPairOverlap hn v b) :
    0≤b+natInverse (n.choose 2) := by
  have hp : 0<(upperPairs n).length := by rw [upperPairs_length]; exact Nat.choose_pos (by omega)
  have h := constant_row_sum_nonnegative em hp (indexedPairVectors hn v)
    (2*((n-2 : ℕ) : CutReal)*(b+natInverse (n.choose 2)))
    (indexed_pair_row_sum hn v hv b hb)
  have hpos : 0<2*(n-2) := by omega
  have ht := mul_nonneg (natInverse_positive hpos).le h
  have he : (2*((n-2 : ℕ) : CutReal))=((2*(n-2) : ℕ) : CutReal) := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
  rw [he,← mul_assoc,mul_comm (natInverse _),natInverse_cancel hpos,one_mul] at ht
  exact ht

end PHI1Paper.TreePairStructuredMatrix
