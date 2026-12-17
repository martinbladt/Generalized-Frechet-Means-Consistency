module

public import PHI1Paper.GlobalSourceClassification

@[expose] public section

/-! # Explicit pair-landmark frames in cophenetic coordinates

The actual normalized pair points have the coordinate matrix
`(1-delta)/(N-1)`. Its inverse coefficients are literal finite sums,
not coefficients chosen from an affine-span assertion.
-/

namespace PHI1Paper.PairLandmarkFrames

open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Choice.FiniteGram PSDGram
open MaskAlgebra MaskPermutations ClusterHeights SourceCentering SourceEuclidean
open NormalizedCompletion SourceConeMetric ProperTreeCoordinates TreeRayPoints
open TreePairOrbits TreePairIncidence TreePairGramSource TreeRayCoordinateBridge
open ProjectiveGramClassification GlobalSourceIsometries

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

def pairPoint (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 3≤n)
    (i : PairIndex n) : ProjectiveTree n :=
  clusterPoint em (Nat.le_trans (by decide) hn)
    (pairIndex hn (pairAt i).1 (pairAt i).2 (ne_of_lt (pairAt_lt i)))

theorem pair_members_iff {n : ℕ} (i j : PairIndex n) :
    (Member (pairAt j).1 (pairMask (pairAt i).1 (pairAt i).2) ∧
     Member (pairAt j).2 (pairMask (pairAt i).1 (pairAt i).2)) ↔ j=i := by
  rw [member_pairMask_iff,member_pairMask_iff]
  constructor
  · rintro ⟨h1,h2⟩
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact False.elim ((ne_of_lt (pairAt_lt j)) (h1.trans h2.symm))
    · apply pairAt_injective
      exact Prod.ext h1 h2
    · have hlt := pairAt_lt j
      rw [h1,h2] at hlt
      exact False.elim (lt_asymm hlt (pairAt_lt i))
    · exact False.elim ((ne_of_lt (pairAt_lt j)) (h1.trans h2.symm))
  · intro h
    subst j
    exact ⟨Or.inl rfl,Or.inr rfl⟩

theorem pairPoint_coordinates (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 3≤n)
    (i j : PairIndex n) :
    upperCoordinates (pairPoint em hn i).val j=
      if j=i then 0 else natInverse (n.choose 2-1) := by
  change (clusterPoint em (Nat.le_trans (by decide) hn)
    (pairIndex hn (pairAt i).1 (pairAt i).2 (ne_of_lt (pairAt_lt i)))).val
      (pairAt j).1 (pairAt j).2=_
  rw [clusterPoint_matrix_entry,cluster_pairIndex,if_neg (ne_of_lt (pairAt_lt j)),
    denominator_pairMask (pairAt i).1 (pairAt i).2 (ne_of_lt (pairAt_lt i))]
  by_cases h : j=i
  · rw [if_pos ((pair_members_iff i j).mpr h),if_pos h]
  · rw [if_neg (fun he => h ((pair_members_iff i j).mp he)),if_neg h]

theorem finSum_constant (m : ℕ) (c : CutReal) :
    finSum (fun _ : Fin m => c)=(m : CutReal)*c := by
  induction m with
  | zero => exact (zero_mul c).symm
  | succ m ih =>
    change c+finSum (fun _ : Fin m => c)=_
    rw [ih,Nat.cast_succ]
    ring

theorem pair_count_sub_one_positive {n : ℕ} (hn : 3≤n) : 0<n.choose 2-1 := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have hab : a≠b := by intro h; have hh := congrArg Fin.val h; exact (by decide : (0:ℕ)≠1) hh
  have h := denominator_positive (pairMask_proper hn a b hab)
  rwa [denominator_pairMask a b hab] at h

def pairCoefficients {n : ℕ} (d : SourceCentering.Matrix CutReal n) : PairIndex n → CutReal :=
  fun i => finSum (upperCoordinates d)-((n.choose 2-1 : ℕ) : CutReal)*upperCoordinates d i

theorem pairCoefficients_sum {n : ℕ} (hn : 2≤n) (d : SourceCentering.Matrix CutReal n) :
    finSum (pairCoefficients d)=finSum (upperCoordinates d) := by
  have he : (n.choose 2 : CutReal)=((n.choose 2-1 : ℕ) : CutReal)+1 := by
    have hnat : n.choose 2=(n.choose 2-1)+1 := by have hp := Nat.choose_pos hn; omega
    calc
      _ = (((n.choose 2-1)+1 : ℕ) : CutReal) := congrArg (fun k : ℕ => (k:CutReal)) hnat
      _ = _ := by rw [Nat.cast_add,Nat.cast_one]
  unfold pairCoefficients
  have hl : ((upperPairs n).length : CutReal)=(n.choose 2 : CutReal) :=
    congrArg (fun k : ℕ => (k:CutReal)) (upperPairs_length n)
  rw [MaskAlgebra.finSum_sub,finSum_constant,hl,finSum_mul_left,he]
  ring

theorem dot_deleted {m : ℕ} (a : Fin m → CutReal) (j : Fin m) (c : CutReal) :
    dot a (fun i => if j=i then 0 else c)=(finSum a-a j)*c := by
  have he : (fun i => a i*(if j=i then 0 else c))=
      (fun i => a i*c-(if i=j then a j*c else 0)) := by
    funext i
    by_cases h : i=j
    · subst i
      rw [if_pos rfl,if_pos rfl,mul_zero,sub_self]
    · rw [if_neg (Ne.symm h),if_neg h,sub_zero]
  rw [IndexedCompletion.dot_eq_finSum,he,MaskAlgebra.finSum_sub,
    QuotientTreeEquivariance.finSum_single]
  rw [show (fun i => a i*c)=(fun i => c*a i) by funext i; exact mul_comm _ _,
    finSum_mul_left]
  ring

theorem pair_frame_reconstruction (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 3≤n)
    (d : SourceCentering.Matrix CutReal n) :
    combine (fun i => upperCoordinates (pairPoint em hn i).val) (pairCoefficients d)=
      upperCoordinates d := by
  funext j
  rw [combine_apply]
  have he : (fun i => upperCoordinates (pairPoint em hn i).val j)=
      (fun i => if j=i then 0 else natInverse (n.choose 2-1)) :=
    funext (fun i => pairPoint_coordinates em hn i j)
  rw [he,dot_deleted,pairCoefficients_sum (Nat.le_trans (by decide) hn)]
  change (finSum (upperCoordinates d)-
      (finSum (upperCoordinates d)-((n.choose 2-1 : ℕ) : CutReal)*upperCoordinates d j))*
      natInverse (n.choose 2-1)=upperCoordinates d j
  calc
    _ = (((n.choose 2-1 : ℕ) : CutReal)*natInverse (n.choose 2-1))*upperCoordinates d j := by ring
    _ = _ := by rw [natInverse_cancel (pair_count_sub_one_positive hn),one_mul]

theorem upper_sum_eq_mass {n : ℕ} (d : SourceCentering.Matrix CutReal n)
    (hd : ∀ i, d i i=0) (hs : ∀ i j, d i j=d j i) :
    finSum (upperCoordinates d)=mass d := by
  have hequi : upperCoordinates (equi (n:=n) (1:CutReal))=(fun _ => 1) := by
    funext i
    exact if_neg (ne_of_lt (pairAt_lt i))
  have hdot : matDot d (equi 1)=matSum d := by
    apply congrArg matSum
    funext i j
    change d i j*(if i=j then 0 else 1)=d i j
    by_cases h : i=j
    · subst j
      rw [if_pos rfl,hd,mul_zero]
    · rw [if_neg h,mul_one]
  have heq : ∀ i j : Fin n, equi (1:CutReal) i j=equi 1 j i := by
    intro i j
    unfold equi
    by_cases h : i=j
    · subst j; rfl
    · rw [if_neg h,if_neg (Ne.symm h)]
  have h := matDot_upperCoordinates d (equi 1) hd hs heq
  rw [hdot,hequi,IndexedCompletion.dot_eq_finSum] at h
  simp only [mul_one] at h
  unfold mass
  rw [h,← mul_assoc,inverse_two,one_mul]

theorem projective_pairCoefficients_sum {n : ℕ} (hn : 2≤n) (x : ProjectiveTree n) :
    finSum (pairCoefficients x.val)=1 := by
  rw [pairCoefficients_sum hn,upper_sum_eq_mass x.val x.property.1.1 x.property.1.2.1]
  exact (mass_eq_one_iff_projectiveSlice x.val).mpr x.property.2

/-- Finite landmark distances transport a specified linear formula. -/
theorem transfer_combination (em : ∀ P : Prop, P ∨ ¬P) {m q r : ℕ}
    (v : Fin m → Fin q → CutReal) (w : Fin m → Fin r → CutReal)
    (x : Fin q → CutReal) (y : Fin r → CutReal) (a : Fin m → CutReal)
    (hGram : ∀ i j, gram v i j=gram w i j)
    (hnorm : dot x x=dot y y)
    (hcross : ∀ i, dot x (v i)=dot y (w i))
    (hy : combine w a=y) : x=combine v a := by
  apply supported_landmark_rigidity em v a x
  · rw [hnorm,← hy]
    exact (gram_preserves_combinations v w hGram a a).symm
  · intro i _
    rw [hcross,← hy,dot_combine_left,dot_combine_left]
    apply congrArg (dot a)
    funext j
    exact (hGram j i).symm

theorem combine_subtract_constant {m q : ℕ} (v : Fin m → Fin q → CutReal)
    (c : Fin q → CutReal) (a : Fin m → CutReal) :
    combine (fun i => v i-c) a=combine v a-(finSum a) • c := by
  induction m with
  | zero => funext j; change 0=0-0*c j; ring
  | succ m ih =>
    funext j
    change a 0*(v 0 j-c j)+combine (fun i => v i.succ-c) (fun i => a i.succ) j=
      (a 0*v 0 j+combine (fun i => v i.succ) (fun i => a i.succ) j)-
      (a 0+finSum (fun i => a i.succ))*c j
    rw [ih]
    change a 0*(v 0 j-c j)+
      (combine (fun i => v i.succ) (fun i => a i.succ) j-finSum (fun i => a i.succ)*c j)=_
    ring

end PHI1Paper.PairLandmarkFrames
