module
public import PHI1Paper.TreePairOrbits
public import Lee.ExteriorAlgebra
@[expose] public section

namespace PHI1Paper.Crossing
open PHI1ACFree MaskAlgebra MaskPermutations ClusterHeights
open PHI1Paper.FinitePartialPermutation Lee.ChoiceFree.Exterior
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {n : ℕ} {A B C D : Mask n}


/-- The four Boolean regions of an ordered pair of clusters. -/
def region (A B : Mask n) (u v : Bool) : Mask n :=
  fromBits (fun i => (bit A i == u) && (bit B i == v))

def sizeOfRegion (A B : Mask n) (u v : Bool) := card (region A B u v)

theorem region_bit (A B : Mask n) (u v : Bool) (i : Fin n) :
    bit (region A B u v) i=true ↔ bit A i=u ∧ bit B i=v := by
  rw [region,bit_fromBits,Bool.and_eq_true,beq_iff_eq,beq_iff_eq]

theorem region_step (a b : Bool) (A B : Mask n) (u v : Bool) :
    sizeOfRegion (n:=n+1) (a,A) (b,B) u v =
      (if ((a==u) && (b==v)) then 1 else 0)+sizeOfRegion A B u v := rfl

theorem region_invariant (σ : Equiv.Perm (Fin n)) (A B : Mask n) (u v : Bool) :
    sizeOfRegion (relabel σ A) (relabel σ B) u v=sizeOfRegion A B u v := by
  have t : region (relabel σ A) (relabel σ B) u v=relabel σ (region A B u v) := by
    apply ext_bits
    intro i
    rw [bit_relabel,region,region,bit_fromBits,bit_fromBits,bit_relabel,bit_relabel]
  rw [sizeOfRegion,t,card_relabel]
  rfl

theorem region_symm (A B : Mask n) (u v : Bool) : sizeOfRegion B A v u=sizeOfRegion A B u v := by
  apply congrArg card
  apply ext_bits
  intro i
  rw [region,region,bit_fromBits,bit_fromBits,Bool.and_comm]

theorem align {a : Bool} (A C : Mask n) (σ : Equiv.Perm (Fin n)) (h : relabel σ A=C) :
    relabel (extendTail σ) (n:=n+1) (a,A)=(a,C) := by
  subst C
  apply ext_bits
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    rw [bit_relabel]
    exact (bit_relabel σ A i).symm

/-- Move a leaf of the required colour to the first place, then
recurse on the remaining leaves. -/
theorem match_regions (h : ∀ u v, sizeOfRegion A B u v=sizeOfRegion C D u v) :
    ∃ σ : Equiv.Perm (Fin n), relabel σ A=C ∧ relabel σ B=D := by
  induction n with
  | zero =>
    exact ⟨Equiv.refl _,ext_bits (fun i => Fin.elim0 i),ext_bits (fun i => Fin.elim0 i)⟩
  | succ n ih =>
    obtain ⟨a,A⟩ := A
    obtain ⟨b,B⟩ := B
    have pos : 0<card (region C D a b) := by
      change 0<sizeOfRegion C D a b
      rw [←h a b,region_step]
      cases a <;> cases b <;> apply Nat.add_pos_left <;> exact Nat.zero_lt_one
    obtain ⟨i,hi⟩ := exists_bit_of_card_pos _ pos
    obtain ⟨ci,di⟩ := (region_bit C D a b i).mp hi
    let τ := swap i (0 : Fin (n+1))
    have step (M : Mask (n+1)) (v : Bool) (hm : bit M i=v) :
        ∃ N : Mask n, relabel τ M=(v,N) := by
      have e := bit_relabel_apply τ M i
      rw [show τ i=0 from swap_left _ _,hm] at e
      exact ⟨(relabel τ M).2,Prod.ext e rfl⟩
    obtain ⟨U,hu⟩ := step C a ci
    obtain ⟨V,hv⟩ := step D b di
    have g (u v : Bool) : sizeOfRegion A B u v=sizeOfRegion U V u v := by
      have m := (h u v).trans (region_invariant τ C D u v).symm
      rw [hu,hv,region_step,region_step] at m
      exact Nat.add_left_cancel m
    obtain ⟨σ,s,t⟩ := ih g
    refine ⟨(extendTail σ).trans τ.symm,?_,?_⟩
    · rw [relabel_composition,align _ _ σ s,←hu,relabel_inverse]
    rw [relabel_composition,align _ _ σ t,←hv,relabel_inverse]

theorem regions_split (A B : Mask n) :
    sizeOfRegion A B true false + sizeOfRegion A B true true=card A ∧
    sizeOfRegion A B false true + sizeOfRegion A B true true=card B ∧
    sizeOfRegion A B true false + sizeOfRegion A B false true +
      sizeOfRegion A B true true + sizeOfRegion A B false false=n := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,A⟩ := A
    obtain ⟨b,B⟩ := B
    obtain ⟨h,i,j⟩ := ih A B
    cases a <;> cases b
    · change (0+sizeOfRegion A B true false)+(0+sizeOfRegion A B true true)=0+card A ∧
        (0+sizeOfRegion A B false true)+(0+sizeOfRegion A B true true)=0+card B ∧
        (0+sizeOfRegion A B true false)+(0+sizeOfRegion A B false true)+(0+sizeOfRegion A B true true)+(1+sizeOfRegion A B false false)=n+1
      refine ⟨?_,?_,?_⟩ <;> omega
    · change (0+sizeOfRegion A B true false)+(0+sizeOfRegion A B true true)=0+card A ∧
        (1+sizeOfRegion A B false true)+(0+sizeOfRegion A B true true)=1+card B ∧
        (0+sizeOfRegion A B true false)+(1+sizeOfRegion A B false true)+(0+sizeOfRegion A B true true)+(0+sizeOfRegion A B false false)=n+1
      refine ⟨?_,?_,?_⟩ <;> omega
    · change (1+sizeOfRegion A B true false)+(0+sizeOfRegion A B true true)=1+card A ∧
        (0+sizeOfRegion A B false true)+(0+sizeOfRegion A B true true)=0+card B ∧
        (1+sizeOfRegion A B true false)+(0+sizeOfRegion A B false true)+(0+sizeOfRegion A B true true)+(0+sizeOfRegion A B false false)=n+1
      refine ⟨?_,?_,?_⟩ <;> omega
    · change (0+sizeOfRegion A B true false)+(1+sizeOfRegion A B true true)=1+card A ∧
        (0+sizeOfRegion A B false true)+(1+sizeOfRegion A B true true)=1+card B ∧
        (0+sizeOfRegion A B true false)+(0+sizeOfRegion A B false true)+(1+sizeOfRegion A B true true)+(0+sizeOfRegion A B false false)=n+1
      refine ⟨?_,?_,?_⟩ <;> omega


theorem positive_iff (A B : Mask n) (u v : Bool) : 0<sizeOfRegion A B u v ↔
    ∃ i, bit A i=u ∧ bit B i=v := by
  constructor
  · intro h
    obtain ⟨i,e⟩ := exists_bit_of_card_pos _ h
    exact ⟨i,(region_bit A B u v i).mp e⟩
  rintro ⟨i,e⟩
  exact card_pos_of_member (A:=region A B u v) (i:=i) ((region_bit _ _ _ _ _).mpr e)

theorem exclusive (A B : Mask n) : ¬Below A B ↔ 0<sizeOfRegion A B true false := by
  rw [positive_iff,below_iff_bits]
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos (sizeOfRegion A B true false) with t|t
    · refine (h ?_).elim
      intro i hi
      cases hb : bit B i with
      | true => rfl
      | false =>
        have g := (positive_iff A B true false).mpr ⟨i,hi,hb⟩
        omega
    exact (positive_iff _ _ _ _).mp t
  rintro ⟨i,x,y⟩ k
  exact Bool.false_ne_true (y.symm.trans (k i x))

theorem crossing_iff (A B : Mask n) : ¬Compat A B ↔
    0<sizeOfRegion A B true false ∧ 0<sizeOfRegion A B false true ∧
    0<sizeOfRegion A B true true := by
  have h : ¬ClusterHeights.Disjoint A B ↔ 0<sizeOfRegion A B true true := by
    constructor
    · intro t
      rcases Nat.eq_zero_or_pos (sizeOfRegion A B true true) with z|z
      · exact (t (fun i a b => (Nat.ne_of_gt ((positive_iff _ _ _ _).mpr ⟨i,a,b⟩)) z)).elim
      exact z
    intro t k
    obtain ⟨i,a,b⟩ := (positive_iff _ _ _ _).mp t
    exact k i a b
  rw [←h,←exclusive,←region_symm A B false true,←exclusive]
  exact ⟨fun no => ⟨fun e => no (.inr (.inl e)),fun e => no (.inr (.inr e)),fun e => no (.inl e)⟩,
    fun ⟨i,j,k⟩ e => e.elim k (fun f => f.elim i j)⟩

end PHI1Paper.Crossing
