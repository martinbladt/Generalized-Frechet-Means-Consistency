module

public import PHI1Paper.RationalTreeCompletion

@[expose] public section

/-! # The complete rational overlap formula

The joint acceptance probability is computed for arbitrary cluster pairs,
including incompatible pairs. This is the displayed closed formula in the
positive-definite-completion proof, derived from the actual finite atom law.
-/
namespace PHI1Paper.RationalTreeJointFormula
open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra TreeAtoms RationalTreeCompletion
set_option autoImplicit false
local notation "Q" => ConstructiveRational
local instance (priority := 2500) : IsOrderedRing Q := explicitOrderedRing
local instance (priority := 2500) : Nontrivial Q :=
  (inferInstance : IsStrictOrderedRing Q).toNontrivial
local instance (priority := 2500) : Inv Q :=
  (inferInstance : Field Q).toDivisionRing.toDivInvMonoid.toInv
local instance (priority := 3000) : DivisionCommMonoid Q := explicitDivisionCommMonoid
local instance (priority := 3000) : NoZeroDivisors Q := explicitNoZeroDivisors

def intersection {n : ℕ} (A B : Mask n) : Mask n :=
  fromBits (fun i => bit A i && bit B i)

theorem bit_intersection {n : ℕ} (A B : Mask n) (i : Fin n) :
    bit (intersection A B) i=true ↔ bit A i=true ∧ bit B i=true := by
  rw [intersection,bit_fromBits,Bool.and_eq_true]

theorem below_intersection {n : ℕ} (U A B : Mask n) :
    Below U (intersection A B) ↔ Below U A ∧ Below U B := by
  constructor
  · intro h
    exact ⟨(below_iff_bits _ _).mpr (fun i hi =>
      ((bit_intersection A B i).mp ((below_iff_bits _ _).mp h i hi)).1),
      (below_iff_bits _ _).mpr (fun i hi =>
      ((bit_intersection A B i).mp ((below_iff_bits _ _).mp h i hi)).2)⟩
  · rintro ⟨ha,hb⟩
    exact (below_iff_bits _ _).mpr (fun i hi => (bit_intersection A B i).mpr
      ⟨(below_iff_bits _ _).mp ha i hi,(below_iff_bits _ _).mp hb i hi⟩)

theorem intersection_card_le_min {n : ℕ} (A B : Mask n) :
    card (intersection A B)≤min (card A) (card B) := by
  have h := (below_intersection (intersection A B) A B).mp (below_refl _)
  exact le_min (card_mono h.1) (card_mono h.2)

theorem principal_joint_iff {n : ℕ} (A B U : Mask n) (i : Fin n) :
    (Accepts A (principal i U) ∧ Accepts B (principal i U)) ↔
      Accepts (intersection A B) (principal i U) := by
  change ((bit A i=true ∧ Below U A) ∧ (bit B i=true ∧ Below U B)) ↔
    (bit (intersection A B) i=true ∧ Below U (intersection A B))
  rw [bit_intersection,below_intersection]
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩,
    fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩

theorem threshold_joint_iff {n : ℕ} (A B : Mask n) (i k : Fin n) :
    (Accepts A (threshold i k) ∧ Accepts B (threshold i k)) ↔
      bit (intersection A B) i=true ∧ k.val<min (card A) (card B) := by
  change ((bit A i=true ∧ k.val<card A) ∧ (bit B i=true ∧ k.val<card B)) ↔ _
  rw [bit_intersection,lt_min_iff]
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩,
    fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩

theorem joint_accepts_root {n : ℕ} (A B : Mask n) (ω : Atom n)
    (h : Accepts A ω ∧ Accepts B ω) : bit (intersection A B) ω.1=true := by
  apply (bit_intersection A B ω.1).mpr
  rcases ω with ⟨i,U|k⟩ <;> exact ⟨h.1.1,h.2.1⟩

theorem jointMarginal_zero {n : ℕ} (A B : Mask n)
    (ht : card (intersection A B)=0) : (jointMarginal A B : Q)=0 := by
  unfold jointMarginal
  apply Eq.trans _ (atomSum_zero n)
  apply congrArg atomSum
  funext ω
  apply if_neg
  intro h
  have hc := card_erase_add_one (intersection A B) ω.1 (joint_accepts_root A B ω h)
  omega

theorem rooted_jointMarginal {n : ℕ} (A B : Mask n)
    (ht : 0<card (intersection A B)) (i : Fin n) :
    sum (fun U => if Accepts A (principal i U) ∧ Accepts B (principal i U)
      then (weight (principal i U) : Q) else 0)+
      finSum (fun k => if Accepts A (threshold i k) ∧ Accepts B (threshold i k)
      then (weight (threshold i k) : Q) else 0)=
    (if bit (intersection A B) i=true then (1 : Q) else 0)*
      (((min (card A) (card B)-1 : ℕ) : Q)*(2 : Q)^(n-1)-
        ((2 : Q)^(min (card A) (card B)-1)-(2 : Q)^(card (intersection A B)-1))) := by
  by_cases hi : bit (intersection A B) i=true
  · have hp : sum (fun U => if Accepts A (principal i U) ∧ Accepts B (principal i U)
        then (weight (principal i U) : Q) else 0)=(2 : Q)^(card (intersection A B)-1)-1 := by
      have he : (fun U => if Accepts A (principal i U) ∧ Accepts B (principal i U)
          then (weight (principal i U) : Q) else 0)=
          (fun U => if Accepts (intersection A B) (principal i U)
          then (weight (principal i U) : Q) else 0) := by
        funext U
        exact if_congr (principal_joint_iff A B U i) rfl rfl
      rw [he,principal_marginal (intersection A B) i hi]
    have hth : finSum (fun k => if Accepts A (threshold i k) ∧ Accepts B (threshold i k)
        then (weight (threshold i k) : Q) else 0)=
        ((min (card A) (card B)-1 : ℕ) : Q)*(2 : Q)^(n-1)-
          ((2 : Q)^(min (card A) (card B)-1)-1) := by
      have he : (fun k => if Accepts A (threshold i k) ∧ Accepts B (threshold i k)
          then (weight (threshold i k) : Q) else 0)=
          (fun k => if k.val<min (card A) (card B)
          then (weight (threshold i k) : Q) else 0) := by
        funext k
        exact if_congr ((threshold_joint_iff A B i k).trans (and_iff_right hi)) rfl rfl
      rw [he,threshold_prefix i (min (card A) (card B))
        ((min_le_left _ _).trans (card_le A))
        (lt_of_lt_of_le ht (intersection_card_le_min A B))]
    rw [hp,hth,if_pos hi,one_mul]
    ring
  · have hp : sum (fun U => if Accepts A (principal i U) ∧ Accepts B (principal i U)
        then (weight (principal i U) : Q) else 0)=0 := by
      apply sum_eq_zero
      intro U
      exact if_neg (fun h => hi (joint_accepts_root A B (principal i U) h))
    have hth : finSum (fun k => if Accepts A (threshold i k) ∧ Accepts B (threshold i k)
        then (weight (threshold i k) : Q) else 0)=0 := by
      apply finSum_eq_zero
      intro k
      exact if_neg (fun h => hi (joint_accepts_root A B (threshold i k) h))
    rw [hp,hth,if_neg hi,zero_mul,zero_add]

theorem jointMarginal_formula {n : ℕ} (A B : Mask n)
    (ht : 0<card (intersection A B)) :
    (jointMarginal A B : Q)=(card (intersection A B) : Q)*
      (((min (card A) (card B)-1 : ℕ) : Q)*(2 : Q)^(n-1)-
        ((2 : Q)^(min (card A) (card B)-1)-(2 : Q)^(card (intersection A B)-1))) := by
  unfold jointMarginal atomSum
  rw [show (fun i => sum (fun U => if Accepts A (principal i U) ∧ Accepts B (principal i U)
      then (weight (principal i U) : Q) else 0)+
      finSum (fun k => if Accepts A (threshold i k) ∧ Accepts B (threshold i k)
      then (weight (threshold i k) : Q) else 0))=
      (fun i => (if bit (intersection A B) i=true then (1 : Q) else 0)*
      (((min (card A) (card B)-1 : ℕ) : Q)*(2 : Q)^(n-1)-
        ((2 : Q)^(min (card A) (card B)-1)-(2 : Q)^(card (intersection A B)-1))))
      from funext (rooted_jointMarginal A B ht)]
  rw [finSum_mul_right,finSum_bit]

def jointClosedForm {n : ℕ} (A B : Mask n) : Q :=
  if card (intersection A B)=0 then 0 else
    (card (intersection A B) : Q)*(n : Q)⁻¹*
      (((min (card A) (card B)-1 : ℕ) : Q)*((n-1 : ℕ) : Q)⁻¹-
      epsilon n*((2 : Q)^(min (card A) (card B)-1)-(2 : Q)^(card (intersection A B)-1)))

theorem joint_polynomial (iN iM iP t q P r s : Q) (hP : iP*P=1) :
    (iP*(iM*iN))*(t*(q*P-(r-s)))=
      t*iN*(q*iM-iP*iM*(r-s)) := by
  calc
    _ = t*iN*(q*iM*(iP*P)-iP*iM*(r-s)) := by ring
    _ = _ := by rw [hP,mul_one]

/-- The exact rational formula depends only on the two cardinalities and
the intersection cardinality, for every pair of actual Boolean clusters. -/
theorem jointProbability_closed_formula {n : ℕ} (hn : 2≤n) (A B : Mask n) :
    jointProbability A B=jointClosedForm A B := by
  rw [jointProbability_eq_jointMarginal]
  by_cases ht : card (intersection A B)=0
  · rw [jointMarginal_zero A B ht,mul_zero,jointClosedForm,if_pos ht]
  · have hp : 0<card (intersection A B) := Nat.pos_of_ne_zero ht
    rw [jointMarginal_formula A B hp,jointClosedForm,if_neg ht,total_eq_root_factor]
    have hP : (2 : Q)^(n-1)≠0 := pow_ne_zero _ (by decide)
    unfold epsilon
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,inverse_product_explicit]
    exact joint_polynomial _ _ _ _ _ _ _ _ (inv_mul_cancel₀ hP)

end PHI1Paper.RationalTreeJointFormula
