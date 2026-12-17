module
public import Lee.LocalCoordinates
public import Mathlib.Topology.Algebra.Module.Equiv
set_option autoImplicit false
set_option Elab.async false

/-! Part 80: Lee.LinearAlgebra.ChoiceFreeMatrixInverse
Source SHA256: cef3f150e90d6f9db5e58501b3e30db0dbc5b8e2f87caf93f79e128e3075befd
-/
section LeeChoiceFreePart80




/-!
# Explicit Cramer inverses without choosing solutions

The independently defined signed determinant and actual finite coordinate
sums give Cramer's formula. The resulting matrix is an actual two-sided
inverse when the determinant is nonzero. Both one-sided inverse criteria,
uniqueness, and a native linear equivalence are proved from these formulas.
No native determinant, selected basis, or chosen solution is used.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Exterior

open Function

variable {R : Type*} [Field R] [CharZero R]

local instance cramerDirectInv : Inv R := DivisionRing.toDivInvMonoid.toInv

omit [CharZero R] in
/-- The determinant of the explicitly defined identity matrix is one. -/
theorem signedDeterminant_identityMatrix (n : Nat) :
    signedDeterminant (identityMatrix (R := R) n) = 1 :=
  compoundMatrix_identity_self (fullIndex n)

/-- Evaluating the determinant on the standard frame with one vector replaced
extracts the corresponding coordinate. -/
theorem determinantAlternating_update_standard {n : Nat} (i : Fin n) (v : Fin n → R) :
    determinantAlternating n (update (FiniteCoordinates.standard (R := R)) i v) = v i := by
  have h := FiniteCoordinates.multilinear_update_coordinateSum
    (determinantAlternating (R := R) n).toMultilinearMap
    (FiniteCoordinates.standard (R := R)) i (FiniteCoordinates.standard (R := R)) v
  rw [FiniteCoordinates.coordinateSum_standard] at h
  change determinantAlternating n (update (FiniteCoordinates.standard (R := R)) i v) =
    ((List.finRange n).map fun j => v j * determinantAlternating n
      (update (FiniteCoordinates.standard (R := R)) i (FiniteCoordinates.standard j))).sum at h
  rw [h]
  rw [FiniteCoordinates.sum_map_single (List.finRange n) (Lee.ChoiceFree.Permutations.finRangeDistinct n)
    i (List.mem_finRange i) _ (by
      intro j _ hji
      have hz : determinantAlternating n
          (update (FiniteCoordinates.standard (R := R)) i (FiniteCoordinates.standard j)) = 0 := by
        apply (determinantAlternating n).map_eq_zero_of_eq' _ i j
        · rw [update_self, update_of_ne hji]
        · exact Ne.symm hji
      rw [hz, mul_zero])]
  rw [Alternation.update_same, determinantAlternating_standard, mul_one]

/-- Cramer's identity for the actual matrix action, without assuming invertibility. -/
theorem signedDeterminant_replaceColumn_matrixLinear {n : Nat}
    (A : Fin n → Fin n → R) (i : Fin n) (v : Fin n → R) :
    signedDeterminant (replaceColumn A i (matrixLinear A v)) = signedDeterminant A * v i := by
  have h := congrArg (fun a : (Fin n → R) [⋀^Fin n]→ₗ[R] R =>
    a (update (FiniteCoordinates.standard (R := R)) i v))
    (pullback_determinantAlternating_matrixLinear A)
  change determinantAlternating n
      (fun j => matrixLinear A (update (FiniteCoordinates.standard (R := R)) i v j)) =
    signedDeterminant A * determinantAlternating n
      (update (FiniteCoordinates.standard (R := R)) i v) at h
  rw [determinantAlternating_update_standard] at h
  have he : (fun j => matrixLinear A (update (FiniteCoordinates.standard (R := R)) i v j)) =
      update (fun j k => A k j) i (matrixLinear A v) := by
    funext j
    by_cases hji : j = i
    · subst j
      rw [update_self, update_self]
    · rw [update_of_ne hji, update_of_ne hji, matrixLinear_column]
  rw [he, determinantAlternating_apply] at h
  exact h

/-- Replacing a fixed column makes the determinant an actual linear covector. -/
def determinantColumnLinear {n : Nat} (A : Fin n → Fin n → R) (i : Fin n) :
    (Fin n → R) →ₗ[R] R where
  toFun v := signedDeterminant (replaceColumn A i v)
  map_add' v w := signedDeterminant_column_add A i v w
  map_smul' c v := signedDeterminant_column_smul A i c v

@[simp] theorem determinantColumnLinear_apply {n : Nat}
    (A : Fin n → Fin n → R) (i : Fin n) (v : Fin n → R) :
    determinantColumnLinear A i v = signedDeterminant (replaceColumn A i v) := rfl

/-- Literal finite coordinate expansion in a replaced column. -/
theorem signedDeterminant_replaceColumn_expansion {n : Nat}
    (A : Fin n → Fin n → R) (i : Fin n) (v : Fin n → R) :
    signedDeterminant (replaceColumn A i v) =
      ((List.finRange n).map fun j =>
        v j * signedDeterminant (replaceColumn A i (FiniteCoordinates.standard j))).sum := by
  have h := FiniteCoordinates.linear_map_list_sum (determinantColumnLinear A i)
    (List.finRange n) (fun j => v j • FiniteCoordinates.standard (R := R) j)
  change determinantColumnLinear A i
      (FiniteCoordinates.coordinateSum (FiniteCoordinates.standard (R := R)) v) = _ at h
  rw [FiniteCoordinates.coordinateSum_standard] at h
  simpa only [LinearMap.map_smul, determinantColumnLinear_apply, smul_eq_mul] using h

/-- The explicit Cramer matrix. It is defined for every matrix; nonzero
determinant is needed only for its inverse laws. -/
def cramerMatrix {n : Nat} (A : Fin n → Fin n → R) : Fin n → Fin n → R :=
  fun i j => (signedDeterminant A)⁻¹ *
    signedDeterminant (replaceColumn A i (FiniteCoordinates.standard j))

omit [CharZero R] in
@[simp] theorem cramerMatrix_apply {n : Nat} (A : Fin n → Fin n → R) (i j : Fin n) :
    cramerMatrix A i j = (signedDeterminant A)⁻¹ *
      signedDeterminant (replaceColumn A i (FiniteCoordinates.standard j)) := rfl

/-- The actual action of the Cramer matrix is the determinant quotient. -/
theorem matrixLinear_cramerMatrix_apply {n : Nat} (A : Fin n → Fin n → R)
    (v : Fin n → R) (i : Fin n) :
    matrixLinear (cramerMatrix A) v i =
      (signedDeterminant A)⁻¹ * signedDeterminant (replaceColumn A i v) := by
  rw [matrixLinear_apply, signedDeterminant_replaceColumn_expansion]
  have he : (List.finRange n).map (fun j => cramerMatrix A i j * v j) =
      (List.finRange n).map (fun j => (signedDeterminant A)⁻¹ *
        (v j * signedDeterminant (replaceColumn A i (FiniteCoordinates.standard j)))) := by
    apply List.map_congr_left
    intro j _
    rw [cramerMatrix_apply, mul_assoc, mul_comm (signedDeterminant
      (replaceColumn A i (FiniteCoordinates.standard j))) (v j)]
  rw [he]
  exact Symmetrization.list_sum_smul (List.finRange n) (signedDeterminant A)⁻¹
    (fun j => v j * signedDeterminant (replaceColumn A i (FiniteCoordinates.standard j)))

/-- Cramer's formula gives a left inverse of the actual matrix action. -/
theorem cramerMatrix_left_action {n : Nat} (A : Fin n → Fin n → R)
    (hA : signedDeterminant A ≠ 0) (v : Fin n → R) :
    matrixLinear (cramerMatrix A) (matrixLinear A v) = v := by
  funext i
  rw [matrixLinear_cramerMatrix_apply, signedDeterminant_replaceColumn_matrixLinear,
    ← mul_assoc, inv_mul_cancel₀ hA, one_mul]

/-- A nonzero explicit determinant gives injectivity, with a constructed left inverse. -/
theorem matrixLinear_injective_of_det_ne_zero {n : Nat} (A : Fin n → Fin n → R)
    (hA : signedDeterminant A ≠ 0) : Function.Injective (matrixLinear A) := by
  intro v w h
  calc
    v = matrixLinear (cramerMatrix A) (matrixLinear A v) := (cramerMatrix_left_action A hA v).symm
    _ = matrixLinear (cramerMatrix A) (matrixLinear A w) := congrArg (matrixLinear (cramerMatrix A)) h
    _ = w := cramerMatrix_left_action A hA w

/-- The literal left matrix-inverse equation. -/
theorem cramerMatrix_left_inverse {n : Nat} (A : Fin n → Fin n → R)
    (hA : signedDeterminant A ≠ 0) :
    matrixProduct (cramerMatrix A) A = identityMatrix n := by
  funext i j
  have h := congrFun (cramerMatrix_left_action A hA (FiniteCoordinates.standard j)) i
  rw [matrixLinear_column] at h
  exact h

/-- A supplied right inverse forces the explicit determinant to be nonzero. -/
theorem signedDeterminant_ne_zero_of_right_inverse {n : Nat}
    (A B : Fin n → Fin n → R) (hAB : matrixProduct A B = identityMatrix n) :
    signedDeterminant A ≠ 0 := by
  have h := signedDeterminant_matrixProduct A B
  rw [hAB, signedDeterminant_identityMatrix] at h
  intro hz
  rw [hz, zero_mul] at h
  exact one_ne_zero h

/-- A supplied left inverse also forces the explicit determinant to be nonzero. -/
theorem signedDeterminant_ne_zero_of_left_inverse {n : Nat}
    (A B : Fin n → Fin n → R) (hBA : matrixProduct B A = identityMatrix n) :
    signedDeterminant A ≠ 0 := by
  have h := signedDeterminant_matrixProduct B A
  rw [hBA, signedDeterminant_identityMatrix] at h
  intro hz
  rw [hz, mul_zero] at h
  exact one_ne_zero h

theorem signedDeterminant_cramerMatrix_ne_zero {n : Nat}
    (A : Fin n → Fin n → R) (hA : signedDeterminant A ≠ 0) :
    signedDeterminant (cramerMatrix A) ≠ 0 :=
  signedDeterminant_ne_zero_of_right_inverse (cramerMatrix A) A (cramerMatrix_left_inverse A hA)

/-- The same constructed matrix is a right inverse of the action. -/
theorem cramerMatrix_right_action {n : Nat} (A : Fin n → Fin n → R)
    (hA : signedDeterminant A ≠ 0) (v : Fin n → R) :
    matrixLinear A (matrixLinear (cramerMatrix A) v) = v := by
  apply matrixLinear_injective_of_det_ne_zero (cramerMatrix A)
    (signedDeterminant_cramerMatrix_ne_zero A hA)
  exact cramerMatrix_left_action A hA (matrixLinear (cramerMatrix A) v)

/-- The literal right matrix-inverse equation. -/
theorem cramerMatrix_right_inverse {n : Nat} (A : Fin n → Fin n → R)
    (hA : signedDeterminant A ≠ 0) :
    matrixProduct A (cramerMatrix A) = identityMatrix n := by
  funext i j
  have h := congrFun (cramerMatrix_right_action A hA (FiniteCoordinates.standard j)) i
  rw [matrixLinear_column] at h
  exact h

/-- An actual linear equivalence with the explicitly defined Cramer inverse. -/
def matrixEquivOfDetNeZero {n : Nat} (A : Fin n → Fin n → R)
    (hA : signedDeterminant A ≠ 0) : (Fin n → R) ≃ₗ[R] (Fin n → R) where
  toLinearMap := matrixLinear A
  invFun := matrixLinear (cramerMatrix A)
  left_inv := cramerMatrix_left_action A hA
  right_inv := cramerMatrix_right_action A hA

@[simp] theorem matrixEquivOfDetNeZero_apply {n : Nat} (A : Fin n → Fin n → R)
    (hA : signedDeterminant A ≠ 0) (v : Fin n → R) :
    matrixEquivOfDetNeZero A hA v = matrixLinear A v := rfl

@[simp] theorem matrixEquivOfDetNeZero_symm_apply {n : Nat} (A : Fin n → Fin n → R)
    (hA : signedDeterminant A ≠ 0) (v : Fin n → R) :
    (matrixEquivOfDetNeZero A hA).symm v = matrixLinear (cramerMatrix A) v := rfl

/-- Every supplied right inverse equals the constructed Cramer matrix. -/
theorem rightInverse_eq_cramerMatrix {n : Nat}
    (A B : Fin n → Fin n → R) (hAB : matrixProduct A B = identityMatrix n) :
    B = cramerMatrix A := by
  have hA := signedDeterminant_ne_zero_of_right_inverse A B hAB
  funext i j
  have h := congrFun (cramerMatrix_left_action A hA (fun k => B k j)) i
  have he : matrixLinear A (fun k => B k j) = FiniteCoordinates.standard j := by
    funext k
    exact congrFun (congrFun hAB k) j
  rw [he, matrixLinear_column] at h
  exact h.symm

/-- Taking the explicit inverse twice recovers the original matrix. -/
theorem cramerMatrix_involutive {n : Nat} (A : Fin n → Fin n → R)
    (hA : signedDeterminant A ≠ 0) : cramerMatrix (cramerMatrix A) = A :=
  (rightInverse_eq_cramerMatrix (cramerMatrix A) A (cramerMatrix_left_inverse A hA)).symm

/-- Every supplied left inverse also equals the explicit Cramer matrix. -/
theorem leftInverse_eq_cramerMatrix {n : Nat}
    (A B : Fin n → Fin n → R) (hBA : matrixProduct B A = identityMatrix n) :
    B = cramerMatrix A := by
  have hB := signedDeterminant_ne_zero_of_right_inverse B A hBA
  have h := rightInverse_eq_cramerMatrix B A hBA
  rw [h, cramerMatrix_involutive B hB]

/-- The determinant of the explicit inverse is the reciprocal determinant. -/
theorem signedDeterminant_cramerMatrix {n : Nat}
    (A : Fin n → Fin n → R) (hA : signedDeterminant A ≠ 0) :
    signedDeterminant (cramerMatrix A) = (signedDeterminant A)⁻¹ := by
  have h := signedDeterminant_matrixProduct (cramerMatrix A) A
  rw [cramerMatrix_left_inverse A hA, signedDeterminant_identityMatrix] at h
  calc
    signedDeterminant (cramerMatrix A) = signedDeterminant (cramerMatrix A) * 1 := (mul_one _).symm
    _ = signedDeterminant (cramerMatrix A) * (signedDeterminant A * (signedDeterminant A)⁻¹) := by
      rw [mul_inv_cancel₀ hA]
    _ = (signedDeterminant (cramerMatrix A) * signedDeterminant A) * (signedDeterminant A)⁻¹ :=
      (mul_assoc _ _ _).symm
    _ = (signedDeterminant A)⁻¹ := by rw [← h, one_mul]

/-- Nonzero determinant is equivalent to existence of a right inverse, with
an explicit inverse supplied by the forward proof. -/
theorem signedDeterminant_ne_zero_iff_exists_right_inverse {n : Nat}
    (A : Fin n → Fin n → R) :
    signedDeterminant A ≠ 0 ↔ ∃ B, matrixProduct A B = identityMatrix n :=
  ⟨fun hA => ⟨cramerMatrix A, cramerMatrix_right_inverse A hA⟩,
    fun ⟨B, hAB⟩ => signedDeterminant_ne_zero_of_right_inverse A B hAB⟩

/-- The corresponding left-inverse existence criterion. -/
theorem signedDeterminant_ne_zero_iff_exists_left_inverse {n : Nat}
    (A : Fin n → Fin n → R) :
    signedDeterminant A ≠ 0 ↔ ∃ B, matrixProduct B A = identityMatrix n :=
  ⟨fun hA => ⟨cramerMatrix A, cramerMatrix_left_inverse A hA⟩,
    fun ⟨B, hBA⟩ => signedDeterminant_ne_zero_of_left_inverse A B hBA⟩

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart80

/-! Part 81: Lee.Topology.ChoiceFreeRelativeContinuity
Source SHA256: becdd95651accd78a7720194d18c64d90195a787c63a13fe88da19d16fa15a46
-/
section LeeChoiceFreePart81





/-!
# Relative continuity by ordinary open neighborhoods

The relative open-neighborhood condition is proved equivalent to native
continuity on the certified subspace topology. Continuous maps whose images
lie in the given set can be composed with such an operation. Neighborhood
witnesses are used locally; no family of neighborhoods is selected.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.Topology.ChoiceFree

variable {A B X : Type*} [tA : TopologicalSpace A] [tB : TopologicalSpace B]
  [TopologicalSpace X]

/-- The usual open-neighborhood condition for continuity restricted to a set. -/
def NeighborhoodContinuousOn (S : Set A) (g : A → B) : Prop :=
  ∀ a ∈ S, ∀ U : Set B, IsOpen U → g a ∈ U →
    ∃ V : Set A, IsOpen V ∧ a ∈ V ∧ ∀ b ∈ V, b ∈ S → g b ∈ U

/-- Relative continuity of an operation suffices for composition with an
actual continuous map whose image lies in the specified set. -/
theorem continuous_comp_of_neighborhoodContinuousOn
    {S : Set A} {g : A → B} (hg : NeighborhoodContinuousOn S g)
    (f : X → A) (hf : Continuous f) (hS : ∀ x, f x ∈ S) :
    Continuous (fun x => g (f x)) := by
  constructor
  intro U hU
  apply isOpen_of_open_neighborhoods
  intro x hx
  obtain ⟨V, hV, hxV, hVU⟩ := hg (f x) (hS x) U hU hx
  exact ⟨f ⁻¹' V, hf.isOpen_preimage V hV, hxV,
    fun y hy => hVU (f y) hy (hS y)⟩

/-- The relative neighborhood condition is exactly native continuity on the
certified subspace, with no hypothesis that the subset is open or closed. -/
theorem neighborhoodContinuousOn_iff_continuous_subspace (S : Set A) (g : A → B) :
    NeighborhoodContinuousOn S g ↔
      @Continuous S B (subspaceTopology S) tB (fun a => g a.val) := by
  constructor
  · intro hg
    exact @continuous_comp_of_neighborhoodContinuousOn A B S tA tB
      (subspaceTopology S) S g hg Subtype.val (continuous_induced Subtype.val tA)
      (fun a => a.property)
  · intro hg a ha U hU hga
    obtain ⟨V, hV, hEq⟩ := hg.isOpen_preimage U hU
    refine ⟨V, hV, ?_, ?_⟩
    · have hm : (⟨a, ha⟩ : S) ∈ (fun a : S => g a.val) ⁻¹' U := hga
      rw [← hEq] at hm
      exact hm
    · intro b hb hbS
      have hm : (⟨b, hbS⟩ : S) ∈ Subtype.val ⁻¹' V := hb
      rw [hEq] at hm
      exact hm

/-- An ambient continuous map satisfies the relative condition on every subset. -/
theorem neighborhoodContinuousOn_of_continuous (S : Set A) (g : A → B)
    (hg : Continuous g) : NeighborhoodContinuousOn S g := by
  intro a _ U hU hga
  exact ⟨g ⁻¹' U, hg.isOpen_preimage U hU, hga, fun _ hb _ => hb⟩

end Lee.Topology.ChoiceFree
end -- Close the original anonymous public section.
end LeeChoiceFreePart81

/-! Part 82: Lee.LinearAlgebra.ChoiceFreeInverseContinuity
Source SHA256: 79a6c782f9e5fa9dcdbce97304e3235f0712cb89d54d01a02b41a5486bae5931
-/
section LeeChoiceFreePart82






/-!
# Continuity of the explicit inverse and supplied inverse matrices

The scalar reciprocal is assumed continuous only away from zero, in the usual
relative neighborhood sense. The statement is proved equivalent to native
continuity on the certified nonzero subspace. Continuous matrix entries then
give continuous entries of the explicitly constructed Cramer inverse whenever
the determinant is nonzero. Uniqueness identifies any supplied one-sided
inverse with this formula, so no continuity of its entries is assumed.
-/

@[expose] public section
set_option autoImplicit false

namespace Lee.Topology.ChoiceFree

variable {X R : Type*} [Field R] [tR : TopologicalSpace R] [TopologicalSpace X]

local instance inverseContinuityDirectInv : Inv R := DivisionRing.toDivInvMonoid.toInv

/-- The standard continuity condition for scalar inversion away from zero. -/
def InverseNeighborhoodContinuous : Prop :=
  NeighborhoodContinuousOn {a : R | a ≠ 0} (fun a => a⁻¹)

/-- The reciprocal premise is exactly native continuity on the certified
nonzero subspace. -/
theorem inverseNeighborhoodContinuous_iff_continuous_nonzero :
    InverseNeighborhoodContinuous (R := R) ↔
      @Continuous {a : R // a ≠ 0} R (subspaceTopology {a : R | a ≠ 0}) tR
        (fun a => a.val⁻¹) :=
  neighborhoodContinuousOn_iff_continuous_subspace {a : R | a ≠ 0} (fun a => a⁻¹)

/-- A continuous nowhere-zero scalar function has continuous reciprocal. -/
theorem continuous_inv_of_ne_zero (hinv : InverseNeighborhoodContinuous (R := R))
    (f : X → R) (hf : Continuous f) (hf0 : ∀ x, f x ≠ 0) :
    Continuous (fun x => (f x)⁻¹) :=
  continuous_comp_of_neighborhoodContinuousOn hinv f hf hf0

/-- Continuous division with a nowhere-zero denominator, using only the
primitive multiplication and reciprocal hypotheses. -/
theorem continuous_div_of_ne_zero
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hinv : InverseNeighborhoodContinuous (R := R))
    (f g : X → R) (hf : Continuous f) (hg : Continuous g) (hg0 : ∀ x, g x ≠ 0) :
    Continuous (fun x => f x / g x) := by
  simpa only [div_eq_mul_inv] using
    continuous_binary_of_jointNeighborhoodContinuous hmul f (fun x => (g x)⁻¹)
      hf (continuous_inv_of_ne_zero hinv g hg hg0)

end Lee.Topology.ChoiceFree

namespace Lee.ChoiceFree.Exterior

open Lee.Topology.ChoiceFree

variable {X R : Type*} [TopologicalSpace X] [TopologicalSpace R] [Field R]

local instance cramerContinuityDirectInv : Inv R := DivisionRing.toDivInvMonoid.toInv

omit [Field R] in
/-- Replacing one column by a continuous vector preserves entrywise continuity. -/
theorem continuous_replaceColumn_entry {n : Nat}
    (A : X → Fin n → Fin n → R) (hA : ∀ i j, Continuous (fun x => A x i j))
    (i : Fin n) (v : X → Fin n → R) (hv : ∀ j, Continuous (fun x => v x j))
    (r s : Fin n) : Continuous (fun x => replaceColumn (A x) i (v x) r s) := by
  by_cases hsi : s = i
  · subst s
    simpa only [replaceColumn_at] using hv r
  · simpa only [replaceColumn_other _ i s hsi] using hA r s

/-- The determinants of actual replaced-column matrices vary continuously. -/
theorem continuous_signedDeterminant_replaceColumn
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    {n : Nat} (A : X → Fin n → Fin n → R)
    (hA : ∀ i j, Continuous (fun x => A x i j))
    (i : Fin n) (v : X → Fin n → R) (hv : ∀ j, Continuous (fun x => v x j)) :
    Continuous (fun x => signedDeterminant (replaceColumn (A x) i (v x))) :=
  continuous_signedDeterminant hadd hmul _ (continuous_replaceColumn_entry A hA i v hv)

/-- Every entry of the explicit Cramer matrix is continuous wherever the
continuous input matrix has nonzero determinant. Characteristic zero is not
needed for continuity of this formula. -/
theorem continuous_cramerMatrix_entry
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hinv : InverseNeighborhoodContinuous (R := R))
    {n : Nat} (A : X → Fin n → Fin n → R)
    (hA : ∀ i j, Continuous (fun x => A x i j))
    (hD : ∀ x, signedDeterminant (A x) ≠ 0) (i j : Fin n) :
    Continuous (fun x => cramerMatrix (A x) i j) :=
  continuous_binary_of_jointNeighborhoodContinuous hmul
    (fun x => (signedDeterminant (A x))⁻¹)
    (fun x => signedDeterminant (replaceColumn (A x) i (FiniteCoordinates.standard j)))
    (continuous_inv_of_ne_zero hinv _ (continuous_signedDeterminant hadd hmul A hA) hD)
    (continuous_signedDeterminant_replaceColumn hadd hmul A hA i
      (fun _ => FiniteCoordinates.standard j) (fun _ => continuous_constant _))

/-- The explicit inverse formula acts continuously on a continuously varying
coordinate vector, in every output coordinate. -/
theorem continuous_cramerMatrix_action_entry
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hinv : InverseNeighborhoodContinuous (R := R))
    {n : Nat} (A : X → Fin n → Fin n → R)
    (hA : ∀ i j, Continuous (fun x => A x i j))
    (hD : ∀ x, signedDeterminant (A x) ≠ 0)
    (v : X → Fin n → R) (hv : ∀ j, Continuous (fun x => v x j)) (i : Fin n) :
    Continuous (fun x => matrixLinear (cramerMatrix (A x)) (v x) i) := by
  apply continuous_list_sum hadd
  intro j _
  exact continuous_binary_of_jointNeighborhoodContinuous hmul
    (fun x => cramerMatrix (A x) i j) (fun x => v x j)
    (continuous_cramerMatrix_entry hadd hmul hinv A hA hD i j) (hv j)

variable [CharZero R]

/-- A supplied right-inverse family is automatically entrywise continuous
when the original matrix family is entrywise continuous. -/
theorem continuous_suppliedRightInverse_entry
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hinv : InverseNeighborhoodContinuous (R := R))
    {n : Nat} (A B : X → Fin n → Fin n → R)
    (hA : ∀ i j, Continuous (fun x => A x i j))
    (hAB : ∀ x, matrixProduct (A x) (B x) = identityMatrix n) (i j : Fin n) :
    Continuous (fun x => B x i j) := by
  have hB : B = fun x => cramerMatrix (A x) := funext (fun x =>
    rightInverse_eq_cramerMatrix (A x) (B x) (hAB x))
  rw [hB]
  exact continuous_cramerMatrix_entry hadd hmul hinv A hA
    (fun x => signedDeterminant_ne_zero_of_right_inverse (A x) (B x) (hAB x)) i j

/-- The same conclusion follows from supplied left-inverse equations alone. -/
theorem continuous_suppliedLeftInverse_entry
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hinv : InverseNeighborhoodContinuous (R := R))
    {n : Nat} (A B : X → Fin n → Fin n → R)
    (hA : ∀ i j, Continuous (fun x => A x i j))
    (hBA : ∀ x, matrixProduct (B x) (A x) = identityMatrix n) (i j : Fin n) :
    Continuous (fun x => B x i j) := by
  have hB : B = fun x => cramerMatrix (A x) := funext (fun x =>
    leftInverse_eq_cramerMatrix (A x) (B x) (hBA x))
  rw [hB]
  exact continuous_cramerMatrix_entry hadd hmul hinv A hA
    (fun x => signedDeterminant_ne_zero_of_left_inverse (A x) (B x) (hBA x)) i j

/-- The inverse of the actual constructed linear equivalence has continuous
coordinate evaluation on any continuously varying input vector. -/
theorem continuous_matrixEquivOfDetNeZero_symm_apply
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hinv : InverseNeighborhoodContinuous (R := R))
    {n : Nat} (A : X → Fin n → Fin n → R)
    (hA : ∀ i j, Continuous (fun x => A x i j))
    (hD : ∀ x, signedDeterminant (A x) ≠ 0)
    (v : X → Fin n → R) (hv : ∀ j, Continuous (fun x => v x j)) (i : Fin n) :
    Continuous (fun x => (matrixEquivOfDetNeZero (A x) (hD x)).symm (v x) i) :=
  continuous_cramerMatrix_action_entry hadd hmul hinv A hA hD v hv i

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart82

/-! Part 83: Lee.LinearAlgebra.ChoiceFreeExteriorCoefficientTopology
Source SHA256: 3ccd0d22e720d8533d6c0fcdc63757b3a54211d4ea55bea65a94237afaade2d2
-/
section LeeChoiceFreePart83





/-!
# Actual topology and joint continuity on exterior coefficient spaces

Finite coefficient families use the certified native-carrier product topology.
The previous coefficientwise continuity theorems therefore give continuity of
the whole coefficient family. Applying them on the actual product of the
parameter space and the coefficient space also proves joint continuity in the
base parameter and the input coefficients.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.ExteriorBasis

open IncreasingIndices
open Lee.Topology.ChoiceFree

variable {X R U V W : Type*}

/-- The certified product topology on the actual increasing coefficient carrier. -/
@[instance_reducible]
def coefficientTopology (n k : Nat) (tW : TopologicalSpace W) :
    TopologicalSpace (Index n k → W) := piTopology (fun _ => tW)

/-- The certified product topology on the actual parameter/coefficient carrier. -/
@[instance_reducible]
def coefficientTotalTopology (n k : Nat) (tX : TopologicalSpace X)
    (tW : TopologicalSpace W) : TopologicalSpace (X × (Index n k → W)) :=
  productTopology tX (coefficientTopology n k tW)

local instance instExteriorCoefficientTopology {n k : Nat} [tW : TopologicalSpace W] :
    TopologicalSpace (Index n k → W) := coefficientTopology n k tW

local instance instExteriorCoefficientTotalTopology {n k : Nat}
    [tX : TopologicalSpace X] [tW : TopologicalSpace W] :
    TopologicalSpace (X × (Index n k → W)) := coefficientTotalTopology n k tX tW

variable [tX : TopologicalSpace X] [tW : TopologicalSpace W]

/-- Continuity into the actual coefficient space is exactly coordinatewise
continuity, including zero and empty increasing-index cases. -/
theorem coefficient_continuous_iff {n k : Nat} (c : X → Index n k → W) :
    Continuous c ↔ ∀ I, Continuous (fun x => c x I) :=
  pi_continuous_iff c

/-- Every actual coefficient evaluation is continuous. -/
theorem continuous_coefficient_eval {n k : Nat} (I : Index n k) :
    Continuous (fun c : Index n k → W => c I) := continuous_pi_eval I

/-- The base projection is continuous for the certified total coefficient topology. -/
theorem continuous_coefficientTotal_base {n k : Nat} :
    Continuous (Prod.fst : X × (Index n k → W) → X) := continuous_product_fst

/-- The entire coefficient projection is continuous. -/
theorem continuous_coefficientTotal_coefficients {n k : Nat} :
    Continuous (Prod.snd : X × (Index n k → W) → (Index n k → W)) :=
  continuous_product_snd

variable [Field R] [CharZero R] [TopologicalSpace R]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

variable (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
  (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
  (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
  (hsmul : JointNeighborhoodContinuous (fun a : R => fun w : W => a • w))

include hadd hmul hWadd hsmul

/-- Actual coefficient pullback is continuous as a whole coefficient family. -/
theorem continuous_coefficientPullback {m n k : Nat}
    (E : X → U ≃ₗ[R] (Fin m → R)) (F : X → V ≃ₗ[R] (Fin n → R))
    (L : X → U →ₗ[R] V)
    (hA : ∀ i j, Continuous (fun x => linearCoordinateMatrix (E x) (F x) (L x) i j))
    (c : X → Index n k → W) (hc : Continuous c) :
    Continuous (fun x => coefficientPullback (E x) (F x) (L x) (c x)) := by
  apply (coefficient_continuous_iff _).2
  intro J
  exact continuous_coefficientPullback_apply hadd hmul hWadd hsmul E F L hA c
    ((coefficient_continuous_iff c).1 hc) J

/-- Actual coordinate changes preserve continuity of the whole coefficient family. -/
theorem continuous_coordinateChange {m n k : Nat}
    (E : X → V ≃ₗ[R] (Fin m → R)) (F : X → V ≃ₗ[R] (Fin n → R))
    (hA : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (LinearMap.id : V →ₗ[R] V) i j))
    (c : X → Index m k → W) (hc : Continuous c) :
    Continuous (fun x => coordinateChange (E x) (F x) (c x)) := by
  apply (coefficient_continuous_iff _).2
  intro J
  exact continuous_coordinateChange_apply hadd hmul hWadd hsmul E F hA c
    ((coefficient_continuous_iff c).1 hc) J

/-- Coefficient pullback is jointly continuous in the parameter and every
input coefficient, with the actual certified product topologies. -/
theorem continuous_coefficientPullback_joint {m n k : Nat}
    (E : X → U ≃ₗ[R] (Fin m → R)) (F : X → V ≃ₗ[R] (Fin n → R))
    (L : X → U →ₗ[R] V)
    (hA : ∀ i j, Continuous (fun x => linearCoordinateMatrix (E x) (F x) (L x) i j)) :
    Continuous (fun p : X × (Index n k → W) =>
      coefficientPullback (E p.1) (F p.1) (L p.1) p.2) := by
  exact continuous_coefficientPullback (X := X × (Index n k → W))
    (R := R) (U := U) (V := V) (W := W) (m := m) (n := n) (k := k)
    hadd hmul hWadd hsmul
    (fun p : X × (Index n k → W) => E p.1)
    (fun p : X × (Index n k → W) => F p.1)
    (fun p : X × (Index n k → W) => L p.1)
    (fun i j => (hA i j).comp continuous_coefficientTotal_base)
    Prod.snd continuous_coefficientTotal_coefficients

/-- Coordinate change is jointly continuous in the parameter and input coefficients. -/
theorem continuous_coordinateChange_joint {m n k : Nat}
    (E : X → V ≃ₗ[R] (Fin m → R)) (F : X → V ≃ₗ[R] (Fin n → R))
    (hA : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (LinearMap.id : V →ₗ[R] V) i j)) :
    Continuous (fun p : X × (Index m k → W) => coordinateChange (E p.1) (F p.1) p.2) := by
  exact continuous_coordinateChange (X := X × (Index m k → W))
    (R := R) (V := V) (W := W) (m := m) (n := n) (k := k)
    hadd hmul hWadd hsmul
    (fun p : X × (Index m k → W) => E p.1)
    (fun p : X × (Index m k → W) => F p.1)
    (fun i j => (hA i j).comp continuous_coefficientTotal_base)
    Prod.snd continuous_coefficientTotal_coefficients

/-- Actual pullback on total coefficient spaces preserves the base and is continuous. -/
theorem continuous_coefficientPullback_total {m n k : Nat}
    (E : X → U ≃ₗ[R] (Fin m → R)) (F : X → V ≃ₗ[R] (Fin n → R))
    (L : X → U →ₗ[R] V)
    (hA : ∀ i j, Continuous (fun x => linearCoordinateMatrix (E x) (F x) (L x) i j)) :
    Continuous (fun p : X × (Index n k → W) =>
      (p.1, coefficientPullback (E p.1) (F p.1) (L p.1) p.2)) :=
  continuous_product_pair _ _ continuous_coefficientTotal_base
    (continuous_coefficientPullback_joint hadd hmul hWadd hsmul E F L hA)

/-- Actual coordinate changes on total coefficient spaces are continuous. -/
theorem continuous_coordinateChange_total {m n k : Nat}
    (E : X → V ≃ₗ[R] (Fin m → R)) (F : X → V ≃ₗ[R] (Fin n → R))
    (hA : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (LinearMap.id : V →ₗ[R] V) i j)) :
    Continuous (fun p : X × (Index m k → W) =>
      (p.1, coordinateChange (E p.1) (F p.1) p.2)) :=
  continuous_product_pair _ _ continuous_coefficientTotal_base
    (continuous_coordinateChange_joint hadd hmul hWadd hsmul E F hA)

/-- The actual jointly continuous pullback, bundled as a native continuous map. -/
def coefficientPullbackContinuousMap {m n k : Nat}
    (E : X → U ≃ₗ[R] (Fin m → R)) (F : X → V ≃ₗ[R] (Fin n → R))
    (L : X → U →ₗ[R] V)
    (hA : ∀ i j, Continuous (fun x => linearCoordinateMatrix (E x) (F x) (L x) i j)) :
    C(X × (Index n k → W), Index m k → W) :=
  ⟨fun p => coefficientPullback (E p.1) (F p.1) (L p.1) p.2,
    continuous_coefficientPullback_joint hadd hmul hWadd hsmul E F L hA⟩

@[simp] theorem coefficientPullbackContinuousMap_apply {m n k : Nat}
    (E : X → U ≃ₗ[R] (Fin m → R)) (F : X → V ≃ₗ[R] (Fin n → R))
    (L : X → U →ₗ[R] V)
    (hA : ∀ i j, Continuous (fun x => linearCoordinateMatrix (E x) (F x) (L x) i j))
    (p : X × (Index n k → W)) :
    coefficientPullbackContinuousMap hadd hmul hWadd hsmul E F L hA p =
      coefficientPullback (E p.1) (F p.1) (L p.1) p.2 := rfl

end Lee.ChoiceFree.ExteriorBasis
end -- Close the original anonymous public section.
end LeeChoiceFreePart83

/-! Part 84: Lee.LinearAlgebra.ChoiceFreeExteriorTransitionHomeomorph
Source SHA256: 11878f6f58c7cc568059ee0d802a8df58c996f26771294ab98d319d50a239db8
-/
section LeeChoiceFreePart84




/-!
# Actual exterior transitions as base-preserving homeomorphisms

Entrywise continuity of both actual coordinate matrices gives a native
homeomorphism on the actual parameter/coefficient product spaces. Its maps
are the previously constructed coefficient linear equivalences, and its
continuity fields are derived from primitive scalar/value operations and
the matrix entries. Identity, inverse and cocycle are proved for the actual
homeomorphisms. No bundle gluing or smoothness is assumed or asserted here.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.ExteriorBasis

open IncreasingIndices
open Lee.Topology.ChoiceFree

variable {X R U V Z W : Type*}

local instance instExteriorTransitionCoefficientTopology {n k : Nat}
    [tW : TopologicalSpace W] : TopologicalSpace (Index n k → W) :=
  coefficientTopology n k tW

local instance instExteriorTransitionTotalTopology {n k : Nat}
    [tX : TopologicalSpace X] [tW : TopologicalSpace W] :
    TopologicalSpace (X × (Index n k → W)) := coefficientTotalTopology n k tX tW

variable [Field R] [CharZero R] [TopologicalSpace X] [TopologicalSpace R]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup Z] [Module R Z] [AddCommGroup W] [Module R W] [TopologicalSpace W]

variable (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
  (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
  (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
  (hsmul : JointNeighborhoodContinuous (fun a : R => fun w : W => a • w))

include hadd hmul hWadd hsmul

/-- The actual base-preserving homeomorphism induced by a supplied family
of linear equivalences, with both continuity fields proved from matrix entries. -/
def coefficientPullbackTotalHomeomorph {m n k : Nat}
    (E : X → U ≃ₗ[R] (Fin m → R)) (F : X → V ≃ₗ[R] (Fin n → R))
    (L : X → U ≃ₗ[R] V)
    (hA : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (F x) (L x).toLinearMap i j))
    (hB : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (L x).symm.toLinearMap i j)) :
    (X × (Index n k → W)) ≃ₜ (X × (Index m k → W)) where
  toFun p := (p.1, coefficientPullback (E p.1) (F p.1) (L p.1).toLinearMap p.2)
  invFun p := (p.1, coefficientPullback (F p.1) (E p.1) (L p.1).symm.toLinearMap p.2)
  left_inv p := by
    apply Prod.ext
    · rfl
    · exact (coefficientPullbackEquiv (E p.1) (F p.1) (L p.1)).symm_apply_apply p.2
  right_inv p := by
    apply Prod.ext
    · rfl
    · exact (coefficientPullbackEquiv (E p.1) (F p.1) (L p.1)).apply_symm_apply p.2
  continuous_toFun := continuous_coefficientPullback_total hadd hmul hWadd hsmul
    E F (fun x => (L x).toLinearMap) hA
  continuous_invFun := continuous_coefficientPullback_total hadd hmul hWadd hsmul
    F E (fun x => (L x).symm.toLinearMap) hB

@[simp] theorem coefficientPullbackTotalHomeomorph_apply {m n k : Nat}
    (E : X → U ≃ₗ[R] (Fin m → R)) (F : X → V ≃ₗ[R] (Fin n → R))
    (L : X → U ≃ₗ[R] V)
    (hA : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (F x) (L x).toLinearMap i j))
    (hB : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (L x).symm.toLinearMap i j))
    (p : X × (Index n k → W)) :
    coefficientPullbackTotalHomeomorph hadd hmul hWadd hsmul E F L hA hB p =
      (p.1, coefficientPullback (E p.1) (F p.1) (L p.1).toLinearMap p.2) := rfl

@[simp] theorem coefficientPullbackTotalHomeomorph_symm_apply {m n k : Nat}
    (E : X → U ≃ₗ[R] (Fin m → R)) (F : X → V ≃ₗ[R] (Fin n → R))
    (L : X → U ≃ₗ[R] V)
    (hA : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (F x) (L x).toLinearMap i j))
    (hB : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (L x).symm.toLinearMap i j))
    (p : X × (Index m k → W)) :
    (coefficientPullbackTotalHomeomorph hadd hmul hWadd hsmul E F L hA hB).symm p =
      (p.1, coefficientPullback (F p.1) (E p.1) (L p.1).symm.toLinearMap p.2) := rfl

/-- Exterior pullback preserves the actual base projection. -/
theorem coefficientPullbackTotalHomeomorph_base {m n k : Nat}
    (E : X → U ≃ₗ[R] (Fin m → R)) (F : X → V ≃ₗ[R] (Fin n → R))
    (L : X → U ≃ₗ[R] V)
    (hA : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (F x) (L x).toLinearMap i j))
    (hB : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (L x).symm.toLinearMap i j))
    (p : X × (Index n k → W)) :
    (coefficientPullbackTotalHomeomorph hadd hmul hWadd hsmul E F L hA hB p).1 = p.1 := rfl

/-- The inverse homeomorphism is the construction for the supplied inverse maps. -/
theorem coefficientPullbackTotalHomeomorph_symm {m n k : Nat}
    (E : X → U ≃ₗ[R] (Fin m → R)) (F : X → V ≃ₗ[R] (Fin n → R))
    (L : X → U ≃ₗ[R] V)
    (hA : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (F x) (L x).toLinearMap i j))
    (hB : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (L x).symm.toLinearMap i j)) :
    (coefficientPullbackTotalHomeomorph (k := k) hadd hmul hWadd hsmul E F L hA hB).symm =
      coefficientPullbackTotalHomeomorph hadd hmul hWadd hsmul F E
        (fun x => (L x).symm) hB hA := by
  apply Homeomorph.ext
  intro p
  rfl

/-- Actual E-to-F coordinate change on the total coefficient spaces. -/
def coordinateTotalHomeomorph {m n k : Nat}
    (E : X → V ≃ₗ[R] (Fin m → R)) (F : X → V ≃ₗ[R] (Fin n → R))
    (hEF : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (LinearMap.id : V →ₗ[R] V) i j))
    (hFE : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (F x) (LinearMap.id : V →ₗ[R] V) i j)) :
    (X × (Index m k → W)) ≃ₜ (X × (Index n k → W)) :=
  coefficientPullbackTotalHomeomorph hadd hmul hWadd hsmul F E
    (fun _ => LinearEquiv.refl R V) hEF hFE

@[simp] theorem coordinateTotalHomeomorph_apply {m n k : Nat}
    (E : X → V ≃ₗ[R] (Fin m → R)) (F : X → V ≃ₗ[R] (Fin n → R))
    (hEF : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (LinearMap.id : V →ₗ[R] V) i j))
    (hFE : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (F x) (LinearMap.id : V →ₗ[R] V) i j))
    (p : X × (Index m k → W)) :
    coordinateTotalHomeomorph hadd hmul hWadd hsmul E F hEF hFE p =
      (p.1, coordinateChange (E p.1) (F p.1) p.2) := rfl

@[simp] theorem coordinateTotalHomeomorph_symm_apply {m n k : Nat}
    (E : X → V ≃ₗ[R] (Fin m → R)) (F : X → V ≃ₗ[R] (Fin n → R))
    (hEF : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (LinearMap.id : V →ₗ[R] V) i j))
    (hFE : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (F x) (LinearMap.id : V →ₗ[R] V) i j))
    (p : X × (Index n k → W)) :
    (coordinateTotalHomeomorph hadd hmul hWadd hsmul E F hEF hFE).symm p =
      (p.1, coordinateChange (F p.1) (E p.1) p.2) := rfl

theorem coordinateTotalHomeomorph_base {m n k : Nat}
    (E : X → V ≃ₗ[R] (Fin m → R)) (F : X → V ≃ₗ[R] (Fin n → R))
    (hEF : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (LinearMap.id : V →ₗ[R] V) i j))
    (hFE : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (F x) (LinearMap.id : V →ₗ[R] V) i j))
    (p : X × (Index m k → W)) :
    (coordinateTotalHomeomorph hadd hmul hWadd hsmul E F hEF hFE p).1 = p.1 := rfl

theorem coordinateTotalHomeomorph_symm {m n k : Nat}
    (E : X → V ≃ₗ[R] (Fin m → R)) (F : X → V ≃ₗ[R] (Fin n → R))
    (hEF : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (LinearMap.id : V →ₗ[R] V) i j))
    (hFE : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (F x) (LinearMap.id : V →ₗ[R] V) i j)) :
    (coordinateTotalHomeomorph (k := k) hadd hmul hWadd hsmul E F hEF hFE).symm =
      coordinateTotalHomeomorph hadd hmul hWadd hsmul F E hFE hEF := by
  apply Homeomorph.ext
  intro p
  rfl

theorem coordinateTotalHomeomorph_refl {n k : Nat}
    (E : X → V ≃ₗ[R] (Fin n → R))
    (hEE : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (E x) (LinearMap.id : V →ₗ[R] V) i j)) :
    coordinateTotalHomeomorph (k := k) hadd hmul hWadd hsmul E E hEE hEE =
      Homeomorph.refl (X × (Index n k → W)) := by
  apply Homeomorph.ext
  intro p
  apply Prod.ext
  · rfl
  · change coordinateChange (E p.1) (E p.1) p.2 = p.2
    rw [coordinateChange_refl]
    rfl

/-- The exact cocycle holds as equality of actual native homeomorphisms. -/
theorem coordinateTotalHomeomorph_trans {m n p k : Nat}
    (E : X → V ≃ₗ[R] (Fin m → R)) (F : X → V ≃ₗ[R] (Fin n → R))
    (G : X → V ≃ₗ[R] (Fin p → R))
    (hEF : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (LinearMap.id : V →ₗ[R] V) i j))
    (hFE : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (F x) (LinearMap.id : V →ₗ[R] V) i j))
    (hFG : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (G x) (F x) (LinearMap.id : V →ₗ[R] V) i j))
    (hGF : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (G x) (LinearMap.id : V →ₗ[R] V) i j))
    (hEG : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (G x) (E x) (LinearMap.id : V →ₗ[R] V) i j))
    (hGE : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (G x) (LinearMap.id : V →ₗ[R] V) i j)) :
    (coordinateTotalHomeomorph (k := k) hadd hmul hWadd hsmul E F hEF hFE).trans
      (coordinateTotalHomeomorph hadd hmul hWadd hsmul F G hFG hGF) =
        coordinateTotalHomeomorph hadd hmul hWadd hsmul E G hEG hGE := by
  apply Homeomorph.ext
  intro q
  apply Prod.ext
  · rfl
  · exact coordinateChange_trans_apply (E q.1) (F q.1) (G q.1) q.2

/-- Continuity of a family of actual alternating maps' coefficients is
independent of the supplied frame when both transition matrices are continuous. -/
theorem continuous_coefficients_coordinate_iff {m n k : Nat}
    (E : X → V ≃ₗ[R] (Fin m → R)) (F : X → V ≃ₗ[R] (Fin n → R))
    (hEF : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (LinearMap.id : V →ₗ[R] V) i j))
    (hFE : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (F x) (LinearMap.id : V →ₗ[R] V) i j))
    (a : X → V [⋀^Fin k]→ₗ[R] W) :
    Continuous (fun x => coefficientsWithValues (E x) (a x)) ↔
      Continuous (fun x => coefficientsWithValues (F x) (a x)) := by
  constructor
  · intro h
    have ht := continuous_coordinateChange hadd hmul hWadd hsmul E F hEF
      (fun x => coefficientsWithValues (E x) (a x)) h
    simpa only [coordinateChange_coefficients] using ht
  · intro h
    have ht := continuous_coordinateChange hadd hmul hWadd hsmul F E hFE
      (fun x => coefficientsWithValues (F x) (a x)) h
    simpa only [coordinateChange_coefficients] using ht

end Lee.ChoiceFree.ExteriorBasis
end -- Close the original anonymous public section.
end LeeChoiceFreePart84

/-! Part 85: Lee.LinearAlgebra.ChoiceFreeExteriorFiberTopology
Source SHA256: c654a0c017d82812affd16b1a566675b899a9013d617b7b199279ba347d36966
-/
section LeeChoiceFreePart85




/-!
# A coordinate-independent topology on the actual exterior fiber

An actual finite coordinate equivalence transports the certified coefficient
topology to the native carrier of alternating maps. The coefficient map is
an actual homeomorphism with its already constructed synthesis inverse.
Under the primitive scalar/value continuity conditions, different supplied
finite frames give equal topologies. This constructs a topological fiber;
it does not construct a total bundle, an atlas, or smooth structure.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.ExteriorBasis

open IncreasingIndices
open Lee.Topology.ChoiceFree

variable {X R V W : Type*} [Field R] [CharZero R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- The actual topology on alternating maps induced by their explicit
increasing-coordinate linear equivalence. The construction uses the
certified initial topology, including its choice-free union proof. -/
@[instance_reducible]
def alternatingCoordinateTopology {n k : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (tW : TopologicalSpace W) :
    TopologicalSpace (V [⋀^Fin k]→ₗ[R] W) :=
  inducedTopology (coefficientsWithValues E) (coefficientTopology n k tW)

/-- The actual coefficient equivalence is a homeomorphism for the
constructed topology, with actual synthesis as its inverse. -/
def alternatingCoordinatesHomeomorph {n k : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (tW : TopologicalSpace W) :
    @Homeomorph (V [⋀^Fin k]→ₗ[R] W) (Index n k → W)
      (alternatingCoordinateTopology E tW) (coefficientTopology n k tW) :=
  @Homeomorph.mk (V [⋀^Fin k]→ₗ[R] W) (Index n k → W)
    (alternatingCoordinateTopology E tW) (coefficientTopology n k tW)
    (coordinatesWithValuesEquiv E).toEquiv
    (continuous_induced (coefficientsWithValues E) _) (by
    apply (continuous_to_induced_iff (coefficientsWithValues E)
      (synthesizeWithValues E) (coefficientTopology n k tW)
      (coefficientTopology n k tW)).2
    have h : (coefficientsWithValues E ∘ synthesizeWithValues E) =
        (id : (Index n k → W) → (Index n k → W)) := by
      funext c
      exact coefficientsWithValues_synthesize E c
    rw [h]
    exact @Continuous.mk (Index n k → W) (Index n k → W)
      (coefficientTopology n k tW) (coefficientTopology n k tW) id (fun _ hU => hU))

@[simp] theorem alternatingCoordinatesHomeomorph_apply {n k : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (tW : TopologicalSpace W)
    (a : V [⋀^Fin k]→ₗ[R] W) :
    alternatingCoordinatesHomeomorph E tW a = coefficientsWithValues E a := rfl

@[simp] theorem alternatingCoordinatesHomeomorph_symm_apply {n k : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (tW : TopologicalSpace W) (c : Index n k → W) :
    (@Homeomorph.symm _ _ (alternatingCoordinateTopology E tW)
      (coefficientTopology n k tW) (alternatingCoordinatesHomeomorph E tW)) c =
        synthesizeWithValues E c := rfl

omit [CharZero R] in
/-- Native continuity into the actual exterior fiber is exactly continuity
of each increasing coefficient. -/
theorem alternating_continuous_iff_coefficients {n k : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (tW : TopologicalSpace W)
    (tX : TopologicalSpace X) (a : X → V [⋀^Fin k]→ₗ[R] W) :
    @Continuous X (V [⋀^Fin k]→ₗ[R] W) tX (alternatingCoordinateTopology E tW) a ↔
      ∀ I, @Continuous X W tX tW (fun x => coefficientsWithValues E (a x) I) := by
  exact (continuous_to_induced_iff (coefficientsWithValues E) a
    (coefficientTopology n k tW) tX).trans
      (@pi_continuous_iff (Index n k) (fun _ => W) X (fun _ => tW) tX
        (coefficientsWithValues E ∘ a))

local instance instExteriorFiberCoefficientTopology {n k : Nat}
    [tW : TopologicalSpace W] : TopologicalSpace (Index n k → W) :=
  coefficientTopology n k tW

variable [tX : TopologicalSpace X] [tW : TopologicalSpace W]

/-- A fixed coordinate change is continuous using only continuity of
addition on the values and of each fixed scalar action. No topology on the
scalar field, or continuity of its addition/multiplication, is required. -/
theorem continuous_coordinateChange_fixed
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    (hScalar : ∀ r : R, Continuous (fun w : W => r • w))
    {m n k : Nat} (E : V ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (c : X → Index m k → W) (hc : Continuous c) :
    Continuous (fun x => coordinateChange E F (c x)) := by
  apply (coefficient_continuous_iff _).2
  intro J
  have h : Continuous (fun x => ((indexList m k).map fun I =>
      pullbackMinor F E (LinearMap.id : V →ₗ[R] V) I J • c x I).sum) := by
    apply Exterior.continuous_list_sum hWadd
    intro I _
    exact (hScalar (pullbackMinor F E LinearMap.id I J)).comp
      ((coefficient_continuous_iff c).1 hc I)
  simpa only [coordinateChange_apply_minors] using h

/-- Two actual finite frames induce exactly the same topology on the
native alternating-map carrier. No frame is selected from existence. -/
theorem alternatingCoordinateTopology_eq
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    (hScalar : ∀ r : R, Continuous (fun w : W => r • w))
    {m n k : Nat} (E : V ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R)) :
    alternatingCoordinateTopology (k := k) E tW = alternatingCoordinateTopology F tW := by
  apply topology_eq_of_continuous_id
  · apply (continuous_to_induced_iff (coefficientsWithValues F) id
      (coefficientTopology n k tW) (alternatingCoordinateTopology E tW)).2
    have h := continuous_coordinateChange_fixed (X := V [⋀^Fin k]→ₗ[R] W)
      (tX := alternatingCoordinateTopology E tW)
      (R := R) (V := V) (W := W) (m := m) (n := n) (k := k) hWadd hScalar E F
      (coefficientsWithValues E) (continuous_induced (coefficientsWithValues E) _)
    simpa only [instExteriorFiberCoefficientTopology, Function.comp_def, id_eq,
      coordinateChange_coefficients] using h
  · apply (continuous_to_induced_iff (coefficientsWithValues E) id
      (coefficientTopology m k tW) (alternatingCoordinateTopology F tW)).2
    have h := continuous_coordinateChange_fixed (X := V [⋀^Fin k]→ₗ[R] W)
      (tX := alternatingCoordinateTopology F tW)
      (R := R) (V := V) (W := W) (m := n) (n := m) (k := k) hWadd hScalar F E
      (coefficientsWithValues F) (continuous_induced (coefficientsWithValues F) _)
    simpa only [instExteriorFiberCoefficientTopology, Function.comp_def, id_eq,
      coordinateChange_coefficients] using h

end Lee.ChoiceFree.ExteriorBasis
end -- Close the original anonymous public section.
end LeeChoiceFreePart85

/-! Part 86: Lee.LinearAlgebra.ChoiceFreeAutomaticExteriorTransitions
Source SHA256: ca4b527fffa3f9d6f512317a7f336346f22e03744373f31ef024526e947289c3
-/
section LeeChoiceFreePart86






/-!
# Exterior transitions from continuity of one matrix direction

Cramer's formula derives continuity of the opposite coordinate matrix from
the actual inverse equations. Hence one direction of entrywise continuity
constructs a genuine base-preserving exterior coefficient homeomorphism.
The reverse map, identity and cocycle are proved for these actual objects;
continuity of a composed transition is itself derived by finite matrix sums.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.ExteriorBasis

open IncreasingIndices Exterior
open Lee.Topology.ChoiceFree

variable {X R U V W : Type*} [Field R] [CharZero R]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]

/-- A supplied finite-coordinate linear equivalence has nonzero actual determinant. -/
theorem linearCoordinateMatrix_equiv_det_ne_zero {n : Nat}
    (E : U ≃ₗ[R] (Fin n → R)) (F : V ≃ₗ[R] (Fin n → R)) (L : U ≃ₗ[R] V) :
    signedDeterminant (linearCoordinateMatrix E F L.toLinearMap) ≠ 0 :=
  signedDeterminant_ne_zero_of_right_inverse _ _
    (linearCoordinateMatrix_equiv_right_inverse E F L)

/-- The actual opposite matrix equals the explicitly constructed Cramer inverse. -/
theorem linearCoordinateMatrix_equiv_symm_eq_cramer {n : Nat}
    (E : U ≃ₗ[R] (Fin n → R)) (F : V ≃ₗ[R] (Fin n → R)) (L : U ≃ₗ[R] V) :
    linearCoordinateMatrix F E L.symm.toLinearMap =
      cramerMatrix (linearCoordinateMatrix E F L.toLinearMap) :=
  rightInverse_eq_cramerMatrix _ _ (linearCoordinateMatrix_equiv_right_inverse E F L)

variable [tX : TopologicalSpace X] [TopologicalSpace R]

/-- Entrywise continuity of one actual coordinate matrix implies continuity
of the supplied inverse matrix; no inverse-continuity conclusion is a premise. -/
theorem continuous_inverse_linearCoordinateMatrix
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hinv : InverseNeighborhoodContinuous (R := R))
    {n : Nat} (E : X → U ≃ₗ[R] (Fin n → R)) (F : X → V ≃ₗ[R] (Fin n → R))
    (L : X → U ≃ₗ[R] V)
    (hA : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (F x) (L x).toLinearMap i j)) (i j : Fin n) :
    Continuous (fun x => linearCoordinateMatrix (F x) (E x) (L x).symm.toLinearMap i j) :=
  continuous_suppliedRightInverse_entry hadd hmul hinv
    (fun x => linearCoordinateMatrix (E x) (F x) (L x).toLinearMap)
    (fun x => linearCoordinateMatrix (F x) (E x) (L x).symm.toLinearMap)
    hA (fun x => linearCoordinateMatrix_equiv_right_inverse (E x) (F x) (L x)) i j

/-- Only the E-to-F transition entries are required; the reverse direction
is a consequence of actual inverse equations and scalar reciprocal continuity. -/
theorem continuous_reverse_coordinateMatrix
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hinv : InverseNeighborhoodContinuous (R := R))
    {n : Nat} (E F : X → V ≃ₗ[R] (Fin n → R))
    (hEF : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (LinearMap.id : V →ₗ[R] V) i j)) (i j : Fin n) :
    Continuous (fun x =>
      linearCoordinateMatrix (E x) (F x) (LinearMap.id : V →ₗ[R] V) i j) :=
  continuous_inverse_linearCoordinateMatrix hadd hmul hinv F E
    (fun _ => LinearEquiv.refl R V) hEF i j

omit [CharZero R] in
theorem continuous_identity_linearCoordinateMatrix {n : Nat}
    (E : X → V ≃ₗ[R] (Fin n → R)) (i j : Fin n) :
    Continuous (fun x => linearCoordinateMatrix (E x) (E x) (LinearMap.id : V →ₗ[R] V) i j) := by
  have he : (fun x => linearCoordinateMatrix (E x) (E x) (LinearMap.id : V →ₗ[R] V) i j) =
      (fun _ : X => identityMatrix (R := R) n i j) := by
    funext x
    exact congrFun (congrFun (linearCoordinateMatrix_id (E x)) i) j
  rw [he]
  exact continuous_constant _

omit [CharZero R] in
/-- The composite transition matrix is continuous by its literal finite
product formula, requiring no separate continuity premise for the composite. -/
theorem continuous_coordinateMatrix_trans
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    {n : Nat} (E F G : X → V ≃ₗ[R] (Fin n → R))
    (hEF : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (LinearMap.id : V →ₗ[R] V) i j))
    (hFG : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (G x) (F x) (LinearMap.id : V →ₗ[R] V) i j)) (i j : Fin n) :
    Continuous (fun x => linearCoordinateMatrix (G x) (E x) (LinearMap.id : V →ₗ[R] V) i j) := by
  have h : Continuous (fun x => matrixProduct
      (linearCoordinateMatrix (F x) (E x) (LinearMap.id : V →ₗ[R] V))
      (linearCoordinateMatrix (G x) (F x) (LinearMap.id : V →ₗ[R] V)) i j) := by
    apply continuous_list_sum hadd
    intro q _
    exact continuous_binary_of_jointNeighborhoodContinuous hmul _ _ (hEF i q) (hFG q j)
  have he : (fun x => linearCoordinateMatrix (G x) (E x) (LinearMap.id : V →ₗ[R] V) i j) =
      (fun x => matrixProduct
        (linearCoordinateMatrix (F x) (E x) (LinearMap.id : V →ₗ[R] V))
        (linearCoordinateMatrix (G x) (F x) (LinearMap.id : V →ₗ[R] V)) i j) := by
    funext x
    exact congrFun (congrFun (linearCoordinateMatrix_comp (G x) (F x) (E x)
      (LinearMap.id : V →ₗ[R] V) LinearMap.id) i) j
  rw [he]
  exact h

local instance instAutomaticCoefficientTopology {n k : Nat}
    [tW : TopologicalSpace W] : TopologicalSpace (Index n k → W) :=
  coefficientTopology n k tW

local instance instAutomaticCoefficientTotalTopology {n k : Nat}
    [tW : TopologicalSpace W] :
    TopologicalSpace (X × (Index n k → W)) := coefficientTotalTopology n k tX tW

variable [AddCommGroup W] [Module R W] [TopologicalSpace W]

variable (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
  (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
  (hinv : InverseNeighborhoodContinuous (R := R))
  (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
  (hsmul : JointNeighborhoodContinuous (fun a : R => fun w : W => a • w))

/-- A genuine total-space homeomorphism from continuity of the original
coordinate matrix alone. The continuity of its inverse is proved by Cramer. -/
def coefficientPullbackTotalHomeomorphOfContinuousMatrix {n k : Nat}
    (E : X → U ≃ₗ[R] (Fin n → R)) (F : X → V ≃ₗ[R] (Fin n → R))
    (L : X → U ≃ₗ[R] V)
    (hA : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (F x) (L x).toLinearMap i j)) :
    (X × (Index n k → W)) ≃ₜ (X × (Index n k → W)) :=
  coefficientPullbackTotalHomeomorph hadd hmul hWadd hsmul E F L hA
    (continuous_inverse_linearCoordinateMatrix hadd hmul hinv E F L hA)

@[simp] theorem coefficientPullbackTotalHomeomorphOfContinuousMatrix_apply {n k : Nat}
    (E : X → U ≃ₗ[R] (Fin n → R)) (F : X → V ≃ₗ[R] (Fin n → R))
    (L : X → U ≃ₗ[R] V)
    (hA : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (F x) (L x).toLinearMap i j))
    (p : X × (Index n k → W)) :
    coefficientPullbackTotalHomeomorphOfContinuousMatrix hadd hmul hinv hWadd hsmul E F L hA p =
      (p.1, coefficientPullback (E p.1) (F p.1) (L p.1).toLinearMap p.2) := rfl

@[simp] theorem coefficientPullbackTotalHomeomorphOfContinuousMatrix_symm_apply {n k : Nat}
    (E : X → U ≃ₗ[R] (Fin n → R)) (F : X → V ≃ₗ[R] (Fin n → R))
    (L : X → U ≃ₗ[R] V)
    (hA : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (E x) (F x) (L x).toLinearMap i j))
    (p : X × (Index n k → W)) :
    (coefficientPullbackTotalHomeomorphOfContinuousMatrix hadd hmul hinv hWadd hsmul
      E F L hA).symm p =
        (p.1, coefficientPullback (F p.1) (E p.1) (L p.1).symm.toLinearMap p.2) := rfl

/-- Actual coordinate-change homeomorphisms require only one direction of
transition-matrix continuity when scalar inversion is continuous away from zero. -/
def coordinateTotalHomeomorphOfContinuousMatrix {n k : Nat}
    (E F : X → V ≃ₗ[R] (Fin n → R))
    (hEF : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (LinearMap.id : V →ₗ[R] V) i j)) :
    (X × (Index n k → W)) ≃ₜ (X × (Index n k → W)) :=
  coordinateTotalHomeomorph hadd hmul hWadd hsmul E F hEF
    (continuous_reverse_coordinateMatrix hadd hmul hinv E F hEF)

@[simp] theorem coordinateTotalHomeomorphOfContinuousMatrix_apply {n k : Nat}
    (E F : X → V ≃ₗ[R] (Fin n → R))
    (hEF : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (LinearMap.id : V →ₗ[R] V) i j))
    (p : X × (Index n k → W)) :
    coordinateTotalHomeomorphOfContinuousMatrix hadd hmul hinv hWadd hsmul E F hEF p =
      (p.1, coordinateChange (E p.1) (F p.1) p.2) := rfl

@[simp] theorem coordinateTotalHomeomorphOfContinuousMatrix_symm_apply {n k : Nat}
    (E F : X → V ≃ₗ[R] (Fin n → R))
    (hEF : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (LinearMap.id : V →ₗ[R] V) i j))
    (p : X × (Index n k → W)) :
    (coordinateTotalHomeomorphOfContinuousMatrix hadd hmul hinv hWadd hsmul E F hEF).symm p =
      (p.1, coordinateChange (F p.1) (E p.1) p.2) := rfl

theorem coordinateTotalHomeomorphOfContinuousMatrix_base {n k : Nat}
    (E F : X → V ≃ₗ[R] (Fin n → R))
    (hEF : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (LinearMap.id : V →ₗ[R] V) i j))
    (p : X × (Index n k → W)) :
    (coordinateTotalHomeomorphOfContinuousMatrix hadd hmul hinv hWadd hsmul E F hEF p).1 = p.1 := rfl

theorem coordinateTotalHomeomorphOfContinuousMatrix_symm {n k : Nat}
    (E F : X → V ≃ₗ[R] (Fin n → R))
    (hEF : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (LinearMap.id : V →ₗ[R] V) i j)) :
    (coordinateTotalHomeomorphOfContinuousMatrix (W := W) (k := k)
      hadd hmul hinv hWadd hsmul E F hEF).symm =
        coordinateTotalHomeomorphOfContinuousMatrix hadd hmul hinv hWadd hsmul F E
          (continuous_reverse_coordinateMatrix hadd hmul hinv E F hEF) := by
  apply Homeomorph.ext
  intro p
  rfl

theorem coordinateTotalHomeomorphOfContinuousMatrix_refl {n k : Nat}
    (E : X → V ≃ₗ[R] (Fin n → R)) :
    coordinateTotalHomeomorphOfContinuousMatrix (W := W) (k := k)
      hadd hmul hinv hWadd hsmul E E (continuous_identity_linearCoordinateMatrix E) =
        Homeomorph.refl (X × (Index n k → W)) := by
  apply Homeomorph.ext
  intro p
  apply Prod.ext
  · rfl
  · change coordinateChange (E p.1) (E p.1) p.2 = p.2
    rw [coordinateChange_refl]
    rfl

/-- The actual homeomorphism cocycle, with continuity of reverse and composite
matrices derived from the two original directed continuity hypotheses. -/
theorem coordinateTotalHomeomorphOfContinuousMatrix_trans {n k : Nat}
    (E F G : X → V ≃ₗ[R] (Fin n → R))
    (hEF : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (LinearMap.id : V →ₗ[R] V) i j))
    (hFG : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (G x) (F x) (LinearMap.id : V →ₗ[R] V) i j)) :
    (coordinateTotalHomeomorphOfContinuousMatrix (W := W) (k := k)
      hadd hmul hinv hWadd hsmul E F hEF).trans
      (coordinateTotalHomeomorphOfContinuousMatrix hadd hmul hinv hWadd hsmul F G hFG) =
        coordinateTotalHomeomorphOfContinuousMatrix hadd hmul hinv hWadd hsmul E G
          (continuous_coordinateMatrix_trans hadd hmul E F G hEF hFG) := by
  apply Homeomorph.ext
  intro p
  apply Prod.ext
  · rfl
  · exact coordinateChange_trans_apply (E p.1) (F p.1) (G p.1) p.2

include hadd hmul hinv hWadd hsmul in
/-- Frame-independence of continuous coefficient families from a single
directed transition-matrix continuity hypothesis. -/
theorem continuous_coefficients_coordinate_iff_of_continuousMatrix {n k : Nat}
    (E F : X → V ≃ₗ[R] (Fin n → R))
    (hEF : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (LinearMap.id : V →ₗ[R] V) i j))
    (a : X → V [⋀^Fin k]→ₗ[R] W) :
    Continuous (fun x => coefficientsWithValues (E x) (a x)) ↔
      Continuous (fun x => coefficientsWithValues (F x) (a x)) :=
  continuous_coefficients_coordinate_iff hadd hmul hWadd hsmul E F hEF
    (continuous_reverse_coordinateMatrix hadd hmul hinv E F hEF) a

end Lee.ChoiceFree.ExteriorBasis
end -- Close the original anonymous public section.
end LeeChoiceFreePart86

/-! Part 87: Lee.LinearAlgebra.ChoiceFreeExteriorEvaluationContinuity
Source SHA256: c8b10de3b7a8acce6a2fed78d87a38174af7553c7224103812f61ab0377ee6f8
-/
section LeeChoiceFreePart87




/-!
# Continuous evaluation and contraction in supplied exterior coordinates

Actual reconstructed alternating maps are evaluated by literal finite sums
of determinants times module-valued coefficients. Continuous coefficients
and continuous coordinate entries of the argument vectors therefore give
native continuous values. This is also an equivalence: testing every such
argument family detects continuity of all increasing coefficients.

The coordinate equivalences may vary with the parameter. Their inverse
vectors have constant coordinate entries, so the evaluation theorem yields
continuity of the actual contraction coefficients, including degree zero.
No topology on the domain module or space of forms is selected here.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.ExteriorBasis

open IncreasingIndices Exterior
open Lee.Topology.ChoiceFree

variable {X R V W : Type*} [Field R] [CharZero R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Evaluation of an actual coordinate wedge is its selected coordinate determinant. -/
theorem basisForm_apply_determinant {N k : Nat} (E : V ≃ₗ[R] (Fin N → R))
    (I : Index N k) (v : Fin k → V) :
    basisForm E I v = signedDeterminant (fun i j => E (v j) (I.val i)) :=
  coordinateMulticovector_apply E.toLinearMap I.val v

/-- Literal determinant evaluation of the actual module-valued synthesis map. -/
theorem synthesizeWithValues_apply_determinants {N k : Nat}
    (E : V ≃ₗ[R] (Fin N → R)) (c : Index N k → W) (v : Fin k → V) :
    synthesizeWithValues E c v =
      ((indexList N k).map fun I =>
        signedDeterminant (fun i j => E (v j) (I.val i)) • c I).sum := by
  rw [synthesizeWithValues_apply]
  apply congrArg List.sum
  apply List.map_congr_left
  intro I _
  rw [basisForm_apply_determinant]

/-- Actual alternating maps evaluate by their proved increasing-coordinate reconstruction. -/
theorem alternating_apply_determinants {N k : Nat} (E : V ≃ₗ[R] (Fin N → R))
    (a : V [⋀^Fin k]→ₗ[R] W) (v : Fin k → V) :
    a v = ((indexList N k).map fun I =>
      signedDeterminant (fun i j => E (v j) (I.val i)) •
        coefficientsWithValues E a I).sum := by
  have h := synthesizeWithValues_apply_determinants E (coefficientsWithValues E a) v
  rw [synthesizeWithValues_coefficients] at h
  exact h

variable [TopologicalSpace X] [TopologicalSpace R] [TopologicalSpace W]

omit [CharZero R] in
/-- The entries of any selected moving coordinate frame are constant, hence continuous. -/
theorem continuous_coordinate_frame {N k : Nat}
    (E : X → V ≃ₗ[R] (Fin N → R)) (J : Fin k → Fin N) (i : Fin N) (j : Fin k) :
    Continuous (fun x => E x (FiniteCoordinates.basisVector (E x) (J j)) i) := by
  have h : (fun x => E x (FiniteCoordinates.basisVector (E x) (J j)) i) =
      fun _ : X => FiniteCoordinates.standard (R := R) (J j) i := by
    funext x
    exact congrFun (FiniteCoordinates.coordinates_basisVector (E x) (J j)) i
  rw [h]
  exact continuous_constant _

/-- Continuous coordinate entries of argument vectors give continuous values
of each actual moving coordinate wedge. -/
theorem continuous_basisForm_apply
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    {N k : Nat} (E : X → V ≃ₗ[R] (Fin N → R)) (I : Index N k)
    (v : X → Fin k → V)
    (hv : ∀ i j, Continuous (fun x => E x (v x j) i)) :
    Continuous (fun x => basisForm (E x) I (v x)) := by
  simpa only [basisForm_apply_determinant] using
    continuous_signedDeterminant hadd hmul
      (fun x i j => E x (v x j) (I.val i)) (fun i j => hv (I.val i) j)

/-- Actual reconstructed values vary continuously when their coefficients
and the coordinate entries of the argument vectors vary continuously. -/
theorem continuous_synthesizeWithValues_apply
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    (hsmul : JointNeighborhoodContinuous (fun a : R => fun w : W => a • w))
    {N k : Nat} (E : X → V ≃ₗ[R] (Fin N → R))
    (c : X → Index N k → W) (hc : ∀ I, Continuous (fun x => c x I))
    (v : X → Fin k → V)
    (hv : ∀ i j, Continuous (fun x => E x (v x j) i)) :
    Continuous (fun x => synthesizeWithValues (E x) (c x) (v x)) := by
  have h : Continuous (fun x => ((indexList N k).map fun I =>
      basisForm (E x) I (v x) • c x I).sum) := by
    apply continuous_list_sum hWadd
    intro I _
    exact continuous_binary_of_jointNeighborhoodContinuous hsmul
      (fun x => basisForm (E x) I (v x)) (fun x => c x I)
      (continuous_basisForm_apply hadd hmul E I v hv) (hc I)
  simpa only [synthesizeWithValues_apply] using h

/-- Actual alternating-map families with continuous coefficients evaluate
continuously on every family of arguments with continuous coordinate entries. -/
theorem continuous_alternating_apply
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    (hsmul : JointNeighborhoodContinuous (fun a : R => fun w : W => a • w))
    {N k : Nat} (E : X → V ≃ₗ[R] (Fin N → R))
    (a : X → V [⋀^Fin k]→ₗ[R] W)
    (ha : ∀ I, Continuous (fun x => coefficientsWithValues (E x) (a x) I))
    (v : X → Fin k → V)
    (hv : ∀ i j, Continuous (fun x => E x (v x j) i)) :
    Continuous (fun x => a x (v x)) := by
  have h := continuous_synthesizeWithValues_apply hadd hmul hWadd hsmul E
    (fun x => coefficientsWithValues (E x) (a x)) ha v hv
  simpa only [synthesizeWithValues_coefficients] using h

/-- Testing all coordinate-continuous argument families is equivalent to
continuity of the increasing coefficients, even for varying coordinates. -/
theorem continuous_coefficients_iff_evaluation
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    (hsmul : JointNeighborhoodContinuous (fun a : R => fun w : W => a • w))
    {N k : Nat} (E : X → V ≃ₗ[R] (Fin N → R))
    (a : X → V [⋀^Fin k]→ₗ[R] W) :
    (∀ I, Continuous (fun x => coefficientsWithValues (E x) (a x) I)) ↔
      ∀ v : X → Fin k → V,
        (∀ i j, Continuous (fun x => E x (v x j) i)) →
          Continuous (fun x => a x (v x)) := by
  constructor
  · intro ha v hv
    exact continuous_alternating_apply hadd hmul hWadd hsmul E a ha v hv
  · intro h I
    exact h (fun x j => FiniteCoordinates.basisVector (E x) (I.val j))
      (continuous_coordinate_frame E I.val)

/-- Actual contraction evaluates continuously on coordinate-continuous
families of the inserted vector and remaining arguments. -/
theorem continuous_interior_apply
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    (hsmul : JointNeighborhoodContinuous (fun a : R => fun w : W => a • w))
    {N k : Nat} (E : X → V ≃ₗ[R] (Fin N → R))
    (a : X → V [⋀^Fin (k + 1)]→ₗ[R] W)
    (ha : ∀ I, Continuous (fun x => coefficientsWithValues (E x) (a x) I))
    (v : X → V) (hv : ∀ i, Continuous (fun x => E x (v x) i))
    (w : X → Fin k → V)
    (hw : ∀ i j, Continuous (fun x => E x (w x j) i)) :
    Continuous (fun x => interior (v x) (a x) (w x)) := by
  apply continuous_alternating_apply hadd hmul hWadd hsmul E a ha
    (fun x => Fin.cons (v x) (w x))
  intro i j
  refine Fin.cases ?_ (fun j => ?_) j
  · simpa only [Fin.cons_zero] using hv i
  · simpa only [Fin.cons_succ] using hw i j

/-- Every increasing coefficient of actual contraction is continuous. -/
theorem continuous_coefficients_interior
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    (hsmul : JointNeighborhoodContinuous (fun a : R => fun w : W => a • w))
    {N k : Nat} (E : X → V ≃ₗ[R] (Fin N → R))
    (a : X → V [⋀^Fin (k + 1)]→ₗ[R] W)
    (ha : ∀ I, Continuous (fun x => coefficientsWithValues (E x) (a x) I))
    (v : X → V) (hv : ∀ i, Continuous (fun x => E x (v x) i))
    (J : Index N k) :
    Continuous (fun x => coefficientsWithValues (E x) (interior (v x) (a x)) J) :=
  continuous_interior_apply hadd hmul hWadd hsmul E a ha v hv
    (fun x j => FiniteCoordinates.basisVector (E x) (J.val j))
    (continuous_coordinate_frame E J.val)

/-- Contraction preserves continuous coefficients in every degree, with the
explicit zero contraction in degree zero. -/
theorem continuous_coefficients_interiorDegree
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    (hsmul : JointNeighborhoodContinuous (fun a : R => fun w : W => a • w))
    {N k : Nat} (E : X → V ≃ₗ[R] (Fin N → R))
    (a : X → V [⋀^Fin k]→ₗ[R] W)
    (ha : ∀ I, Continuous (fun x => coefficientsWithValues (E x) (a x) I))
    (v : X → V) (hv : ∀ i, Continuous (fun x => E x (v x) i))
    (J : Index N (k - 1)) :
    Continuous (fun x => coefficientsWithValues (E x) (interiorDegree k (v x) (a x)) J) := by
  cases k with
  | zero => exact continuous_constant 0
  | succ k => exact continuous_coefficients_interior hadd hmul hWadd hsmul E a ha v hv J

end Lee.ChoiceFree.ExteriorBasis
end -- Close the original anonymous public section.
end LeeChoiceFreePart87

/-! Part 88: Lee.LinearAlgebra.ChoiceFreeExteriorWedgeContinuity
Source SHA256: 4a48622f63042f71f3457d5549d21c36570e8ff57c5753b32ae64a9b0dbbb457
-/
section LeeChoiceFreePart88





/-!
# Continuous exterior multiplication in supplied coordinates

The actual scalar exterior product has continuous evaluation and coefficients
when its two input form families have continuous increasing coefficients.
The proof uses the previously proved finite signed-permutation formula.
Only scalar addition and multiplication vary; all factorial inverses are
constants, so no continuity hypothesis on inversion is required.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.ExteriorBasis

open IncreasingIndices Exterior
open Lee.Topology.ChoiceFree

variable {X R V : Type*} [Field R] [CharZero R]
  [AddCommGroup V] [Module R V]
  [TopologicalSpace X] [TopologicalSpace R]

local instance wedgeContinuityDirectInv : Inv R := DivisionRing.toDivInvMonoid.toInv

/-- Continuous coefficients and coordinate-continuous argument vectors give
continuous values of the actual exterior product. -/
theorem continuous_wedge_apply
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    {N m n : Nat} (E : X → V ≃ₗ[R] (Fin N → R))
    (a : X → V [⋀^Fin m]→ₗ[R] R)
    (b : X → V [⋀^Fin n]→ₗ[R] R)
    (ha : ∀ I, Continuous (fun x => coefficientsWithValues (E x) (a x) I))
    (hb : ∀ I, Continuous (fun x => coefficientsWithValues (E x) (b x) I))
    (v : X → Fin (m + n) → V)
    (hv : ∀ i j, Continuous (fun x => E x (v x j) i)) :
    Continuous (fun x => wedge (a x) (b x) (v x)) := by
  have hsum : Continuous (fun x =>
      ((Permutations.finPermList (m + n)).map fun σ =>
        PermutationSign.sign (R := R) σ *
          (a x (leftArgs (v x ∘ σ)) * b x (rightArgs (v x ∘ σ)))).sum) := by
    apply continuous_list_sum hadd
    intro σ _
    apply continuous_binary_of_jointNeighborhoodContinuous hmul
      (fun _ : X => PermutationSign.sign (R := R) σ)
      (fun x => a x (leftArgs (v x ∘ σ)) * b x (rightArgs (v x ∘ σ)))
      (continuous_constant _)
    apply continuous_binary_of_jointNeighborhoodContinuous hmul
      (fun x => a x (leftArgs (v x ∘ σ)))
      (fun x => b x (rightArgs (v x ∘ σ)))
    · exact continuous_alternating_apply hadd hmul hadd hmul E a ha
        (fun x => leftArgs (v x ∘ σ)) (fun i j => hv i (σ (Fin.castAdd n j)))
    · exact continuous_alternating_apply hadd hmul hadd hmul E b hb
        (fun x => rightArgs (v x ∘ σ)) (fun i j => hv i (σ (Fin.natAdd m j)))
  have h := continuous_binary_of_jointNeighborhoodContinuous hmul
    (fun _ : X => ((m.factorial : R) * (n.factorial : R))⁻¹)
    (fun x => ((Permutations.finPermList (m + n)).map fun σ =>
      PermutationSign.sign (R := R) σ *
        (a x (leftArgs (v x ∘ σ)) * b x (rightArgs (v x ∘ σ)))).sum)
    (continuous_constant _) hsum
  have he : (fun x => wedge (a x) (b x) (v x)) =
      fun x => ((m.factorial : R) * (n.factorial : R))⁻¹ *
        ((Permutations.finPermList (m + n)).map fun σ =>
          PermutationSign.sign (R := R) σ *
            (a x (leftArgs (v x ∘ σ)) * b x (rightArgs (v x ∘ σ)))).sum := by
    funext x
    exact wedge_signed_sum (a x) (b x) (v x)
  rw [he]
  exact h

/-- Every coefficient of the actual exterior product of two continuous
coefficient families is continuous, including the zero-degree cases. -/
theorem continuous_coefficients_wedge
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    {N m n : Nat} (E : X → V ≃ₗ[R] (Fin N → R))
    (a : X → V [⋀^Fin m]→ₗ[R] R)
    (b : X → V [⋀^Fin n]→ₗ[R] R)
    (ha : ∀ I, Continuous (fun x => coefficientsWithValues (E x) (a x) I))
    (hb : ∀ I, Continuous (fun x => coefficientsWithValues (E x) (b x) I))
    (J : Index N (m + n)) :
    Continuous (fun x => coefficientsWithValues (E x) (wedge (a x) (b x)) J) :=
  continuous_wedge_apply hadd hmul E a b ha hb
    (fun x j => FiniteCoordinates.basisVector (E x) (J.val j))
    (continuous_coordinate_frame E J.val)

/-- Exterior multiplication of two actually synthesized coefficient families
has continuous coefficients whenever the input coefficient functions do. -/
theorem continuous_coefficients_wedge_synthesize
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    {N m n : Nat} (E : X → V ≃ₗ[R] (Fin N → R))
    (c : X → Index N m → R) (d : X → Index N n → R)
    (hc : ∀ I, Continuous (fun x => c x I))
    (hd : ∀ I, Continuous (fun x => d x I))
    (J : Index N (m + n)) :
    Continuous (fun x => coefficientsWithValues (E x)
      (wedge (synthesizeWithValues (E x) (c x)) (synthesizeWithValues (E x) (d x))) J) := by
  apply continuous_coefficients_wedge hadd hmul E
    (fun x => synthesizeWithValues (E x) (c x))
    (fun x => synthesizeWithValues (E x) (d x))
  · intro I
    simpa only [coefficientsWithValues_synthesize] using hc I
  · intro I
    simpa only [coefficientsWithValues_synthesize] using hd I

end Lee.ChoiceFree.ExteriorBasis
end -- Close the original anonymous public section.
end LeeChoiceFreePart88

/-! Part 89: Lee.LinearAlgebra.ChoiceFreeGeneralLinearGroup
Source SHA256: e518adfb15c290ca7976200188bfd57184dba53f1d8a3deaf747caa938905250
-/
section LeeChoiceFreePart89





/-!
# An actual group of nonsingular finite matrices

The carrier consists of actual finite matrix functions with nonzero explicit
signed determinant. Multiplication is the literal finite matrix product and
inversion is the constructed Cramer matrix. Matrix algebra follows from the
actual coordinate action, and every group law is proved.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Exterior

open ExteriorBasis

variable {R : Type*} [Field R]

local instance generalLinearDirectInv : Inv R := DivisionRing.toDivInvMonoid.toInv

/-- The actual coordinate action determines every matrix entry. -/
theorem matrixLinear_injective {m n : Nat} :
    Function.Injective (matrixLinear : (Fin m → Fin n → R) →
      ((Fin n → R) →ₗ[R] (Fin m → R))) := by
  intro A B h
  funext i j
  have he := congrArg
    (fun L : (Fin n → R) →ₗ[R] (Fin m → R) => L (FiniteCoordinates.standard j) i) h
  rw [matrixLinear_column, matrixLinear_column] at he
  exact he

/-- The matrix of its own actual action in the standard coordinates is unchanged. -/
theorem linearCoordinateMatrix_matrixLinear {m n : Nat} (A : Fin m → Fin n → R) :
    linearCoordinateMatrix (LinearEquiv.refl R (Fin n → R))
      (LinearEquiv.refl R (Fin m → R)) (matrixLinear A) = A := by
  funext i j
  exact congrFun (matrixLinear_column A j) i

/-- Literal matrix multiplication agrees with composition of the actual actions. -/
theorem matrixLinear_matrixProduct {l m n : Nat}
    (A : Fin l → Fin m → R) (B : Fin m → Fin n → R) :
    matrixLinear (matrixProduct A B) = (matrixLinear A).comp (matrixLinear B) := by
  have h := linearCoordinateMatrix_comp (LinearEquiv.refl R (Fin n → R))
    (LinearEquiv.refl R (Fin m → R)) (LinearEquiv.refl R (Fin l → R))
    (matrixLinear B) (matrixLinear A)
  rw [linearCoordinateMatrix_matrixLinear, linearCoordinateMatrix_matrixLinear] at h
  apply LinearMap.ext
  intro v
  rw [← h]
  exact matrixLinear_linearCoordinateMatrix (LinearEquiv.refl R (Fin n → R))
    (LinearEquiv.refl R (Fin l → R)) ((matrixLinear A).comp (matrixLinear B)) v

/-- The explicit identity matrix acts as the identity linear map. -/
theorem matrixLinear_identityMatrix (n : Nat) :
    matrixLinear (identityMatrix (R := R) n) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  have h := matrixLinear_linearCoordinateMatrix (LinearEquiv.refl R (Fin n → R))
    (LinearEquiv.refl R (Fin n → R)) (LinearMap.id : (Fin n → R) →ₗ[R] (Fin n → R)) v
  rw [linearCoordinateMatrix_id] at h
  exact h

theorem matrixProduct_assoc {k l m n : Nat}
    (A : Fin k → Fin l → R) (B : Fin l → Fin m → R) (C : Fin m → Fin n → R) :
    matrixProduct (matrixProduct A B) C = matrixProduct A (matrixProduct B C) := by
  apply matrixLinear_injective
  rw [matrixLinear_matrixProduct, matrixLinear_matrixProduct,
    matrixLinear_matrixProduct, matrixLinear_matrixProduct]
  rfl

theorem matrixProduct_identity_left {m n : Nat} (A : Fin m → Fin n → R) :
    matrixProduct (identityMatrix m) A = A := by
  apply matrixLinear_injective
  rw [matrixLinear_matrixProduct, matrixLinear_identityMatrix]
  rfl

theorem matrixProduct_identity_right {m n : Nat} (A : Fin m → Fin n → R) :
    matrixProduct A (identityMatrix n) = A := by
  apply matrixLinear_injective
  rw [matrixLinear_matrixProduct, matrixLinear_identityMatrix]
  rfl

/-- Actual square matrices with nonzero explicit signed determinant. -/
abbrev NonsingularMatrix (R : Type*) [Field R] (n : Nat) :=
  {A : Fin n → Fin n → R // signedDeterminant A ≠ 0}

variable [CharZero R]

/-- Product closure is proved from determinant multiplicativity and explicit
field cancellation, without a choice-bearing zero-divisor instance. -/
theorem signedDeterminant_matrixProduct_ne_zero {n : Nat}
    (A B : Fin n → Fin n → R)
    (hA : signedDeterminant A ≠ 0) (hB : signedDeterminant B ≠ 0) :
    signedDeterminant (matrixProduct A B) ≠ 0 := by
  rw [signedDeterminant_matrixProduct]
  intro h
  have he := congrArg (fun r : R => (signedDeterminant A)⁻¹ * r) h
  rw [← mul_assoc, inv_mul_cancel₀ hA, one_mul, mul_zero] at he
  exact hB he

/-- The group operations are the actual finite product and constructed Cramer inverse. -/
instance nonsingularMatrixGroup (n : Nat) : Group (NonsingularMatrix R n) where
  mul A B := ⟨matrixProduct A.val B.val,
    signedDeterminant_matrixProduct_ne_zero A.val B.val A.property B.property⟩
  one := ⟨identityMatrix n, by rw [signedDeterminant_identityMatrix]; exact one_ne_zero⟩
  inv A := ⟨cramerMatrix A.val, signedDeterminant_cramerMatrix_ne_zero A.val A.property⟩
  mul_assoc A B C := Subtype.ext (matrixProduct_assoc A.val B.val C.val)
  one_mul A := Subtype.ext (matrixProduct_identity_left A.val)
  mul_one A := Subtype.ext (matrixProduct_identity_right A.val)
  inv_mul_cancel A := Subtype.ext (cramerMatrix_left_inverse A.val A.property)

@[simp] theorem nonsingularMatrix_mul_val {n : Nat} (A B : NonsingularMatrix R n) :
    (A * B).val = matrixProduct A.val B.val := rfl

@[simp] theorem nonsingularMatrix_one_val (n : Nat) :
    (1 : NonsingularMatrix R n).val = identityMatrix n := rfl

@[simp] theorem nonsingularMatrix_inv_val {n : Nat} (A : NonsingularMatrix R n) :
    (A⁻¹).val = cramerMatrix A.val := rfl

/-- The actual group element acts by the supplied determinant-based linear equivalence. -/
def nonsingularMatrixEquiv {n : Nat} (A : NonsingularMatrix R n) :
    (Fin n → R) ≃ₗ[R] (Fin n → R) := matrixEquivOfDetNeZero A.val A.property

@[simp] theorem nonsingularMatrixEquiv_apply {n : Nat} (A : NonsingularMatrix R n)
    (v : Fin n → R) : nonsingularMatrixEquiv A v = matrixLinear A.val v := rfl

theorem nonsingularMatrixEquiv_one (n : Nat) :
    nonsingularMatrixEquiv (1 : NonsingularMatrix R n) = LinearEquiv.refl R (Fin n → R) := by
  apply LinearEquiv.ext
  intro v
  exact congrArg (fun L : (Fin n → R) →ₗ[R] (Fin n → R) => L v)
    (matrixLinear_identityMatrix n)

theorem nonsingularMatrixEquiv_mul {n : Nat} (A B : NonsingularMatrix R n) :
    nonsingularMatrixEquiv (A * B) =
      (nonsingularMatrixEquiv B).trans (nonsingularMatrixEquiv A) := by
  apply LinearEquiv.ext
  intro v
  exact congrArg (fun L : (Fin n → R) →ₗ[R] (Fin n → R) => L v)
    (matrixLinear_matrixProduct A.val B.val)

theorem nonsingularMatrixEquiv_inv {n : Nat} (A : NonsingularMatrix R n) :
    nonsingularMatrixEquiv A⁻¹ = (nonsingularMatrixEquiv A).symm := by
  apply LinearEquiv.ext
  intro v
  rfl

/-- The actual linear action faithfully distinguishes the nonsingular matrices. -/
theorem nonsingularMatrixEquiv_injective {n : Nat} :
    Function.Injective (nonsingularMatrixEquiv : NonsingularMatrix R n →
      ((Fin n → R) ≃ₗ[R] (Fin n → R))) := by
  intro A B h
  apply Subtype.ext
  apply matrixLinear_injective
  exact congrArg LinearEquiv.toLinearMap h

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart89

/-! Part 90: Lee.LinearAlgebra.ChoiceFreeGeneralLinearTopology
Source SHA256: 19aedd30e6913596325ed1f74546c2a7d9b0e142d4e834c43bf15c8422bc1180
-/
section LeeChoiceFreePart90






/-!
# Continuous operations on the actual nonsingular-matrix group

The matrix carrier has the certified iterated product topology, and the actual
group carrier has its certified subspace topology. Multiplication, inversion,
and the actual action on coordinate vectors are native continuous functions.
Only scalar addition, multiplication, and reciprocal away from zero are
assumed continuous. All finite dimensions, including zero, are covered.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Exterior

open Lee.Topology.ChoiceFree

variable {X R : Type*}

/-- The actual finite matrix carrier with its certified iterated product topology. -/
@[instance_reducible]
def matrixTopology (m n : Nat) (tR : TopologicalSpace R) :
    TopologicalSpace (Fin m → Fin n → R) :=
  piTopology (fun _ => piTopology (fun _ => tR))

local instance generalLinearVectorTopology {n : Nat} [tR : TopologicalSpace R] :
    TopologicalSpace (Fin n → R) := piTopology (fun _ => tR)

local instance generalLinearMatrixTopology {m n : Nat} [tR : TopologicalSpace R] :
    TopologicalSpace (Fin m → Fin n → R) := matrixTopology m n tR

local instance generalLinearProductTopology {A B : Type*}
    [tA : TopologicalSpace A] [tB : TopologicalSpace B] :
    TopologicalSpace (A × B) := productTopology tA tB

variable [TopologicalSpace X] [tR : TopologicalSpace R]

/-- Continuity of an actual matrix family is exactly continuity of all entries. -/
theorem matrix_continuous_iff {m n : Nat} (A : X → Fin m → Fin n → R) :
    Continuous A ↔ ∀ i j, Continuous (fun x => A x i j) := by
  constructor
  · intro hA i j
    exact (pi_continuous_iff _).1 ((pi_continuous_iff A).1 hA i) j
  · intro hA
    apply (pi_continuous_iff A).2
    intro i
    exact (pi_continuous_iff _).2 (hA i)

/-- Every entry evaluation on the actual matrix carrier is continuous. -/
theorem continuous_matrix_entry {m n : Nat} (i : Fin m) (j : Fin n) :
    Continuous (fun A : Fin m → Fin n → R => A i j) :=
  (continuous_pi_eval j).comp (continuous_pi_eval i)

variable [Field R]

local instance generalLinearTopologyDirectInv : Inv R := DivisionRing.toDivInvMonoid.toInv

/-- The nonsingular matrices carry the certified subspace topology of matrix space. -/
@[instance_reducible]
def nonsingularMatrixTopology (n : Nat) (tR : TopologicalSpace R) :
    TopologicalSpace (NonsingularMatrix R n) :=
  @subspaceTopology (Fin n → Fin n → R) (matrixTopology n n tR)
    {A | signedDeterminant A ≠ 0}

local instance generalLinearSubspaceTopology {n : Nat} :
    TopologicalSpace (NonsingularMatrix R n) := nonsingularMatrixTopology n tR

/-- The inclusion of the actual group carrier into matrix space is continuous. -/
theorem continuous_nonsingular_val {n : Nat} :
    Continuous (Subtype.val : NonsingularMatrix R n → Fin n → Fin n → R) :=
  (subspaceInclusion {A : Fin n → Fin n → R | signedDeterminant A ≠ 0}).continuous

/-- A family of nonsingular matrices is continuous exactly when its entries are. -/
theorem nonsingular_continuous_iff {n : Nat} (A : X → NonsingularMatrix R n) :
    Continuous A ↔ ∀ i j, Continuous (fun x => (A x).val i j) := by
  exact (subspace_continuous_iff
    {B : Fin n → Fin n → R | signedDeterminant B ≠ 0} A).trans
      (matrix_continuous_iff (fun x => (A x).val))

/-- Every scalar entry on the actual nonsingular-matrix carrier is continuous. -/
theorem continuous_nonsingular_entry {n : Nat} (i j : Fin n) :
    Continuous (fun A : NonsingularMatrix R n => A.val i j) :=
  (continuous_matrix_entry i j).comp continuous_nonsingular_val

variable (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
  (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))

include hadd hmul

/-- Literal finite matrix products preserve continuity of actual matrix families. -/
theorem continuous_matrixProduct {l m n : Nat}
    (A : X → Fin l → Fin m → R) (B : X → Fin m → Fin n → R)
    (hA : Continuous A) (hB : Continuous B) :
    Continuous (fun x => matrixProduct (A x) (B x)) := by
  apply (matrix_continuous_iff _).2
  intro i j
  apply continuous_list_sum hadd
  intro k _
  exact continuous_binary_of_jointNeighborhoodContinuous hmul
    (fun x => A x i k) (fun x => B x k j)
    ((matrix_continuous_iff A).1 hA i k) ((matrix_continuous_iff B).1 hB k j)

/-- The actual determinant is a continuous scalar function on matrix space. -/
theorem continuous_signedDeterminant_matrixSpace (n : Nat) :
    Continuous (signedDeterminant : (Fin n → Fin n → R) → R) :=
  continuous_signedDeterminant hadd hmul _ continuous_matrix_entry

/-- If the nonzero scalars form an open set, the nonsingular matrices are open. -/
theorem isOpen_nonsingularMatrices (n : Nat) (h0 : IsOpen {a : R | a ≠ 0}) :
    IsOpen {A : Fin n → Fin n → R | signedDeterminant A ≠ 0} :=
  (continuous_signedDeterminant_matrixSpace hadd hmul n).isOpen_preimage _ h0

/-- Literal matrix action preserves continuity for a varying matrix and vector. -/
theorem continuous_matrixLinear_apply {m n : Nat}
    (A : X → Fin m → Fin n → R) (v : X → Fin n → R)
    (hA : Continuous A) (hv : Continuous v) :
    Continuous (fun x => matrixLinear (A x) (v x)) := by
  apply (pi_continuous_iff _).2
  intro i
  apply continuous_list_sum hadd
  intro j _
  exact continuous_binary_of_jointNeighborhoodContinuous hmul
    (fun x => A x i j) (fun x => v x j)
    ((matrix_continuous_iff A).1 hA i j) ((pi_continuous_iff v).1 hv j)

variable [CharZero R]

/-- Multiplication of the actual group is jointly continuous for the certified
product of its subspace topology. -/
theorem continuous_nonsingular_mul {n : Nat} :
    Continuous (fun p : NonsingularMatrix R n × NonsingularMatrix R n => p.1 * p.2) := by
  apply (nonsingular_continuous_iff _).2
  intro i j
  exact (matrix_continuous_iff _).1
    (continuous_matrixProduct hadd hmul
      (fun p : NonsingularMatrix R n × NonsingularMatrix R n => p.1.val)
      (fun p : NonsingularMatrix R n × NonsingularMatrix R n => p.2.val)
      (continuous_nonsingular_val.comp continuous_product_fst)
      (continuous_nonsingular_val.comp continuous_product_snd)) i j

/-- The actual group inverse is continuous, from reciprocal continuity only
away from zero and the derived Cramer formula. -/
theorem continuous_nonsingular_inv
    (hinv : InverseNeighborhoodContinuous (R := R)) {n : Nat} :
    Continuous (fun A : NonsingularMatrix R n => A⁻¹) := by
  apply (nonsingular_continuous_iff _).2
  intro i j
  exact continuous_cramerMatrix_entry hadd hmul hinv
    (fun A : NonsingularMatrix R n => A.val) continuous_nonsingular_entry
    (fun A => A.property) i j

/-- The actual faithful linear action is jointly continuous in the group
element and vector, for certified product and coordinate topologies. -/
theorem continuous_nonsingular_action {n : Nat} :
    Continuous (fun p : NonsingularMatrix R n × (Fin n → R) =>
      nonsingularMatrixEquiv p.1 p.2) :=
  continuous_matrixLinear_apply hadd hmul
    (fun p : NonsingularMatrix R n × (Fin n → R) => p.1.val) Prod.snd
    (continuous_nonsingular_val.comp continuous_product_fst) continuous_product_snd

/-- Actual group multiplication as a native bundled continuous map. -/
def nonsingularMultiplication (n : Nat) :
    C(NonsingularMatrix R n × NonsingularMatrix R n, NonsingularMatrix R n) :=
  ⟨fun p => p.1 * p.2, continuous_nonsingular_mul hadd hmul⟩

/-- Actual group inversion as a native bundled continuous map. -/
def nonsingularInversion (hinv : InverseNeighborhoodContinuous (R := R)) (n : Nat) :
    C(NonsingularMatrix R n, NonsingularMatrix R n) :=
  ⟨fun A => A⁻¹, continuous_nonsingular_inv hadd hmul hinv⟩

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart90

/-! Part 91: Lee.LinearAlgebra.ChoiceFreeCoordinateExistence
Source SHA256: 6a471862451c4454c6a7d8567444d78cd55258d1e8baba11e3675e95bea523de
-/
section LeeChoiceFreePart91




/-!
# Mere existence of finite coordinates

`HasFiniteCoordinates R V` is a proposition. It records that some finite
coordinate equivalence exists, without selecting a dimension or a frame as
public data. Its constructors and transport proofs eliminate existence only
into propositions. The results require only semirings and modules.
-/

@[expose] public section
set_option autoImplicit false

namespace Lee.ChoiceFree.FiniteCoordinates

universe u v w

/-- Some finite coordinate equivalence exists. This is a proposition, not a
selected frame or an extraction function. -/
def HasFiniteCoordinates (R : Type u) (V : Type v)
    [Semiring R] [AddCommMonoid V] [Module R V] : Prop :=
  ∃ n : Nat, Nonempty (V ≃ₗ[R] (Fin n → R))

variable {R : Type u} {V : Type v} {W : Type w}
  [Semiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W]

/-- Actual coordinates imply their mere existence. -/
theorem hasFiniteCoordinates_of_coordinates {n : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) : HasFiniteCoordinates R V :=
  ⟨n, ⟨E⟩⟩

/-- A finite coordinate space has the supplied identity frame. -/
theorem hasFiniteCoordinates_fin (R : Type u) [Semiring R] (n : Nat) :
    HasFiniteCoordinates R (Fin n → R) :=
  hasFiniteCoordinates_of_coordinates (LinearEquiv.refl R (Fin n → R))

/-- Transport existence along an actual linear equivalence. No frame is
extracted from the resulting proposition. -/
theorem hasFiniteCoordinates_transport (E : V ≃ₗ[R] W)
    (hV : HasFiniteCoordinates R V) : HasFiniteCoordinates R W := by
  obtain ⟨n, ⟨F⟩⟩ := hV
  exact hasFiniteCoordinates_of_coordinates (E.symm.trans F)

/-- Mere finite-coordinate existence is invariant under a supplied linear
equivalence. -/
theorem hasFiniteCoordinates_linearEquiv_iff (E : V ≃ₗ[R] W) :
    HasFiniteCoordinates R V ↔ HasFiniteCoordinates R W :=
  ⟨hasFiniteCoordinates_transport E, hasFiniteCoordinates_transport E.symm⟩

/-- The only eliminator supplied here concludes a proposition. In particular,
it does not produce a dimension or frame as data. -/
theorem HasFiniteCoordinates.elim {P : Prop} (hV : HasFiniteCoordinates R V)
    (h : ∀ (n : Nat), (V ≃ₗ[R] (Fin n → R)) → P) : P := by
  obtain ⟨n, ⟨E⟩⟩ := hV
  exact h n E

end Lee.ChoiceFree.FiniteCoordinates
end -- Close the original anonymous public section.
end LeeChoiceFreePart91

/-! Part 92: Lee.LinearAlgebra.ChoiceFreeFiniteCoordinateTopology
Source SHA256: 298c264dab237c35620388e7c3aed755a6bc3eef5b71416e9797e60131e79daf
-/
section LeeChoiceFreePart92





/-!
# Native topologies from supplied finite linear coordinates

A supplied finite linear coordinate equivalence induces a native topology on
the original vector space through the certified product and initial topology
constructions. The actual equivalence is a homeomorphism. Continuity is exactly
coordinatewise continuity, and every actual linear map between such spaces is
continuous from continuity of scalar addition and each fixed scalar multiplier.
Different supplied frames therefore induce equal topologies. All results hold
over a field, including dimension zero, without selecting coordinates.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.FiniteCoordinates

open Lee.Topology.ChoiceFree
open Exterior ExteriorBasis

variable {X R U V : Type*} [Field R]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]

/-- The native topology induced by an actual finite coordinate equivalence. -/
@[instance_reducible]
def finiteCoordinateTopology {n : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (tR : TopologicalSpace R) : TopologicalSpace V :=
  inducedTopology E (piTopology (fun _ => tR))

/-- The supplied coordinate equivalence is an actual homeomorphism. -/
def finiteCoordinatesHomeomorph {n : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (tR : TopologicalSpace R) :
    @Homeomorph V (Fin n → R) (finiteCoordinateTopology E tR)
      (piTopology (fun _ => tR)) :=
  @Homeomorph.mk V (Fin n → R) (finiteCoordinateTopology E tR)
    (piTopology (fun _ => tR)) E.toEquiv (continuous_induced E _) (by
      apply (continuous_to_induced_iff E E.symm
        (piTopology (fun _ => tR)) (piTopology (fun _ => tR))).2
      have h : (E ∘ E.symm) = (id : (Fin n → R) → (Fin n → R)) := by
        funext c
        exact E.apply_symm_apply c
      rw [h]
      exact @Continuous.mk (Fin n → R) (Fin n → R)
        (piTopology (fun _ => tR)) (piTopology (fun _ => tR)) id (fun _ hU => hU))

@[simp] theorem finiteCoordinatesHomeomorph_apply {n : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (tR : TopologicalSpace R) (v : V) :
    finiteCoordinatesHomeomorph E tR v = E v := rfl

@[simp] theorem finiteCoordinatesHomeomorph_symm_apply {n : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (tR : TopologicalSpace R) (c : Fin n → R) :
    (@Homeomorph.symm V (Fin n → R) (finiteCoordinateTopology E tR)
      (piTopology (fun _ => tR)) (finiteCoordinatesHomeomorph E tR)) c = E.symm c := rfl

/-- Continuity into the original vector space is exactly scalar-coordinate
continuity for the topology induced by the supplied frame. -/
theorem finiteCoordinate_continuous_iff {n : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (tR : TopologicalSpace R)
    (tX : TopologicalSpace X) (f : X → V) :
    @Continuous X V tX (finiteCoordinateTopology E tR) f ↔
      ∀ i, @Continuous X R tX tR (fun x => E (f x) i) :=
  (continuous_to_induced_iff E f (piTopology (fun _ => tR)) tX).trans
    (@pi_continuous_iff (Fin n) (fun _ => R) X (fun _ => tR) tX (E ∘ f))

/-- Each actual coordinate function on the original vector space is continuous. -/
theorem continuous_finiteCoordinate_entry {n : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (tR : TopologicalSpace R) (i : Fin n) :
    @Continuous V R (finiteCoordinateTopology E tR) tR (fun v => E v i) := by
  let : TopologicalSpace R := tR
  let : TopologicalSpace V := finiteCoordinateTopology E tR
  let : TopologicalSpace (Fin n → R) := piTopology (fun _ => tR)
  exact (@continuous_pi_eval (Fin n) (fun _ => R) (fun _ => tR) i).comp
    (continuous_induced E (piTopology (fun _ => tR)))

variable [tR : TopologicalSpace R]

/-- Every actual linear map between supplied finite-coordinate spaces is
continuous. Only scalar addition and fixed scalar multiplication are needed. -/
theorem continuous_finiteCoordinate_linearMap_fixed
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hScalar : ∀ r : R, Continuous (fun a : R => r * a))
    {m n : Nat} (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : U →ₗ[R] V) :
    @Continuous U V (finiteCoordinateTopology E tR) (finiteCoordinateTopology F tR) L := by
  let : TopologicalSpace U := finiteCoordinateTopology E tR
  apply (finiteCoordinate_continuous_iff F tR (finiteCoordinateTopology E tR) L).2
  intro i
  have h : @Continuous U R (finiteCoordinateTopology E tR) tR
      (fun u => ((List.finRange m).map fun j =>
        linearCoordinateMatrix E F L i j * E u j).sum) := by
    apply continuous_list_sum hadd
    intro j _
    exact (hScalar (linearCoordinateMatrix E F L i j)).comp
      (continuous_finiteCoordinate_entry E tR j)
  have heq : (fun u => ((List.finRange m).map fun j =>
      linearCoordinateMatrix E F L i j * E u j).sum) = (fun u => F (L u) i) := by
    funext u
    exact congrFun (matrixLinear_linearCoordinateMatrix_coordinates E F L u) i
  rw [heq] at h
  exact h

/-- Joint scalar multiplication implies all fixed scalar multiplier hypotheses. -/
theorem finiteCoordinate_continuous_scalarMultiplier
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b)) (r : R) :
    Continuous (fun a : R => r * a) :=
  continuous_binary_of_jointNeighborhoodContinuous hmul (fun _ : R => r) id
    (continuous_constant r) (@Continuous.mk R R tR tR id (fun _ hU => hU))

/-- Primitive joint scalar addition and multiplication suffice for continuity
of every actual linear map between supplied finite-coordinate spaces. -/
theorem continuous_finiteCoordinate_linearMap
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    {m n : Nat} (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : U →ₗ[R] V) :
    @Continuous U V (finiteCoordinateTopology E tR) (finiteCoordinateTopology F tR) L :=
  continuous_finiteCoordinate_linearMap_fixed hadd
    (finiteCoordinate_continuous_scalarMultiplier hmul) E F L

/-- The topologies from two supplied frames agree under the weaker fixed
scalar multiplier hypotheses; no frame is selected from existence. -/
theorem finiteCoordinateTopology_eq_fixed
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hScalar : ∀ r : R, Continuous (fun a : R => r * a))
    {m n : Nat} (E : V ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R)) :
    finiteCoordinateTopology E tR = finiteCoordinateTopology F tR := by
  apply topology_eq_of_continuous_id
  · exact continuous_finiteCoordinate_linearMap_fixed hadd hScalar E F LinearMap.id
  · exact continuous_finiteCoordinate_linearMap_fixed hadd hScalar F E LinearMap.id

/-- Primitive joint addition and multiplication give equality of the two
native topologies induced by actual finite frames. -/
theorem finiteCoordinateTopology_eq
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    {m n : Nat} (E : V ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R)) :
    finiteCoordinateTopology E tR = finiteCoordinateTopology F tR :=
  finiteCoordinateTopology_eq_fixed hadd (finiteCoordinate_continuous_scalarMultiplier hmul) E F

end Lee.ChoiceFree.FiniteCoordinates
end -- Close the original anonymous public section.
end LeeChoiceFreePart92

/-! Part 93: Lee.LinearAlgebra.ChoiceFreeIntrinsicCoordinateTopology
Source SHA256: 24b4000b6f493379032d6eb91ac0a364d68ccc27c4dd30c56309ab04419312e8
-/
section LeeChoiceFreePart93






/-!
# Intrinsic finite-coordinate topology and automatic linear continuity

The topology is defined by existential frame openness, with no chosen frame.
All existence elimination occurs inside proofs. Continuous linear maps and
continuous linear equivalences retain the supplied algebraic map as data.
Only scalar addition and each fixed scalar multiplier need be continuous.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.FiniteCoordinates

open Lee.Topology.ChoiceFree

variable {X R U V : Type*} [Field R]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]

/-- Openness in at least one finite coordinate frame. -/
def IsIntrinsicCoordinateOpen (tR : TopologicalSpace R) (S : Set V) : Prop :=
  ∃ n : Nat, ∃ E : V ≃ₗ[R] (Fin n → R),
    @IsOpen V (finiteCoordinateTopology E tR) S

variable (tR : TopologicalSpace R)
  (hadd : @JointNeighborhoodContinuous R R R tR tR tR (fun a b : R => a + b))
  (hScalar : ∀ r : R, @Continuous R R tR tR (fun a : R => r * a))

include hadd hScalar in
/-- Existential openness can be tested in any supplied frame. -/
theorem isIntrinsicCoordinateOpen_iff_frame {n : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (S : Set V) :
    IsIntrinsicCoordinateOpen tR S ↔ @IsOpen V (finiteCoordinateTopology E tR) S := by
  constructor
  · rintro ⟨m, F, hS⟩
    exact (finiteCoordinateTopology_eq_fixed (tR := tR) hadd hScalar F E) ▸ hS
  · intro hS
    exact ⟨n, E, hS⟩

/-- A native topology constructed using only mere finite-coordinate existence. -/
@[instance_reducible]
def intrinsicCoordinateTopology (hfinite : HasFiniteCoordinates R V) : TopologicalSpace V where
  IsOpen := IsIntrinsicCoordinateOpen tR
  isOpen_univ := by
    obtain ⟨n, ⟨E⟩⟩ := hfinite
    exact ⟨n, E, (finiteCoordinateTopology E tR).isOpen_univ⟩
  isOpen_inter := by
    intro S T hS hT
    obtain ⟨n, E, hSE⟩ := hS
    exact ⟨n, E, (finiteCoordinateTopology E tR).isOpen_inter S T hSE
      ((isIntrinsicCoordinateOpen_iff_frame tR hadd hScalar E T).1 hT)⟩
  isOpen_sUnion S h := by
    obtain ⟨n, ⟨E⟩⟩ := hfinite
    refine ⟨n, E, (finiteCoordinateTopology E tR).isOpen_sUnion S ?_⟩
    intro T hT
    exact (isIntrinsicCoordinateOpen_iff_frame tR hadd hScalar E T).1 (h T hT)

variable (hfinite : HasFiniteCoordinates R V)

/-- The intrinsic topology agrees with every supplied finite frame. -/
theorem intrinsicCoordinateTopology_eq {n : Nat} (E : V ≃ₗ[R] (Fin n → R)) :
    intrinsicCoordinateTopology tR hadd hScalar hfinite = finiteCoordinateTopology E tR := by
  apply TopologicalSpace.ext
  funext S
  exact propext (isIntrinsicCoordinateOpen_iff_frame tR hadd hScalar E S)

/-- The topology is definitionally independent of the proof arguments. -/
theorem intrinsicCoordinateTopology_proof_irrel (hfinite' : HasFiniteCoordinates R V)
    (hadd' : @JointNeighborhoodContinuous R R R tR tR tR (fun a b : R => a + b))
    (hScalar' : ∀ r : R, @Continuous R R tR tR (fun a : R => r * a)) :
    intrinsicCoordinateTopology tR hadd hScalar hfinite =
      intrinsicCoordinateTopology tR hadd' hScalar' hfinite' := rfl

/-- Native continuity can be checked coordinatewise in any supplied frame. -/
theorem intrinsicCoordinate_continuous_iff {n : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (tX : TopologicalSpace X) (f : X → V) :
    @Continuous X V tX (intrinsicCoordinateTopology tR hadd hScalar hfinite) f ↔
      ∀ i, @Continuous X R tX tR (fun x => E (f x) i) := by
  rw [intrinsicCoordinateTopology_eq tR hadd hScalar hfinite E]
  exact finiteCoordinate_continuous_iff E tR tX f

/-- Native openness can be checked in every finite frame. -/
theorem intrinsicCoordinate_isOpen_iff_all_frames (S : Set V) :
    @IsOpen V (intrinsicCoordinateTopology tR hadd hScalar hfinite) S ↔
      ∀ (n : Nat) (E : V ≃ₗ[R] (Fin n → R)),
        @IsOpen V (finiteCoordinateTopology E tR) S := by
  constructor
  · intro hS n E
    exact (isIntrinsicCoordinateOpen_iff_frame tR hadd hScalar E S).1 hS
  · intro hS
    obtain ⟨n, ⟨E⟩⟩ := hfinite
    exact ⟨n, E, hS n E⟩

/-- Every actual linear map is continuous for the intrinsic topologies.
The two coordinate-existence premises are eliminated only in this proof. -/
theorem continuous_intrinsicCoordinate_linearMap
    (hU : HasFiniteCoordinates R U) (L : U →ₗ[R] V) :
    @Continuous U V (intrinsicCoordinateTopology tR hadd hScalar hU)
      (intrinsicCoordinateTopology tR hadd hScalar hfinite) L := by
  obtain ⟨m, ⟨E⟩⟩ := hU
  obtain ⟨n, ⟨F⟩⟩ := hfinite
  rw [intrinsicCoordinateTopology_eq tR hadd hScalar (hasFiniteCoordinates_of_coordinates E) E,
    intrinsicCoordinateTopology_eq tR hadd hScalar (hasFiniteCoordinates_of_coordinates F) F]
  exact continuous_finiteCoordinate_linearMap_fixed (tR := tR) hadd hScalar E F L

/-- The actual supplied linear map, bundled as a native continuous linear map.
Its data do not depend on a selected coordinate frame. -/
def intrinsicContinuousLinearMap (hU : HasFiniteCoordinates R U) (L : U →ₗ[R] V) :
    letI : TopologicalSpace U := intrinsicCoordinateTopology tR hadd hScalar hU
    letI : TopologicalSpace V := intrinsicCoordinateTopology tR hadd hScalar hfinite
    U →L[R] V := by
  letI : TopologicalSpace U := intrinsicCoordinateTopology tR hadd hScalar hU
  letI : TopologicalSpace V := intrinsicCoordinateTopology tR hadd hScalar hfinite
  exact
    { toLinearMap := L
      cont := continuous_intrinsicCoordinate_linearMap tR hadd hScalar hfinite hU L }

@[simp] theorem intrinsicContinuousLinearMap_apply (hU : HasFiniteCoordinates R U)
    (L : U →ₗ[R] V) (u : U) :
    intrinsicContinuousLinearMap tR hadd hScalar hfinite hU L u = L u := rfl

/-- An actual linear equivalence is a native continuous linear equivalence
under mere finite-coordinate existence on each side. -/
def intrinsicContinuousLinearEquiv (hU : HasFiniteCoordinates R U) (E : U ≃ₗ[R] V) :
    letI : TopologicalSpace U := intrinsicCoordinateTopology tR hadd hScalar hU
    letI : TopologicalSpace V := intrinsicCoordinateTopology tR hadd hScalar hfinite
    U ≃L[R] V := by
  letI : TopologicalSpace U := intrinsicCoordinateTopology tR hadd hScalar hU
  letI : TopologicalSpace V := intrinsicCoordinateTopology tR hadd hScalar hfinite
  exact
    { toLinearEquiv := E
      continuous_toFun := continuous_intrinsicCoordinate_linearMap tR hadd hScalar hfinite hU E.toLinearMap
      continuous_invFun := continuous_intrinsicCoordinate_linearMap tR hadd hScalar hU hfinite E.symm.toLinearMap }

@[simp] theorem intrinsicContinuousLinearEquiv_apply (hU : HasFiniteCoordinates R U)
    (E : U ≃ₗ[R] V) (u : U) :
    intrinsicContinuousLinearEquiv tR hadd hScalar hfinite hU E u = E u := rfl

/-- The inverse of the native continuous linear equivalence is the supplied
algebraic inverse, with no selection step. -/
theorem intrinsicContinuousLinearEquiv_invFun (hU : HasFiniteCoordinates R U)
    (E : U ≃ₗ[R] V) (v : V) :
    (intrinsicContinuousLinearEquiv tR hadd hScalar hfinite hU E).invFun v = E.symm v := rfl

end Lee.ChoiceFree.FiniteCoordinates
end -- Close the original anonymous public section.
end LeeChoiceFreePart93

/-! Part 94: Lee.LinearAlgebra.ChoiceFreeIntrinsicExteriorTopology
Source SHA256: 3e6b0ec64f51fc3bfeec315788aca4c1c23fd33e6c55721fc0295e4781e8b152
-/
section LeeChoiceFreePart94





/-!
# An intrinsic exterior topology from mere finite-coordinate existence

The open-set predicate quantifies existentially over all finite coordinate
frames. It is independent of any supplied frame. Mere existence of a frame
is used only inside proofs of propositions, including the topology axioms;
no dimension or frame is extracted as data. In the arbitrary-union proof,
one frame is used locally and each member is transported to it separately,
without selecting a family of frames.

The hypotheses are joint continuity of addition on the value module and
continuity of each fixed scalar action. No topology on the scalar field is
required. Characteristic zero is inherited solely from the existing exterior
reconstruction and frame-independence interface. This module constructs an
actual topology and actual coefficient/synthesis homeomorphisms, but no
smooth structure or real-number specialization.
-/

@[expose] public section
set_option autoImplicit false

namespace Lee.ChoiceFree.ExteriorBasis

open IncreasingIndices
open FiniteCoordinates
open Lee.Topology.ChoiceFree

variable {X R V W : Type*} [Field R] [CharZero R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- A set is intrinsically open when it is open for some finite coordinate
frame. This proposition itself needs neither coordinate existence nor
continuity hypotheses. -/
def IsIntrinsicExteriorOpen {k : Nat} (tW : TopologicalSpace W)
    (U : Set (V [⋀^Fin k]→ₗ[R] W)) : Prop :=
  ∃ n : Nat, ∃ E : V ≃ₗ[R] (Fin n → R),
    @IsOpen _ (alternatingCoordinateTopology E tW) U

variable (tW : TopologicalSpace W)
  (hWadd : @JointNeighborhoodContinuous W W W tW tW tW (fun a b : W => a + b))
  (hScalar : ∀ r : R, @Continuous W W tW tW (fun w : W => r • w))

include hWadd hScalar

/-- Existential frame openness agrees with openness in every actual supplied
frame, using only the primitive value-operation continuity hypotheses. -/
theorem isIntrinsicExteriorOpen_iff_frame {n k : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (U : Set (V [⋀^Fin k]→ₗ[R] W)) :
    IsIntrinsicExteriorOpen tW U ↔
      @IsOpen _ (alternatingCoordinateTopology E tW) U := by
  constructor
  · rintro ⟨m, F, hU⟩
    have htop := alternatingCoordinateTopology_eq (tW := tW)
      (k := k) hWadd hScalar F E
    exact htop ▸ hU
  · intro hU
    exact ⟨n, E, hU⟩

/-- The actual topology on alternating maps from mere propositional
finite-coordinate existence. Its open-set predicate selects no frame. -/
@[instance_reducible]
def intrinsicExteriorTopology {k : Nat}
    (hfinite : HasFiniteCoordinates R V) :
    TopologicalSpace (V [⋀^Fin k]→ₗ[R] W) where
  IsOpen := IsIntrinsicExteriorOpen tW
  isOpen_univ := by
    obtain ⟨n, ⟨E⟩⟩ := hfinite
    exact ⟨n, E, (alternatingCoordinateTopology E tW).isOpen_univ⟩
  isOpen_inter := by
    intro U Z hU hZ
    obtain ⟨n, E, hUE⟩ := hU
    have hZE := (isIntrinsicExteriorOpen_iff_frame tW hWadd hScalar E Z).1 hZ
    exact ⟨n, E, (alternatingCoordinateTopology E tW).isOpen_inter U Z hUE hZE⟩
  isOpen_sUnion S h := by
    obtain ⟨n, ⟨E⟩⟩ := hfinite
    refine ⟨n, E, (alternatingCoordinateTopology E tW).isOpen_sUnion S ?_⟩
    intro U hU
    exact (isIntrinsicExteriorOpen_iff_frame tW hWadd hScalar E U).1 (h U hU)

variable (hfinite : HasFiniteCoordinates R V)

/-- The intrinsic topology equals the topology induced by any supplied
finite frame, regardless of the witnessing dimension. -/
theorem intrinsicExteriorTopology_eq {n k : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) :
    intrinsicExteriorTopology (k := k) tW hWadd hScalar hfinite =
      alternatingCoordinateTopology E tW := by
  apply TopologicalSpace.ext
  funext U
  exact propext (isIntrinsicExteriorOpen_iff_frame tW hWadd hScalar E U)

/-- The topology is independent of all existence and continuity proof data.
Only the given value topology and underlying algebraic structures remain. -/
theorem intrinsicExteriorTopology_proof_irrel {k : Nat}
    (hfinite' : HasFiniteCoordinates R V)
    (hWadd' : @JointNeighborhoodContinuous W W W tW tW tW (fun a b : W => a + b))
    (hScalar' : ∀ r : R, @Continuous W W tW tW (fun w : W => r • w)) :
    intrinsicExteriorTopology (k := k) tW hWadd hScalar hfinite =
      intrinsicExteriorTopology tW hWadd' hScalar' hfinite' := rfl

/-- The defining existential open-set test, stated using native `IsOpen`. -/
theorem intrinsicExterior_isOpen_iff_exists_frame {k : Nat}
    (U : Set (V [⋀^Fin k]→ₗ[R] W)) :
    @IsOpen _ (intrinsicExteriorTopology tW hWadd hScalar hfinite) U ↔
      ∃ n : Nat, ∃ E : V ≃ₗ[R] (Fin n → R),
        @IsOpen _ (alternatingCoordinateTopology E tW) U := Iff.rfl

/-- Native openness can be checked in any one supplied frame. -/
theorem intrinsicExterior_isOpen_iff_frame {n k : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (U : Set (V [⋀^Fin k]→ₗ[R] W)) :
    @IsOpen _ (intrinsicExteriorTopology tW hWadd hScalar hfinite) U ↔
      @IsOpen _ (alternatingCoordinateTopology E tW) U :=
  isIntrinsicExteriorOpen_iff_frame tW hWadd hScalar E U

/-- The same open-set predicate is equivalently universal over all frames.
Finite-coordinate existence prevents the universal test from being vacuous. -/
theorem intrinsicExterior_isOpen_iff_all_frames {k : Nat}
    (U : Set (V [⋀^Fin k]→ₗ[R] W)) :
    @IsOpen _ (intrinsicExteriorTopology tW hWadd hScalar hfinite) U ↔
      ∀ (n : Nat) (E : V ≃ₗ[R] (Fin n → R)),
        @IsOpen _ (alternatingCoordinateTopology E tW) U := by
  constructor
  · intro hU n E
    exact (intrinsicExterior_isOpen_iff_frame tW hWadd hScalar hfinite E U).1 hU
  · intro hU
    obtain ⟨n, ⟨E⟩⟩ := hfinite
    exact ⟨n, E, hU n E⟩

/-- Native continuity into the intrinsic exterior topology is exactly
continuity of all increasing coefficients in any supplied frame. -/
theorem intrinsicExterior_continuous_iff_coefficients {n k : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (tX : TopologicalSpace X)
    (a : X → V [⋀^Fin k]→ₗ[R] W) :
    @Continuous X (V [⋀^Fin k]→ₗ[R] W) tX
        (intrinsicExteriorTopology tW hWadd hScalar hfinite) a ↔
      ∀ I, @Continuous X W tX tW (fun x => coefficientsWithValues E (a x) I) := by
  rw [intrinsicExteriorTopology_eq tW hWadd hScalar hfinite E]
  exact alternating_continuous_iff_coefficients E tW tX a

/-- Continuity is also equivalent to coefficientwise continuity in every
finite frame, without selecting any frame in the statement. -/
theorem intrinsicExterior_continuous_iff_all_coefficients {k : Nat}
    (tX : TopologicalSpace X) (a : X → V [⋀^Fin k]→ₗ[R] W) :
    @Continuous X (V [⋀^Fin k]→ₗ[R] W) tX
        (intrinsicExteriorTopology tW hWadd hScalar hfinite) a ↔
      ∀ (n : Nat) (E : V ≃ₗ[R] (Fin n → R)) (I : Index n k),
        @Continuous X W tX tW (fun x => coefficientsWithValues E (a x) I) := by
  constructor
  · intro ha n E
    exact (intrinsicExterior_continuous_iff_coefficients
      tW hWadd hScalar hfinite E tX a).1 ha
  · intro ha
    exact HasFiniteCoordinates.elim hfinite (fun n E =>
      (intrinsicExterior_continuous_iff_coefficients
        tW hWadd hScalar hfinite E tX a).2 (ha n E))

/-- It also suffices that some finite frame has continuous coefficients;
its existence is eliminated only into the continuity proposition. -/
theorem intrinsicExterior_continuous_iff_exists_coefficients {k : Nat}
    (tX : TopologicalSpace X) (a : X → V [⋀^Fin k]→ₗ[R] W) :
    @Continuous X (V [⋀^Fin k]→ₗ[R] W) tX
        (intrinsicExteriorTopology tW hWadd hScalar hfinite) a ↔
      ∃ n : Nat, ∃ E : V ≃ₗ[R] (Fin n → R),
        ∀ I, @Continuous X W tX tW (fun x => coefficientsWithValues E (a x) I) := by
  constructor
  · intro ha
    exact HasFiniteCoordinates.elim hfinite (fun n E =>
      ⟨n, E, (intrinsicExterior_continuous_iff_coefficients
        tW hWadd hScalar hfinite E tX a).1 ha⟩)
  · rintro ⟨n, E, ha⟩
    exact (intrinsicExterior_continuous_iff_coefficients
      tW hWadd hScalar hfinite E tX a).2 ha

/-- The actual coefficient map is continuous for the intrinsic topology. -/
theorem continuous_intrinsicExterior_coefficients {n k : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) :
    @Continuous (V [⋀^Fin k]→ₗ[R] W) (Index n k → W)
      (intrinsicExteriorTopology tW hWadd hScalar hfinite)
      (coefficientTopology n k tW) (coefficientsWithValues E) := by
  rw [intrinsicExteriorTopology_eq tW hWadd hScalar hfinite E]
  exact continuous_induced (coefficientsWithValues E) (coefficientTopology n k tW)

/-- The actual synthesis map is continuous into the intrinsic topology. -/
theorem continuous_intrinsicExterior_synthesize {n k : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) :
    @Continuous (Index n k → W) (V [⋀^Fin k]→ₗ[R] W)
      (coefficientTopology n k tW)
      (intrinsicExteriorTopology tW hWadd hScalar hfinite) (synthesizeWithValues E) := by
  rw [intrinsicExteriorTopology_eq tW hWadd hScalar hfinite E]
  exact @Homeomorph.continuous_invFun _ _ (alternatingCoordinateTopology E tW)
    (coefficientTopology n k tW) (alternatingCoordinatesHomeomorph E tW)

/-- Any actual frame gives a native homeomorphism from the intrinsic exterior
fiber to its coefficient space. The underlying functions are definitionally
the existing coefficient and synthesis maps. -/
def intrinsicExteriorCoordinatesHomeomorph {n k : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) :
    @Homeomorph (V [⋀^Fin k]→ₗ[R] W) (Index n k → W)
      (intrinsicExteriorTopology tW hWadd hScalar hfinite)
      (coefficientTopology n k tW) :=
  @Homeomorph.mk (V [⋀^Fin k]→ₗ[R] W) (Index n k → W)
    (intrinsicExteriorTopology tW hWadd hScalar hfinite) (coefficientTopology n k tW)
    (coordinatesWithValuesEquiv E).toEquiv
    (continuous_intrinsicExterior_coefficients tW hWadd hScalar hfinite E)
    (continuous_intrinsicExterior_synthesize tW hWadd hScalar hfinite E)

@[simp] theorem intrinsicExteriorCoordinatesHomeomorph_apply {n k : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (a : V [⋀^Fin k]→ₗ[R] W) :
    intrinsicExteriorCoordinatesHomeomorph tW hWadd hScalar hfinite E a =
      coefficientsWithValues E a := rfl

@[simp] theorem intrinsicExteriorCoordinatesHomeomorph_symm_apply {n k : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (c : Index n k → W) :
    (@Homeomorph.symm _ _ (intrinsicExteriorTopology tW hWadd hScalar hfinite)
      (coefficientTopology n k tW)
      (intrinsicExteriorCoordinatesHomeomorph tW hWadd hScalar hfinite E)) c =
        synthesizeWithValues E c := rfl

end Lee.ChoiceFree.ExteriorBasis
end -- Close the original anonymous public section.
end LeeChoiceFreePart94

/-! Part 95: Lee.LinearAlgebra.ChoiceFreeExteriorFiberOperations
Source SHA256: 10c0fd440d7d3b11022e9eef7aebfaff907fed689d452aefaee1fff8b27ab4c2
-/
section LeeChoiceFreePart95




/-!
# Continuous operations on the actual exterior fiber

The certified coefficient topology makes the native addition, negation,
and scalar operations on alternating maps continuous whenever the
corresponding operations on their values are continuous. These are actual
maps on alternating forms, not operations on a surrogate coefficient type.
Constants and fixed scalar actions require no topology on the scalar field.
No characteristic-zero hypothesis is used in this module.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.ExteriorBasis

open IncreasingIndices
open Lee.Topology.ChoiceFree

variable {X R V W : Type*} [Field R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- The certified product topology for a pair of actual alternating forms. -/
@[instance_reducible]
def alternatingPairTopology {n k : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (tW : TopologicalSpace W) :
    TopologicalSpace ((V [⋀^Fin k]→ₗ[R] W) × (V [⋀^Fin k]→ₗ[R] W)) :=
  productTopology (alternatingCoordinateTopology E tW)
    (alternatingCoordinateTopology E tW)

/-- The certified product topology for a scalar and an actual alternating form. -/
@[instance_reducible]
def alternatingScalarTopology {n k : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (tR : TopologicalSpace R) (tW : TopologicalSpace W) :
    TopologicalSpace (R × (V [⋀^Fin k]→ₗ[R] W)) :=
  productTopology tR (alternatingCoordinateTopology E tW)

variable [tX : TopologicalSpace X] [tW : TopologicalSpace W]

/-- Each increasing coefficient is a continuous function of the actual form. -/
theorem continuous_alternatingCoefficient {n k : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (I : Index n k) :
    @Continuous (V [⋀^Fin k]→ₗ[R] W) W
      (alternatingCoordinateTopology E tW) tW
      (fun a => coefficientsWithValues E a I) :=
  (alternating_continuous_iff_coefficients E tW
    (alternatingCoordinateTopology E tW) id).1
    (@Continuous.mk _ _ (alternatingCoordinateTopology E tW)
      (alternatingCoordinateTopology E tW) id (fun _ hU => hU)) I

/-- The native increasing coefficient map, bundled with its proved continuity. -/
def alternatingCoefficientContinuousMap {n k : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (I : Index n k) :
    @ContinuousMap (V [⋀^Fin k]→ₗ[R] W) W
      (alternatingCoordinateTopology E tW) tW :=
  @ContinuousMap.mk _ _ (alternatingCoordinateTopology E tW) tW
    (fun a => coefficientsWithValues E a I) (continuous_alternatingCoefficient E I)

@[simp] theorem alternatingCoefficientContinuousMap_apply {n k : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (I : Index n k) (a : V [⋀^Fin k]→ₗ[R] W) :
    alternatingCoefficientContinuousMap (tW := tW) E I a =
      coefficientsWithValues E a I := rfl

/-- Every constant family of actual forms is continuous. -/
theorem continuous_alternating_const {n k : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (a : V [⋀^Fin k]→ₗ[R] W) :
    @Continuous X (V [⋀^Fin k]→ₗ[R] W) tX
      (alternatingCoordinateTopology E tW) (fun _ => a) :=
  @continuous_constant X (V [⋀^Fin k]→ₗ[R] W) tX
    (alternatingCoordinateTopology E tW) a

/-- In particular the actual zero form gives a continuous zero family. -/
theorem continuous_alternating_zero {n k : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) :
    @Continuous X (V [⋀^Fin k]→ₗ[R] W) tX
      (alternatingCoordinateTopology E tW) (fun _ => 0) :=
  continuous_alternating_const E 0

/-- The actual constant map into the exterior fiber. -/
def alternatingConstContinuousMap {n k : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (a : V [⋀^Fin k]→ₗ[R] W) :
    @ContinuousMap X (V [⋀^Fin k]→ₗ[R] W) tX
      (alternatingCoordinateTopology E tW) :=
  @ContinuousMap.mk _ _ tX (alternatingCoordinateTopology E tW)
    (fun _ => a) (continuous_alternating_const E a)

@[simp] theorem alternatingConstContinuousMap_apply {n k : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (a : V [⋀^Fin k]→ₗ[R] W) (x : X) :
    alternatingConstContinuousMap (tX := tX) (tW := tW) E a x = a := rfl

/-- Continuous form families can be added using only joint continuity of
addition on their values. -/
theorem continuous_alternating_add_family
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R))
    (a b : X → V [⋀^Fin k]→ₗ[R] W)
    (ha : @Continuous X _ tX (alternatingCoordinateTopology E tW) a)
    (hb : @Continuous X _ tX (alternatingCoordinateTopology E tW) b) :
    @Continuous X _ tX (alternatingCoordinateTopology E tW) (fun x => a x + b x) := by
  apply (alternating_continuous_iff_coefficients E tW tX _).2
  intro I
  change Continuous (fun x => coefficientsWithValues E (a x) I +
    coefficientsWithValues E (b x) I)
  exact continuous_binary_of_jointNeighborhoodContinuous hWadd _ _
    ((alternating_continuous_iff_coefficients E tW tX a).1 ha I)
    ((alternating_continuous_iff_coefficients E tW tX b).1 hb I)

/-- Native addition is jointly continuous on the actual alternating-form carrier. -/
theorem continuous_alternating_add
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R)) :
    @Continuous ((V [⋀^Fin k]→ₗ[R] W) × (V [⋀^Fin k]→ₗ[R] W))
      (V [⋀^Fin k]→ₗ[R] W) (alternatingPairTopology E tW)
      (alternatingCoordinateTopology E tW) (fun p => p.1 + p.2) :=
  continuous_alternating_add_family (tX := alternatingPairTopology E tW)
    hWadd E Prod.fst Prod.snd
    (@continuous_product_fst _ _ (alternatingCoordinateTopology E tW)
      (alternatingCoordinateTopology E tW))
    (@continuous_product_snd _ _ (alternatingCoordinateTopology E tW)
      (alternatingCoordinateTopology E tW))

/-- Actual addition, bundled with its derived joint continuity. -/
def alternatingAddContinuousMap
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R)) :
    @ContinuousMap ((V [⋀^Fin k]→ₗ[R] W) × (V [⋀^Fin k]→ₗ[R] W))
      (V [⋀^Fin k]→ₗ[R] W) (alternatingPairTopology E tW)
      (alternatingCoordinateTopology E tW) :=
  @ContinuousMap.mk _ _ (alternatingPairTopology E tW)
    (alternatingCoordinateTopology E tW)
    (fun p => p.1 + p.2) (continuous_alternating_add hWadd E)

@[simp] theorem alternatingAddContinuousMap_apply
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R))
    (a b : V [⋀^Fin k]→ₗ[R] W) :
    alternatingAddContinuousMap hWadd E (a, b) = a + b := rfl

/-- Continuous value negation makes negation of any continuous form family continuous. -/
theorem continuous_alternating_neg_family
    (hWneg : Continuous (fun w : W => -w))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R))
    (a : X → V [⋀^Fin k]→ₗ[R] W)
    (ha : @Continuous X _ tX (alternatingCoordinateTopology E tW) a) :
    @Continuous X _ tX (alternatingCoordinateTopology E tW) (fun x => -a x) := by
  apply (alternating_continuous_iff_coefficients E tW tX _).2
  intro I
  change Continuous (fun x => -coefficientsWithValues E (a x) I)
  exact hWneg.comp ((alternating_continuous_iff_coefficients E tW tX a).1 ha I)

/-- Native negation is continuous on the actual alternating-form carrier. -/
theorem continuous_alternating_neg
    (hWneg : Continuous (fun w : W => -w))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R)) :
    @Continuous (V [⋀^Fin k]→ₗ[R] W) (V [⋀^Fin k]→ₗ[R] W)
      (alternatingCoordinateTopology E tW) (alternatingCoordinateTopology E tW)
      (fun a => -a) := by
  apply continuous_alternating_neg_family
    (tX := alternatingCoordinateTopology (k := k) E tW) hWneg E id
  exact @Continuous.mk _ _ (alternatingCoordinateTopology E tW)
    (alternatingCoordinateTopology E tW) id (fun _ hU => hU)

/-- Actual negation, bundled with its derived continuity. -/
def alternatingNegContinuousMap
    (hWneg : Continuous (fun w : W => -w))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R)) :
    @ContinuousMap (V [⋀^Fin k]→ₗ[R] W) (V [⋀^Fin k]→ₗ[R] W)
      (alternatingCoordinateTopology E tW) (alternatingCoordinateTopology E tW) :=
  @ContinuousMap.mk _ _ (alternatingCoordinateTopology E tW)
    (alternatingCoordinateTopology E tW)
    (fun a => -a) (continuous_alternating_neg hWneg E)

@[simp] theorem alternatingNegContinuousMap_apply
    (hWneg : Continuous (fun w : W => -w))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R)) (a : V [⋀^Fin k]→ₗ[R] W) :
    alternatingNegContinuousMap hWneg E a = -a := rfl

/-- A fixed scalar acts continuously on any continuous form family as soon
as it acts continuously on values. No scalar topology is required. -/
theorem continuous_alternating_const_smul_family
    (r : R) (hScalar : Continuous (fun w : W => r • w))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R))
    (a : X → V [⋀^Fin k]→ₗ[R] W)
    (ha : @Continuous X _ tX (alternatingCoordinateTopology E tW) a) :
    @Continuous X _ tX (alternatingCoordinateTopology E tW) (fun x => r • a x) := by
  apply (alternating_continuous_iff_coefficients E tW tX _).2
  intro I
  change Continuous (fun x => r • coefficientsWithValues E (a x) I)
  exact hScalar.comp ((alternating_continuous_iff_coefficients E tW tX a).1 ha I)

/-- Native action by a supplied fixed scalar is continuous. -/
theorem continuous_alternating_const_smul
    (r : R) (hScalar : Continuous (fun w : W => r • w))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R)) :
    @Continuous (V [⋀^Fin k]→ₗ[R] W) (V [⋀^Fin k]→ₗ[R] W)
      (alternatingCoordinateTopology E tW) (alternatingCoordinateTopology E tW)
      (fun a => r • a) := by
  apply continuous_alternating_const_smul_family
    (tX := alternatingCoordinateTopology (k := k) E tW) r hScalar E id
  exact @Continuous.mk _ _ (alternatingCoordinateTopology E tW)
    (alternatingCoordinateTopology E tW) id (fun _ hU => hU)

/-- Actual action by a fixed scalar, bundled with its proved continuity. -/
def alternatingConstSmulContinuousMap
    (r : R) (hScalar : Continuous (fun w : W => r • w))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R)) :
    @ContinuousMap (V [⋀^Fin k]→ₗ[R] W) (V [⋀^Fin k]→ₗ[R] W)
      (alternatingCoordinateTopology E tW) (alternatingCoordinateTopology E tW) :=
  @ContinuousMap.mk _ _ (alternatingCoordinateTopology E tW)
    (alternatingCoordinateTopology E tW)
    (fun a => r • a) (continuous_alternating_const_smul r hScalar E)

@[simp] theorem alternatingConstSmulContinuousMap_apply
    (r : R) (hScalar : Continuous (fun w : W => r • w))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R)) (a : V [⋀^Fin k]→ₗ[R] W) :
    alternatingConstSmulContinuousMap r hScalar E a = r • a := rfl

variable [tR : TopologicalSpace R]

/-- Joint continuity of the scalar action on values gives continuity of
scalar multiplication of arbitrary continuous scalar and form families. -/
theorem continuous_alternating_smul_family
    (hsmul : JointNeighborhoodContinuous (fun r : R => fun w : W => r • w))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R))
    (r : X → R) (a : X → V [⋀^Fin k]→ₗ[R] W)
    (hr : Continuous r)
    (ha : @Continuous X _ tX (alternatingCoordinateTopology E tW) a) :
    @Continuous X _ tX (alternatingCoordinateTopology E tW) (fun x => r x • a x) := by
  apply (alternating_continuous_iff_coefficients E tW tX _).2
  intro I
  change Continuous (fun x => r x • coefficientsWithValues E (a x) I)
  exact continuous_binary_of_jointNeighborhoodContinuous hsmul _ _ hr
    ((alternating_continuous_iff_coefficients E tW tX a).1 ha I)

/-- Native scalar multiplication is jointly continuous on scalars and actual forms. -/
theorem continuous_alternating_smul
    (hsmul : JointNeighborhoodContinuous (fun r : R => fun w : W => r • w))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R)) :
    @Continuous (R × (V [⋀^Fin k]→ₗ[R] W)) (V [⋀^Fin k]→ₗ[R] W)
      (alternatingScalarTopology E tR tW) (alternatingCoordinateTopology E tW)
      (fun p => p.1 • p.2) :=
  continuous_alternating_smul_family (tX := alternatingScalarTopology E tR tW)
    hsmul E Prod.fst Prod.snd
    (@continuous_product_fst _ _ tR (alternatingCoordinateTopology E tW))
    (@continuous_product_snd _ _ tR (alternatingCoordinateTopology E tW))

/-- Actual scalar multiplication, bundled with its derived joint continuity. -/
def alternatingSmulContinuousMap
    (hsmul : JointNeighborhoodContinuous (fun r : R => fun w : W => r • w))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R)) :
    @ContinuousMap (R × (V [⋀^Fin k]→ₗ[R] W)) (V [⋀^Fin k]→ₗ[R] W)
      (alternatingScalarTopology E tR tW) (alternatingCoordinateTopology E tW) :=
  @ContinuousMap.mk _ _ (alternatingScalarTopology E tR tW)
    (alternatingCoordinateTopology E tW)
    (fun p => p.1 • p.2) (continuous_alternating_smul hsmul E)

@[simp] theorem alternatingSmulContinuousMap_apply
    (hsmul : JointNeighborhoodContinuous (fun r : R => fun w : W => r • w))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R)) (r : R) (a : V [⋀^Fin k]→ₗ[R] W) :
    alternatingSmulContinuousMap hsmul E (r, a) = r • a := rfl

end Lee.ChoiceFree.ExteriorBasis
end -- Close the original anonymous public section.
end LeeChoiceFreePart95

/-! Part 96: Lee.LinearAlgebra.ChoiceFreeExteriorFiberEvaluation
Source SHA256: b61c9d8d36457b546e86adae3e4201e3662332e96b19b74fd9d2d59b5282ba74
-/
section LeeChoiceFreePart96






/-!
# Joint evaluation and contraction on actual exterior fibers

The supplied finite coordinates equip the vector carrier with the certified
coordinate topology. The finite product of that topology is the argument
tuple topology. Evaluation and contraction are then actual native continuous
maps on forms and vectors. The proof derives their continuity from finite
determinant expansions and continuity of primitive scalar/value operations.
For a fixed argument tuple, continuity needs only continuous value addition
and fixed scalar actions, with no topology on the scalar field.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.ExteriorBasis

open IncreasingIndices Exterior
open Lee.Topology.ChoiceFree

variable {X R V W : Type*} [Field R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- The certified finite product topology on actual argument tuples. -/
@[instance_reducible]
def alternatingTupleTopology {n k : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (tR : TopologicalSpace R) :
    TopologicalSpace (Fin k → V) :=
  piTopology (fun _ => FiniteCoordinates.finiteCoordinateTopology E tR)

/-- The certified product topology for an actual form and argument tuple. -/
@[instance_reducible]
def alternatingEvaluationTopology {n k : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (tR : TopologicalSpace R) (tW : TopologicalSpace W) :
    TopologicalSpace ((V [⋀^Fin k]→ₗ[R] W) × (Fin k → V)) :=
  productTopology (alternatingCoordinateTopology E tW) (alternatingTupleTopology E tR)

/-- The certified product topology for an inserted vector and an actual form. -/
@[instance_reducible]
def alternatingInteriorTopology {n k : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (tR : TopologicalSpace R) (tW : TopologicalSpace W) :
    TopologicalSpace (V × (V [⋀^Fin k]→ₗ[R] W)) :=
  productTopology (FiniteCoordinates.finiteCoordinateTopology E tR)
    (alternatingCoordinateTopology E tW)

/-- Native continuity of an argument-tuple family is exactly continuity of
every scalar coordinate entry. This criterion itself needs no characteristic-zero assumption. -/
theorem alternatingTuple_continuous_iff {n k : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (tR : TopologicalSpace R)
    (tX : TopologicalSpace X) (v : X → Fin k → V) :
    @Continuous X (Fin k → V) tX (alternatingTupleTopology E tR) v ↔
      ∀ i j, @Continuous X R tX tR (fun x => E (v x j) i) := by
  constructor
  · intro hv i j
    exact (FiniteCoordinates.finiteCoordinate_continuous_iff E tR tX
      (fun x => v x j)).1
        ((@pi_continuous_iff (Fin k) (fun _ => V) X
          (fun _ => FiniteCoordinates.finiteCoordinateTopology E tR) tX v).1 hv j) i
  · intro hv
    apply (@pi_continuous_iff (Fin k) (fun _ => V) X
      (fun _ => FiniteCoordinates.finiteCoordinateTopology E tR) tX v).2
    intro j
    exact (FiniteCoordinates.finiteCoordinate_continuous_iff E tR tX
      (fun x => v x j)).2 (fun i => hv i j)

/-- Each scalar coordinate of each argument is a native continuous function
on the actual tuple space. -/
theorem continuous_alternatingTuple_entry {n k : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (tR : TopologicalSpace R)
    (i : Fin n) (j : Fin k) :
    @Continuous (Fin k → V) R (alternatingTupleTopology E tR) tR
      (fun v => E (v j) i) :=
  (alternatingTuple_continuous_iff E tR (alternatingTupleTopology E tR) id).1
    (@Continuous.mk _ _ (alternatingTupleTopology E tR)
      (alternatingTupleTopology E tR) id (fun _ hU => hU)) i j

variable [CharZero R] [tX : TopologicalSpace X] [tW : TopologicalSpace W]

/-- Evaluation on any fixed tuple preserves continuity of actual form
families. No topology or operation-continuity hypothesis on the scalar field is needed. -/
theorem continuous_alternating_evaluate_fixed_family
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    (hScalar : ∀ r : R, Continuous (fun w : W => r • w))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R))
    (a : X → V [⋀^Fin k]→ₗ[R] W)
    (ha : @Continuous X _ tX (alternatingCoordinateTopology E tW) a)
    (v : Fin k → V) : Continuous (fun x => a x v) := by
  have h : Continuous (fun x => ((indexList n k).map fun I =>
      signedDeterminant (fun i j => E (v j) (I.val i)) •
        coefficientsWithValues E (a x) I).sum) := by
    apply continuous_list_sum hWadd
    intro I _
    exact (hScalar (signedDeterminant (fun i j => E (v j) (I.val i)))).comp
      ((alternating_continuous_iff_coefficients E tW tX a).1 ha I)
  simpa only [alternating_apply_determinants E] using h

/-- Continuity into the actual exterior fiber can be tested by every fixed
argument tuple. Thus its topology also has the pointwise-evaluation criterion. -/
theorem alternating_continuous_iff_evaluations_fixed
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    (hScalar : ∀ r : R, Continuous (fun w : W => r • w))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R)) (a : X → V [⋀^Fin k]→ₗ[R] W) :
    @Continuous X _ tX (alternatingCoordinateTopology E tW) a ↔
      ∀ v : Fin k → V, Continuous (fun x => a x v) := by
  constructor
  · intro ha v
    exact continuous_alternating_evaluate_fixed_family hWadd hScalar E a ha v
  · intro h
    apply (alternating_continuous_iff_coefficients E tW tX a).2
    intro I
    exact h (fun i => FiniteCoordinates.basisVector E (I.val i))

/-- Evaluation on a supplied fixed tuple is continuous as a map from actual forms. -/
theorem continuous_alternating_evaluate_fixed
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    (hScalar : ∀ r : R, Continuous (fun w : W => r • w))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R)) (v : Fin k → V) :
    @Continuous (V [⋀^Fin k]→ₗ[R] W) W (alternatingCoordinateTopology E tW) tW
      (fun a => a v) :=
  continuous_alternating_evaluate_fixed_family
    (tX := alternatingCoordinateTopology E tW) hWadd hScalar E id
    (@Continuous.mk _ _ (alternatingCoordinateTopology E tW)
      (alternatingCoordinateTopology E tW) id (fun _ hU => hU)) v

/-- Actual fixed-tuple evaluation, bundled with its derived continuity. -/
def alternatingEvalContinuousMap
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    (hScalar : ∀ r : R, Continuous (fun w : W => r • w))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R)) (v : Fin k → V) :
    @ContinuousMap (V [⋀^Fin k]→ₗ[R] W) W (alternatingCoordinateTopology E tW) tW :=
  @ContinuousMap.mk _ _ (alternatingCoordinateTopology E tW) tW
    (fun a => a v) (continuous_alternating_evaluate_fixed hWadd hScalar E v)

@[simp] theorem alternatingEvalContinuousMap_apply
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    (hScalar : ∀ r : R, Continuous (fun w : W => r • w))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R)) (v : Fin k → V)
    (a : V [⋀^Fin k]→ₗ[R] W) :
    alternatingEvalContinuousMap hWadd hScalar E v a = a v := rfl

variable [tR : TopologicalSpace R]

/-- Actual continuous form families evaluate continuously on actual
continuous argument-tuple families. -/
theorem continuous_alternating_evaluate_family
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    (hsmul : JointNeighborhoodContinuous (fun r : R => fun w : W => r • w))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R))
    (a : X → V [⋀^Fin k]→ₗ[R] W)
    (ha : @Continuous X _ tX (alternatingCoordinateTopology E tW) a)
    (v : X → Fin k → V)
    (hv : @Continuous X _ tX (alternatingTupleTopology E tR) v) :
    Continuous (fun x => a x (v x)) :=
  continuous_alternating_apply hadd hmul hWadd hsmul (fun _ => E) a
    ((alternating_continuous_iff_coefficients E tW tX a).1 ha) v
    ((alternatingTuple_continuous_iff E tR tX v).1 hv)

/-- Evaluation is jointly continuous in the actual alternating form and all
of its actual vector arguments, in every degree including zero. -/
theorem continuous_alternating_evaluate
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    (hsmul : JointNeighborhoodContinuous (fun r : R => fun w : W => r • w))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R)) :
    @Continuous ((V [⋀^Fin k]→ₗ[R] W) × (Fin k → V)) W
      (alternatingEvaluationTopology E tR tW) tW (fun p => p.1 p.2) :=
  continuous_alternating_evaluate_family (tX := alternatingEvaluationTopology E tR tW)
    hadd hmul hWadd hsmul E Prod.fst
    (@continuous_product_fst _ _ (alternatingCoordinateTopology E tW)
      (alternatingTupleTopology E tR)) Prod.snd
    (@continuous_product_snd _ _ (alternatingCoordinateTopology E tW)
      (alternatingTupleTopology E tR))

/-- Actual joint evaluation, bundled with its proved native continuity. -/
def alternatingEvaluationContinuousMap
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    (hsmul : JointNeighborhoodContinuous (fun r : R => fun w : W => r • w))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R)) :
    @ContinuousMap ((V [⋀^Fin k]→ₗ[R] W) × (Fin k → V)) W
      (alternatingEvaluationTopology E tR tW) tW :=
  @ContinuousMap.mk _ _ (alternatingEvaluationTopology E tR tW) tW
    (fun p => p.1 p.2) (continuous_alternating_evaluate hadd hmul hWadd hsmul E)

@[simp] theorem alternatingEvaluationContinuousMap_apply
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    (hsmul : JointNeighborhoodContinuous (fun r : R => fun w : W => r • w))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R)) (a : V [⋀^Fin k]→ₗ[R] W)
    (v : Fin k → V) :
    alternatingEvaluationContinuousMap hadd hmul hWadd hsmul E (a, v) = a v := rfl

/-- Contraction of a continuous form family with a continuous vector family
is an actual continuous family of lower-degree forms. -/
theorem continuous_alternating_interior_family
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    (hsmul : JointNeighborhoodContinuous (fun r : R => fun w : W => r • w))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R))
    (v : X → V) (hv : @Continuous X V tX (FiniteCoordinates.finiteCoordinateTopology E tR) v)
    (a : X → V [⋀^Fin (k + 1)]→ₗ[R] W)
    (ha : @Continuous X _ tX (alternatingCoordinateTopology E tW) a) :
    @Continuous X _ tX (alternatingCoordinateTopology E tW)
      (fun x => interior (v x) (a x)) := by
  apply (alternating_continuous_iff_coefficients E tW tX _).2
  exact continuous_coefficients_interior hadd hmul hWadd hsmul (fun _ => E) a
    ((alternating_continuous_iff_coefficients E tW tX a).1 ha) v
    ((FiniteCoordinates.finiteCoordinate_continuous_iff E tR tX v).1 hv)

/-- Native positive-degree contraction is jointly continuous in vector and form. -/
theorem continuous_alternating_interior
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    (hsmul : JointNeighborhoodContinuous (fun r : R => fun w : W => r • w))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R)) :
    @Continuous (V × (V [⋀^Fin (k + 1)]→ₗ[R] W)) (V [⋀^Fin k]→ₗ[R] W)
      (alternatingInteriorTopology E tR tW) (alternatingCoordinateTopology E tW)
      (fun p => interior p.1 p.2) :=
  continuous_alternating_interior_family (tX := alternatingInteriorTopology E tR tW)
    hadd hmul hWadd hsmul E Prod.fst
    (@continuous_product_fst _ _ (FiniteCoordinates.finiteCoordinateTopology E tR)
      (alternatingCoordinateTopology E tW)) Prod.snd
    (@continuous_product_snd _ _ (FiniteCoordinates.finiteCoordinateTopology E tR)
      (alternatingCoordinateTopology E tW))

/-- Actual positive-degree contraction, bundled with its joint continuity. -/
def alternatingInteriorContinuousMap
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    (hsmul : JointNeighborhoodContinuous (fun r : R => fun w : W => r • w))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R)) :
    @ContinuousMap (V × (V [⋀^Fin (k + 1)]→ₗ[R] W)) (V [⋀^Fin k]→ₗ[R] W)
      (alternatingInteriorTopology E tR tW) (alternatingCoordinateTopology E tW) :=
  @ContinuousMap.mk _ _ (alternatingInteriorTopology E tR tW)
    (alternatingCoordinateTopology E tW) (fun p => interior p.1 p.2)
    (continuous_alternating_interior hadd hmul hWadd hsmul E)

@[simp] theorem alternatingInteriorContinuousMap_apply
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    (hsmul : JointNeighborhoodContinuous (fun r : R => fun w : W => r • w))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R)) (v : V)
    (a : V [⋀^Fin (k + 1)]→ₗ[R] W) :
    alternatingInteriorContinuousMap hadd hmul hWadd hsmul E (v, a) = interior v a := rfl

/-- Degree-uniform contraction is continuous on continuous vector/form
families; degree zero is the previously defined zero contraction. -/
theorem continuous_alternating_interiorDegree_family
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    (hsmul : JointNeighborhoodContinuous (fun r : R => fun w : W => r • w))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R))
    (v : X → V) (hv : @Continuous X V tX (FiniteCoordinates.finiteCoordinateTopology E tR) v)
    (a : X → V [⋀^Fin k]→ₗ[R] W)
    (ha : @Continuous X _ tX (alternatingCoordinateTopology E tW) a) :
    @Continuous X _ tX (alternatingCoordinateTopology E tW)
      (fun x => interiorDegree k (v x) (a x)) := by
  apply (alternating_continuous_iff_coefficients E tW tX _).2
  exact continuous_coefficients_interiorDegree hadd hmul hWadd hsmul (fun _ => E) a
    ((alternating_continuous_iff_coefficients E tW tX a).1 ha) v
    ((FiniteCoordinates.finiteCoordinate_continuous_iff E tR tX v).1 hv)

/-- Degree-uniform native contraction is jointly continuous, including degree zero. -/
theorem continuous_alternating_interiorDegree
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    (hsmul : JointNeighborhoodContinuous (fun r : R => fun w : W => r • w))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R)) :
    @Continuous (V × (V [⋀^Fin k]→ₗ[R] W)) (V [⋀^Fin (k - 1)]→ₗ[R] W)
      (alternatingInteriorTopology E tR tW) (alternatingCoordinateTopology E tW)
      (fun p => interiorDegree k p.1 p.2) :=
  continuous_alternating_interiorDegree_family (tX := alternatingInteriorTopology E tR tW)
    hadd hmul hWadd hsmul E Prod.fst
    (@continuous_product_fst _ _ (FiniteCoordinates.finiteCoordinateTopology E tR)
      (alternatingCoordinateTopology E tW)) Prod.snd
    (@continuous_product_snd _ _ (FiniteCoordinates.finiteCoordinateTopology E tR)
      (alternatingCoordinateTopology E tW))

/-- Actual degree-uniform contraction, bundled with its derived joint continuity. -/
def alternatingInteriorDegreeContinuousMap
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    (hsmul : JointNeighborhoodContinuous (fun r : R => fun w : W => r • w))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R)) :
    @ContinuousMap (V × (V [⋀^Fin k]→ₗ[R] W)) (V [⋀^Fin (k - 1)]→ₗ[R] W)
      (alternatingInteriorTopology E tR tW) (alternatingCoordinateTopology E tW) :=
  @ContinuousMap.mk _ _ (alternatingInteriorTopology E tR tW)
    (alternatingCoordinateTopology E tW) (fun p => interiorDegree k p.1 p.2)
    (continuous_alternating_interiorDegree hadd hmul hWadd hsmul E)

@[simp] theorem alternatingInteriorDegreeContinuousMap_apply
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    (hsmul : JointNeighborhoodContinuous (fun r : R => fun w : W => r • w))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R)) (v : V) (a : V [⋀^Fin k]→ₗ[R] W) :
    alternatingInteriorDegreeContinuousMap hadd hmul hWadd hsmul E (v, a) =
      interiorDegree k v a := rfl

end Lee.ChoiceFree.ExteriorBasis
end -- Close the original anonymous public section.
end LeeChoiceFreePart96

/-! Part 97: Lee.LinearAlgebra.ChoiceFreeExteriorPointwiseTopology
Source SHA256: 9a3ca6db3efd9663f99455d0ce86cd4045087aebd995a519e46f6e9df3007541
-/
section LeeChoiceFreePart97




/-!
# The canonical pointwise topology on arbitrary alternating-form spaces

All actual evaluations together define a canonical topology on alternating
forms, without any coordinates, finite-dimensionality premise, or Choice.
The universal continuity criterion proves actual continuous addition, scalar
actions, fixed pullback, and fixed-vector contraction directly. These basic
constructions work over a commutative semiring. Over a characteristic-zero
field with finite supplied coordinates, this topology equals the certified
finite-coordinate topology under continuity of value addition and each
fixed scalar action; no topology on the scalar field is needed for equality.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.ExteriorBasis

open Exterior
open Lee.Topology.ChoiceFree

section General

variable {X R U V W : Type*} [CommSemiring R]
  [AddCommMonoid U] [Module R U] [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W]

/-- The canonical topology of pointwise convergence on all actual argument
tuples, defined on every alternating-form space without choosing a frame. -/
@[instance_reducible]
def alternatingPointwiseTopology {k : Nat} (tW : TopologicalSpace W) :
    TopologicalSpace (V [⋀^Fin k]→ₗ[R] W) :=
  inducedTopology (fun a : V [⋀^Fin k]→ₗ[R] W => fun v : Fin k → V => a v)
    (piTopology (fun _ : Fin k → V => tW))

/-- Its defining universal property: a family of actual forms is continuous
exactly when every actual fixed-tuple evaluation is continuous. -/
theorem alternatingPointwise_continuous_iff_evaluations {k : Nat}
    (tW : TopologicalSpace W) (tX : TopologicalSpace X)
    (a : X → V [⋀^Fin k]→ₗ[R] W) :
    @Continuous X (V [⋀^Fin k]→ₗ[R] W) tX (alternatingPointwiseTopology tW) a ↔
      ∀ v : Fin k → V, @Continuous X W tX tW (fun x => a x v) := by
  exact (continuous_to_induced_iff
    (fun b : V [⋀^Fin k]→ₗ[R] W => fun v : Fin k → V => b v) a
    (piTopology (fun _ : Fin k → V => tW)) tX).trans
      (@pi_continuous_iff (Fin k → V) (fun _ => W) X (fun _ => tW) tX
        (fun x v => a x v))

/-- Every supplied evaluation is continuous for the canonical pointwise topology. -/
theorem continuous_alternatingPointwise_eval {k : Nat}
    (tW : TopologicalSpace W) (v : Fin k → V) :
    @Continuous (V [⋀^Fin k]→ₗ[R] W) W (alternatingPointwiseTopology tW) tW
      (fun a => a v) :=
  (alternatingPointwise_continuous_iff_evaluations tW (alternatingPointwiseTopology tW)
    (id : (V [⋀^Fin k]→ₗ[R] W) → (V [⋀^Fin k]→ₗ[R] W))).1
    (@Continuous.mk _ _ (alternatingPointwiseTopology tW)
      (alternatingPointwiseTopology tW) id (fun _ hO => hO)) v

/-- Actual evaluation at a supplied tuple as a native continuous map. -/
def alternatingPointwiseEvalContinuousMap {k : Nat}
    (tW : TopologicalSpace W) (v : Fin k → V) :
    @ContinuousMap (V [⋀^Fin k]→ₗ[R] W) W (alternatingPointwiseTopology tW) tW :=
  @ContinuousMap.mk _ _ (alternatingPointwiseTopology tW) tW
    (fun a => a v) (continuous_alternatingPointwise_eval tW v)

@[simp] theorem alternatingPointwiseEvalContinuousMap_apply {k : Nat}
    (tW : TopologicalSpace W) (v : Fin k → V) (a : V [⋀^Fin k]→ₗ[R] W) :
    alternatingPointwiseEvalContinuousMap tW v a = a v := rfl

/-- The certified product topology for two arbitrary-dimensional form spaces. -/
@[instance_reducible]
def alternatingPointwisePairTopology {k : Nat} (tW : TopologicalSpace W) :
    TopologicalSpace ((V [⋀^Fin k]→ₗ[R] W) × (V [⋀^Fin k]→ₗ[R] W)) :=
  productTopology (alternatingPointwiseTopology tW) (alternatingPointwiseTopology tW)

/-- The certified product topology for a scalar and an arbitrary-dimensional form. -/
@[instance_reducible]
def alternatingPointwiseScalarTopology {k : Nat}
    (tR : TopologicalSpace R) (tW : TopologicalSpace W) :
    TopologicalSpace (R × (V [⋀^Fin k]→ₗ[R] W)) :=
  productTopology tR (alternatingPointwiseTopology tW)

variable [tX : TopologicalSpace X] [tW : TopologicalSpace W]

/-- Constant actual form families are pointwise continuous without any
operation-continuity hypotheses. -/
theorem continuous_alternatingPointwise_const {k : Nat} (a : V [⋀^Fin k]→ₗ[R] W) :
    @Continuous X (V [⋀^Fin k]→ₗ[R] W) tX (alternatingPointwiseTopology tW)
      (fun _ => a) :=
  @continuous_constant X (V [⋀^Fin k]→ₗ[R] W) tX (alternatingPointwiseTopology tW) a

/-- Addition preserves continuous pointwise form families in arbitrary dimension. -/
theorem continuous_alternatingPointwise_add_family
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    {k : Nat} (a b : X → V [⋀^Fin k]→ₗ[R] W)
    (ha : @Continuous X _ tX (alternatingPointwiseTopology tW) a)
    (hb : @Continuous X _ tX (alternatingPointwiseTopology tW) b) :
    @Continuous X _ tX (alternatingPointwiseTopology tW) (fun x => a x + b x) := by
  apply (alternatingPointwise_continuous_iff_evaluations tW tX _).2
  intro v
  change Continuous (fun x => a x v + b x v)
  exact continuous_binary_of_jointNeighborhoodContinuous hWadd _ _
    ((alternatingPointwise_continuous_iff_evaluations tW tX a).1 ha v)
    ((alternatingPointwise_continuous_iff_evaluations tW tX b).1 hb v)

/-- Native addition is jointly pointwise continuous on arbitrary form spaces. -/
theorem continuous_alternatingPointwise_add
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b)) {k : Nat} :
    @Continuous ((V [⋀^Fin k]→ₗ[R] W) × (V [⋀^Fin k]→ₗ[R] W))
      (V [⋀^Fin k]→ₗ[R] W) (alternatingPointwisePairTopology tW)
      (alternatingPointwiseTopology tW) (fun p => p.1 + p.2) :=
  continuous_alternatingPointwise_add_family (tX := alternatingPointwisePairTopology tW)
    hWadd Prod.fst Prod.snd
    (@continuous_product_fst _ _ (alternatingPointwiseTopology tW)
      (alternatingPointwiseTopology tW))
    (@continuous_product_snd _ _ (alternatingPointwiseTopology tW)
      (alternatingPointwiseTopology tW))

/-- Native addition as an actual continuous map for the pointwise topology. -/
def alternatingPointwiseAddContinuousMap
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b)) {k : Nat} :
    @ContinuousMap ((V [⋀^Fin k]→ₗ[R] W) × (V [⋀^Fin k]→ₗ[R] W))
      (V [⋀^Fin k]→ₗ[R] W) (alternatingPointwisePairTopology tW)
      (alternatingPointwiseTopology tW) :=
  @ContinuousMap.mk _ _ (alternatingPointwisePairTopology tW)
    (alternatingPointwiseTopology tW) (fun p => p.1 + p.2)
    (continuous_alternatingPointwise_add hWadd)

@[simp] theorem alternatingPointwiseAddContinuousMap_apply
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b)) {k : Nat}
    (a b : V [⋀^Fin k]→ₗ[R] W) :
    alternatingPointwiseAddContinuousMap hWadd (a, b) = a + b := rfl

/-- A fixed continuous scalar action on values induces the same continuous
action on arbitrary-dimensional pointwise form families. -/
theorem continuous_alternatingPointwise_const_smul_family
    (r : R) (hScalar : Continuous (fun w : W => r • w))
    {k : Nat} (a : X → V [⋀^Fin k]→ₗ[R] W)
    (ha : @Continuous X _ tX (alternatingPointwiseTopology tW) a) :
    @Continuous X _ tX (alternatingPointwiseTopology tW) (fun x => r • a x) := by
  apply (alternatingPointwise_continuous_iff_evaluations tW tX _).2
  intro v
  change Continuous (fun x => r • a x v)
  exact hScalar.comp ((alternatingPointwise_continuous_iff_evaluations tW tX a).1 ha v)

/-- Native action by a fixed scalar is pointwise continuous in arbitrary dimension. -/
theorem continuous_alternatingPointwise_const_smul
    (r : R) (hScalar : Continuous (fun w : W => r • w)) {k : Nat} :
    @Continuous (V [⋀^Fin k]→ₗ[R] W) (V [⋀^Fin k]→ₗ[R] W)
      (alternatingPointwiseTopology tW) (alternatingPointwiseTopology tW)
      (fun a => r • a) :=
  continuous_alternatingPointwise_const_smul_family
    (tX := alternatingPointwiseTopology (R := R) (V := V) (k := k) tW)
    r hScalar id (@Continuous.mk _ _ (alternatingPointwiseTopology tW)
      (alternatingPointwiseTopology tW) id (fun _ hO => hO))

/-- Actual fixed pullback preserves pointwise continuous form families.
The domain modules require no topologies and no dimension assumptions. -/
theorem continuous_alternatingPointwise_pullback_family {k : Nat}
    (F : U →ₗ[R] V) (a : X → V [⋀^Fin k]→ₗ[R] W)
    (ha : @Continuous X _ tX (alternatingPointwiseTopology tW) a) :
    @Continuous X _ tX (alternatingPointwiseTopology tW)
      (fun x => pullbackAlternating (a x) F) := by
  apply (alternatingPointwise_continuous_iff_evaluations tW tX _).2
  intro v
  exact (alternatingPointwise_continuous_iff_evaluations tW tX a).1 ha
    (fun i => F (v i))

/-- Fixed pullback is an actual continuous map between arbitrary-dimensional
pointwise form spaces, without any value-operation continuity hypotheses. -/
theorem continuous_alternatingPointwise_pullback {k : Nat} (F : U →ₗ[R] V) :
    @Continuous (V [⋀^Fin k]→ₗ[R] W) (U [⋀^Fin k]→ₗ[R] W)
      (alternatingPointwiseTopology tW) (alternatingPointwiseTopology tW)
      (fun a => pullbackAlternating a F) :=
  continuous_alternatingPointwise_pullback_family
    (tX := alternatingPointwiseTopology (R := R) (V := V) (k := k) tW)
    F id (@Continuous.mk _ _ (alternatingPointwiseTopology tW)
      (alternatingPointwiseTopology tW) id (fun _ hO => hO))

/-- Actual fixed pullback bundled with its derived pointwise continuity. -/
def alternatingPointwisePullbackContinuousMap {k : Nat} (F : U →ₗ[R] V) :
    @ContinuousMap (V [⋀^Fin k]→ₗ[R] W) (U [⋀^Fin k]→ₗ[R] W)
      (alternatingPointwiseTopology tW) (alternatingPointwiseTopology tW) :=
  @ContinuousMap.mk _ _ (alternatingPointwiseTopology tW)
    (alternatingPointwiseTopology tW) (fun a => pullbackAlternating a F)
    (continuous_alternatingPointwise_pullback F)

@[simp] theorem alternatingPointwisePullbackContinuousMap_apply {k : Nat}
    (F : U →ₗ[R] V) (a : V [⋀^Fin k]→ₗ[R] W) :
    alternatingPointwisePullbackContinuousMap (tW := tW) F a = pullbackAlternating a F := rfl

/-- An actual supplied linear equivalence gives a homeomorphism of the
pointwise form spaces, using its supplied inverse and no selected data. -/
def alternatingPointwisePullbackHomeomorph {k : Nat} (F : U ≃ₗ[R] V) :
    @Homeomorph (V [⋀^Fin k]→ₗ[R] W) (U [⋀^Fin k]→ₗ[R] W)
      (alternatingPointwiseTopology tW) (alternatingPointwiseTopology tW) :=
  @Homeomorph.mk _ _ (alternatingPointwiseTopology tW) (alternatingPointwiseTopology tW)
    (alternatingPullbackEquiv k F).toEquiv
    (continuous_alternatingPointwise_pullback F.toLinearMap)
    (continuous_alternatingPointwise_pullback F.symm.toLinearMap)

@[simp] theorem alternatingPointwisePullbackHomeomorph_apply {k : Nat}
    (F : U ≃ₗ[R] V) (a : V [⋀^Fin k]→ₗ[R] W) :
    alternatingPointwisePullbackHomeomorph (tW := tW) F a =
      pullbackAlternating a F.toLinearMap := rfl

@[simp] theorem alternatingPointwisePullbackHomeomorph_symm_apply {k : Nat}
    (F : U ≃ₗ[R] V) (a : U [⋀^Fin k]→ₗ[R] W) :
    (@Homeomorph.symm _ _ (alternatingPointwiseTopology tW)
      (alternatingPointwiseTopology tW)
      (alternatingPointwisePullbackHomeomorph (tW := tW) F)) a =
      pullbackAlternating a F.symm.toLinearMap := rfl

/-- Insertion of a fixed actual vector is pointwise continuous in the form,
without finite-dimensionality or value-operation continuity assumptions. -/
theorem continuous_alternatingPointwise_interior_const {k : Nat} (v : V) :
    @Continuous (V [⋀^Fin (k + 1)]→ₗ[R] W) (V [⋀^Fin k]→ₗ[R] W)
      (alternatingPointwiseTopology tW) (alternatingPointwiseTopology tW)
      (fun a => interior v a) := by
  apply (alternatingPointwise_continuous_iff_evaluations tW
    (alternatingPointwiseTopology tW) _).2
  intro w
  exact continuous_alternatingPointwise_eval tW (Fin.cons v w)

variable [tR : TopologicalSpace R]

/-- Jointly continuous scalar action on values gives the corresponding
operation on arbitrary-dimensional continuous pointwise form families. -/
theorem continuous_alternatingPointwise_smul_family
    (hsmul : JointNeighborhoodContinuous (fun r : R => fun w : W => r • w))
    {k : Nat} (r : X → R) (a : X → V [⋀^Fin k]→ₗ[R] W)
    (hr : Continuous r)
    (ha : @Continuous X _ tX (alternatingPointwiseTopology tW) a) :
    @Continuous X _ tX (alternatingPointwiseTopology tW) (fun x => r x • a x) := by
  apply (alternatingPointwise_continuous_iff_evaluations tW tX _).2
  intro v
  change Continuous (fun x => r x • a x v)
  exact continuous_binary_of_jointNeighborhoodContinuous hsmul _ _ hr
    ((alternatingPointwise_continuous_iff_evaluations tW tX a).1 ha v)

/-- Native scalar multiplication is jointly pointwise continuous in arbitrary dimension. -/
theorem continuous_alternatingPointwise_smul
    (hsmul : JointNeighborhoodContinuous (fun r : R => fun w : W => r • w)) {k : Nat} :
    @Continuous (R × (V [⋀^Fin k]→ₗ[R] W)) (V [⋀^Fin k]→ₗ[R] W)
      (alternatingPointwiseScalarTopology tR tW) (alternatingPointwiseTopology tW)
      (fun p => p.1 • p.2) :=
  continuous_alternatingPointwise_smul_family
    (tX := alternatingPointwiseScalarTopology tR tW) hsmul Prod.fst Prod.snd
    (@continuous_product_fst _ _ tR (alternatingPointwiseTopology tW))
    (@continuous_product_snd _ _ tR (alternatingPointwiseTopology tW))

/-- Native scalar multiplication bundled with its derived pointwise continuity. -/
def alternatingPointwiseSmulContinuousMap
    (hsmul : JointNeighborhoodContinuous (fun r : R => fun w : W => r • w)) {k : Nat} :
    @ContinuousMap (R × (V [⋀^Fin k]→ₗ[R] W)) (V [⋀^Fin k]→ₗ[R] W)
      (alternatingPointwiseScalarTopology tR tW) (alternatingPointwiseTopology tW) :=
  @ContinuousMap.mk _ _ (alternatingPointwiseScalarTopology tR tW)
    (alternatingPointwiseTopology tW) (fun p => p.1 • p.2)
    (continuous_alternatingPointwise_smul hsmul)

@[simp] theorem alternatingPointwiseSmulContinuousMap_apply
    (hsmul : JointNeighborhoodContinuous (fun r : R => fun w : W => r • w)) {k : Nat}
    (r : R) (a : V [⋀^Fin k]→ₗ[R] W) :
    alternatingPointwiseSmulContinuousMap hsmul (r, a) = r • a := rfl

end General

section Negation

variable {X R V W : Type*} [CommSemiring R]
  [AddCommMonoid V] [Module R V] [AddCommGroup W] [Module R W]
  [tX : TopologicalSpace X] [tW : TopologicalSpace W]

/-- Continuous negation of values induces continuous negation of pointwise
form families over a commutative semiring. -/
theorem continuous_alternatingPointwise_neg_family
    (hWneg : Continuous (fun w : W => -w)) {k : Nat}
    (a : X → V [⋀^Fin k]→ₗ[R] W)
    (ha : @Continuous X _ tX (alternatingPointwiseTopology tW) a) :
    @Continuous X _ tX (alternatingPointwiseTopology tW) (fun x => -a x) := by
  apply (alternatingPointwise_continuous_iff_evaluations tW tX _).2
  intro v
  change Continuous (fun x => -a x v)
  exact hWneg.comp ((alternatingPointwise_continuous_iff_evaluations tW tX a).1 ha v)

/-- Native negation is pointwise continuous in arbitrary dimension. -/
theorem continuous_alternatingPointwise_neg
    (hWneg : Continuous (fun w : W => -w)) {k : Nat} :
    @Continuous (V [⋀^Fin k]→ₗ[R] W) (V [⋀^Fin k]→ₗ[R] W)
      (alternatingPointwiseTopology tW) (alternatingPointwiseTopology tW)
      (fun a => -a) :=
  continuous_alternatingPointwise_neg_family
    (tX := alternatingPointwiseTopology (R := R) (V := V) (k := k) tW)
    hWneg id (@Continuous.mk _ _ (alternatingPointwiseTopology tW)
      (alternatingPointwiseTopology tW) id (fun _ hO => hO))

end Negation

section FiniteCoordinates

variable {R V W : Type*} [Field R] [CharZero R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [tW : TopologicalSpace W]

/-- In finite supplied coordinates the canonical pointwise topology is
exactly the finite-coordinate topology. Equality needs only continuous value
addition and each fixed scalar action, and no topology on the scalar field. -/
theorem alternatingCoordinateTopology_eq_pointwise
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    (hScalar : ∀ r : R, Continuous (fun w : W => r • w))
    {n k : Nat} (E : V ≃ₗ[R] (Fin n → R)) :
    alternatingCoordinateTopology (k := k) E tW = alternatingPointwiseTopology tW := by
  apply topology_eq_of_continuous_id
  · apply (alternatingPointwise_continuous_iff_evaluations tW
      (alternatingCoordinateTopology E tW) id).2
    intro v
    exact continuous_alternating_evaluate_fixed hWadd hScalar E v
  · apply (alternating_continuous_iff_evaluations_fixed
      (tX := alternatingPointwiseTopology tW) hWadd hScalar E id).2
    intro v
    exact continuous_alternatingPointwise_eval tW v

end FiniteCoordinates

end Lee.ChoiceFree.ExteriorBasis
end -- Close the original anonymous public section.
end LeeChoiceFreePart97

/-! Part 98: Lee.LinearAlgebra.ChoiceFreeExteriorPointwiseWedge
Source SHA256: 4030ea1cf2c98806e2a156e42a799d0e88f861460aa60378b28bb770431282de
-/
section LeeChoiceFreePart98





/-!
# Joint pointwise continuity of exterior multiplication in arbitrary dimension

The literal finite signed-permutation formula proves continuity of the
actual exterior product on the canonical pointwise form spaces. Neither a
finite coordinate equivalence nor finite-dimensionality is required. The
factorial inverse depends only on the two degrees, so continuity of scalar
inversion is not a premise.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.ExteriorBasis

open Exterior
open Lee.Topology.ChoiceFree

variable {X R V : Type*} [Field R] [CharZero R]
  [AddCommGroup V] [Module R V]
  [tX : TopologicalSpace X] [tR : TopologicalSpace R]

local instance pointwiseWedgeDirectInv : Inv R := DivisionRing.toDivInvMonoid.toInv

/-- The certified product of the two canonical pointwise form topologies. -/
@[instance_reducible]
def alternatingPointwiseWedgeTopology {m n : Nat} (tR : TopologicalSpace R) :
    TopologicalSpace ((V [⋀^Fin m]→ₗ[R] R) × (V [⋀^Fin n]→ₗ[R] R)) :=
  productTopology (alternatingPointwiseTopology tR) (alternatingPointwiseTopology tR)

/-- The actual exterior product of pointwise continuous form families is
pointwise continuous in every dimension and every pair of finite degrees. -/
theorem continuous_alternatingPointwise_wedge_family
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    {m n : Nat} (a : X → V [⋀^Fin m]→ₗ[R] R) (b : X → V [⋀^Fin n]→ₗ[R] R)
    (ha : @Continuous X _ tX (alternatingPointwiseTopology tR) a)
    (hb : @Continuous X _ tX (alternatingPointwiseTopology tR) b) :
    @Continuous X _ tX (alternatingPointwiseTopology tR) (fun x => wedge (a x) (b x)) := by
  apply (alternatingPointwise_continuous_iff_evaluations tR tX _).2
  intro v
  have hsum : Continuous (fun x =>
      ((Permutations.finPermList (m + n)).map fun σ =>
        PermutationSign.sign (R := R) σ *
          (a x (leftArgs (v ∘ σ)) * b x (rightArgs (v ∘ σ)))).sum) := by
    apply continuous_list_sum hadd
    intro σ _
    apply continuous_binary_of_jointNeighborhoodContinuous hmul
      (fun _ : X => PermutationSign.sign (R := R) σ)
      (fun x => a x (leftArgs (v ∘ σ)) * b x (rightArgs (v ∘ σ)))
      (continuous_constant _)
    exact continuous_binary_of_jointNeighborhoodContinuous hmul _ _
      ((alternatingPointwise_continuous_iff_evaluations tR tX a).1 ha
        (leftArgs (v ∘ σ)))
      ((alternatingPointwise_continuous_iff_evaluations tR tX b).1 hb
        (rightArgs (v ∘ σ)))
  have h := continuous_binary_of_jointNeighborhoodContinuous hmul
    (fun _ : X => ((m.factorial : R) * (n.factorial : R))⁻¹)
    (fun x => ((Permutations.finPermList (m + n)).map fun σ =>
      PermutationSign.sign (R := R) σ *
        (a x (leftArgs (v ∘ σ)) * b x (rightArgs (v ∘ σ)))).sum)
    (continuous_constant _) hsum
  have he : (fun x => wedge (a x) (b x) v) =
      fun x => ((m.factorial : R) * (n.factorial : R))⁻¹ *
        ((Permutations.finPermList (m + n)).map fun σ =>
          PermutationSign.sign (R := R) σ *
            (a x (leftArgs (v ∘ σ)) * b x (rightArgs (v ∘ σ)))).sum := by
    funext x
    exact wedge_signed_sum (a x) (b x) v
  rw [he]
  exact h

/-- Exterior multiplication is an actual jointly continuous map of pointwise
form spaces, with no dimension bound or supplied coordinates. -/
theorem continuous_alternatingPointwise_wedge
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b)) {m n : Nat} :
    @Continuous ((V [⋀^Fin m]→ₗ[R] R) × (V [⋀^Fin n]→ₗ[R] R))
      (V [⋀^Fin (m + n)]→ₗ[R] R) (alternatingPointwiseWedgeTopology tR)
      (alternatingPointwiseTopology tR) (fun p => wedge p.1 p.2) :=
  continuous_alternatingPointwise_wedge_family
    (tX := alternatingPointwiseWedgeTopology tR) hadd hmul Prod.fst Prod.snd
    (@continuous_product_fst _ _ (alternatingPointwiseTopology tR)
      (alternatingPointwiseTopology tR))
    (@continuous_product_snd _ _ (alternatingPointwiseTopology tR)
      (alternatingPointwiseTopology tR))

/-- The actual exterior product, bundled with its proved joint pointwise continuity. -/
def alternatingPointwiseWedgeContinuousMap
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b)) {m n : Nat} :
    @ContinuousMap ((V [⋀^Fin m]→ₗ[R] R) × (V [⋀^Fin n]→ₗ[R] R))
      (V [⋀^Fin (m + n)]→ₗ[R] R) (alternatingPointwiseWedgeTopology tR)
      (alternatingPointwiseTopology tR) :=
  @ContinuousMap.mk _ _ (alternatingPointwiseWedgeTopology tR)
    (alternatingPointwiseTopology tR) (fun p => wedge p.1 p.2)
    (continuous_alternatingPointwise_wedge hadd hmul)

@[simp] theorem alternatingPointwiseWedgeContinuousMap_apply
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b)) {m n : Nat}
    (a : V [⋀^Fin m]→ₗ[R] R) (b : V [⋀^Fin n]→ₗ[R] R) :
    alternatingPointwiseWedgeContinuousMap hadd hmul (a, b) = wedge a b := rfl

end Lee.ChoiceFree.ExteriorBasis
end -- Close the original anonymous public section.
end LeeChoiceFreePart98

/-! Part 99: Lee.LinearAlgebra.ChoiceFreeExteriorFiberPullback
Source SHA256: 532d4c6a7b3bb128bc0bb7d1910af5ad10c4020c29b02ca6b058efbce535f5da
-/
section LeeChoiceFreePart99





/-!
# Continuous pullback on the actual spaces of alternating maps

Fixed linear-map pullback is continuous for the native finite-coordinate
topologies. Its continuity follows from the literal finite minor formula and
requires only joint addition and fixed scalar actions on the value module.
It is bundled as an actual continuous map, and a supplied linear equivalence
gives an actual homeomorphism with the supplied inverse. Identity, composition,
and inverse hold as equalities of these native bundled objects.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.ExteriorBasis

open IncreasingIndices Exterior
open Lee.Topology.ChoiceFree

variable {X R U V Z W : Type*} [Field R] [CharZero R]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup Z] [Module R Z] [AddCommGroup W] [Module R W]
  [tX : TopologicalSpace X] [tW : TopologicalSpace W]

section Fixed

variable (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
  (hScalar : ∀ r : R, Continuous (fun w : W => r • w))

include hWadd hScalar

/-- Pullback by a fixed supplied linear map preserves continuous families
of actual alternating maps, without a topology on the scalar field. -/
theorem continuous_alternatingPullback_fixed {m n k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : U →ₗ[R] V) (a : X → V [⋀^Fin k]→ₗ[R] W)
    (ha : @Continuous X (V [⋀^Fin k]→ₗ[R] W) tX (alternatingCoordinateTopology F tW) a) :
    @Continuous X (U [⋀^Fin k]→ₗ[R] W) tX (alternatingCoordinateTopology E tW)
      (fun x => pullbackAlternating (a x) L) := by
  apply (alternating_continuous_iff_coefficients E tW tX _).2
  intro J
  have h : Continuous (fun x => ((indexList n k).map fun I =>
      pullbackMinor E F L I J • coefficientsWithValues F (a x) I).sum) := by
    apply continuous_list_sum hWadd
    intro I _
    exact (hScalar (pullbackMinor E F L I J)).comp
      ((alternating_continuous_iff_coefficients F tW tX a).1 ha I)
  have heq : (fun x => coefficientsWithValues E (pullbackAlternating (a x) L) J) =
      (fun x => ((indexList n k).map fun I =>
        pullbackMinor E F L I J • coefficientsWithValues F (a x) I).sum) := by
    funext x
    exact coefficients_pullback_apply E F L (a x) J
  rw [heq]
  exact h

/-- The actual linear pullback operator is a native continuous function. -/
theorem continuous_alternatingPullback_map {m n k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R)) (L : U →ₗ[R] V) :
    @Continuous (V [⋀^Fin k]→ₗ[R] W) (U [⋀^Fin k]→ₗ[R] W)
      (alternatingCoordinateTopology F tW) (alternatingCoordinateTopology E tW)
      (alternatingPullbackLinear k L) :=
  continuous_alternatingPullback_fixed (tX := alternatingCoordinateTopology F tW)
    hWadd hScalar E F L id
    (@Continuous.mk (V [⋀^Fin k]→ₗ[R] W) (V [⋀^Fin k]→ₗ[R] W)
      (alternatingCoordinateTopology F tW) (alternatingCoordinateTopology F tW)
      id (fun _ hU => hU))

/-- Actual pullback bundled as a native continuous map. -/
def alternatingPullbackContinuousMap {m n k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R)) (L : U →ₗ[R] V) :
    @ContinuousMap (V [⋀^Fin k]→ₗ[R] W) (U [⋀^Fin k]→ₗ[R] W)
      (alternatingCoordinateTopology F tW) (alternatingCoordinateTopology E tW) :=
  @ContinuousMap.mk (V [⋀^Fin k]→ₗ[R] W) (U [⋀^Fin k]→ₗ[R] W)
    (alternatingCoordinateTopology F tW) (alternatingCoordinateTopology E tW)
    (alternatingPullbackLinear k L) (continuous_alternatingPullback_map hWadd hScalar E F L)

@[simp] theorem alternatingPullbackContinuousMap_apply {m n k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R)) (L : U →ₗ[R] V)
    (a : V [⋀^Fin k]→ₗ[R] W) :
    alternatingPullbackContinuousMap hWadd hScalar E F L a = pullbackAlternating a L := rfl

/-- Identity holds for the actual bundled pullback. -/
theorem alternatingPullbackContinuousMap_id {n k : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) :
    alternatingPullbackContinuousMap (k := k) hWadd hScalar E E LinearMap.id =
      @ContinuousMap.id (V [⋀^Fin k]→ₗ[R] W) (alternatingCoordinateTopology E tW) := by
  apply @ContinuousMap.ext _ _ (alternatingCoordinateTopology E tW)
    (alternatingCoordinateTopology E tW)
  intro a
  exact pullbackAlternating_id a

/-- Pullback reverses composition as equality of actual continuous maps. -/
theorem alternatingPullbackContinuousMap_comp {m n p k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (G : Z ≃ₗ[R] (Fin p → R)) (L : U →ₗ[R] V) (M : V →ₗ[R] Z) :
    alternatingPullbackContinuousMap (k := k) hWadd hScalar E G (M.comp L) =
      @ContinuousMap.comp (Z [⋀^Fin k]→ₗ[R] W) (V [⋀^Fin k]→ₗ[R] W)
        (U [⋀^Fin k]→ₗ[R] W) (alternatingCoordinateTopology G tW)
        (alternatingCoordinateTopology F tW) (alternatingCoordinateTopology E tW)
        (alternatingPullbackContinuousMap hWadd hScalar E F L)
        (alternatingPullbackContinuousMap hWadd hScalar F G M) := by
  apply @ContinuousMap.ext _ _ (alternatingCoordinateTopology G tW)
    (alternatingCoordinateTopology E tW)
  intro a
  exact pullbackAlternating_comp a M L

/-- A supplied linear equivalence induces a native homeomorphism of the
actual alternating-map fibers, using its given inverse. -/
def alternatingPullbackHomeomorph {m n k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R)) (L : U ≃ₗ[R] V) :
    @Homeomorph (V [⋀^Fin k]→ₗ[R] W) (U [⋀^Fin k]→ₗ[R] W)
      (alternatingCoordinateTopology F tW) (alternatingCoordinateTopology E tW) :=
  @Homeomorph.mk (V [⋀^Fin k]→ₗ[R] W) (U [⋀^Fin k]→ₗ[R] W)
    (alternatingCoordinateTopology F tW) (alternatingCoordinateTopology E tW)
    (alternatingPullbackEquiv k L).toEquiv
    (continuous_alternatingPullback_map hWadd hScalar E F L.toLinearMap)
    (continuous_alternatingPullback_map hWadd hScalar F E L.symm.toLinearMap)

@[simp] theorem alternatingPullbackHomeomorph_apply {m n k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R)) (L : U ≃ₗ[R] V)
    (a : V [⋀^Fin k]→ₗ[R] W) :
    alternatingPullbackHomeomorph hWadd hScalar E F L a =
      pullbackAlternating a L.toLinearMap := rfl

@[simp] theorem alternatingPullbackHomeomorph_symm_apply {m n k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R)) (L : U ≃ₗ[R] V)
    (a : U [⋀^Fin k]→ₗ[R] W) :
    (@Homeomorph.symm _ _ (alternatingCoordinateTopology F tW)
      (alternatingCoordinateTopology E tW)
      (alternatingPullbackHomeomorph hWadd hScalar E F L)) a =
        pullbackAlternating a L.symm.toLinearMap := rfl

/-- The actual inverse homeomorphism is pullback by the supplied inverse. -/
theorem alternatingPullbackHomeomorph_symm {m n k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R)) (L : U ≃ₗ[R] V) :
    @Homeomorph.symm _ _ (alternatingCoordinateTopology F tW)
      (alternatingCoordinateTopology E tW)
      (alternatingPullbackHomeomorph (k := k) hWadd hScalar E F L) =
        alternatingPullbackHomeomorph hWadd hScalar F E L.symm := by
  apply @Homeomorph.ext _ _ (alternatingCoordinateTopology E tW)
    (alternatingCoordinateTopology F tW)
  intro a
  rfl

/-- Pullback by the identity equivalence is the actual identity homeomorphism. -/
theorem alternatingPullbackHomeomorph_refl {n k : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) :
    alternatingPullbackHomeomorph (k := k) hWadd hScalar E E (LinearEquiv.refl R V) =
      @Homeomorph.refl (V [⋀^Fin k]→ₗ[R] W) (alternatingCoordinateTopology E tW) := by
  apply @Homeomorph.ext _ _ (alternatingCoordinateTopology E tW)
    (alternatingCoordinateTopology E tW)
  intro a
  exact pullbackAlternating_id a

/-- Supplied equivalence composition is contravariant at the level of actual
native homeomorphisms. -/
theorem alternatingPullbackHomeomorph_trans {m n p k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (G : Z ≃ₗ[R] (Fin p → R)) (L : U ≃ₗ[R] V) (M : V ≃ₗ[R] Z) :
    alternatingPullbackHomeomorph (k := k) hWadd hScalar E G (L.trans M) =
      @Homeomorph.trans (Z [⋀^Fin k]→ₗ[R] W) (V [⋀^Fin k]→ₗ[R] W)
        (U [⋀^Fin k]→ₗ[R] W) (alternatingCoordinateTopology G tW)
        (alternatingCoordinateTopology F tW) (alternatingCoordinateTopology E tW)
        (alternatingPullbackHomeomorph hWadd hScalar F G M)
        (alternatingPullbackHomeomorph hWadd hScalar E F L) := by
  apply @Homeomorph.ext _ _ (alternatingCoordinateTopology G tW)
    (alternatingCoordinateTopology E tW)
  intro a
  apply AlternatingMap.ext
  intro v
  rfl

end Fixed

section Families

variable [tR : TopologicalSpace R]

variable (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
  (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
  (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
  (hsmul : JointNeighborhoodContinuous (fun a : R => fun w : W => a • w))

include hadd hmul hWadd hsmul

/-- A parameter-dependent supplied linear map pulls a continuous family of
actual forms back continuously when its actual coordinate entries are continuous. -/
theorem continuous_alternatingPullback_family {m n k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : X → U →ₗ[R] V)
    (hA : ∀ i j, Continuous (fun x => linearCoordinateMatrix E F (L x) i j))
    (a : X → V [⋀^Fin k]→ₗ[R] W)
    (ha : @Continuous X (V [⋀^Fin k]→ₗ[R] W) tX (alternatingCoordinateTopology F tW) a) :
    @Continuous X (U [⋀^Fin k]→ₗ[R] W) tX (alternatingCoordinateTopology E tW)
      (fun x => pullbackAlternating (a x) (L x)) := by
  apply (alternating_continuous_iff_coefficients E tW tX _).2
  intro J
  exact continuous_coefficients_pullback_apply hadd hmul hWadd hsmul
    (fun _ => E) (fun _ => F) L hA a
    ((alternating_continuous_iff_coefficients F tW tX a).1 ha) J

/-- Parameter-dependent pullback is jointly continuous in the parameter and
the actual alternating map, for the certified product topology. -/
theorem continuous_alternatingPullback_joint {m n k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : X → U →ₗ[R] V)
    (hA : ∀ i j, Continuous (fun x => linearCoordinateMatrix E F (L x) i j)) :
    @Continuous (X × (V [⋀^Fin k]→ₗ[R] W)) (U [⋀^Fin k]→ₗ[R] W)
      (productTopology tX (alternatingCoordinateTopology F tW))
      (alternatingCoordinateTopology E tW)
      (fun p => pullbackAlternating p.2 (L p.1)) := by
  let : TopologicalSpace (V [⋀^Fin k]→ₗ[R] W) := alternatingCoordinateTopology F tW
  let : TopologicalSpace (X × (V [⋀^Fin k]→ₗ[R] W)) :=
    productTopology tX (alternatingCoordinateTopology F tW)
  exact continuous_alternatingPullback_family hadd hmul hWadd hsmul E F
    (fun p : X × (V [⋀^Fin k]→ₗ[R] W) => L p.1)
    (fun i j => (hA i j).comp continuous_product_fst) Prod.snd continuous_product_snd

/-- Joint native pullback bundled as an actual continuous map. -/
def alternatingPullbackJointContinuousMap {m n k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : X → U →ₗ[R] V)
    (hA : ∀ i j, Continuous (fun x => linearCoordinateMatrix E F (L x) i j)) :
    @ContinuousMap (X × (V [⋀^Fin k]→ₗ[R] W)) (U [⋀^Fin k]→ₗ[R] W)
      (productTopology tX (alternatingCoordinateTopology F tW))
      (alternatingCoordinateTopology E tW) :=
  @ContinuousMap.mk (X × (V [⋀^Fin k]→ₗ[R] W)) (U [⋀^Fin k]→ₗ[R] W)
    (productTopology tX (alternatingCoordinateTopology F tW))
    (alternatingCoordinateTopology E tW)
    (fun p => pullbackAlternating p.2 (L p.1))
    (continuous_alternatingPullback_joint hadd hmul hWadd hsmul E F L hA)

/-- The actual base-preserving pullback map on the parameter/fiber products
is continuous, including parameter values where the linear map is singular. -/
theorem continuous_alternatingPullback_total {m n k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : X → U →ₗ[R] V)
    (hA : ∀ i j, Continuous (fun x => linearCoordinateMatrix E F (L x) i j)) :
    @Continuous (X × (V [⋀^Fin k]→ₗ[R] W)) (X × (U [⋀^Fin k]→ₗ[R] W))
      (productTopology tX (alternatingCoordinateTopology F tW))
      (productTopology tX (alternatingCoordinateTopology E tW))
      (fun p => (p.1, pullbackAlternating p.2 (L p.1))) := by
  let : TopologicalSpace (V [⋀^Fin k]→ₗ[R] W) := alternatingCoordinateTopology F tW
  let : TopologicalSpace (U [⋀^Fin k]→ₗ[R] W) := alternatingCoordinateTopology E tW
  let : TopologicalSpace (X × (V [⋀^Fin k]→ₗ[R] W)) :=
    productTopology tX (alternatingCoordinateTopology F tW)
  exact continuous_product_pair Prod.fst _ continuous_product_fst
    (continuous_alternatingPullback_joint hadd hmul hWadd hsmul E F L hA)

/-- A supplied family of actual linear equivalences gives an actual
base-preserving native homeomorphism once both coordinate matrices have
continuous entries. No inverse is chosen and no pullback continuity is assumed. -/
def alternatingPullbackTotalHomeomorph {m n k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : X → U ≃ₗ[R] V)
    (hA : ∀ i j, Continuous (fun x => linearCoordinateMatrix E F (L x).toLinearMap i j))
    (hB : ∀ i j, Continuous (fun x => linearCoordinateMatrix F E (L x).symm.toLinearMap i j)) :
    @Homeomorph (X × (V [⋀^Fin k]→ₗ[R] W)) (X × (U [⋀^Fin k]→ₗ[R] W))
      (productTopology tX (alternatingCoordinateTopology F tW))
      (productTopology tX (alternatingCoordinateTopology E tW)) :=
  @Homeomorph.mk (X × (V [⋀^Fin k]→ₗ[R] W)) (X × (U [⋀^Fin k]→ₗ[R] W))
    (productTopology tX (alternatingCoordinateTopology F tW))
    (productTopology tX (alternatingCoordinateTopology E tW))
    { toFun p := (p.1, pullbackAlternating p.2 (L p.1).toLinearMap)
      invFun p := (p.1, pullbackAlternating p.2 (L p.1).symm.toLinearMap)
      left_inv p := by
        apply Prod.ext
        · rfl
        · exact (alternatingPullbackEquiv k (L p.1)).symm_apply_apply p.2
      right_inv p := by
        apply Prod.ext
        · rfl
        · exact (alternatingPullbackEquiv k (L p.1)).apply_symm_apply p.2 }
    (continuous_alternatingPullback_total hadd hmul hWadd hsmul
      E F (fun x => (L x).toLinearMap) hA)
    (continuous_alternatingPullback_total hadd hmul hWadd hsmul
      F E (fun x => (L x).symm.toLinearMap) hB)

@[simp] theorem alternatingPullbackTotalHomeomorph_apply {m n k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : X → U ≃ₗ[R] V)
    (hA : ∀ i j, Continuous (fun x => linearCoordinateMatrix E F (L x).toLinearMap i j))
    (hB : ∀ i j, Continuous (fun x => linearCoordinateMatrix F E (L x).symm.toLinearMap i j))
    (p : X × (V [⋀^Fin k]→ₗ[R] W)) :
    alternatingPullbackTotalHomeomorph hadd hmul hWadd hsmul E F L hA hB p =
      (p.1, pullbackAlternating p.2 (L p.1).toLinearMap) := rfl

/-- The native total pullback homeomorphism preserves its actual base coordinate. -/
theorem alternatingPullbackTotalHomeomorph_base {m n k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : X → U ≃ₗ[R] V)
    (hA : ∀ i j, Continuous (fun x => linearCoordinateMatrix E F (L x).toLinearMap i j))
    (hB : ∀ i j, Continuous (fun x => linearCoordinateMatrix F E (L x).symm.toLinearMap i j))
    (p : X × (V [⋀^Fin k]→ₗ[R] W)) :
    (alternatingPullbackTotalHomeomorph hadd hmul hWadd hsmul E F L hA hB p).1 = p.1 := rfl

/-- Taking the actual inverse total homeomorphism is pullback by the
supplied inverse family. -/
theorem alternatingPullbackTotalHomeomorph_symm {m n k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : X → U ≃ₗ[R] V)
    (hA : ∀ i j, Continuous (fun x => linearCoordinateMatrix E F (L x).toLinearMap i j))
    (hB : ∀ i j, Continuous (fun x => linearCoordinateMatrix F E (L x).symm.toLinearMap i j)) :
    @Homeomorph.symm _ _ (productTopology tX (alternatingCoordinateTopology F tW))
      (productTopology tX (alternatingCoordinateTopology E tW))
      (alternatingPullbackTotalHomeomorph (k := k) hadd hmul hWadd hsmul E F L hA hB) =
        alternatingPullbackTotalHomeomorph hadd hmul hWadd hsmul F E
          (fun x => (L x).symm) hB hA := by
  apply @Homeomorph.ext _ _ (productTopology tX (alternatingCoordinateTopology E tW))
    (productTopology tX (alternatingCoordinateTopology F tW))
  intro p
  rfl

/-- For equal supplied coordinate dimensions, continuity of the forward
matrix alone constructs the native total homeomorphism. The inverse matrix
continuity follows from the certified Cramer theorem and reciprocal continuity. -/
def alternatingPullbackTotalHomeomorphOfContinuousMatrix
    (hinv : InverseNeighborhoodContinuous (R := R)) {n k : Nat}
    (E : U ≃ₗ[R] (Fin n → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : X → U ≃ₗ[R] V)
    (hA : ∀ i j, Continuous (fun x => linearCoordinateMatrix E F (L x).toLinearMap i j)) :
    @Homeomorph (X × (V [⋀^Fin k]→ₗ[R] W)) (X × (U [⋀^Fin k]→ₗ[R] W))
      (productTopology tX (alternatingCoordinateTopology F tW))
      (productTopology tX (alternatingCoordinateTopology E tW)) :=
  alternatingPullbackTotalHomeomorph hadd hmul hWadd hsmul E F L hA
    (continuous_inverse_linearCoordinateMatrix hadd hmul hinv (fun _ => E) (fun _ => F) L hA)

@[simp] theorem alternatingPullbackTotalHomeomorphOfContinuousMatrix_apply
    (hinv : InverseNeighborhoodContinuous (R := R)) {n k : Nat}
    (E : U ≃ₗ[R] (Fin n → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : X → U ≃ₗ[R] V)
    (hA : ∀ i j, Continuous (fun x => linearCoordinateMatrix E F (L x).toLinearMap i j))
    (p : X × (V [⋀^Fin k]→ₗ[R] W)) :
    alternatingPullbackTotalHomeomorphOfContinuousMatrix hadd hmul hWadd hsmul
      hinv E F L hA p = (p.1, pullbackAlternating p.2 (L p.1).toLinearMap) := rfl

@[simp] theorem alternatingPullbackTotalHomeomorphOfContinuousMatrix_symm_apply
    (hinv : InverseNeighborhoodContinuous (R := R)) {n k : Nat}
    (E : U ≃ₗ[R] (Fin n → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : X → U ≃ₗ[R] V)
    (hA : ∀ i j, Continuous (fun x => linearCoordinateMatrix E F (L x).toLinearMap i j))
    (p : X × (U [⋀^Fin k]→ₗ[R] W)) :
    (@Homeomorph.symm _ _ (productTopology tX (alternatingCoordinateTopology F tW))
      (productTopology tX (alternatingCoordinateTopology E tW))
      (alternatingPullbackTotalHomeomorphOfContinuousMatrix hadd hmul hWadd hsmul
        hinv E F L hA)) p = (p.1, pullbackAlternating p.2 (L p.1).symm.toLinearMap) := rfl

end Families

end Lee.ChoiceFree.ExteriorBasis
end -- Close the original anonymous public section.
end LeeChoiceFreePart99

/-! Part 100: Lee.LinearAlgebra.ChoiceFreeIntrinsicExteriorOperations
Source SHA256: f9c0092556301a7e800b03aa493531e40e78fa59cb41625acfe8cc59041d72c1
-/
section LeeChoiceFreePart100









/-!
# Native continuous exterior operations without stored frames

Finite-coordinate existence is used only inside continuity proofs. The actual
bundled maps retain their algebraic operations as data. Fixed pullback needs
no topology on the scalar field; joint evaluation and contraction use the
intrinsic vector topology. This constructs no smooth structure.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.ExteriorBasis

open FiniteCoordinates Exterior IncreasingIndices
open Lee.Topology.ChoiceFree

section Pointwise

variable {R U V W : Type*} [CommSemiring R]
  [AddCommMonoid U] [Module R U] [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W]
  (tW : TopologicalSpace W)

/-- Pointwise pullback is a native continuous linear map in arbitrary dimension,
with no topology on the domain modules and no value-operation continuity premises. -/
def alternatingPointwisePullbackContinuousLinearMap {k : Nat} (L : U →ₗ[R] V) :
    letI : TopologicalSpace (V [⋀^Fin k]→ₗ[R] W) := alternatingPointwiseTopology tW
    letI : TopologicalSpace (U [⋀^Fin k]→ₗ[R] W) := alternatingPointwiseTopology tW
    (V [⋀^Fin k]→ₗ[R] W) →L[R] (U [⋀^Fin k]→ₗ[R] W) := by
  letI : TopologicalSpace (V [⋀^Fin k]→ₗ[R] W) := alternatingPointwiseTopology tW
  letI : TopologicalSpace (U [⋀^Fin k]→ₗ[R] W) := alternatingPointwiseTopology tW
  exact
    { toLinearMap := alternatingPullbackLinear k L
      cont := continuous_alternatingPointwise_pullback (tW := tW) L }

@[simp] theorem alternatingPointwisePullbackContinuousLinearMap_apply {k : Nat}
    (L : U →ₗ[R] V) (a : V [⋀^Fin k]→ₗ[R] W) :
    alternatingPointwisePullbackContinuousLinearMap tW L a = pullbackAlternating a L := rfl

/-- A supplied linear equivalence gives a native continuous linear equivalence
of arbitrary pointwise exterior spaces, without choosing a frame. -/
def alternatingPointwisePullbackContinuousLinearEquiv {k : Nat} (L : U ≃ₗ[R] V) :
    letI : TopologicalSpace (V [⋀^Fin k]→ₗ[R] W) := alternatingPointwiseTopology tW
    letI : TopologicalSpace (U [⋀^Fin k]→ₗ[R] W) := alternatingPointwiseTopology tW
    (V [⋀^Fin k]→ₗ[R] W) ≃L[R] (U [⋀^Fin k]→ₗ[R] W) := by
  letI : TopologicalSpace (V [⋀^Fin k]→ₗ[R] W) := alternatingPointwiseTopology tW
  letI : TopologicalSpace (U [⋀^Fin k]→ₗ[R] W) := alternatingPointwiseTopology tW
  exact
    { toLinearEquiv := alternatingPullbackEquiv k L
      continuous_toFun := continuous_alternatingPointwise_pullback (tW := tW) L.toLinearMap
      continuous_invFun := continuous_alternatingPointwise_pullback (tW := tW) L.symm.toLinearMap }

@[simp] theorem alternatingPointwisePullbackContinuousLinearEquiv_apply {k : Nat}
    (L : U ≃ₗ[R] V) (a : V [⋀^Fin k]→ₗ[R] W) :
    alternatingPointwisePullbackContinuousLinearEquiv tW L a = pullbackAlternating a L.toLinearMap := rfl

/-- The inverse data are the pullback by the given algebraic inverse. -/
theorem alternatingPointwisePullbackContinuousLinearEquiv_invFun {k : Nat}
    (L : U ≃ₗ[R] V) (a : U [⋀^Fin k]→ₗ[R] W) :
    (alternatingPointwisePullbackContinuousLinearEquiv tW L).invFun a =
      pullbackAlternating a L.symm.toLinearMap := rfl

/-- Degree-uniform contraction by a fixed vector is pointwise continuous in
arbitrary dimension, including the defined zero map in degree zero. -/
theorem continuous_alternatingPointwise_interiorDegree (k : Nat) (v : V) :
    @Continuous (V [⋀^Fin k]→ₗ[R] W) (V [⋀^Fin (k - 1)]→ₗ[R] W)
      (alternatingPointwiseTopology tW) (alternatingPointwiseTopology tW)
      (interiorDegree k v) := by
  cases k with
  | zero =>
      exact @continuous_constant (V [⋀^Fin 0]→ₗ[R] W) (V [⋀^Fin 0]→ₗ[R] W)
        (alternatingPointwiseTopology tW) (alternatingPointwiseTopology tW) 0
  | succ k => exact continuous_alternatingPointwise_interior_const (tW := tW) v

/-- The actual degree-uniform fixed-vector contraction as a native continuous
linear map on arbitrary-dimensional pointwise exterior spaces. -/
def alternatingPointwiseInteriorContinuousLinearMap (k : Nat) (v : V) :
    letI : TopologicalSpace (V [⋀^Fin k]→ₗ[R] W) := alternatingPointwiseTopology tW
    letI : TopologicalSpace (V [⋀^Fin (k - 1)]→ₗ[R] W) := alternatingPointwiseTopology tW
    (V [⋀^Fin k]→ₗ[R] W) →L[R] (V [⋀^Fin (k - 1)]→ₗ[R] W) := by
  letI : TopologicalSpace (V [⋀^Fin k]→ₗ[R] W) := alternatingPointwiseTopology tW
  letI : TopologicalSpace (V [⋀^Fin (k - 1)]→ₗ[R] W) := alternatingPointwiseTopology tW
  exact
    { toLinearMap := interiorDegreeLinear k v
      cont := continuous_alternatingPointwise_interiorDegree tW k v }

@[simp] theorem alternatingPointwiseInteriorContinuousLinearMap_apply (k : Nat)
    (v : V) (a : V [⋀^Fin k]→ₗ[R] W) :
    alternatingPointwiseInteriorContinuousLinearMap tW k v a = interiorDegree k v a := rfl

end Pointwise

variable {X R U V W : Type*} [Field R] [CharZero R]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

variable (tW : TopologicalSpace W)
  (hWadd : @JointNeighborhoodContinuous W W W tW tW tW (fun a b : W => a + b))
  (hWScalar : ∀ r : R, @Continuous W W tW tW (fun w : W => r • w))
  (hV : HasFiniteCoordinates R V)

/-- Existential-frame topology and canonical pointwise topology agree under
mere finite-coordinate existence; the conclusion selects no frame. -/
theorem intrinsicExteriorTopology_eq_pointwise {k : Nat} :
    intrinsicExteriorTopology (k := k) tW hWadd hWScalar hV =
      alternatingPointwiseTopology tW := by
  obtain ⟨n, ⟨E⟩⟩ := hV
  rw [intrinsicExteriorTopology_eq tW hWadd hWScalar (hasFiniteCoordinates_of_coordinates E) E]
  exact alternatingCoordinateTopology_eq_pointwise (tW := tW) hWadd hWScalar E

/-- Continuity in the intrinsic topology is exactly continuity of all fixed
point evaluations. No frame occurs in the statement. -/
theorem intrinsicExterior_continuous_iff_evaluations {k : Nat}
    (tX : TopologicalSpace X) (a : X → V [⋀^Fin k]→ₗ[R] W) :
    @Continuous X _ tX (intrinsicExteriorTopology tW hWadd hWScalar hV) a ↔
      ∀ v : Fin k → V, @Continuous X W tX tW (fun x => a x v) := by
  obtain ⟨n, ⟨E⟩⟩ := hV
  rw [intrinsicExteriorTopology_eq tW hWadd hWScalar (hasFiniteCoordinates_of_coordinates E) E]
  exact alternating_continuous_iff_evaluations_fixed
    (tX := tX) (tW := tW) hWadd hWScalar E a

/-- Fixed pullback is continuous without any frame in its statement. -/
theorem continuous_intrinsicExterior_pullback {k : Nat}
    (hU : HasFiniteCoordinates R U) (L : U →ₗ[R] V) :
    @Continuous (V [⋀^Fin k]→ₗ[R] W) (U [⋀^Fin k]→ₗ[R] W)
      (intrinsicExteriorTopology tW hWadd hWScalar hV)
      (intrinsicExteriorTopology tW hWadd hWScalar hU) (alternatingPullbackLinear k L) := by
  rw [intrinsicExteriorTopology_eq_pointwise tW hWadd hWScalar hV,
    intrinsicExteriorTopology_eq_pointwise tW hWadd hWScalar hU]
  exact continuous_alternatingPointwise_pullback (tW := tW) L

/-- The actual contravariant linear pullback bundled as a native continuous
linear map, with no frame stored or selected. -/
def intrinsicExteriorPullbackContinuousLinearMap {k : Nat}
    (hU : HasFiniteCoordinates R U) (L : U →ₗ[R] V) :
    letI : TopologicalSpace (V [⋀^Fin k]→ₗ[R] W) :=
      intrinsicExteriorTopology tW hWadd hWScalar hV
    letI : TopologicalSpace (U [⋀^Fin k]→ₗ[R] W) :=
      intrinsicExteriorTopology tW hWadd hWScalar hU
    (V [⋀^Fin k]→ₗ[R] W) →L[R] (U [⋀^Fin k]→ₗ[R] W) := by
  letI : TopologicalSpace (V [⋀^Fin k]→ₗ[R] W) :=
    intrinsicExteriorTopology tW hWadd hWScalar hV
  letI : TopologicalSpace (U [⋀^Fin k]→ₗ[R] W) :=
    intrinsicExteriorTopology tW hWadd hWScalar hU
  exact
    { toLinearMap := alternatingPullbackLinear k L
      cont := continuous_intrinsicExterior_pullback tW hWadd hWScalar hV hU L }

@[simp] theorem intrinsicExteriorPullbackContinuousLinearMap_apply {k : Nat}
    (hU : HasFiniteCoordinates R U) (L : U →ₗ[R] V) (a : V [⋀^Fin k]→ₗ[R] W) :
    intrinsicExteriorPullbackContinuousLinearMap tW hWadd hWScalar hV hU L a =
      pullbackAlternating a L := rfl

/-- Pullback by a supplied linear equivalence is a native continuous linear
equivalence of the intrinsic exterior spaces. -/
def intrinsicExteriorPullbackContinuousLinearEquiv {k : Nat}
    (hU : HasFiniteCoordinates R U) (L : U ≃ₗ[R] V) :
    letI : TopologicalSpace (V [⋀^Fin k]→ₗ[R] W) :=
      intrinsicExteriorTopology tW hWadd hWScalar hV
    letI : TopologicalSpace (U [⋀^Fin k]→ₗ[R] W) :=
      intrinsicExteriorTopology tW hWadd hWScalar hU
    (V [⋀^Fin k]→ₗ[R] W) ≃L[R] (U [⋀^Fin k]→ₗ[R] W) := by
  letI : TopologicalSpace (V [⋀^Fin k]→ₗ[R] W) :=
    intrinsicExteriorTopology tW hWadd hWScalar hV
  letI : TopologicalSpace (U [⋀^Fin k]→ₗ[R] W) :=
    intrinsicExteriorTopology tW hWadd hWScalar hU
  exact
    { toLinearEquiv := alternatingPullbackEquiv k L
      continuous_toFun := continuous_intrinsicExterior_pullback tW hWadd hWScalar hV hU L.toLinearMap
      continuous_invFun := continuous_intrinsicExterior_pullback tW hWadd hWScalar hU hV L.symm.toLinearMap }

@[simp] theorem intrinsicExteriorPullbackContinuousLinearEquiv_apply {k : Nat}
    (hU : HasFiniteCoordinates R U) (L : U ≃ₗ[R] V) (a : V [⋀^Fin k]→ₗ[R] W) :
    intrinsicExteriorPullbackContinuousLinearEquiv tW hWadd hWScalar hV hU L a =
      pullbackAlternating a L.toLinearMap := rfl

/-- The inverse is precisely pullback by the algebraic inverse supplied in L. -/
theorem intrinsicExteriorPullbackContinuousLinearEquiv_invFun {k : Nat}
    (hU : HasFiniteCoordinates R U) (L : U ≃ₗ[R] V) (a : U [⋀^Fin k]→ₗ[R] W) :
    (intrinsicExteriorPullbackContinuousLinearEquiv tW hWadd hWScalar hV hU L).invFun a =
      pullbackAlternating a L.symm.toLinearMap := rfl

variable (tR : TopologicalSpace R)
  (hadd : @JointNeighborhoodContinuous R R R tR tR tR (fun a b : R => a + b))
  (hRScalar : ∀ r : R, @Continuous R R tR tR (fun a : R => r * a))

/-- Joint evaluation of the actual form and vector tuple, with intrinsic
finite-coordinate topologies and no selected frame. -/
theorem continuous_intrinsicExterior_evaluate {k : Nat}
    (hmul : @JointNeighborhoodContinuous R R R tR tR tR (fun a b : R => a * b))
    (hsmul : @JointNeighborhoodContinuous R W W tR tW tW (fun r : R => fun w : W => r • w)) :
    @Continuous ((V [⋀^Fin k]→ₗ[R] W) × (Fin k → V)) W
      (productTopology (intrinsicExteriorTopology tW hWadd hWScalar hV)
        (piTopology (fun _ : Fin k => intrinsicCoordinateTopology tR hadd hRScalar hV)))
      tW (fun p => p.1 p.2) := by
  obtain ⟨n, ⟨E⟩⟩ := hV
  rw [intrinsicExteriorTopology_eq tW hWadd hWScalar (hasFiniteCoordinates_of_coordinates E) E,
    intrinsicCoordinateTopology_eq tR hadd hRScalar (hasFiniteCoordinates_of_coordinates E) E]
  exact continuous_alternating_evaluate (tR := tR) (tW := tW) hadd hmul hWadd hsmul E

/-- Joint evaluation as an actual native continuous map without stored frames. -/
def intrinsicExteriorEvaluationContinuousMap {k : Nat}
    (hmul : @JointNeighborhoodContinuous R R R tR tR tR (fun a b : R => a * b))
    (hsmul : @JointNeighborhoodContinuous R W W tR tW tW (fun r : R => fun w : W => r • w)) :
    @ContinuousMap ((V [⋀^Fin k]→ₗ[R] W) × (Fin k → V)) W
      (productTopology (intrinsicExteriorTopology tW hWadd hWScalar hV)
        (piTopology (fun _ : Fin k => intrinsicCoordinateTopology tR hadd hRScalar hV))) tW :=
  @ContinuousMap.mk ((V [⋀^Fin k]→ₗ[R] W) × (Fin k → V)) W
    (productTopology (intrinsicExteriorTopology tW hWadd hWScalar hV)
      (piTopology (fun _ : Fin k => intrinsicCoordinateTopology tR hadd hRScalar hV))) tW
    (fun p => p.1 p.2)
    (continuous_intrinsicExterior_evaluate tW hWadd hWScalar hV tR hadd hRScalar hmul hsmul)

@[simp] theorem intrinsicExteriorEvaluationContinuousMap_apply {k : Nat}
    (hmul : @JointNeighborhoodContinuous R R R tR tR tR (fun a b : R => a * b))
    (hsmul : @JointNeighborhoodContinuous R W W tR tW tW (fun r : R => fun w : W => r • w))
    (a : V [⋀^Fin k]→ₗ[R] W) (v : Fin k → V) :
    intrinsicExteriorEvaluationContinuousMap tW hWadd hWScalar hV tR hadd hRScalar hmul hsmul (a, v) = a v := rfl

/-- Degree-uniform contraction is jointly continuous in the intrinsic vector
and exterior topologies, including the zero-degree convention. -/
theorem continuous_intrinsicExterior_interiorDegree {k : Nat}
    (hmul : @JointNeighborhoodContinuous R R R tR tR tR (fun a b : R => a * b))
    (hsmul : @JointNeighborhoodContinuous R W W tR tW tW (fun r : R => fun w : W => r • w)) :
    @Continuous (V × (V [⋀^Fin k]→ₗ[R] W)) (V [⋀^Fin (k - 1)]→ₗ[R] W)
      (productTopology (intrinsicCoordinateTopology tR hadd hRScalar hV)
        (intrinsicExteriorTopology tW hWadd hWScalar hV))
      (intrinsicExteriorTopology tW hWadd hWScalar hV)
      (fun p => interiorDegree k p.1 p.2) := by
  obtain ⟨n, ⟨E⟩⟩ := hV
  rw [intrinsicCoordinateTopology_eq tR hadd hRScalar (hasFiniteCoordinates_of_coordinates E) E,
    intrinsicExteriorTopology_eq (k := k) tW hWadd hWScalar (hasFiniteCoordinates_of_coordinates E) E,
    intrinsicExteriorTopology_eq (k := k - 1) tW hWadd hWScalar (hasFiniteCoordinates_of_coordinates E) E]
  exact continuous_alternating_interiorDegree (tR := tR) (tW := tW) hadd hmul hWadd hsmul E

/-- Actual degree-uniform contraction bundled as a native continuous map. -/
def intrinsicExteriorInteriorContinuousMap {k : Nat}
    (hmul : @JointNeighborhoodContinuous R R R tR tR tR (fun a b : R => a * b))
    (hsmul : @JointNeighborhoodContinuous R W W tR tW tW (fun r : R => fun w : W => r • w)) :
    @ContinuousMap (V × (V [⋀^Fin k]→ₗ[R] W)) (V [⋀^Fin (k - 1)]→ₗ[R] W)
      (productTopology (intrinsicCoordinateTopology tR hadd hRScalar hV)
        (intrinsicExteriorTopology tW hWadd hWScalar hV))
      (intrinsicExteriorTopology tW hWadd hWScalar hV) :=
  @ContinuousMap.mk (V × (V [⋀^Fin k]→ₗ[R] W)) (V [⋀^Fin (k - 1)]→ₗ[R] W)
    (productTopology (intrinsicCoordinateTopology tR hadd hRScalar hV)
      (intrinsicExteriorTopology tW hWadd hWScalar hV))
    (intrinsicExteriorTopology tW hWadd hWScalar hV)
    (fun p => interiorDegree k p.1 p.2)
    (continuous_intrinsicExterior_interiorDegree tW hWadd hWScalar hV tR hadd hRScalar hmul hsmul)

@[simp] theorem intrinsicExteriorInteriorContinuousMap_apply {k : Nat}
    (hmul : @JointNeighborhoodContinuous R R R tR tR tR (fun a b : R => a * b))
    (hsmul : @JointNeighborhoodContinuous R W W tR tW tW (fun r : R => fun w : W => r • w))
    (v : V) (a : V [⋀^Fin k]→ₗ[R] W) :
    intrinsicExteriorInteriorContinuousMap tW hWadd hWScalar hV tR hadd hRScalar hmul hsmul (v, a) =
      interiorDegree k v a := rfl

end Lee.ChoiceFree.ExteriorBasis
end -- Close the original anonymous public section.
end LeeChoiceFreePart100

