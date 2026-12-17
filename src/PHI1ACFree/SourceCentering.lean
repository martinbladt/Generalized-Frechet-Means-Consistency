module

public import PHI1ACFree.NativeClusterCoefficients
public import PHI1ACFree.ClusterFactor

@[expose] public section

/-! # Actual matrix mass and centered cluster coordinates

Matrix sums count each unordered leaf pair twice. The source functions are
literal matrices, and the scalar reciprocals are explicit rational cuts.
The normalized-ray coefficients are `D_A * alpha_A`, not the height drops
themselves. No pair enumeration or scalar comparison procedure is supplied.
-/

namespace PHI1ACFree.SourceCentering

open PhiMeans.ChoiceFree MaskAlgebra ClusterHeights

private instance memberDecision {n : ℕ} (i : Fin n) (A : Mask n) :
    Decidable (Member i A) := inferInstanceAs (Decidable (bit A i = true))

section Algebra
variable {K : Type*} [CommRing K]

abbrev Matrix (K : Type*) (n : ℕ) := Fin n → Fin n → K

def matSum {n : ℕ} (x : Matrix K n) : K := finSum (fun i => finSum (x i))

def matDot {n : ℕ} (x y : Matrix K n) : K :=
  matSum (fun i j => x i j * y i j)

def inside {n : ℕ} (A : Mask n) : Matrix K n :=
  fun i j => if i=j then 0 else if Member i A ∧ Member j A then 1 else 0

def equi {n : ℕ} (h : K) : Matrix K n := fun i j => if i=j then 0 else h

theorem finSum_eq_native {n : ℕ} (f : Fin n → K) : finSum f = sumFin f := by
  induction n with
  | zero => rfl
  | succ n ih => change f 0 + finSum (fun i : Fin n => f i.succ) = _; rw [ih]; rfl

theorem matSum_eq_native {n : ℕ} (x : Matrix K n) :
    matSum x = TreeClusterGeometry.matrixSum x := by
  unfold matSum TreeClusterGeometry.matrixSum
  simp only [finSum_eq_native]

theorem matDot_eq_native {n : ℕ} (x y : Matrix K n) :
    matDot x y = TreeClusterGeometry.matrixDot x y := matSum_eq_native _

theorem matSum_zero (n : ℕ) : matSum (fun _ _ : Fin n => (0 : K)) = 0 := by
  simp only [matSum, finSum_zero]

theorem matSum_add {n : ℕ} (x y : Matrix K n) :
    matSum (fun i j => x i j+y i j) = matSum x + matSum y := by
  simp only [matSum, finSum_add]

theorem matSum_sub {n : ℕ} (x y : Matrix K n) :
    matSum (fun i j => x i j-y i j) = matSum x - matSum y := by
  simp only [matSum, MaskAlgebra.finSum_sub]

theorem matSum_mul {n : ℕ} (c : K) (x : Matrix K n) :
    matSum (fun i j => c*x i j) = c*matSum x := by
  simp only [matSum, finSum_mul_left]

theorem matSum_mask_sum {n m : ℕ} (f : Mask m → Matrix K n) :
    matSum (fun i j => sum (fun A => f A i j)) = sum (fun A => matSum (f A)) := by
  simp only [matSum, finSum_sum_swap]

theorem matSum_equi {n : ℕ} (h : K) : matSum (equi (n := n) h) = 2*(n.choose 2 : K)*h := by
  rw [matSum_eq_native]
  change TreeClusterGeometry.matrixSum (TreeClusterGeometry.equidistant h) = _
  rw [TreeClusterGeometry.matrixSum_equidistant, TreeClusterGeometry.orderedCount_choose]

theorem finSum_diagonal_deleted {n : ℕ} (i : Fin n) (f : Fin n → K) :
    finSum (fun j => if i=j then 0 else f j) = finSum f-f i := by
  have he : (fun j => if i=j then 0 else f j) =
      (fun j => f j-(if j=i then f i else 0)) := by
    funext j
    by_cases h : j=i
    · subst j; rw [if_pos rfl, if_pos rfl, sub_self]
    · rw [if_neg (Ne.symm h), if_neg h, sub_zero]
  rw [he, MaskAlgebra.finSum_sub, finSum_eq_native (fun j => if j=i then f i else 0),
    TreeAffine.sumFin_single]

theorem matSum_inside {n : ℕ} (A : Mask n) : matSum (inside (K := K) A) = 2*((card A).choose 2 : K) := by
  have hi (i : Fin n) : finSum (inside (K := K) A i) =
      (if Member i A then (1 : K) else 0)*((card A : K)-1) := by
    by_cases hm : Member i A
    · have he : (fun j => if Member i A ∧ Member j A then (1 : K) else 0) =
          (fun j => if bit A j = true then 1 else 0) := by
        funext j
        by_cases hj : Member j A
        · rw [if_pos ⟨hm,hj⟩]
          exact (if_pos hj).symm
        · rw [if_neg (fun h => hj h.2)]
          exact (if_neg hj).symm
      unfold inside
      rw [finSum_diagonal_deleted, he, finSum_bit, if_pos hm, if_pos ⟨hm,hm⟩, one_mul]
    · have he : inside (K := K) A i = fun _ => 0 := by
        funext j
        unfold inside
        rw [if_neg (fun h : Member i A ∧ Member j A => hm h.1)]
        exact ite_self _
      rw [he, finSum_zero, if_neg hm, zero_mul]
  unfold matSum
  rw [show (fun i => finSum (inside (K := K) A i)) =
    (fun i => (if Member i A then (1 : K) else 0)*((card A : K)-1)) from funext hi]
  rw [finSum_mul_right]
  change finSum (fun i => if bit A i = true then (1 : K) else 0) * _ = _
  rw [finSum_bit]
  exact TreeClusterGeometry.orderedCount_choose (card A)

theorem coefficientPoint_expansion {n : ℕ} (H : K) (a : Mask n → K) :
    coefficientPoint H a = fun i j => equi H i j - sum (fun A => a A * inside A i j) := by
  funext i j
  by_cases hij : i=j
  · subst j
    simp only [coefficientPoint, equi, inside, ↓reduceIte, mul_zero, sum_zero, sub_self]
  · simp only [coefficientPoint, equi, inside, if_neg hij]
    congr 1
    unfold pairSum
    apply congrArg sum
    funext A
    by_cases h : Member i A ∧ Member j A
    · simp only [if_pos h, mul_one]
    · simp only [if_neg h, mul_zero]

theorem matSum_coefficientPoint {n : ℕ} (H : K) (a : Mask n → K) :
    matSum (coefficientPoint H a) =
      2*((n.choose 2 : K)*H - sum (fun A => ((card A).choose 2 : K)*a A)) := by
  rw [coefficientPoint_expansion, matSum_sub, matSum_equi, matSum_mask_sum]
  simp only [matSum_mul, matSum_inside]
  have he : (fun A => a A*(2*((card A).choose 2 : K))) =
      (fun A => 2*(((card A).choose 2 : K)*a A)) := by funext A; ring
  rw [he, sum_mul_left]
  ring

end Algebra

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

open NativeClusterCoefficients NormalizedCompletion

def mass {n : ℕ} (d : Matrix CutReal n) : CutReal := natInverse 2 * matSum d

def mean {n : ℕ} (d : Matrix CutReal n) : CutReal := natInverse (n.choose 2) * mass d

def center {n : ℕ} (d : Matrix CutReal n) : Matrix CutReal n :=
  fun i j => d i j - equi (mean d) i j

/-- The actual centered normalized cluster ray in ordered matrix coordinates. -/
def ray {n : ℕ} (A : Mask n) : Matrix CutReal n := fun i j =>
  natInverse (denominator A) *
    (equi (((card A).choose 2 : CutReal)*natInverse (n.choose 2)) i j - inside A i j)

def beta {n : ℕ} (d : Matrix CutReal n) (A : Mask n) : CutReal :=
  (denominator A : CutReal) * coefficients d A

theorem inverse_two : natInverse 2 * (2 : CutReal) = 1 := by
  rw [mul_comm]; exact natInverse_cancel (by decide)

theorem mass_coefficientPoint {n : ℕ} (H : CutReal) (a : Mask n → CutReal) :
    mass (coefficientPoint H a) =
      (n.choose 2 : CutReal)*H - sum (fun A => ((card A).choose 2 : CutReal)*a A) := by
  rw [mass, matSum_coefficientPoint, ← mul_assoc, inverse_two, one_mul]

theorem mass_reconstruct (em : ∀ P : Prop, P ∨ ¬ P) {n : ℕ} (hn : 2 ≤ n)
    (d : Matrix CutReal n) (hd : TreeClusterGeometry.IsUltrametric d) :
    mass d = (n.choose 2 : CutReal)*rootHeight d -
      sum (fun A => ((card A).choose 2 : CutReal)*coefficients d A) := by
  calc
    mass d = mass (coefficientPoint (rootHeight d) (coefficients d)) :=
      congrArg mass (reconstruct em hn d hd).2
    _ = _ := mass_coefficientPoint _ _

theorem coefficients_proper_support (em : ∀ P : Prop, P ∨ ¬ P)
    {n : ℕ} (hn : 2 ≤ n) (d : Matrix CutReal n) (hd : TreeClusterGeometry.IsUltrametric d) :
    TreeAtoms.ProperSupport (coefficients d) := by
  intro A hA
  rcases em (coefficients d A=0) with he | he
  · exact he
  · exact False.elim (hA (proper_support em hn d hd he))

theorem beta_proper_support (em : ∀ P : Prop, P ∨ ¬ P)
    {n : ℕ} (hn : 2 ≤ n) (d : Matrix CutReal n) (hd : TreeClusterGeometry.IsUltrametric d) :
    TreeAtoms.ProperSupport (beta d) := by
  intro A hA
  rw [beta, coefficients_proper_support em hn d hd A hA, mul_zero]

theorem nat_cut_nonnegative (m : ℕ) : (0 : CutReal) ≤ (m : CutReal) := by
  induction m with
  | zero => rw [Nat.cast_zero]
  | succ m ih => rw [Nat.cast_succ]; exact add_nonneg ih CutAtomCompletion.one_positive.le

theorem beta_nonnegative (em : ∀ P : Prop, P ∨ ¬ P)
    {n : ℕ} (hn : 2 ≤ n) (d : Matrix CutReal n) (hd : TreeClusterGeometry.IsUltrametric d)
    (A : Mask n) : 0 ≤ beta d A :=
  mul_nonneg (nat_cut_nonnegative _) (nonnegative em hn d hd A)

theorem coefficients_eq_of_beta_eq (em : ∀ P : Prop, P ∨ ¬ P)
    {n : ℕ} (hn : 2 ≤ n) {d e : Matrix CutReal n}
    (hd : TreeClusterGeometry.IsUltrametric d) (he : TreeClusterGeometry.IsUltrametric e)
    (hbeta : beta d = beta e) : coefficients d = coefficients e := by
  funext A
  by_cases hA : Proper A
  · exact nat_left_cancel (denominator_positive hA) (congrFun hbeta A)
  · rw [coefficients_proper_support em hn d hd A hA,
      coefficients_proper_support em hn e he A hA]

theorem equal_from_mass_and_beta (em : ∀ P : Prop, P ∨ ¬ P)
    {n : ℕ} (hn : 2 ≤ n) {d e : Matrix CutReal n}
    (hd : TreeClusterGeometry.IsUltrametric d) (he : TreeClusterGeometry.IsUltrametric e)
    (hmass : mass d = mass e) (hbeta : beta d = beta e) : d=e := by
  have hc := coefficients_eq_of_beta_eq em hn hd he hbeta
  have hroot : rootHeight d = rootHeight e := by
    apply nat_left_cancel (Nat.choose_pos hn)
    have hm := hmass
    rw [mass_reconstruct em hn d hd, mass_reconstruct em hn e he, hc] at hm
    have hh := congrArg (fun z => z + sum (fun A => ((card A).choose 2 : CutReal)*coefficients e A)) hm
    simpa only [sub_add_cancel] using hh
  exact equal_from_root_and_coefficients em hn hd he hroot hc

theorem root_sub_mean (em : ∀ P : Prop, P ∨ ¬ P) {n : ℕ} (hn : 2 ≤ n)
    (d : Matrix CutReal n) (hd : TreeClusterGeometry.IsUltrametric d) :
    rootHeight d - mean d = natInverse (n.choose 2) *
      sum (fun A => ((card A).choose 2 : CutReal)*coefficients d A) := by
  have hi : natInverse (n.choose 2)*(n.choose 2 : CutReal)=1 := by
    rw [mul_comm]; exact natInverse_cancel (Nat.choose_pos hn)
  unfold mean
  rw [mass_reconstruct em hn d hd, mul_sub, ← mul_assoc, hi, one_mul]
  ring

theorem beta_ray (em : ∀ P : Prop, P ∨ ¬ P) {n : ℕ} (hn : 2 ≤ n)
    (d : Matrix CutReal n) (hd : TreeClusterGeometry.IsUltrametric d)
    (A : Mask n) (i j : Fin n) :
    beta d A * ray A i j = coefficients d A *
      (equi (((card A).choose 2 : CutReal)*natInverse (n.choose 2)) i j - inside A i j) := by
  by_cases hA : Proper A
  · unfold beta ray
    calc
      _ = ((denominator A : CutReal)*natInverse (denominator A)) *
          (coefficients d A *
            (equi (((card A).choose 2 : CutReal)*natInverse (n.choose 2)) i j - inside A i j)) := by ring
      _ = _ := by rw [natInverse_cancel (denominator_positive hA), one_mul]
  · unfold beta
    rw [coefficients_proper_support em hn d hd A hA, mul_zero, zero_mul, zero_mul]

/-- Literal centered-matrix reconstruction in the normalized cluster rays. -/
theorem center_reconstruct (em : ∀ P : Prop, P ∨ ¬ P) {n : ℕ} (hn : 2 ≤ n)
    (d : Matrix CutReal n) (hd : TreeClusterGeometry.IsUltrametric d) :
    center d = fun i j => sum (fun A => beta d A * ray A i j) := by
  funext i j
  change d i j-equi (mean d) i j = _
  rw [show (fun A => beta d A*ray A i j) =
      (fun A => coefficients d A *
        (equi (((card A).choose 2 : CutReal)*natInverse (n.choose 2)) i j - inside A i j)) from
      funext (fun A => beta_ray em hn d hd A i j)]
  by_cases hij : i=j
  · subst j
    simp only [hd.1 i, equi, inside, ↓reduceIte, sub_self, mul_zero, sum_zero]
  · have hdij := congrArg (fun z : Matrix CutReal n => z i j) (reconstruct em hn d hd).2
    change d i j = coefficientPoint (rootHeight d) (coefficients d) i j at hdij
    rw [coefficientPoint, if_neg hij] at hdij
    simp only [equi, inside, if_neg hij]
    have he : (fun A => coefficients d A *
        (((card A).choose 2 : CutReal)*natInverse (n.choose 2) -
          (if Member i A ∧ Member j A then 1 else 0))) =
        (fun A => natInverse (n.choose 2)*(((card A).choose 2 : CutReal)*coefficients d A) -
          (if Member i A ∧ Member j A then coefficients d A else 0)) := by
      funext A
      by_cases hp : Member i A ∧ Member j A
      · simp only [if_pos hp]; ring
      · simp only [if_neg hp]; ring
    rw [he, sum_sub, sum_mul_left]
    change d i j-mean d = natInverse (n.choose 2)*
      sum (fun A => ((card A).choose 2 : CutReal)*coefficients d A) - pairSum (coefficients d) i j
    rw [hdij, ← root_sub_mean em hn d hd]
    ring

theorem mass_eq_one_iff_projectiveSlice {n : ℕ} (d : Matrix CutReal n) :
    mass d=1 ↔ d ∈ TreeClusterGeometry.projectiveSlice n := by
  change mass d=1 ↔ TreeClusterGeometry.matrixSum d=2
  rw [← matSum_eq_native]
  constructor
  · intro h
    have hi : (2 : CutReal)*natInverse 2=1 := natInverse_cancel (by decide)
    have hh := congrArg (fun z : CutReal => 2*z) h
    rw [mass, ← mul_assoc, hi, one_mul, mul_one] at hh
    exact hh
  · intro h
    rw [mass, h, inverse_two]

abbrev ProjectiveTree (n : ℕ) :=
  {d : Matrix CutReal n // TreeClusterGeometry.IsUltrametric d ∧
    d ∈ TreeClusterGeometry.projectiveSlice n}

def projectiveMap {n d : ℕ} (v : Mask n → Fin d → CutReal) :
    ProjectiveTree n → Fin d → CutReal :=
  fun x => ClusterFactor.combineMasks v (beta x.val)

theorem projectiveMap_injective (em : ∀ P : Prop, P ∨ ¬ P)
    {n d : ℕ} (hn : 2 ≤ n) (v : Mask n → Fin d → CutReal)
    (hv : ∀ A B, PHI1Choice.FiniteGram.dot (v A) (v B) = completion A B) :
    Function.Injective (projectiveMap v) := by
  intro x y he
  have hb : beta x.val = beta y.val :=
    ClusterFactor.combineMasks_injective_on_proper em hn v hv _ _
      (beta_proper_support em hn x.val x.property.1)
      (beta_proper_support em hn y.val y.property.1) he
  have hm : mass x.val=mass y.val :=
    ((mass_eq_one_iff_projectiveSlice x.val).mpr x.property.2).trans
      ((mass_eq_one_iff_projectiveSlice y.val).mpr y.property.2).symm
  exact Subtype.ext (equal_from_mass_and_beta em hn x.property.1 y.property.1 hm hb)

/-- An injective target map of the actual projective ultrametric slice is a
conclusion. Its cellwise metric identity is proved in the source metric layer. -/
theorem exists_injective_projective_map (em : ∀ P : Prop, P ∨ ¬ P)
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ v : Mask n → Fin (MaskIndex.size n) → CutReal,
      (∀ A B, PHI1Choice.FiniteGram.dot (v A) (v B) = completion A B) ∧
      Function.Injective (projectiveMap v) := by
  obtain ⟨v, hv⟩ := ClusterFactor.exists_cluster_factor em hn
  exact ⟨v, hv, projectiveMap_injective em hn v hv⟩

end PHI1ACFree.SourceCentering
