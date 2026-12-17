module

public import PHI1ACFree.SourceCentering
public import PHI1ACFree.CutEuclideanGram
public import PHI1ACFree.CompressedClusterFactor

@[expose] public section

namespace PHI1ACFree.SourceMetric

open PhiMeans.ChoiceFree MaskAlgebra ClusterHeights SourceCentering

private instance memberDecision {n : ℕ} (i : Fin n) (A : Mask n) :
    Decidable (Member i A) := inferInstanceAs (Decidable (bit A i = true))

section Algebra
variable {K : Type*} [CommRing K]

theorem matDot_comm {n : ℕ} (x y : Matrix K n) : matDot x y=matDot y x := by
  unfold matDot
  apply congrArg matSum
  funext i j
  exact mul_comm _ _

theorem matDot_sub_left {n : ℕ} (x y z : Matrix K n) :
    matDot (fun i j => x i j-y i j) z=matDot x z-matDot y z := by
  simp only [matDot, sub_mul, matSum_sub]

theorem matDot_sub_right {n : ℕ} (x y z : Matrix K n) :
    matDot x (fun i j => y i j-z i j)=matDot x y-matDot x z := by
  simp only [matDot, mul_sub, matSum_sub]

theorem matDot_mul_left {n : ℕ} (c : K) (x y : Matrix K n) :
    matDot (fun i j => c*x i j) y=c*matDot x y := by
  simp only [matDot, mul_assoc, matSum_mul]

theorem matDot_mul_right {n : ℕ} (c : K) (x y : Matrix K n) :
    matDot x (fun i j => c*y i j)=c*matDot x y := by
  rw [matDot_comm, matDot_mul_left, matDot_comm y x]

theorem matDot_equi_left {n : ℕ} (c : K) (x : Matrix K n)
    (hx : ∀ i, x i i=0) : matDot (equi c) x=c*matSum x := by
  unfold matDot
  have he : (fun i j => equi c i j*x i j) = (fun i j => c*x i j) := by
    funext i j
    by_cases hij : i=j
    · subst j; rw [equi, if_pos rfl, hx i, zero_mul, mul_zero]
    · rw [equi, if_neg hij]
  rw [he, matSum_mul]

theorem matDot_equi_right {n : ℕ} (c : K) (x : Matrix K n)
    (hx : ∀ i, x i i=0) : matDot x (equi c)=c*matSum x := by
  rw [matDot_comm, matDot_equi_left c x hx]

theorem inside_diagonal {n : ℕ} (A : Mask n) (i : Fin n) : inside (K := K) A i i=0 := if_pos rfl
theorem equi_diagonal {n : ℕ} (c : K) (i : Fin n) : equi c i i=0 := if_pos rfl

theorem matDot_inside_nested {n : ℕ} {A B : Mask n} (h : Below A B) :
    matDot (inside (K := K) A) (inside B)=2*((card A).choose 2 : K) := by
  have he : (fun i j => inside (K := K) A i j*inside B i j) = inside A := by
    funext i j
    by_cases hij : i=j
    · subst j; rw [inside_diagonal, inside_diagonal, zero_mul]
    · simp only [inside, if_neg hij]
      by_cases hp : Member i A ∧ Member j A
      · have hpB : Member i B ∧ Member j B :=
          ⟨member_of_below h hp.1, member_of_below h hp.2⟩
        simp only [if_pos hp, if_pos hpB, one_mul]
      · simp only [if_neg hp, zero_mul]
  rw [matDot, he, matSum_inside]

theorem matDot_inside_disjoint {n : ℕ} {A B : Mask n} (h : Disjoint A B) :
    matDot (inside (K := K) A) (inside B)=0 := by
  have he : (fun i j => inside (K := K) A i j*inside B i j) = (fun _ _ => 0) := by
    funext i j
    by_cases hij : i=j
    · subst j; rw [inside_diagonal, zero_mul]
    · simp only [inside, if_neg hij]
      by_cases hp : Member i A ∧ Member j A
      · have hpB : ¬ (Member i B ∧ Member j B) := fun hh => h i hp.1 hh.1
        simp only [if_pos hp, if_neg hpB, mul_zero]
      · simp only [if_neg hp, zero_mul]
  rw [matDot, he, matSum_zero]

def combineMatrices {n m : ℕ} (u : Mask m → Matrix K n) (a : Mask m → K) : Matrix K n :=
  fun i j => sum (fun A => a A*u A i j)

theorem matDot_mask_sum_left {n m : ℕ} (u : Mask m → Matrix K n) (y : Matrix K n) :
    matDot (fun i j => sum (fun A => u A i j)) y = sum (fun A => matDot (u A) y) := by
  unfold matDot
  simp only [← sum_mul_right, matSum_mask_sum]

theorem matDot_mask_sum_right {n m : ℕ} (x : Matrix K n) (u : Mask m → Matrix K n) :
    matDot x (fun i j => sum (fun A => u A i j)) = sum (fun A => matDot x (u A)) := by
  rw [matDot_comm, matDot_mask_sum_left]
  apply congrArg sum
  funext A
  exact matDot_comm _ _

theorem matDot_combineMatrices {n m : ℕ} (u : Mask m → Matrix K n) (a b : Mask m → K) :
    matDot (combineMatrices u a) (combineMatrices u b) =
      sum (fun A => a A*sum (fun B => b B*matDot (u A) (u B))) := by
  unfold combineMatrices
  rw [matDot_mask_sum_left]
  apply congrArg sum
  funext A
  rw [matDot_mul_left, matDot_mask_sum_right]
  simp only [matDot_mul_right]

theorem combineMatrices_sub {n m : ℕ} (u : Mask m → Matrix K n) (a b : Mask m → K) :
    combineMatrices u (fun A => a A-b A) =
      fun i j => combineMatrices u a i j-combineMatrices u b i j := by
  funext i j
  simp only [combineMatrices, sub_mul, sum_sub]

end Algebra

local instance : IsOrderedRing CutReal := CutScalars.orderedRing
open NativeClusterCoefficients NormalizedCompletion

def atom {n : ℕ} (A : Mask n) : Matrix CutReal n := fun i j =>
  equi (((card A).choose 2 : CutReal)*natInverse (n.choose 2)) i j - inside A i j

theorem matDot_atoms {n : ℕ} (hn : 2 ≤ n) (A B : Mask n) :
    matDot (atom A) (atom B) = matDot (inside A) (inside B) -
      2*((card A).choose 2 : CutReal)*((card B).choose 2 : CutReal)*natInverse (n.choose 2) := by
  have hi : (n.choose 2 : CutReal)*natInverse (n.choose 2)=1 := natInverse_cancel (Nat.choose_pos hn)
  unfold atom
  rw [matDot_sub_left, matDot_sub_right, matDot_sub_right,
    matDot_equi_left _ _ (equi_diagonal _),
    matDot_equi_left _ _ (inside_diagonal _),
    matDot_equi_right _ _ (inside_diagonal _), matSum_equi, matSum_inside, matSum_inside]
  calc
    _ = matDot (inside A) (inside B) +
        2*((card A).choose 2 : CutReal)*((card B).choose 2 : CutReal)*natInverse (n.choose 2)*
          ((n.choose 2 : CutReal)*natInverse (n.choose 2)-2) := by ring
    _ = _ := by rw [hi]; ring

theorem denominator_mul_ray {n : ℕ} {A : Mask n} (hA : Proper A) :
    (fun i j => (denominator A : CutReal)*ray A i j) = atom A := by
  funext i j
  change (denominator A : CutReal)*(natInverse (denominator A)*atom A i j)=atom A i j
  rw [← mul_assoc, natInverse_cancel (denominator_positive hA), one_mul]

theorem matDot_rays_cleared {n : ℕ} {A B : Mask n} (hA : Proper A) (hB : Proper B) :
    (denominator A : CutReal)*(denominator B : CutReal)*matDot (ray A) (ray B) =
      matDot (atom A) (atom B) := by
  calc
    _ = matDot (fun i j => (denominator A : CutReal)*ray A i j)
        (fun i j => (denominator B : CutReal)*ray B i j) := by
      rw [matDot_mul_left, matDot_mul_right]
      ring
    _ = _ := by rw [denominator_mul_ray hA, denominator_mul_ray hB]

theorem ray_gram_nested {n : ℕ} (hn : 2 ≤ n) {A B : Mask n}
    (hA : Proper A) (hB : Proper B) (hAB : Below A B) :
    matDot (ray A) (ray B)=2*completion A B := by
  have hi : (n.choose 2 : CutReal)*natInverse (n.choose 2)=1 := natInverse_cancel (Nat.choose_pos hn)
  apply nat_left_cancel (Nat.mul_pos (Nat.mul_pos (Nat.choose_pos hn)
    (denominator_positive hA)) (denominator_positive hB))
  simp only [Nat.cast_mul]
  calc
    _ = (n.choose 2 : CutReal)*
        ((denominator A : CutReal)*(denominator B : CutReal)*matDot (ray A) (ray B)) := by ring
    _ = (n.choose 2 : CutReal)*(2*((card A).choose 2 : CutReal)-
        2*((card A).choose 2 : CutReal)*((card B).choose 2 : CutReal)*natInverse (n.choose 2)) := by
      rw [matDot_rays_cleared hA hB, matDot_atoms hn, matDot_inside_nested hAB]
    _ = 2*((n.choose 2 : CutReal)*((card A).choose 2 : CutReal) -
        ((card A).choose 2 : CutReal)*((card B).choose 2 : CutReal)) := by
      calc
        _ = 2*((n.choose 2 : CutReal)*((card A).choose 2 : CutReal) -
            ((card A).choose 2 : CutReal)*((card B).choose 2 : CutReal)*
              ((n.choose 2 : CutReal)*natInverse (n.choose 2))) := by ring
        _ = _ := by rw [hi, mul_one]
    _ = _ := by rw [← nested_entry_cleared hn hA hB hAB]; ring

theorem ray_gram_disjoint {n : ℕ} (hn : 2 ≤ n) {A B : Mask n}
    (hA : Proper A) (hB : Proper B) (hAB : Disjoint A B) :
    matDot (ray A) (ray B)=2*completion A B := by
  have hi : (n.choose 2 : CutReal)*natInverse (n.choose 2)=1 := natInverse_cancel (Nat.choose_pos hn)
  have hdis : TreeAtoms.DisjointMasks A B := fun i hh => hAB i hh.1 hh.2
  apply nat_left_cancel (Nat.mul_pos (Nat.mul_pos (Nat.choose_pos hn)
    (denominator_positive hA)) (denominator_positive hB))
  simp only [Nat.cast_mul]
  calc
    _ = (n.choose 2 : CutReal)*
        ((denominator A : CutReal)*(denominator B : CutReal)*matDot (ray A) (ray B)) := by ring
    _ = (n.choose 2 : CutReal)*(0-
        2*((card A).choose 2 : CutReal)*((card B).choose 2 : CutReal)*natInverse (n.choose 2)) := by
      rw [matDot_rays_cleared hA hB, matDot_atoms hn, matDot_inside_disjoint hAB]
    _ = 2*(-((card A).choose 2 : CutReal)*((card B).choose 2 : CutReal)) := by
      calc
        _ = -2*((card A).choose 2 : CutReal)*((card B).choose 2 : CutReal)*
            ((n.choose 2 : CutReal)*natInverse (n.choose 2)) := by ring
        _ = _ := by rw [hi, mul_one]; ring
    _ = _ := by rw [← disjoint_entry_cleared hn hA hB hdis]; ring

theorem ray_gram_compatible {n : ℕ} (hn : 2 ≤ n) {A B : Mask n}
    (hA : Proper A) (hB : Proper B) (hAB : Compat A B) :
    matDot (ray A) (ray B)=2*completion A B := by
  rcases hAB with h | h | h
  · exact ray_gram_disjoint hn hA hB h
  · exact ray_gram_nested hn hA hB h
  · rw [matDot_comm, completion_symmetric A B]
    exact ray_gram_nested hn hB hA h

def SupportedIn {n k : ℕ} (F : Fin k → Mask n) (a : Mask n → CutReal) : Prop :=
  ∀ A, a A ≠ 0 → ∃ i, F i=A

theorem beta_supported (em : ∀ P : Prop, P ∨ ¬ P) {n k : ℕ} (hn : 2 ≤ n)
    (F : Fin k → Mask n) (hF : IsHierarchy F) (d : Matrix CutReal n)
    (hd : TreeClusterGeometry.IsUltrametric d) (hcell : LatticeSource.ThresholdSupported F d) :
    SupportedIn F (beta d) := by
  intro A hA
  have ha : coefficients d A ≠ 0 := by
    intro he
    apply hA
    rw [beta, he, mul_zero]
  exact cell_support em hn F hF d hd hcell ha

theorem supported_sub (em : ∀ P : Prop, P ∨ ¬ P) {n k : ℕ} (F : Fin k → Mask n)
    (a b : Mask n → CutReal) (ha : SupportedIn F a) (hb : SupportedIn F b) :
    SupportedIn F (fun A => a A-b A) := by
  intro A hA
  rcases em (a A=0) with he | he
  · apply hb A
    intro hb0
    exact hA (by change a A-b A=0; rw [he, hb0, sub_self])
  · exact ha A he

theorem matrix_pairing_eq_target (em : ∀ P : Prop, P ∨ ¬ P)
    {n k d : ℕ} (hn : 2 ≤ n) (F : Fin k → Mask n) (hF : IsHierarchy F)
    (v : Mask n → Fin d → CutReal)
    (hv : ∀ A B, PHI1Choice.FiniteGram.dot (v A) (v B)=completion A B)
    (a b : Mask n → CutReal) (ha : SupportedIn F a) (hb : SupportedIn F b) :
    matDot (combineMatrices ray a) (combineMatrices ray b) =
      2*PHI1Choice.FiniteGram.dot (ClusterFactor.combineMasks v a) (ClusterFactor.combineMasks v b) := by
  rw [matDot_combineMatrices, ClusterFactor.dot_combineMasks]
  calc
    _ = sum (fun A => a A*sum (fun B => b B*
        (2*PHI1Choice.FiniteGram.dot (v A) (v B)))) := by
      apply congrArg sum
      funext A
      rcases em (a A=0) with ha0 | ha0
      · rw [ha0, zero_mul, zero_mul]
      · obtain ⟨i, hi⟩ := ha A ha0
        congr 1
        apply congrArg sum
        funext B
        rcases em (b B=0) with hb0 | hb0
        · rw [hb0, zero_mul, zero_mul]
        · obtain ⟨j, hj⟩ := hb B hb0
          have hA : Proper A := hi ▸ hF.1 i
          have hB : Proper B := hj ▸ hF.1 j
          have hAB : Compat A B := hi ▸ hj ▸ hF.2 i j
          rw [ray_gram_compatible hn hA hB hAB, hv A B]
    _ = _ := by
      have he : (fun A => a A*sum (fun B => b B*(2*PHI1Choice.FiniteGram.dot (v A) (v B)))) =
          (fun A => 2*(a A*sum (fun B => b B*PHI1Choice.FiniteGram.dot (v A) (v B)))) := by
        funext A
        have hi : (fun B => b B*(2*PHI1Choice.FiniteGram.dot (v A) (v B))) =
            (fun B => 2*(b B*PHI1Choice.FiniteGram.dot (v A) (v B))) := by funext B; ring
        rw [hi, sum_mul_left]
        ring
      rw [he, sum_mul_left]

theorem matrix_difference_reconstruct (em : ∀ P : Prop, P ∨ ¬ P)
    {n : ℕ} (hn : 2 ≤ n) (d e : Matrix CutReal n)
    (hd : TreeClusterGeometry.IsUltrametric d) (he : TreeClusterGeometry.IsUltrametric e)
    (hm : mass d=mass e) :
    (fun i j => d i j-e i j) = combineMatrices ray (fun A => beta d A-beta e A) := by
  have hmean : mean d=mean e := congrArg (fun z => natInverse (n.choose 2)*z) hm
  rw [combineMatrices_sub]
  change (fun i j => d i j-e i j) =
    (fun i j => (sum (fun A => beta d A*ray A i j))-(sum (fun A => beta e A*ray A i j)))
  funext i j
  have hd' := congrArg (fun z : Matrix CutReal n => z i j) (center_reconstruct em hn d hd)
  have he' := congrArg (fun z : Matrix CutReal n => z i j) (center_reconstruct em hn e he)
  change center d i j = sum (fun A => beta d A*ray A i j) at hd'
  change center e i j = sum (fun A => beta e A*ray A i j) at he'
  rw [← hd', ← he']
  unfold center
  rw [hmean]
  ring

theorem matDot_self_nonnegative {n : ℕ} (x : Matrix CutReal n) : 0 ≤ matDot x x := by
  apply finSum_nonnegative
  intro i
  apply finSum_nonnegative
  intro j
  exact BracketedReal.cutMul_self_nonneg (x i j)

/-- Squared Euclidean distance in unordered-pair coordinates, expressed
without selecting an enumeration of those coordinates. -/
def squaredDistance {n : ℕ} (d e : Matrix CutReal n) : CutReal :=
  natInverse 2 * matDot (fun i j => d i j-e i j) (fun i j => d i j-e i j)

theorem squaredDistance_eq_native {n : ℕ} (d e : Matrix CutReal n) :
    squaredDistance d e = natInverse 2 * TreeClusterGeometry.matrixSquaredDistance d e := by
  unfold squaredDistance
  congr 1
  rw [matDot_eq_native]
  unfold TreeClusterGeometry.matrixDot TreeClusterGeometry.matrixSquaredDistance
  simp only [pow_two]

theorem squaredDistance_nonnegative {n : ℕ} (d e : Matrix CutReal n) :
    0 ≤ squaredDistance d e :=
  mul_nonneg (natInverse_positive (by decide : 0 < 2)).le (matDot_self_nonnegative _)

def distance {n : ℕ} (d e : Matrix CutReal n) : CutReal :=
  BracketedReal.cutSqrt (squaredDistance d e) (squaredDistance_nonnegative d e)

theorem distance_nonnegative {n : ℕ} (d e : Matrix CutReal n) : 0 ≤ distance d e :=
  BracketedReal.cutSqrt_nonnegative _

theorem distance_squared {n : ℕ} (d e : Matrix CutReal n) :
    distance d e*distance d e=squaredDistance d e := BracketedReal.cutSqrt_mul_self _

theorem same_cell_squared_distance (em : ∀ P : Prop, P ∨ ¬ P)
    {n k q : ℕ} (hn : 2 ≤ n) (F : Fin k → Mask n) (hF : IsHierarchy F)
    (v : Mask n → Fin q → CutReal)
    (hv : ∀ A B, PHI1Choice.FiniteGram.dot (v A) (v B)=completion A B)
    (d e : Matrix CutReal n)
    (hd : TreeClusterGeometry.IsUltrametric d) (he : TreeClusterGeometry.IsUltrametric e)
    (hcellD : LatticeSource.ThresholdSupported F d)
    (hcellE : LatticeSource.ThresholdSupported F e) (hm : mass d=mass e) :
    CutEuclidean.distanceData.dist (ClusterFactor.combineMasks v (beta d))
        (ClusterFactor.combineMasks v (beta e)) *
      CutEuclidean.distanceData.dist (ClusterFactor.combineMasks v (beta d))
        (ClusterFactor.combineMasks v (beta e)) = squaredDistance d e := by
  have hs := supported_sub em F (beta d) (beta e)
    (beta_supported em hn F hF d hd hcellD) (beta_supported em hn F hF e he hcellE)
  rw [CutEuclidean.distance_mul_self]
  change CutEuclidean.dot
      (ClusterFactor.combineMasks v (beta d)-ClusterFactor.combineMasks v (beta e))
      (ClusterFactor.combineMasks v (beta d)-ClusterFactor.combineMasks v (beta e)) = _
  rw [CutEuclideanGram.native_dot_eq_recursive, ← ClusterFactor.combineMasks_sub]
  unfold squaredDistance
  rw [matrix_difference_reconstruct em hn d e hd he hm,
    matrix_pairing_eq_target em hn F hF v hv _ _ hs hs,
    ← mul_assoc, inverse_two, one_mul]

/-- The constructed map preserves the actual Euclidean distance on every
common tree cell. This statement covers full cells, including their faces. -/
theorem same_cell_distance (em : ∀ P : Prop, P ∨ ¬ P)
    {n k q : ℕ} (hn : 2 ≤ n) (F : Fin k → Mask n) (hF : IsHierarchy F)
    (v : Mask n → Fin q → CutReal)
    (hv : ∀ A B, PHI1Choice.FiniteGram.dot (v A) (v B)=completion A B)
    (d e : Matrix CutReal n)
    (hd : TreeClusterGeometry.IsUltrametric d) (he : TreeClusterGeometry.IsUltrametric e)
    (hcellD : LatticeSource.ThresholdSupported F d)
    (hcellE : LatticeSource.ThresholdSupported F e) (hm : mass d=mass e) :
    CutEuclidean.distanceData.dist (ClusterFactor.combineMasks v (beta d))
      (ClusterFactor.combineMasks v (beta e)) = distance d e := by
  have hs := (same_cell_squared_distance em hn F hF v hv d e hd he hcellD hcellE hm).trans
    (distance_squared d e).symm
  exact le_antisymm
    (BracketedReal.le_of_cutMul_self_le_cutMul_self (distance_nonnegative d e) hs.le)
    (BracketedReal.le_of_cutMul_self_le_cutMul_self (CutEuclidean.distanceData.nonnegative _ _) hs.ge)

theorem exists_injective_cellwise_projective_map (em : ∀ P : Prop, P ∨ ¬ P)
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ v : Mask n → Fin (2^n-n-2) → CutReal,
      (∀ A B, PHI1Choice.FiniteGram.dot (v A) (v B)=completion A B) ∧
      Function.Injective (projectiveMap v) ∧
      ∀ {k : ℕ} (F : Fin k → Mask n), IsHierarchy F →
        ∀ x y : ProjectiveTree n, LatticeSource.ThresholdSupported F x.val →
          LatticeSource.ThresholdSupported F y.val →
          CutEuclidean.distanceData.dist (projectiveMap v x) (projectiveMap v y) =
            distance x.val y.val := by
  obtain ⟨v, hv, _⟩ := CompressedClusterFactor.exists_injective_proper_coefficient_map em hn
  refine ⟨v, hv, projectiveMap_injective em hn v hv, ?_⟩
  intro k F hF x y hx hy
  have hm : mass x.val=mass y.val :=
    ((mass_eq_one_iff_projectiveSlice x.val).mpr x.property.2).trans
      ((mass_eq_one_iff_projectiveSlice y.val).mpr y.property.2).symm
  exact same_cell_distance em hn F hF v hv x.val y.val x.property.1 y.property.1 hx hy hm

end PHI1ACFree.SourceMetric
