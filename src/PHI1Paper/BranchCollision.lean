module
public import PHI1Paper.TreeExactGroupRealization
public import PHI1Paper.TreeAlternatingClassification
public import PHI1Paper.SupportedClosure

@[expose] public section

namespace PHI1Paper.BranchRestriction
open PhiMeans.ChoiceFree PHI1ACFree MaskAlgebra MaskPermutations ClusterHeights
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open ProperTreeCoordinates ProperTreeSymmetry GeneralTreeGram TreeEquivariantExistence
open CanonicalAmbientAction FiniteOrthogonalCongruence NormalizedCompletion SharpGramFactor
open ProjectiveGramClassification TreeFreePairClosure
set_option autoImplicit false
local instance : IsOrderedRing CutReal := CutScalars.orderedRing
local instance (priority := 3000) branchGroup (n : ℕ) : Group (Equiv.Perm (Fin n)) :=
  leafPermutationGroup n
local notation "C" => CutReal
abbrev Idx (n : ℕ) := Fin (ProperClusterIndex.size n)
abbrev Family (n q : ℕ) := Idx n → Coordinates q
variable {k n q : ℕ}

/-- A subfan represented by an injection of cluster indices. Its common
axis may be added to either of two cells to test an alleged collision. -/
structure Subfan (k n : ℕ) where
  f : Idx k → Idx n
  r : Idx n
  inj : Function.Injective f
  avoid : ∀ i, f i ≠ r
  compat : ∀ i j, Compat (cluster i) (cluster j) → Compat (cluster (f i)) (cluster (f j))
  below : ∀ i, Below (cluster (f i)) (cluster r)

def rows (S : Subfan k n) (c : Idx k → C) (i : Idx k) : Idx n → C :=
  c i • unitCoefficient (S.f i)

def push (S : Subfan k n) (c a : Idx k → C) (z : C) : Idx n → C :=
  combine (rows S c) a + z • unitCoefficient S.r

theorem push_at (S : Subfan k n) (c a : Idx k → C) (z : C) (i : Idx k) :
    push S c a z (S.f i) = a i * c i := by
  rw [push,Pi.add_apply,Pi.smul_apply,smul_eq_mul,unitCoefficient,if_neg (S.avoid i),
    mul_zero,add_zero,combine_apply,IndexedCompletion.dot_eq_finSum]
  refine Eq.trans ?_ (QuotientTreeEquivariance.finSum_single i (a i*c i))
  apply congrArg finSum
  funext j
  change a j * (c j * (if S.f i = S.f j then 1 else 0)) = _
  by_cases h : j=i
  · subst j; rw [if_pos rfl,if_pos rfl,mul_one]
  · rw [if_neg (fun e => h (S.inj e.symm)),if_neg h,mul_zero,mul_zero]

theorem push_admissible (em : ∀ P : Prop, P ∨ ¬ P) (S : Subfan k n) (c a : Idx k → C)
    (hc : ∀ i, 0 ≤ c i) (ha : Admissible a) (z : C) (hz : 0 ≤ z) :
    Admissible (push S c a z) := by
  have support (j : Idx n) (hj : push S c a z j ≠ 0) :
      j = S.r ∨ ∃ i, j = S.f i ∧ a i ≠ 0 := by
    by_cases he : j = S.r
    · exact Or.inl he
    right
    rcases em (∃ i, j = S.f i ∧ a i ≠ 0) with h|h
    · exact h
    apply False.elim
    apply hj
    rw [push,Pi.add_apply,Pi.smul_apply,smul_eq_mul,unitCoefficient,if_neg he,
      mul_zero,add_zero,combine_apply,IndexedCompletion.dot_eq_finSum]
    refine Eq.trans ?_ (finSum_zero (ProperClusterIndex.size k))
    apply congrArg finSum
    funext i
    change a i*(c i*(if j=S.f i then 1 else 0)) = 0
    by_cases hi : j=S.f i
    · rcases em (a i=0) with hi'|hi'
      · rw [hi',zero_mul]
      · exact (h ⟨i,hi,hi'⟩).elim
    · rw [if_neg hi,mul_zero,mul_zero]
  constructor
  · intro j
    rw [push,Pi.add_apply,Pi.smul_apply,smul_eq_mul,combine_apply,IndexedCompletion.dot_eq_finSum]
    have unit0 (l : Idx n) : (0 : C) ≤ unitCoefficient l j := by
      unfold unitCoefficient
      split
      · exact CutAtomCompletion.one_positive.le
      · exact le_rfl
    apply add_nonneg _ (mul_nonneg hz (unit0 _))
    apply PositiveDefinitePerturbation.finSum_nonnegative
    exact fun i => mul_nonneg (ha.1 i) (mul_nonneg (hc i) (unit0 _))
  · intro i j hi hj
    rcases support i hi with rfl|⟨x,rfl,hx⟩ <;> rcases support j hj with rfl|⟨y,rfl,hy⟩
    · exact .inr (.inl (below_refl _))
    · exact .inr (.inr (S.below _))
    · exact .inr (.inl (S.below _))
    · exact S.compat _ _ (ha.2 x y hx hy)

theorem push_combination (S : Subfan k n) (v : Family n q) (c a : Idx k → C) (z : C) :
    combine v (push S c a z) = combine (fun i => c i • v (S.f i)) a + z • v S.r := by
  rw [push,combine_add_coefficients,combine_smul_coefficients,combine_unit]
  apply congrArg (fun u : Coordinates q => u + z • v S.r)
  funext j
  rw [combine_apply,dot_combine_left,combine_apply]
  apply congrArg (dot a)
  funext i
  rw [rows,dot_smul_left,dot_unit_left]
  rfl

theorem reflected_combination (S : Subfan k n) (v : Family n q) (c b a : Idx k → C) :
    combine (fun i => c i • v (S.f i) - b i • v S.r) a =
      combine (fun i => c i • v (S.f i)) a - dot a b • v S.r := by
  funext j
  rw [combine_apply,Pi.sub_apply,combine_apply,Pi.smul_apply,smul_eq_mul]
  change dot a ((fun i => (c i • v (S.f i)) j) - (fun i => b i * v S.r j)) = _ 
  rw [dot_sub_right_pi,FiniteCoordinateSpan.dot_mul_right_const]

/-- If projected rays collide, add the other side's removed axial
coefficient to each side. This yields a collision in the original fan. -/
theorem no_projected_collision (em : ∀ P : Prop, P ∨ ¬ P)
    (S : Subfan k n) (v : Family n q) (h : NoCompatibleCollisions (gram v))
    (c b : Idx k → C) (hc : ∀ i, 0 ≤ c i) (hb : ∀ i, 0 ≤ b i)
    (cancel : ∀ i (x y : C), x*c i=y*c i → x=y) :
    NoCompatibleCollisions (gram (fun i => c i • v (S.f i) - b i • v S.r)) := by
  intro a d ha hd he
  let w : Family k q := fun i => c i • v (S.f i) - b i • v S.r
  have eq := (CutEuclideanGram.coordinate_collision_iff (gram w) w (fun _ _ => rfl) a d).mpr he
  unfold w at eq
  rw [reflected_combination,reflected_combination] at eq
  have nonneg (x : Idx k → C) (hx : Admissible x) : 0 ≤ dot x b := by
    rw [IndexedCompletion.dot_eq_finSum]
    exact PositiveDefinitePerturbation.finSum_nonnegative _ (fun i => mul_nonneg (hx.1 i) (hb i))
  have heights := sub_eq_sub_iff_add_eq_add.mp eq
  have both := h _ _ (push_admissible em S c a hc ha _ (nonneg d hd))
    (push_admissible em S c d hc hd _ (nonneg a ha))
    ((CutEuclideanGram.coordinate_collision_iff _ v (fun _ _ => rfl) _ _).mp (by
      rw [push_combination,push_combination]; exact heights))
  funext i
  have hi := congrFun both (S.f i)
  rw [push_at,push_at] at hi
  exact cancel i _ _ hi

end PHI1Paper.BranchRestriction
