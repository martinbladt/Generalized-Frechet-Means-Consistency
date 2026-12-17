module

public import PHI1ACFree.Native.ChoiceFreeCutPowerLoss
public import PHI1ACFree.Native.ChoiceFreeUniformIntegral
public import PHI1ACFree.Native.Geometry.ChoiceFreeCutEuclidean

@[expose] public section

namespace PhiMeans.ChoiceFree.CutEuclidean

open BracketedReal

variable {Q : Type*} [Field Q] [LinearOrder Q] [IsStrictOrderedRing Q] [DenselyOrdered Q]

private local instance (priority := 2000) orderedAddMonoidOfStrictOrder : IsOrderedAddMonoid Q :=
  (IsStrictOrderedRing.toIsOrderedCancelAddMonoid (R := Q)).toIsOrderedAddMonoid

private local instance (priority := 2000) nontrivialOfStrictOrder : Nontrivial Q :=
  IsStrictOrderedRing.toNontrivial

local notation "C" => BracketedReal Q

private theorem cut_mul_nonneg {a b : C} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rw [signedMul_eq_mulNonneg ha hb]
  exact mulNonneg_nonneg a b ha hb

private theorem cutAbs_of_nonnegative {a : C} (ha : 0 ≤ a) : cutAbs a = a := by
  have hn := BracketedReal.add_le_add ha (le_rfl : -a ≤ -a)
  have hn' : -a ≤ 0 := by simpa only [_root_.zero_add, add_neg_cancel] using hn
  rw [cutAbs, posPart_of_nonneg ha, posPart_of_nonpos hn', _root_.add_zero]

private theorem exists_pos_ofBase_ge (a : C) : ∃ B > (0 : Q), a ≤ ofBase B := by
  obtain ⟨_, u, _, hu, _⟩ := a.bracket (zero_lt_one : (0 : Q) < 1)
  exact ⟨max u 1, (zero_lt_one : (0 : Q) < 1).trans_le (le_max_right _ _),
    (le_ofBase_of_not_lower hu).trans (ofBase_le_iff.mpr (le_max_left _ _))⟩

/-- The scalar cut derivative, expressed with positive base-field tolerances. -/
def HasScalarCutDerivAt (f : C → C) (f' x : C) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ δ : Q, 0 < δ ∧
    ∀ z : C, cutAbs z ≤ ofBase δ → cutAbs (f (x + z) - f x - f' * z) ≤ ofBase ε * cutAbs z

section Exponential

local notation "R" => ConstructiveRational
local notation "C₀" => CutReal

attribute [local instance 2000] orderedRingOfStrictLinearOrder

private local instance (priority := 2000) addLeftReflectLE_of_orderedGroup
    {A : Type*} [AddCommGroup A] [Preorder A] [IsOrderedAddMonoid A] : AddLeftReflectLE A where
  le_of_add_le_add_left {a _ _} h := by
    have h' := IsOrderedAddMonoid.add_le_add_right _ _ h (-a)
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using h'

private local instance (priority := 2000) addRightReflectLE_of_orderedGroup
    {A : Type*} [AddCommGroup A] [Preorder A] [IsOrderedAddMonoid A] : AddRightReflectLE A where
  le_of_add_le_add_right {b _ _} h := by
    have h' := IsOrderedAddMonoid.add_le_add_left _ _ h (-b)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using h'

/-- The exponential constructed from Taylor sums and extended to bracketed rational cuts. -/
def jacobiExp (x : C₀) : C₀ := (cutExponentialTaylor.equiv x).1

@[simp] theorem jacobiExp_zero : jacobiExp 0 = 1 := cutExponentialTaylor.exp_zero

private theorem jacobiExp_add (x y : C₀) : jacobiExp (x + y) = jacobiExp x * jacobiExp y :=
  congrArg Subtype.val (cutExponentialTaylor.map_add x y)

private theorem jacobiExp_monotone : Monotone jacobiExp :=
  fun _ _ h => cutExponentialTaylor.monotone_exp h

private theorem jacobiExp_ofBase (r : R) : jacobiExp (ofBase r) = expTaylorLimit r :=
  cutExponentialTaylor_ofBase r

private theorem expPartialSum_two (r : R) : expTaylorPartialSum r 2 = 1 + r := by
  have hrec : natReciprocal 0 = 1 := by
    simpa only [Nat.zero_add, Nat.cast_one, mul_one] using natReciprocal_mul_cast 0
  change 0 + 1 + (1 * r * natReciprocal 0) = 1 + r
  rw [hrec, _root_.zero_add, one_mul, mul_one]

private theorem expPartialSum_sub_two (r : R) (n : ℕ) :
    expTaylorPartialSum r (2 + n) - (1 + r) = partialSum (fun j => expTaylorTerm r (2 + j)) n := by
  induction n with
  | zero => rw [Nat.add_zero, expPartialSum_two, sub_self]; rfl
  | succ n ih =>
    change expTaylorPartialSum r (2 + n) + expTaylorTerm r (2 + n) - (1 + r) =
      partialSum (fun j => expTaylorTerm r (2 + j)) n + expTaylorTerm r (2 + n)
    rw [← ih]
    ring

private theorem abs_expPartialSum_sub_two_le {r : R} (hr : |r| ≤ 1) (n : ℕ) :
    |expTaylorPartialSum r (2 + n) - (1 + r)| ≤ r * r := by
  have hx : |r| + |r| ≤ ((2 + 1 : ℕ) : R) :=
    (_root_.add_le_add hr hr).trans (by decide)
  have he := abs_expTaylor_tail_le r hx n
  rw [expTaylorTerm_eq_pow_fieldInverse_factorial, pow_two] at he
  have hfac : (Nat.factorial 2 : R) = 1 + 1 := by decide
  have hi : 0 ≤ fieldInverse (1 + 1 : R) := by decide
  rw [hfac, abs_of_nonneg (mul_nonneg (mul_self_nonneg r) hi)] at he
  have hcancel : (1 + 1 : R) * (r * r * fieldInverse (1 + 1)) = r * r := calc
    _ = r * r * (fieldInverse (1 + 1) * (1 + 1)) := by ring
    _ = _ := by rw [show fieldInverse (1 + 1 : R) * (1 + 1) = 1 from by decide, mul_one]
  rw [hcancel] at he
  rw [expPartialSum_sub_two]
  exact he

private theorem base_jacobiExp_bounds {r : R} (hr : |r| ≤ 1) :
    ofBase (1 + r - r * r) ≤ jacobiExp (ofBase r) ∧
      jacobiExp (ofBase r) ≤ ofBase (1 + r + r * r) := by
  rw [jacobiExp_ofBase]
  have hclose ε (hε : 0 < ε) :
      ofBase (1 + r - r * r) ≤ expTaylorLimit r + ofBase ε ∧
      expTaylorLimit r ≤ ofBase (1 + r + r * r) + ofBase ε := by
    obtain ⟨N, hN⟩ := baseConvergesTo_expTaylorLimit r ε hε
    have hlim := hN (2 + N) (Nat.le_add_left N 2)
    have hb := abs_le.mp (abs_expPartialSum_sub_two_le hr N)
    let S := expTaylorPartialSum r (2 + N)
    have hlo : 1 + r - r * r ≤ S := by
      have hb' : -(r * r) ≤ S - (1 + r) := hb.1
      calc
        _ = (1 + r) + -(r * r) := by ring
        _ ≤ (1 + r) + (S - (1 + r)) := _root_.add_le_add le_rfl hb'
        _ = _ := by ring
    have hhi : S ≤ 1 + r + r * r := by
      simpa only [_root_.add_comm (1 + r)] using (sub_le_iff_le_add.mp hb.2)
    constructor
    · have hεlo : ofBase (S - ε) + ofBase ε ≤ expTaylorLimit r + ofBase ε :=
        BracketedReal.add_le_add hlim.1 le_rfl
      rw [← ofBase_add, sub_add_cancel] at hεlo
      exact (ofBase_le_iff.mpr hlo).trans hεlo
    · rw [← ofBase_add]
      exact hlim.2.trans (ofBase_le_iff.mpr (_root_.add_le_add hhi le_rfl))
  exact ⟨le_of_forall_le_add_ofBase fun ε hε => (hclose ε hε).1,
    le_of_forall_le_add_ofBase fun ε hε => (hclose ε hε).2⟩

private theorem cutAbs_ofBase (r : R) : cutAbs (ofBase r) = ofBase |r| := by
  by_cases hr : 0 ≤ r
  · rw [abs_of_nonneg hr, cutAbs_of_nonnegative (ofBase_le_iff.mpr hr)]
  · have hr' : r ≤ 0 := (lt_of_not_ge hr).le
    rw [abs_of_nonpos hr', ← cutAbs_neg (ofBase r), ← ofBase_neg]
    exact cutAbs_of_nonnegative (ofBase_le_iff.mpr (neg_nonneg.mpr hr'))

private theorem small_cut_brackets {x : C₀} (hx : cutAbs x ≤ (1 : C₀)) {e : R} (he : 0 < e) :
    ∃ l u : R, -1 ≤ l ∧ l ≤ u ∧ u ≤ 1 ∧ ofBase l ≤ x ∧ x ≤ ofBase u ∧ u - l ≤ e := by
  have h1 : (0 : C₀) ≤ 1 := ofBase_le_iff.mpr (by decide)
  obtain ⟨hx₁, hnx₁⟩ := (cutAbs_le_iff h1).mp hx
  have hx₀ : ofBase (-1 : R) ≤ x := by
    rw [ofBase_neg]
    change -(1 : C₀) ≤ x
    simpa only [neg_neg] using (neg_le_neg hnx₁ : -(1 : C₀) ≤ -(-x))
  obtain ⟨l, u, hl, hu, hg⟩ := x.bracket he
  let l' : R := max l (-1)
  let u' : R := min u 1
  have hl' : ofBase l' ≤ x := by
    rw [← sup_ofBase]
    exact sup_le (ofBase_le_of_lower hl) hx₀
  have hu' : x ≤ ofBase u' := by
    rcases le_total u (1 : R) with h | h
    · simpa only [u', min_eq_left h] using le_ofBase_of_not_lower hu
    · change x ≤ ofBase (1 : R) at hx₁
      simpa only [u', min_eq_right h] using hx₁
  exact ⟨l', u', le_max_right _ _, ofBase_le_iff.mp (hl'.trans hu'), min_le_right _ _, hl', hu',
    (sub_le_sub (min_le_left u 1) (le_max_left l (-1))).trans hg.le⟩

private def quadratic (c x : C₀) : C₀ := 1 + x + c * (x * x)

private theorem quadratic_ofBase (c r : R) :
    quadratic (ofBase c) (ofBase r) = ofBase (1 + r + c * (r * r)) := by
  change ofBase (1 : R) + ofBase r + ofBase c * (ofBase r * ofBase r) = _
  rw [← ofBase_mul, ← ofBase_mul, ← ofBase_add, ← ofBase_add]

private theorem quadratic_cutAbs_diff_bound {c x y : C₀} {e : R}
    (hc : cutAbs c ≤ 1) (hx : cutAbs x ≤ 1) (hy : cutAbs y ≤ 1)
    (hxy : cutAbs (x - y) ≤ ofBase e) :
    cutAbs (quadratic c x - quadratic c y) ≤ ofBase (e * (1 + 1 + 1)) := by
  have hsum : cutAbs (x + y) ≤ (1 : C₀) + 1 :=
    (cutAbs_add_le _ _).trans (BracketedReal.add_le_add hx hy)
  have he : quadratic c x - quadratic c y = (x - y) + c * ((x - y) * (x + y)) := by
    unfold quadratic
    ring
  have hmul {u v A B : C₀} (hu : cutAbs u ≤ A) (hv : cutAbs v ≤ B) :
      cutAbs (u * v) ≤ A * B :=
    (cutAbs_mul_le u v).trans (mul_le_mul_of_nonnegative (cutAbs_nonneg u) (cutAbs_nonneg v) hu hv)
  rw [he]
  calc
    _ ≤ cutAbs (x - y) + cutAbs (c * ((x - y) * (x + y))) := cutAbs_add_le _ _
    _ ≤ ofBase e + 1 * (ofBase e * (1 + 1)) :=
      BracketedReal.add_le_add hxy (hmul hc (hmul hxy hsum))
    _ = _ := by
      change ofBase e + ofBase (1 : R) * (ofBase e * (ofBase (1 : R) + ofBase (1 : R))) = _
      rw [← ofBase_add, ← ofBase_mul, ← ofBase_mul, ← ofBase_add]
      congr 1
      ring

private theorem jacobiExp_quadratic_bounds {x : C₀} (hx : cutAbs x ≤ (1 : C₀)) :
    quadratic (-1) x ≤ jacobiExp x ∧ jacobiExp x ≤ quadratic 1 x := by
  have hclose ε (hε : 0 < ε) : quadratic (-1) x ≤ jacobiExp x + ofBase ε ∧
      jacobiExp x ≤ quadratic 1 x + ofBase ε := by
    let e := fieldRatio ε (1 + 1 + 1)
    have he : 0 < e := fieldRatio_pos hε (by decide)
    have heq : e * (1 + 1 + 1) = ε := fieldRatio_mul_cancel _ _ (by decide)
    obtain ⟨l, u, hl, hlu, hu, hlx, hxu, hgap⟩ := small_cut_brackets hx he
    have hlAbs : |l| ≤ (1 : R) := abs_le.mpr ⟨hl, hlu.trans hu⟩
    have huAbs : |u| ≤ (1 : R) := abs_le.mpr ⟨hl.trans hlu, hu⟩
    have hule : ofBase u ≤ ofBase l + ofBase e := by
      rw [← ofBase_add]
      exact ofBase_le_iff.mpr (sub_le_iff_le_add'.mp hgap)
    have he₀ : (0 : C₀) ≤ ofBase e := ofBase_le_iff.mpr he.le
    have hdl : cutAbs (x - ofBase l) ≤ ofBase e := (cutDistanceData_dist_le_iff he₀).mpr
      ⟨hxu.trans hule, by simpa only [_root_.add_zero] using BracketedReal.add_le_add hlx he₀⟩
    have hdu : cutAbs (ofBase u - x) ≤ ofBase e := (cutDistanceData_dist_le_iff he₀).mpr
      ⟨hule.trans (BracketedReal.add_le_add hlx le_rfl),
        by simpa only [_root_.add_zero] using BracketedReal.add_le_add hxu he₀⟩
    have hone : (0 : C₀) ≤ 1 := ofBase_le_iff.mpr (by decide : (0 : R) ≤ 1)
    have h1 : cutAbs (1 : C₀) ≤ 1 := by rw [cutAbs_of_nonnegative hone]
    have hn1 : cutAbs (-1 : C₀) ≤ 1 := by rw [cutAbs_neg]; exact h1
    have hlcut : cutAbs (ofBase l) ≤ (1 : C₀) := by rw [cutAbs_ofBase]; exact ofBase_le_iff.mpr hlAbs
    have hucut : cutAbs (ofBase u) ≤ (1 : C₀) := by rw [cutAbs_ofBase]; exact ofBase_le_iff.mpr huAbs
    have hpl := quadratic_cutAbs_diff_bound hn1 hx hlcut hdl
    have hpu := quadratic_cutAbs_diff_bound h1 hucut hx hdu
    rw [heq] at hpl hpu
    have hLo : quadratic (-1) (ofBase l) ≤ jacobiExp (ofBase l) := by
      rw [show (-1 : C₀) = ofBase (-1 : R) from (ofBase_neg _).symm, quadratic_ofBase, neg_one_mul]
      exact (base_jacobiExp_bounds hlAbs).1
    have hHi : jacobiExp (ofBase u) ≤ quadratic 1 (ofBase u) := by
      change jacobiExp (ofBase u) ≤ quadratic (ofBase (1 : R)) (ofBase u)
      rw [quadratic_ofBase, one_mul]
      exact (base_jacobiExp_bounds huAbs).2
    have hdlo := (cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mp hpl
    have hdhi := (cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mp hpu
    exact ⟨hdlo.1.trans (BracketedReal.add_le_add (hLo.trans (jacobiExp_monotone hlx)) le_rfl),
      (jacobiExp_monotone hxu).trans (hHi.trans hdhi.1)⟩
  exact ⟨le_of_forall_le_add_ofBase fun e he => (hclose e he).1,
    le_of_forall_le_add_ofBase fun e he => (hclose e he).2⟩

private theorem jacobiExp_sub_linear_bound {z : C₀} (hz : cutAbs z ≤ (1 : C₀)) :
    cutAbs (jacobiExp z - 1 - z) ≤ z * z := by
  obtain ⟨hlo, hhi⟩ := jacobiExp_quadratic_bounds hz
  have hlo' : 1 + z - z * z ≤ jacobiExp z := by
    have he : quadratic (-1) z = 1 + z - z * z := by unfold quadratic; ring
    rwa [he] at hlo
  have hhi' : jacobiExp z ≤ 1 + z + z * z := by simpa only [quadratic, one_mul] using hhi
  rw [show jacobiExp z - 1 - z = jacobiExp z - (1 + z) by ring]
  apply (cutAbs_le_iff (cutMul_self_nonneg z)).mpr
  refine ⟨sub_le_iff_le_add'.mpr hhi', ?_⟩
  rw [neg_sub]
  exact sub_le_iff_le_add'.mpr (by
    have hh := BracketedReal.add_le_add hlo' (le_rfl : z * z ≤ z * z)
    rwa [sub_add_cancel] at hh)

/-- The Taylor cut exponential is differentiable and is its own derivative. -/
theorem jacobiExp_hasScalarCutDerivAt (x : C₀) : HasScalarCutDerivAt jacobiExp (jacobiExp x) x := by
  intro ε hε
  obtain ⟨B, hB, hBx⟩ := exists_pos_ofBase_ge (cutAbs (jacobiExp x))
  let η := fieldRatio ε B
  have hη : 0 < η := fieldRatio_pos hε hB
  refine ⟨min 1 η, lt_min (by decide) hη, fun z hz => ?_⟩
  have hzη := hz.trans (ofBase_le_iff.mpr (min_le_right 1 η))
  have hz1 := hz.trans (ofBase_le_iff.mpr (min_le_left 1 η))
  have hr : cutAbs (jacobiExp z - 1 - z) ≤ ofBase η * cutAbs z :=
    (jacobiExp_sub_linear_bound hz1).trans (by
      rw [← cutAbs_mul_self]
      exact mul_le_mul_of_nonnegative (cutAbs_nonneg z) (cutAbs_nonneg z) hzη le_rfl)
  rw [jacobiExp_add, show jacobiExp x * jacobiExp z - jacobiExp x - jacobiExp x * z =
    jacobiExp x * (jacobiExp z - 1 - z) by ring]
  calc
    _ ≤ cutAbs (jacobiExp x) * cutAbs (jacobiExp z - 1 - z) := cutAbs_mul_le _ _
    _ ≤ ofBase B * (ofBase η * cutAbs z) :=
      mul_le_mul_of_nonnegative (cutAbs_nonneg _) (cutAbs_nonneg _) hBx hr
    _ = _ := by rw [← _root_.mul_assoc, mul_comm (ofBase B), ← ofBase_mul, fieldRatio_mul_cancel _ _ hB.ne']


end Exponential
end PhiMeans.ChoiceFree.CutEuclidean
