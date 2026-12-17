module

public import PHI1ACFree.Native.ChoiceFreeCutRing
public import PHI1ACFree.Native.ChoiceFreeCutDistance
public import PHI1ACFree.Native.ChoiceFreeScaleBalance
@[expose] public section

/-! # Multiplication estimates for the absolute value of bracketed cuts -/

namespace PhiMeans.ChoiceFree.BracketedReal

variable {Q : Type*} [Field Q] [LinearOrder Q] [IsStrictOrderedRing Q] [DenselyOrdered Q]

private local instance (priority := 2000) orderedAddMonoidOfStrictOrder : IsOrderedAddMonoid Q :=
  (IsStrictOrderedRing.toIsOrderedCancelAddMonoid (R := Q)).toIsOrderedAddMonoid

private theorem product_nonnegative {x y : BracketedReal Q} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ x * y := by
  have h := mulNonneg_nonneg x y hx hy
  rwa [← signedMul_eq_mulNonneg hx hy] at h

theorem mul_le_mul_of_nonnegative {x y u v : BracketedReal Q}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxu : x ≤ u) (hyv : y ≤ v) : x * y ≤ u * v := by
  have hu := hx.trans hxu
  have hv := hy.trans hyv
  rw [signedMul_eq_mulNonneg hx hy, signedMul_eq_mulNonneg hu hv]
  exact mulNonneg_mono hxu hyv

private theorem cutAbs_sub_le_add_of_nonneg {a b : BracketedReal Q}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : cutAbs (a - b) ≤ a + b := by
  apply (cutAbs_le_iff (add_nonneg ha hb)).mpr
  have hneg {x : BracketedReal Q} (hx : 0 ≤ x) : -x ≤ 0 := by
    have h := add_le_add (le_refl (-x)) hx
    rwa [_root_.add_zero, neg_add] at h
  constructor
  · exact add_le_add (le_refl a) ((hneg hb).trans hb)
  · rw [neg_sub, add_comm a b]
    exact add_le_add (le_refl b) ((hneg ha).trans ha)

/-- Absolute values of products satisfy the submultiplicative bound.
The proof uses positive-part decomposition and works in the cut order. -/
theorem cutAbs_mul_le (x y : BracketedReal Q) : cutAbs (x * y) ≤ cutAbs x * cutAbs y := by
  let a := posPart x
  let b := posPart (-x)
  let c := posPart y
  let d := posPart (-y)
  have hxa : x = a - b := by
    rw [sub_eq_add_neg]
    exact (posPart_add_neg_posPart_neg x).symm
  have hyc : y = c - d := by
    rw [sub_eq_add_neg]
    exact (posPart_add_neg_posPart_neg y).symm
  have hmul : x * y = (a * c + b * d) - (a * d + b * c) := by
    rw [hxa, hyc]
    ring
  rw [hmul]
  refine (cutAbs_sub_le_add_of_nonneg
    (add_nonneg (product_nonnegative (posPart_nonneg x) (posPart_nonneg y))
      (product_nonnegative (posPart_nonneg (-x)) (posPart_nonneg (-y))))
    (add_nonneg (product_nonnegative (posPart_nonneg x) (posPart_nonneg (-y)))
      (product_nonnegative (posPart_nonneg (-x)) (posPart_nonneg y)))).trans ?_
  apply le_of_eq
  change (a * c + b * d) + (a * d + b * c) = (a + b) * (c + d)
  ring

/-- A two-variable perturbation estimate for multiplication in the
cut-valued distance. -/
theorem cutDistanceData_mul_dist_le (x y x' y' : BracketedReal Q) :
    (cutDistanceData (Q := Q)).dist (x * y) (x' * y') ≤
      cutAbs x * (cutDistanceData (Q := Q)).dist y y' +
        (cutDistanceData (Q := Q)).dist x x' * cutAbs y' := by
  change cutAbs (x * y - x' * y') ≤ cutAbs x * cutAbs (y - y') + cutAbs (x - x') * cutAbs y'
  have h : x * y - x' * y' = x * (y - y') + (x - x') * y' := by ring
  rw [h]
  exact (cutAbs_add_le _ _).trans (add_le_add (cutAbs_mul_le _ _) (cutAbs_mul_le _ _))

private theorem exists_pos_ofBase_ge_cut [NoMaxOrder Q] (x : BracketedReal Q) :
    ∃ r : Q, 0 < r ∧ x ≤ ofBase r := by
  obtain ⟨ε, hε⟩ := exists_gt (0 : Q)
  obtain ⟨_, u, _, hu, _⟩ := x.bracket hε
  exact ⟨max u ε, hε.trans_le (le_max_right u ε),
    (le_ofBase_of_not_lower hu).trans (ofBase_le_iff.mpr (le_max_left u ε))⟩

/-- Products of convergent sequences converge in the cut distance. The
proof uses bounds from rational brackets on the factors. -/
theorem CutConvergesTo.mul [NoMaxOrder Q] {f g : ℕ → BracketedReal Q}
    {x y : BracketedReal Q} (hf : CutConvergesTo f x) (hg : CutConvergesTo g y) :
    CutConvergesTo (fun n => f n * g n) (x * y) := by
  let d := cutDistanceData (Q := Q)
  apply cutConvergesTo_iff_dist.mpr
  intro ε hε
  obtain ⟨r, hr, hRx⟩ := exists_pos_ofBase_ge_cut (cutAbs x)
  obtain ⟨s, hs, hRy⟩ := exists_pos_ofBase_ge_cut (cutAbs y)
  let B := r + r + s
  have hB : 0 < B := add_pos (add_pos hr hr) hs
  let δ := fieldRatio ε B
  have hδ : 0 < δ := fieldRatio_pos hε hB
  have hδε : B * δ = ε := (mul_comm _ _).trans (fieldRatio_mul_cancel ε B hB.ne')
  obtain ⟨N₀, hN₀⟩ := cutConvergesTo_iff_dist.mp hf r hr
  obtain ⟨N₁, hN₁⟩ := cutConvergesTo_iff_dist.mp hf δ hδ
  obtain ⟨N₂, hN₂⟩ := cutConvergesTo_iff_dist.mp hg δ hδ
  refine ⟨max (max N₀ N₁) N₂, fun n hn => ?_⟩
  have hn₀ := (le_max_left N₀ N₁).trans ((le_max_left (max N₀ N₁) N₂).trans hn)
  have hn₁ := (le_max_right N₀ N₁).trans ((le_max_left (max N₀ N₁) N₂).trans hn)
  have hn₂ := (le_max_right (max N₀ N₁) N₂).trans hn
  have hfR : cutAbs (f n) ≤ ofBase (r + r) := calc
    _ = cutAbs ((f n - x) + x) := congrArg cutAbs (sub_add_cancel (f n) x).symm
    _ ≤ cutAbs (f n - x) + cutAbs x := cutAbs_add_le _ _
    _ ≤ ofBase r + ofBase r := add_le_add (hN₀ n hn₀) hRx
    _ = _ := (ofBase_add _ _).symm
  have hmul₁ := mul_le_mul_of_nonnegative (cutAbs_nonneg (f n))
    (d.nonnegative (g n) y) hfR (hN₂ n hn₂)
  have hmul₂ := mul_le_mul_of_nonnegative (d.nonnegative (f n) x)
    (cutAbs_nonneg y) (hN₁ n hn₁) hRy
  calc
    _ ≤ cutAbs (f n) * d.dist (g n) y + d.dist (f n) x * cutAbs y :=
      cutDistanceData_mul_dist_le _ _ _ _
    _ ≤ ofBase (r + r) * ofBase δ + ofBase δ * ofBase s := add_le_add hmul₁ hmul₂
    _ = ofBase (B * δ) := by rw [← ofBase_mul, ← ofBase_mul, ← ofBase_add]; congr 1; dsimp [B]; ring
    _ = _ := congrArg ofBase hδε

end PhiMeans.ChoiceFree.BracketedReal
