module

public import PHI1ACFree.Native.ChoiceFreeCutLattice
@[expose] public section

/-! # The complete distance of bracketed real cuts -/

namespace PhiMeans.ChoiceFree.BracketedReal

variable {Q : Type*} [AddCommGroup Q] [LinearOrder Q] [IsOrderedAddMonoid Q] [DenselyOrdered Q]

private theorem sum_nonnegative {x y : BracketedReal Q} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ x + y := by
  have h := add_le_add hx hy
  rwa [zero_add] at h

/-- The absolute value of a cut is the sum of its positive and negative parts. -/
def cutAbs (x : BracketedReal Q) : BracketedReal Q := posPart x + posPart (-x)

theorem cutAbs_nonneg (x : BracketedReal Q) : 0 ≤ cutAbs x :=
  sum_nonnegative (posPart_nonneg _) (posPart_nonneg _)

theorem le_cutAbs (x : BracketedReal Q) : x ≤ cutAbs x := by
  apply (le_posPart x).trans
  conv_lhs => rw [← add_zero (posPart x)]
  exact add_le_add (le_refl _) (posPart_nonneg _)

theorem cutAbs_neg (x : BracketedReal Q) : cutAbs (-x) = cutAbs x := by
  unfold cutAbs
  rw [neg_neg, add_comm]

theorem cutAbs_eq_zero_iff (x : BracketedReal Q) : cutAbs x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have h₁ := le_cutAbs x
    have h₂ := le_cutAbs (-x)
    rw [cutAbs_neg, hx] at h₂
    rw [hx] at h₁
    apply le_antisymm h₁
    calc
      0 = -x + x := (neg_add x).symm
      _ ≤ 0 + x := add_le_add h₂ (le_refl x)
      _ = x := zero_add x
  · rintro rfl
    unfold cutAbs
    rw [neg_zero, posPart_of_nonneg (le_refl 0), add_zero]

private theorem posPart_add_le (x y : BracketedReal Q) :
    posPart (x + y) ≤ posPart x + posPart y :=
  posPart_le_iff.mpr ⟨add_le_add (le_posPart x) (le_posPart y),
    sum_nonnegative (posPart_nonneg x) (posPart_nonneg y)⟩

theorem cutAbs_add_le (x y : BracketedReal Q) : cutAbs (x + y) ≤ cutAbs x + cutAbs y := by
  unfold cutAbs
  rw [neg_add_rev, add_comm (-y)]
  refine (add_le_add (posPart_add_le x y) (posPart_add_le (-x) (-y))).trans ?_
  exact le_of_eq (by abel)

theorem cutAbs_le_iff {x ε : BracketedReal Q} (hε : 0 ≤ ε) :
    cutAbs x ≤ ε ↔ x ≤ ε ∧ -x ≤ ε := by
  constructor
  · intro h
    exact ⟨(le_cutAbs x).trans h, (le_cutAbs (-x)).trans ((cutAbs_neg x).symm ▸ h)⟩
  · rintro ⟨h₁, h₂⟩
    have haux : posPart x + -x = 0 ⊔ -x := by
      rw [add_comm, posPart, add_sup, neg_add, add_zero]
    change posPart x + ((-x) ⊔ 0) ≤ ε
    rw [add_sup, haux, add_zero]
    exact sup_le (sup_le hε h₂) (posPart_le_iff.mpr ⟨h₁, hε⟩)

/-- Cut-valued distances satisfying the metric axioms, constructed without
the standard real-valued Mathlib metric space structure. -/
def cutDistanceData : DistanceData (BracketedReal Q) (BracketedReal Q) where
  dist x y := cutAbs (x - y)
  nonnegative x y := cutAbs_nonneg (x - y)
  eq_zero_iff x y := (cutAbs_eq_zero_iff (x - y)).trans sub_eq_zero
  symmetric x y := by
    have h : x - y = -(y - x) := by abel
    rw [h, cutAbs_neg]
  triangle x y z := by
    have h : x - z = (x - y) + (y - z) := by abel
    rw [h]
    exact cutAbs_add_le _ _

private theorem sub_le_iff_le_add_cut {x y ε : BracketedReal Q} :
    x - y ≤ ε ↔ x ≤ y + ε := by
  constructor
  · intro h
    calc
      x = (x - y) + y := by abel
      _ ≤ ε + y := add_le_add h (le_refl y)
      _ = y + ε := add_comm _ _
  · intro h
    calc
      x - y ≤ (y + ε) - y := add_le_add h (le_refl (-y))
      _ = ε := by abel

theorem cutDistanceData_dist_le_iff {x y ε : BracketedReal Q} (hε : 0 ≤ ε) :
    (cutDistanceData (Q := Q)).dist x y ≤ ε ↔ x ≤ y + ε ∧ y ≤ x + ε := by
  change cutAbs (x - y) ≤ ε ↔ _
  rw [cutAbs_le_iff hε, sub_le_iff_le_add_cut, neg_sub, sub_le_iff_le_add_cut]

/-- The absolute value is a contraction in the cut distance. -/
theorem cutDistanceData_cutAbs_le (x y : BracketedReal Q) :
    cutDistanceData.dist (cutAbs x) (cutAbs y) ≤ cutDistanceData.dist x y := by
  apply (cutDistanceData_dist_le_iff (cutDistanceData.nonnegative x y)).mpr
  constructor
  · change cutAbs x ≤ cutAbs y + cutAbs (x - y)
    rw [_root_.add_comm]
    have h := cutAbs_add_le (x - y) y
    rwa [sub_add_cancel] at h
  · change cutAbs y ≤ cutAbs x + cutAbs (x - y)
    rw [_root_.add_comm, ← cutAbs_neg (x - y), neg_sub]
    have h := cutAbs_add_le (y - x) x
    rwa [sub_add_cancel] at h

/-- The cut-valued convergence test is equivalent to convergence in
the cut-valued distance with positive base tolerances. -/
theorem cutConvergesTo_iff_dist {f : ℕ → BracketedReal Q} {x : BracketedReal Q} :
    CutConvergesTo f x ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, (cutDistanceData (Q := Q)).dist (f n) x ≤ ofBase ε := by
  unfold CutConvergesTo
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn => (cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mpr (hN n hn)⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn => (cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mp (hN n hn)⟩

/-- Every sequence that is Cauchy in the cut distance has a unique limit. -/
theorem cutDistanceData_existsUnique_limit (f : ℕ → BracketedReal Q)
    (h : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      (cutDistanceData (Q := Q)).dist (f m) (f n) ≤ ofBase ε) :
    ∃! x, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      (cutDistanceData (Q := Q)).dist (f n) x ≤ ofBase ε := by
  have hc : IsCutCauchy f := by
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun m hm n hn =>
      ((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mp (hN m hm n hn)).1⟩
  obtain ⟨x, hx, hu⟩ := (isCutCauchy_iff_existsUnique_limit f).mp hc
  exact ⟨x, cutConvergesTo_iff_dist.mp hx, fun y hy => hu y (cutConvergesTo_iff_dist.mpr hy)⟩

end PhiMeans.ChoiceFree.BracketedReal
