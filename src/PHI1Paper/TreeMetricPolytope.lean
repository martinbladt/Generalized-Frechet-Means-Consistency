module

public import PHI1Paper.TreeConvexity

@[expose] public section

/-! # The projectivized metric cone

The article states that the unit slice of the cone of pseudometrics on `n`
labelled points is a convex polytope of dimension `N-1`, where `N` is the
number of unordered pairs. Here the slice is the set of pseudometrics of
total mass one. It is closed under affine interpolation, its entries are
bounded, and it contains every symmetric matrix with zero diagonal and total
mass one whose off-diagonal entries are within a fixed positive distance of
the equilateral value. The last statement says that the slice has nonempty
interior in the hyperplane of total mass one, which has dimension `N-1`.
The unit slice of the ultrametric cone is contained in it.
-/

namespace PHI1Paper.TreeMetricPolytope

open PhiMeans.ChoiceFree PHI1ACFree MaskAlgebra
open ProperTreeCoordinates TreeRayPoints TreeRayCoordinateBridge NormalizedCompletion SourceCentering
open TreeSourceCompactness
open PHI1Paper.Tripod PHI1Paper.TreeConvexity

set_option autoImplicit false
local notation "C" => CutReal
private local instance : IsOrderedRing C := CutScalars.orderedRing

variable {n : ℕ} {x y z : Matrix C n} {t : C}

/-- Pseudometrics of total mass one. -/
def metricSlice (n : ℕ) : Set (Matrix C n) := {x | Pseudo x ∧ mass x = 1}

theorem slice_subset_metricSlice (n : ℕ) : slice n ⊆ metricSlice n :=
  fun _ h => ⟨pseudo_of_ultra h.1,h.2⟩

/-- The projectivized metric cone is closed under affine interpolation. -/
theorem metricSlice_convex (hx : x ∈ metricSlice n) (hy : y ∈ metricSlice n)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : mix x y t ∈ metricSlice n := by
  refine ⟨pseudo_mix hx.1 hy.1 h0 h1,?_⟩
  rw [mix_mass,hx.2,hy.2]
  ring

theorem matSum_of_mass (h : mass x = 1) : matSum x = 2 := by
  have k : (2 : C)*natInverse 2 = 1 := natInverse_cancel (by decide)
  calc
    matSum x = (2*natInverse 2)*matSum x := by rw [k,one_mul]
    _ = 2*mass x := by unfold mass; ring
    _ = 2 := by rw [h,mul_one]

/-- The entries of a pseudometric of total mass one are bounded. -/
theorem metricSlice_bounded (hx : x ∈ metricSlice n) (i j : Fin n) :
    0 ≤ x i j ∧ x i j ≤ 2 := by
  refine ⟨hx.1.2.2.1 i j,?_⟩
  have a : x i j ≤ finSum (x i) := term_le_finSum (x i) (fun k => hx.1.2.2.1 i k) j
  have rows : ∀ k, 0 ≤ finSum (x k) := fun k =>
    (hx.1.2.2.1 k j).trans (term_le_finSum (x k) (fun l => hx.1.2.2.1 k l) j)
  have b : finSum (x i) ≤ matSum x := term_le_finSum (fun k => finSum (x k)) rows i
  rw [matSum_of_mass hx.2] at b
  exact a.trans b

theorem equi_diag (e : C) (i : Fin n) : equi (n := n) e i i = 0 := by
  unfold equi
  exact if_pos rfl

theorem equi_off (e : C) {i j : Fin n} (h : i ≠ j) : equi (n := n) e i j = e := by
  unfold equi
  exact if_neg h

theorem equi_symm (e : C) (i j : Fin n) : equi (n := n) e i j = equi e j i := by
  by_cases h : i = j
  · rw [h]
  · rw [equi_off e h,equi_off e (fun w => h w.symm)]

/-- The projectivized metric cone contains a relative neighbourhood of the equilateral
point in the hyperplane of total mass one. -/
theorem metricSlice_interior (em : ∀ P : Prop, P ∨ ¬P) (hn : 2 ≤ n) :
    ∃ e r : C, 0 < r ∧ equi e ∈ metricSlice n ∧
      ∀ z : Matrix C n, (∀ i, z i i = 0) → (∀ i j, z i j = z j i) → mass z = 1 →
        (∀ i j, i ≠ j → e - r ≤ z i j ∧ z i j ≤ e + r) → z ∈ metricSlice n := by
  have f : mass (equi (n := n) (natInverse (n.choose 2))) = 1 := by
    have q := (mass_eq_one_iff_projectiveSlice _).mpr (star em hn).property.2
    rw [star_matrix] at q
    exact q
  have pe : 0 < natInverse (n.choose 2) := natInverse_positive (Nat.choose_pos hn)
  have third : (3 : C)*natInverse 3 = 1 := natInverse_cancel (by decide)
  obtain ⟨r,pr,he⟩ : ∃ r : C, 0 < r ∧ natInverse (n.choose 2) = 3*r :=
    ⟨natInverse 3*natInverse (n.choose 2),
      CutScalars.product_positive em _ _ (natInverse_positive (by decide)) pe,
      by rw [← mul_assoc,third,one_mul]⟩
  have low : (0 : C) ≤ natInverse (n.choose 2) - r := by
    have e : natInverse (n.choose 2) - r = r + r := by rw [he]; ring
    rw [e]
    exact add_nonneg pr.le pr.le
  have top : natInverse (n.choose 2) + r =
      (natInverse (n.choose 2) - r) + (natInverse (n.choose 2) - r) := by
    rw [he]; ring
  have box : ∀ z : Matrix C n, (∀ i, z i i = 0) → (∀ i j, z i j = z j i) →
      (∀ i j, i ≠ j → natInverse (n.choose 2) - r ≤ z i j ∧ z i j ≤ natInverse (n.choose 2) + r) →
      Pseudo z := fun z hd hs hb =>
    pseudo_of_box low hd hs (fun i j ne => ⟨(hb i j ne).1,top ▸ (hb i j ne).2⟩)
  refine ⟨natInverse (n.choose 2),r,pr,⟨box _ (equi_diag _) (equi_symm _) ?_,f⟩,
    fun z hd hs hm hb => ⟨box z hd hs hb,hm⟩⟩
  intro i j ne
  rw [equi_off _ ne]
  exact ⟨sub_le_self _ pr.le,le_add_of_nonneg_right pr.le⟩

end PHI1Paper.TreeMetricPolytope
