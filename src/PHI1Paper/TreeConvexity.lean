module

public import PHI1Paper.TreeWalks
public import PHI1Paper.TreeRayCoordinateBridge
public import PHI1Paper.TreePairOrbits

@[expose] public section

/-! # Convexity of the metric cone and non-convexity of the ultrametric cone

The article states that the cone of pseudometrics on `n` labelled points is
a convex full-dimensional cone, while the ultrametric cone and its unit
slice are not convex once there are at least three leaves.

For the positive statement we use the same affine interpolation `mix` as
the path-metric development. For the negative statement we take the two
actual normalized cluster landmarks of the pair masks `{0,1}` and `{1,2}`.
Both lie on the unit slice. At their midpoint the entry on the pair
`(0,2)` strictly exceeds the entries on `(0,1)` and `(2,1)`, which
contradicts the strong triangle inequality.
-/

namespace PHI1Paper.TreeConvexity

open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra ClusterHeights SourceCentering NormalizedCompletion
open ProperTreeCoordinates TreeRayPoints TreeRayCoordinateBridge
open PHI1Paper.Tripod

set_option autoImplicit false
local notation "C" => CutReal
private local instance : IsOrderedRing C := CutScalars.orderedRing
private instance memberDecision {n : ℕ} (i : Fin n) (A : Mask n) :
    Decidable (Member i A) := inferInstanceAs (Decidable (bit A i = true))

variable {n : ℕ} {x y z : Matrix C n} {t c : C}

/-- Pseudometric matrices on `n` labelled points. This is the cone called
`M_n` in the article, in the same full-matrix coordinates as `Ultra`. -/
def Pseudo (x : Matrix C n) : Prop :=
  (∀ i, x i i = 0) ∧ (∀ i j, x i j = x j i) ∧ (∀ i j, 0 ≤ x i j) ∧
    ∀ i j k, x i j ≤ x i k + x k j

def metricCone (n : ℕ) : Set (Matrix C n) := {x | Pseudo x}

/-- The strong triangle inequality implies the ordinary one. -/
theorem pseudo_of_ultra (h : Ultra x) : Pseudo x := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro i j k
  rcases h.2.2.2 i j k with u | u
  · exact u.trans (le_add_of_nonneg_right (h.2.2.1 k j))
  · rw [h.2.1 j k] at u
    exact u.trans (le_add_of_nonneg_left (h.2.2.1 i k))

theorem cone_subset_metricCone (n : ℕ) : cone n ⊆ metricCone n :=
  fun _ h => pseudo_of_ultra h

theorem mix_entry (x y : Matrix C n) (t : C) (i j : Fin n) :
    mix x y t i j = x i j*(1-t) + y i j*t := by
  unfold mix; ring

/-- The pseudometric cone is closed under affine interpolation. -/
theorem pseudo_mix (hx : Pseudo x) (hy : Pseudo y) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Pseudo (mix x y t) := by
  have s : 0 ≤ 1-t := sub_nonneg.mpr h1
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    rw [mix_entry,hx.1 i,hy.1 i]; ring
  · intro i j
    rw [mix_entry,mix_entry,hx.2.1 i j,hy.2.1 i j]
  · intro i j
    rw [mix_entry]
    exact add_nonneg (mul_nonneg (hx.2.2.1 i j) s) (mul_nonneg (hy.2.2.1 i j) h0)
  · intro i j k
    rw [mix_entry,mix_entry,mix_entry]
    have a := mul_le_mul_of_nonneg_right (hx.2.2.2 i j k) s
    have b := mul_le_mul_of_nonneg_right (hy.2.2.2 i j k) h0
    have e : (x i k + x k j)*(1-t) + (y i k + y k j)*t =
        x i k*(1-t) + y i k*t + (x k j*(1-t) + y k j*t) := by ring
    exact (add_le_add a b).trans_eq e

theorem metricCone_convex (hx : x ∈ metricCone n) (hy : y ∈ metricCone n)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : mix x y t ∈ metricCone n :=
  pseudo_mix hx hy h0 h1

/-- Every symmetric matrix with zero diagonal whose off-diagonal entries lie
between `c` and `c+c` is a pseudometric. For positive `c` this is a box with
nonempty interior in the space of symmetric zero-diagonal matrices, so the
metric cone has the full dimension `n(n-1)/2`. -/
theorem pseudo_of_box (hc : 0 ≤ c) (hd : ∀ i, z i i = 0) (hs : ∀ i j, z i j = z j i)
    (hb : ∀ i j, i ≠ j → c ≤ z i j ∧ z i j ≤ c+c) : Pseudo z := by
  have pos : ∀ i j, 0 ≤ z i j := by
    intro i j
    by_cases e : i = j
    · subst j; exact (hd i).ge
    · exact hc.trans (hb i j e).1
  refine ⟨hd,hs,pos,?_⟩
  intro i j k
  by_cases e : i = j
  · subst j
    rw [hd i]
    exact add_nonneg (pos i k) (pos k i)
  by_cases f : i = k
  · subst k
    rw [hd i,zero_add]
  by_cases g : k = j
  · subst k
    rw [hd j,add_zero]
  exact (hb i j e).2.trans (add_le_add (hb i k f).1 (hb k j g).1)

/-- The half of one in the cut reals. -/
theorem half_facts : 0 < natInverse 2 ∧ natInverse 2 ≤ 1 ∧ (1 : C) - natInverse 2 = natInverse 2 := by
  have p : 0 < natInverse 2 := natInverse_positive (by decide)
  have k : (2 : C)*natInverse 2 = 1 := natInverse_cancel (by decide)
  have e : (1 : C) - natInverse 2 = natInverse 2 := by
    rw [← k]; ring
  refine ⟨p,?_,e⟩
  apply sub_nonneg.mp
  rw [e]
  exact p.le

/-- The entries of the normalized landmark of a two-leaf cluster. -/
theorem pair_landmark (em : ∀ P : Prop, P ∨ ¬P) (hn : 3 ≤ n) {a b : Fin n} (hab : a ≠ b) :
    ∃ x ∈ slice n, ∃ d : C, 0 < d ∧ ∀ p q : Fin n,
      x p q = if p = q then 0 else if (p = a ∨ p = b) ∧ (q = a ∨ q = b) then 0 else d := by
  have h2 : 2 ≤ n := by omega
  have pr := TreePairOrbits.pairMask_proper hn a b hab
  obtain ⟨i,hi⟩ : ∃ i, cluster i = pairMask a b :=
    ⟨clusterIndex _ pr,cluster_clusterIndex _ pr⟩
  refine ⟨(clusterPoint em h2 i).val,
    ⟨(clusterPoint em h2 i).property.1,
      (mass_eq_one_iff_projectiveSlice _).mpr (clusterPoint em h2 i).property.2⟩,
    natInverse (denominator (pairMask a b)),
    natInverse_positive (denominator_positive pr),?_⟩
  intro p q
  have e := clusterPoint_matrix_entry em h2 i p q
  rw [hi] at e
  rw [e]
  by_cases hpq : p = q
  · rw [if_pos hpq,if_pos hpq]
  rw [if_neg hpq,if_neg hpq]
  by_cases m : Member p (pairMask a b) ∧ Member q (pairMask a b)
  · rw [if_pos m,if_pos ⟨(member_pairMask_iff a b p).mp m.1,(member_pairMask_iff a b q).mp m.2⟩]
  · rw [if_neg m,if_neg (fun w => m ⟨(member_pairMask_iff a b p).mpr w.1,
      (member_pairMask_iff a b q).mpr w.2⟩)]

/-- Two points of the unit slice whose midpoint is not an ultrametric. -/
theorem slice_midpoint (em : ∀ P : Prop, P ∨ ¬P) (hn : 3 ≤ n) :
    ∃ x ∈ slice n, ∃ y ∈ slice n, ∃ t : C, 0 ≤ t ∧ t ≤ 1 ∧ ¬ Ultra (mix x y t) := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  have hab : a ≠ b := fun h => absurd (show (0 : ℕ) = 1 from congrArg Fin.val h) (by decide)
  have hbc : b ≠ c := fun h => absurd (show (1 : ℕ) = 2 from congrArg Fin.val h) (by decide)
  have hac : a ≠ c := fun h => absurd (show (0 : ℕ) = 2 from congrArg Fin.val h) (by decide)
  obtain ⟨x,hx,dA,pA,ex⟩ := pair_landmark em hn hab
  obtain ⟨y,hy,dB,pB,ey⟩ := pair_landmark em hn hbc
  obtain ⟨pt,t1,e1⟩ := half_facts
  refine ⟨x,hx,y,hy,natInverse 2,pt.le,t1,?_⟩
  intro hU
  have xac : x a c = dA := by
    rw [ex,if_neg hac,if_neg (fun w => w.2.elim (fun u => hac u.symm) (fun u => hbc u.symm))]
  have xab : x a b = 0 := by
    rw [ex,if_neg hab,if_pos ⟨.inl rfl,.inr rfl⟩]
  have xcb : x c b = dA := by
    rw [ex,if_neg hbc.symm,if_neg (fun w => w.1.elim (fun u => hac u.symm) (fun u => hbc u.symm))]
  have yac : y a c = dB := by
    rw [ey,if_neg hac,if_neg (fun w => w.1.elim (fun u => hab u) (fun u => hac u))]
  have yab : y a b = dB := by
    rw [ey,if_neg hab,if_neg (fun w => w.1.elim (fun u => hab u) (fun u => hac u))]
  have ycb : y c b = 0 := by
    rw [ey,if_neg hbc.symm,if_pos ⟨.inr rfl,.inl rfl⟩]
  have key := hU.2.2.2 a c b
  rw [mix_entry,mix_entry,mix_entry,xac,yac,xab,yab,xcb,ycb] at key
  rcases key with k | k
  · have w : dA*(1-natInverse 2) ≤ 0 := by
      have e : dA*(1-natInverse 2) =
          dA*(1-natInverse 2) + dB*natInverse 2 - (0*(1-natInverse 2) + dB*natInverse 2) := by ring
      rw [e]
      exact sub_nonpos.mpr k
    rw [e1] at w
    exact not_le_of_gt (CutScalars.product_positive em _ _ pA pt) w
  · have w : dB*natInverse 2 ≤ 0 := by
      have e : dB*natInverse 2 =
          dA*(1-natInverse 2) + dB*natInverse 2 - (dA*(1-natInverse 2) + 0*natInverse 2) := by ring
      rw [e]
      exact sub_nonpos.mpr k
    exact not_le_of_gt (CutScalars.product_positive em _ _ pB pt) w

/-- For at least three leaves the unit slice of the ultrametric cone is not convex. -/
theorem slice_not_convex (em : ∀ P : Prop, P ∨ ¬P) (hn : 3 ≤ n) :
    ¬ ∀ x ∈ slice n, ∀ y ∈ slice n, ∀ t : C, 0 ≤ t → t ≤ 1 → mix x y t ∈ slice n := by
  intro h
  obtain ⟨x,hx,y,hy,t,h0,h1,bad⟩ := slice_midpoint em hn
  exact bad (h x hx y hy t h0 h1).1

/-- For at least three leaves the ultrametric cone is not convex. -/
theorem cone_not_convex (em : ∀ P : Prop, P ∨ ¬P) (hn : 3 ≤ n) :
    ¬ ∀ x ∈ cone n, ∀ y ∈ cone n, ∀ t : C, 0 ≤ t → t ≤ 1 → mix x y t ∈ cone n := by
  intro h
  obtain ⟨x,hx,y,hy,t,h0,h1,bad⟩ := slice_midpoint em hn
  exact bad (h x hx.1 y hy.1 t h0 h1)

end PHI1Paper.TreeConvexity
