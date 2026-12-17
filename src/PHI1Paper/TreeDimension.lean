module

public import PHI1Paper.TreeClusterCount
public import PHI1Paper.TreeRayPoints

@[expose] public section

/-! # The polyhedral dimension of the projectivized ultrametric space

In canonical coordinates a point of the unit slice on `n` leaves is a
nonnegative coefficient vector indexed by the proper clusters, with pairwise
compatible support. The earlier modules prove that these coordinates are
injective and that the cluster directions of every hierarchy are linearly
independent. The dimension of the cell of a hierarchy is therefore its
number of clusters.

Here we prove that the support of every point has at most `n-2` members,
and that the chain of initial segments `{0,1}, {0,1,2}, …` gives a point
with exactly `n-2` nonzero coordinates. Together these are the statement
that the slice is a polyhedral set of dimension `n-2`.
-/

namespace PHI1Paper.TreeDimension

open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra ClusterHeights SourceCentering NormalizedCompletion
open ProperTreeCoordinates ProjectiveCoefficientRealization TreeRayPoints
open PHI1Paper.TreeClusterCount

set_option autoImplicit false
local notation "C" => CutReal
private local instance : IsOrderedRing C := CutScalars.orderedRing
private instance maskEquality {n : ℕ} : DecidableEq (Mask n) := maskDecidableEq n

theorem cluster_injective {n : ℕ} : Function.Injective (cluster (n := n)) := by
  intro i j h
  exact (ProperClusterIndex.properEquivalence n).injective (Subtype.ext h)

/-- The support of an admissible coefficient vector has at most `n-2` members. -/
theorem support_count {n k : ℕ} (hn : 2 ≤ n) (a : Fin (ProperClusterIndex.size n) → C)
    (ha : Admissible a) (p : Fin k → Fin (ProperClusterIndex.size n))
    (inj : Function.Injective p) (nz : ∀ j, a (p j) ≠ 0) : k + 2 ≤ n :=
  hierarchy_length hn (fun j => cluster (p j))
    ⟨fun j => cluster_proper (p j),fun i j => ha.2 _ _ (nz i) (nz j)⟩
    (fun _ _ h => inj (cluster_injective h))

/-- Every ultrametric matrix on `n` points has at most `n-2` nonzero canonical cluster
coordinates. With the mean level, which is the remaining coordinate of the centred
reconstruction, this bounds the dimension of the ultrametric cone by `n-1`. -/
theorem ultrametric_support (em : ∀ P : Prop, P ∨ ¬P) {n k : ℕ} (hn : 2 ≤ n)
    (d : NativeClusterCoefficients.Matrix n) (hd : TreeClusterGeometry.IsUltrametric d)
    (p : Fin k → Fin (ProperClusterIndex.size n)) (inj : Function.Injective p)
    (nz : ∀ j, coordinates d (p j) ≠ 0) : k + 2 ≤ n :=
  support_count hn _ (coordinates_admissible em hn d hd) p inj nz

/-- Every point of the unit slice has at most `n-2` nonzero canonical coordinates. -/
theorem slice_support (em : ∀ P : Prop, P ∨ ¬P) {n k : ℕ} (hn : 2 ≤ n) (x : ProjectiveTree n)
    (p : Fin k → Fin (ProperClusterIndex.size n)) (inj : Function.Injective p)
    (nz : ∀ j, coordinates x.val (p j) ≠ 0) : k + 2 ≤ n :=
  ultrametric_support em hn x.val x.property.1 p inj nz

/-- The mask of the first `m` leaves. -/
def pre : (n : ℕ) → ℕ → Mask n
  | 0, _ => PUnit.unit
  | n+1, 0 => (false,pre n 0)
  | n+1, m+1 => (true,pre n m)

theorem card_pre : ∀ (n m : ℕ), m ≤ n → card (pre n m) = m
  | 0, 0, _ => rfl
  | 0, m+1, h => absurd h (Nat.not_succ_le_zero m)
  | n+1, 0, _ => by
    change card (n := n+1) (false,pre n 0) = 0
    rw [card_false]
    exact card_pre n 0 (Nat.zero_le n)
  | n+1, m+1, h => by
    change card (n := n+1) (true,pre n m) = m+1
    rw [card_true,card_pre n m (Nat.le_of_succ_le_succ h)]
    omega

theorem below_pre : ∀ (n : ℕ) {m m' : ℕ}, m ≤ m' → Below (pre n m) (pre n m')
  | 0, _, _, _ => trivial
  | n+1, 0, 0, _ => ⟨fun h => h,below_pre n (Nat.le_refl 0)⟩
  | n+1, 0, m'+1, _ => ⟨fun _ => rfl,below_pre n (Nat.zero_le m')⟩
  | _+1, m+1, 0, h => absurd h (Nat.not_succ_le_zero m)
  | n+1, _+1, _+1, h => ⟨fun _ => rfl,below_pre n (Nat.le_of_succ_le_succ h)⟩

theorem proper_pre {n m : ℕ} (h2 : 2 ≤ m) (hm : m < n) : Proper (pre n m) := by
  change 2 ≤ card (pre n m) ∧ card (pre n m) < n
  rw [card_pre n m hm.le]
  exact ⟨h2,hm⟩

/-- The coefficient vector equal to `e` on the proper initial segments and zero elsewhere. -/
def chainVector (n : ℕ) (e : C) : Fin (ProperClusterIndex.size n) → C :=
  fun i => if cluster i = pre n (card (cluster i)) then e else 0

theorem chain_le {n : ℕ} {e : C} (he : 0 ≤ e) (i : Fin (ProperClusterIndex.size n)) :
    0 ≤ chainVector n e i ∧ chainVector n e i ≤ e := by
  change 0 ≤ (if cluster i = pre n (card (cluster i)) then e else 0) ∧
    (if cluster i = pre n (card (cluster i)) then e else 0) ≤ e
  by_cases h : cluster i = pre n (card (cluster i))
  · rw [if_pos h]; exact ⟨he,le_rfl⟩
  · rw [if_neg h]; exact ⟨le_rfl,he⟩

theorem chain_admissible {n : ℕ} {e : C} (he : 0 ≤ e) : Admissible (chainVector n e) := by
  refine ⟨fun i => (chain_le he i).1,fun i j hi hj => ?_⟩
  have ci : cluster i = pre n (card (cluster i)) :=
    Decidable.byContradiction (fun w => hi (by
      change (if cluster i = pre n (card (cluster i)) then e else 0) = 0
      exact if_neg w))
  have cj : cluster j = pre n (card (cluster j)) :=
    Decidable.byContradiction (fun w => hj (by
      change (if cluster j = pre n (card (cluster j)) then e else 0) = 0
      exact if_neg w))
  rw [ci,cj]
  rcases Nat.le_total (card (cluster i)) (card (cluster j)) with h | h
  · exact .inr (.inl (below_pre n h))
  · exact .inr (.inr (below_pre n h))

theorem chain_value {n m : ℕ} {e : C} (h2 : 2 ≤ m) (hm : m < n) :
    chainVector n e (clusterIndex (pre n m) (proper_pre h2 hm)) = e := by
  change (if cluster (clusterIndex (pre n m) (proper_pre h2 hm)) =
    pre n (card (cluster (clusterIndex (pre n m) (proper_pre h2 hm)))) then e else 0) = e
  rw [cluster_clusterIndex,card_pre n m hm.le]
  exact if_pos rfl

theorem sum_mono {m : ℕ} (f g : Fin m → C) (h : ∀ i, f i ≤ g i) : finSum f ≤ finSum g := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    exact BracketedReal.add_le_add (h 0)
      (ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ))

theorem sum_constant (m : ℕ) (c : C) : finSum (fun _ : Fin m => c) = (m : C)*c := by
  induction m with
  | zero => exact (zero_mul c).symm
  | succ m ih =>
    change c + finSum (fun _ : Fin m => c) = _
    rw [ih,Nat.cast_succ]
    ring

/-- A point of the unit slice with exactly `n-2` nonzero canonical coordinates. -/
theorem slice_full_support (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 3 ≤ n) :
    ∃ x : ProjectiveTree n, ∃ p : Fin (n-2) → Fin (ProperClusterIndex.size n),
      Function.Injective p ∧ ∀ j, coordinates x.val (p j) ≠ 0 := by
  have h2 : 2 ≤ n := by omega
  have hs : 0 < ProperClusterIndex.size n :=
    (clusterIndex (pre n 2) (proper_pre (Nat.le_refl 2) hn)).pos
  have he : 0 < natInverse (ProperClusterIndex.size n) := natInverse_positive hs
  have small : finSum (chainVector n (natInverse (ProperClusterIndex.size n))) ≤ 1 := by
    have a := sum_mono (chainVector n (natInverse (ProperClusterIndex.size n)))
      (fun _ => natInverse (ProperClusterIndex.size n)) (fun i => (chain_le he.le i).2)
    rw [sum_constant,natInverse_cancel hs] at a
    exact a
  have bound : ∀ j : Fin (n-2), j.val + 2 < n := fun j => by have := j.isLt; omega
  refine ⟨smallCoefficientTree em h2 _ (chain_admissible he.le) small,
    fun j => clusterIndex (pre n (j.val+2)) (proper_pre (Nat.le_add_left 2 j.val) (bound j)),?_,?_⟩
  · intro i j h
    have e := congrArg cluster h
    rw [cluster_clusterIndex,cluster_clusterIndex] at e
    have c := congrArg card e
    rw [card_pre n _ (bound i).le,card_pre n _ (bound j).le] at c
    exact Fin.ext (by omega)
  · intro j
    rw [coordinates_smallCoefficientTree,chain_value (Nat.le_add_left 2 j.val) (bound j)]
    exact he.ne'

/-- In canonical coordinates the unit slice has polyhedral dimension `n-2`. -/
theorem slice_dimension (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 3 ≤ n) :
    (∀ (x : ProjectiveTree n) (k : ℕ) (p : Fin k → Fin (ProperClusterIndex.size n)),
      Function.Injective p → (∀ j, coordinates x.val (p j) ≠ 0) → k ≤ n-2) ∧
    ∃ x : ProjectiveTree n, ∃ p : Fin (n-2) → Fin (ProperClusterIndex.size n),
      Function.Injective p ∧ ∀ j, coordinates x.val (p j) ≠ 0 := by
  refine ⟨fun x k p inj nz => ?_,slice_full_support em hn⟩
  have w := slice_support em (by omega) x p inj nz
  omega

end PHI1Paper.TreeDimension
