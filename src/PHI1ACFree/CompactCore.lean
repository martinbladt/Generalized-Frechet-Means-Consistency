module

public import PHI1ACFree.CutScalars
public import PHI1ACFree.Native.ChoiceFreeScaleBalance
public import PHI1ACFree.Native.ChoiceFreeCutTopology

@[expose] public section

/-! # Finite-open-cover compactness for actual native cut metrics

Focused extraction from the recovered compact-product/continuity sources.
Definitions retain their actual finite-subcover and continuity meanings;
no minimizing point or scalar comparison selector is assumed.
-/

namespace PHI1ACFree.CompactAnalysis
open PhiMeans.ChoiceFree
open Set BracketedReal
set_option autoImplicit false
universe u v w
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := CutScalars.orderedRing
variable {X : Type u} {Y : Type v}

/-- A relative open set in a cut metric contains a positive rational
closed neighborhood of each of its points in the ambient subset. -/
def IsCutOpenIn (d : DistanceData C X) (K U : Set X) : Prop :=
  ∀ x ∈ K, x ∈ U → ∃ r : Q, 0 < r ∧ ∀ y ∈ K, d.dist x y ≤ q r → y ∈ U

/-- Finite subcovers of relative open covers with indices in the stated universe. -/
def HasFiniteCutOpenSubcovers (d : DistanceData C X) (K : Set X) : Prop :=
  ∀ (I : Type w) (U : I → Set X), (∀ i, IsCutOpenIn d K (U i)) →
    (∀ x ∈ K, ∃ i, x ∈ U i) → ∃ seeds : List I, ∀ x ∈ K, ∃ i ∈ seeds, x ∈ U i

/-- An open rational ball with an explicit positive margin in the radius. -/
def cutRationalOpenBall (d : DistanceData C X) (x : X) (r : Q) : Set X :=
  {y | ∃ s < r, d.dist x y ≤ q s}

theorem isCutOpenIn_cutRationalOpenBall (d : DistanceData C X) (K : Set X) (x : X) (r : Q) :
    IsCutOpenIn d K (cutRationalOpenBall d x r) := by
  intro y _ hy
  obtain ⟨s, hs, hxy⟩ := hy
  obtain ⟨t, ht, htr⟩ := exists_between (sub_pos.mpr hs)
  have hst : s + t < r := by
    have h := add_lt_add_left htr s
    rw [sub_add_cancel] at h
    simpa only [_root_.add_comm t s] using h
  refine ⟨t, ht, fun z _ hyz => ⟨s + t, hst, ?_⟩⟩
  rw [ofBase_add]
  exact (d.triangle x y z).trans (BracketedReal.add_le_add hxy hyz)

/-- A finite list of positive rational values has a common positive lower bound. -/
theorem exists_positive_rational_lowerBound_of_list {I : Type*} (δ : I → Q) (hδ : ∀ i, 0 < δ i)
    (seeds : List I) : ∃ t : Q, 0 < t ∧ ∀ i ∈ seeds, t ≤ δ i := by
  induction seeds with
  | nil => exact ⟨1, by decide, fun _ h => (List.not_mem_nil h).elim⟩
  | cons i seeds ih =>
      obtain ⟨t, ht, h⟩ := ih
      refine ⟨min (δ i) t, lt_min (hδ i) ht, fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with e | hj
      · subst j
        exact min_le_left _ _
      · exact (min_le_right _ _).trans (h j hj)

/-- One-sided uniform variation bound for a scalar cut objective. Reversing
the two arguments gives the other side. -/
def CutUniformScalarModulus (d : DistanceData C X) (K : Set X) (f : X → C) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ δ : Q, 0 < δ ∧
    ∀ x ∈ K, ∀ y ∈ K, d.dist x y ≤ ofBase δ → f x ≤ f y + ofBase ε

/-- The literal restricted metric on a subset. -/
def cutSubtypeDistanceData (d : DistanceData C X) (K : Set X) : DistanceData C K where
  dist x y := d.dist x.val y.val
  nonnegative x y := d.nonnegative x.val y.val
  eq_zero_iff x y := by
    constructor
    · intro h
      exact Subtype.ext ((d.eq_zero_iff x.val y.val).mp h)
    · intro h
      exact (d.eq_zero_iff x.val y.val).mpr (congrArg Subtype.val h)
  symmetric x y := d.symmetric x.val y.val
  triangle x y z := d.triangle x.val y.val z.val

/-- Halving a positive explicit rational uses its concrete field division. -/
theorem exists_rational_half {ε : Q} (hε : 0 < ε) :
    ∃ δ : Q, 0 < δ ∧ δ + δ = ε := by
  have h₂ : (0 : Q) < 2 := by decide
  let δ := fieldRatio ε 2
  have hδ : 0 < δ := fieldRatio_pos hε h₂
  refine ⟨δ, hδ, ?_⟩
  calc
    _ = δ * 2 := by ring
    _ = _ := fieldRatio_mul_cancel _ _ h₂.ne'

end PHI1ACFree.CompactAnalysis
