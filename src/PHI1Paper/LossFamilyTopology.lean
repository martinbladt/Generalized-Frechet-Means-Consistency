module

public import PHI1Paper.AdmissibleLoss
public import PHI1Paper.CompactLocalization

@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u w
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
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

/-- The compact-open window relation on the nonnegative ray. -/
def LossWindowClose (φ θ : C → C) (B : C) (r : Q) : Prop :=
  ∀ t, 0 ≤ t → t ≤ B → cutDistanceData.dist (φ t) (θ t) ≤ q r

/-- Open sets relative to the loss family in its nonnegative compact-open
window topology. Negative values of the total-function model are irrelevant. -/
def IsLossWindowOpenIn (Ψ U : Set (C → C)) : Prop :=
  ∀ φ ∈ Ψ, φ ∈ U → ∃ B : C, 0 ≤ B ∧ ∃ r : Q, 0 < r ∧
    ∀ θ ∈ Ψ, LossWindowClose θ φ B r → θ ∈ U

def HasLossOpenSubcovers (Ψ : Set (C → C)) : Prop :=
  ∀ (I : Type w) (U : I → Set (C → C)), (∀ i, IsLossWindowOpenIn Ψ (U i)) →
    (∀ φ ∈ Ψ, ∃ i, φ ∈ U i) → ∃ L : List I, ∀ φ ∈ Ψ, ∃ i ∈ L, φ ∈ U i

variable {X : Type u}

/-- Uniform closeness of restrictions to K (no supremum object is needed). -/
def ObjectiveCloseOn (K : Set X) (f g : X → C) (r : Q) : Prop :=
  ∀ x ∈ K, cutDistanceData.dist (f x) (g x) ≤ q r

def IsObjectiveUniformOpenIn (K : Set X) (A U : Set (X → C)) : Prop :=
  ∀ f ∈ A, f ∈ U → ∃ r : Q, 0 < r ∧ ∀ g ∈ A, ObjectiveCloseOn K g f r → g ∈ U

/-- Compactness of the image in the uniform topology on restrictions.
Values of the function outside K do not affect this relative topology. -/
def HasObjectiveUniformSubcovers (K : Set X) (A : Set (X → C)) : Prop :=
  ∀ (I : Type w) (U : I → Set (X → C)), (∀ i, IsObjectiveUniformOpenIn K A (U i)) →
    (∀ f ∈ A, ∃ i, f ∈ U i) → ∃ L : List I, ∀ f ∈ A, ∃ i ∈ L, f ∈ U i

/-- Compactness of an admissible loss family implies nondegeneracy, in
its actual rational lower-bound form. The finite cover uses only φ(1). -/
theorem lossCompact_nondegenerate (Ψ : Set (C → C))
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{w} Ψ) :
    ∃ a : C, HasPositiveLowerBound a ∧ ∀ φ ∈ Ψ, a ≤ φ 1 := by
  let I := ULift.{w} {r : Q // 0 < r}
  let U (i : I) : Set (C → C) := {φ | ∃ s : Q, i.down.val < s ∧ q s ≤ φ 1}
  have hOpen (i : I) : IsLossWindowOpenIn Ψ (U i) := by
    intro φ _ hφ
    obtain ⟨s,hs,hS⟩ := hφ
    obtain ⟨δ,hδ,hδlt⟩ := exists_between (sub_pos.mpr hs)
    refine ⟨1,ofBase_le_iff.mpr (ConstructiveRational.zero_lt_fraction_one.le),δ,hδ,fun θ _ hNear => ?_⟩
    have hNear' := ((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hδ.le)).mp
      (hNear 1 (ofBase_le_iff.mpr ConstructiveRational.zero_lt_fraction_one.le) le_rfl)).2
    refine ⟨s-δ,?_,?_⟩
    · exact lt_sub_iff_add_lt.mpr (by simpa only [_root_.add_comm] using lt_sub_iff_add_lt.mp hδlt)
    · calc
        q (s-δ) = q s+(-q δ) := by rw [sub_eq_add_neg,ofBase_add,ofBase_neg]
        _ ≤ (θ 1+q δ)+(-q δ) := BracketedReal.add_le_add (hS.trans hNear') le_rfl
        _ = θ 1 := by abel
  have hCover : ∀ φ ∈ Ψ, ∃ i, φ ∈ U i := by
    intro φ hφ
    obtain ⟨s,hs,hS⟩ := (hΨ φ hφ).positiveAtOne
    obtain ⟨r,hr,hrs⟩ := exists_between hs
    exact ⟨⟨⟨r,hr⟩⟩,s,hrs,ofBase_le_of_lower hS⟩
  obtain ⟨L,hL⟩ := hCompact I U hOpen hCover
  obtain ⟨a,ha,hA⟩ := exists_positive_rational_lowerBound_of_list
    (fun i : I => i.down.val) (fun i => i.down.property) L
  refine ⟨q a,ofBase_hasPositiveLowerBound ha,fun φ hφ => ?_⟩
  obtain ⟨i,hi,s,hs,hS⟩ := hL φ hφ
  exact (ofBase_le_iff.mpr ((hA i hi).trans hs.le)).trans hS

/-- Uniform-open balls are open in the above restriction topology. -/
theorem objectiveUniformBall_open (K : Set X) (A : Set (X → C)) (f : X → C) (r : Q) :
    IsObjectiveUniformOpenIn K A {g | ∃ s < r, ObjectiveCloseOn K g f s} := by
  intro g _ hg
  obtain ⟨s,hs,hNear⟩ := hg
  obtain ⟨t,ht,htlt⟩ := exists_between (sub_pos.mpr hs)
  refine ⟨t,ht,fun h _ hh => ⟨t+s,lt_sub_iff_add_lt.mp htlt,fun x hx => ?_⟩⟩
  exact ((cutDistanceData.triangle (h x) (g x) (f x)).trans
    (BracketedReal.add_le_add (hh x hx) (hNear x hx))).trans_eq (ofBase_add _ _).symm

/-- Unique attainment expressed relationally: no minimizer map. -/
def UniqueMinOn (K : Set X) (f : X → C) : Prop :=
  ∃ m, IsCutMinOn f K m ∧ ∀ x, IsCutMinOn f K x → x = m

end PhiMeans.ChoiceFree.PHI1
