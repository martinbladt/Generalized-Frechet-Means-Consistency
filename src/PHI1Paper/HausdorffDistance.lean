module

public import PHI1Paper.CutSupremum
public import PHI1Paper.ArticleSamplingCore

@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1

open Set BracketedReal ExtendedCutIntegral PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u v
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

variable {X : Type u}

theorem negativeDistances_nonempty (d : DistanceData C X) (x : X)
    {B : Set X} (hB : B.Nonempty) : ∃ t : C, ∃ y ∈ B, t = -d.dist x y := by
  obtain ⟨y,hy⟩ := hB
  exact ⟨_,y,hy,rfl⟩

theorem negativeDistances_bounded (d : DistanceData C X) (x : X)
    (B : Set X) : ∃ M : C, ∀ t : C, (∃ y ∈ B, t = -d.dist x y) → t ≤ M := by
  refine ⟨0,fun t ht => ?_⟩
  obtain ⟨y,_,rfl⟩ := ht
  exact neg_nonpos.mpr (d.nonnegative x y)

/-- The actual infimum of all distances to a nonempty target. -/
def pointSetDistance (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X)
    (x : X) (B : Set X) (hB : B.Nonempty) : C :=
  -cutSupOfBoundedEM em (fun t => ∃ y ∈ B, t = -d.dist x y)
    (negativeDistances_nonempty d x hB) (negativeDistances_bounded d x B)

theorem pointSetDistance_isGLB (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X)
    (x : X) (B : Set X) (hB : B.Nonempty) :
    IsGLB {t : C | ∃ y ∈ B, t = d.dist x y} (pointSetDistance em d x B hB) := by
  have H := cutSupOfBoundedEM_spec em (fun t => ∃ y ∈ B, t = -d.dist x y)
    (negativeDistances_nonempty d x hB) (negativeDistances_bounded d x B)
  constructor
  · intro t ht
    obtain ⟨y,hy,rfl⟩ := ht
    have hb := H.1 _ ⟨y,hy,rfl⟩
    change -cutSupOfBoundedEM em _ _ _ ≤ d.dist x y
    simpa only [neg_neg] using (neg_le_neg hb)
  · intro t ht
    have hb := H.2 (-t) (fun v hv => by
      obtain ⟨y,hy,rfl⟩ := hv
      exact neg_le_neg (ht (show d.dist x y ∈ {s : C | ∃ z ∈ B, s = d.dist x z} from ⟨y,hy,rfl⟩)))
    change t ≤ -cutSupOfBoundedEM em _ _ _
    simpa only [neg_neg] using (neg_le_neg hb)

theorem pointSetDistance_nonnegative (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X)
    (x : X) (B : Set X) (hB : B.Nonempty) : 0 ≤ pointSetDistance em d x B hB :=
  (pointSetDistance_isGLB em d x B hB).2 (fun t ht => by
    obtain ⟨y,_,rfl⟩ := ht
    exact d.nonnegative x y)

theorem pointSetDistance_le (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X)
    (x : X) (B : Set X) (hB : B.Nonempty) {y : X} (hy : y ∈ B) :
    pointSetDistance em d x B hB ≤ d.dist x y :=
  (pointSetDistance_isGLB em d x B hB).1 ⟨y,hy,rfl⟩

theorem pointSetDistances_nonempty (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X)
    {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ t : C, ∃ x ∈ A, t = pointSetDistance em d x B hB := by
  obtain ⟨x,hx⟩ := hA
  exact ⟨_,x,hx,rfl⟩

theorem pointSetDistances_bounded (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X)
    {A B : Set X} (hA : HasFiniteCutOpenSubcovers.{u,u} d A) (hB : B.Nonempty) :
    ∃ M : C, ∀ t : C, (∃ x ∈ A, t = pointSetDistance em d x B hB) → t ≤ M := by
  obtain ⟨y,hy⟩ := hB
  obtain ⟨R,hR⟩ := compact_exists_integer_bound d hA y
  refine ⟨q (R : Q),fun t ht => ?_⟩
  obtain ⟨x,hx,rfl⟩ := ht
  exact (pointSetDistance_le em d x B ⟨y,hy⟩ hy).trans ((d.symmetric x y).trans_le (hR x hx))

/-- `sup_{x∈A} inf_{y∈B} d(x,y)` with actual cut suprema and infima.
The compactness proof and nonemptiness witnesses are proposition-valued. -/
def oneSidedHausdorff (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X)
    (A B : Set X) (hA : A.Nonempty) (hAc : HasFiniteCutOpenSubcovers.{u,u} d A)
    (hB : B.Nonempty) : C :=
  cutSupOfBoundedEM em (fun t => ∃ x ∈ A, t = pointSetDistance em d x B hB)
    (pointSetDistances_nonempty em d hA hB) (pointSetDistances_bounded em d hAc hB)

theorem oneSidedHausdorff_isLUB (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X)
    (A B : Set X) (hA : A.Nonempty) (hAc : HasFiniteCutOpenSubcovers.{u,u} d A)
    (hB : B.Nonempty) :
    IsLUB {t : C | ∃ x ∈ A, t = pointSetDistance em d x B hB}
      (oneSidedHausdorff em d A B hA hAc hB) := by
  have H := cutSupOfBoundedEM_spec em (fun t => ∃ x ∈ A, t = pointSetDistance em d x B hB)
    (pointSetDistances_nonempty em d hA hB) (pointSetDistances_bounded em d hAc hB)
  exact ⟨fun _ h => H.1 _ h,fun _ h => H.2 _ (fun _ hv => h hv)⟩

theorem oneSidedHausdorff_nonnegative (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X)
    (A B : Set X) (hA : A.Nonempty) (hAc : HasFiniteCutOpenSubcovers.{u,u} d A)
    (hB : B.Nonempty) : 0 ≤ oneSidedHausdorff em d A B hA hAc hB := by
  obtain ⟨x,hx⟩ := hA
  exact (pointSetDistance_nonnegative em d x B hB).trans
    ((oneSidedHausdorff_isLUB em d A B ⟨x,hx⟩ hAc hB).1 ⟨x,hx,rfl⟩)

theorem oneSidedHausdorff_le_of_near (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X)
    (A B : Set X) (hA : A.Nonempty) (hAc : HasFiniteCutOpenSubcovers.{u,u} d A)
    (hB : B.Nonempty) {r : C} (hNear : ∀ x ∈ A, ∃ y ∈ B, d.dist x y ≤ r) :
    oneSidedHausdorff em d A B hA hAc hB ≤ r := by
  apply (oneSidedHausdorff_isLUB em d A B hA hAc hB).2
  intro t ht
  obtain ⟨x,hx,rfl⟩ := ht
  obtain ⟨y,hy,hxy⟩ := hNear x hx
  exact (pointSetDistance_le em d x B ⟨y,hy⟩ hy).trans hxy

end PhiMeans.ChoiceFree.PHI1
