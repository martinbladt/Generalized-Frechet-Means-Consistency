module

public import PHI1Paper.FiniteCoordinateCompactness
public import PHI1Paper.Native.ChoiceFreeCutScaleBalance
public import PHI1ACFree.CompactContinuity

@[expose] public section

/-! Radial uniqueness and compact partial graphs. Ported from continuation 28. -/
namespace PhiMeans.ChoiceFree.CutEuclidean
open Set BracketedReal PHI1Paper.FiniteCoordinateCompactness PHI1ACFree.CompactAnalysis
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder

/-- A distance-realizing suffix of positive length has at most one
backward extension endpoint at a given distance. This is a metric
form of nonbranching, not an assumption of unique geodesics. -/
def HasUniqueBackwardExtension28 {X : Type*} (d : DistanceData C X) : Prop :=
  ∀ p b x y : X, HasPositiveLowerBound (d.dist x y) →
    d.dist p x = d.dist b x →
    d.dist p y = d.dist p x + d.dist x y →
    d.dist b y = d.dist b x + d.dist x y → p = b

/-- Two distinct points on a minimizing radial segment cannot both
be equidistant from the two distinct centers. -/
theorem radialBisector_unique28 {X : Type*} (d : DistanceData C X)
    (hBack : HasUniqueBackwardExtension28 d) {p z x y : X} (hpz : p ≠ z)
    (hx : d.dist p x = d.dist z x) (hy : d.dist p y = d.dist z y)
    (hMin : d.dist p y = d.dist p x + d.dist x y)
    (hGap : HasPositiveLowerBound (d.dist x y)) : False := by
  apply hpz
  apply hBack p z x y hGap hx hMin
  rw [← hy, ← hx]
  exact hMin

/-- Compactness of the separated-pair set and continuity of horizontal
distance turn fibre uniqueness into a uniform height modulus. No total
height extension or minimum selector is required. -/
theorem partialGraph_modulus_of_compactSeparatedPairs28 {n : ℕ} {Y : Type}
    (em : ∀ P : Prop, P ∨ ¬ P) (dy : DistanceData C Y)
    (S : Set Y) (P : Y → Point Q n) (height : Y → C)
    (hUnique : ∀ x ∈ S, ∀ y ∈ S, P x = P y → height x = height y)
    (hCompact : ∀ ε : Q, 0 < ε → HasFiniteCutOpenSubcovers.{0,0}
      (cutProductDistance dy dy)
      {w : Y × Y | w.1 ∈ S ∧ w.2 ∈ S ∧ q ε ≤ cutDistanceData.dist (height w.1) (height w.2)})
    (hCont : ∀ ε : Q, 0 < ε → PHI1ACFree.CompactAnalysis.CutContinuousOn (cutProductDistance dy dy)
      {w : Y × Y | w.1 ∈ S ∧ w.2 ∈ S ∧ q ε ≤ cutDistanceData.dist (height w.1) (height w.2)}
      (fun w => distanceData.dist (P w.1) (P w.2))) :
    ∀ ε : Q, 0 < ε → ∃ η > (0 : Q), ∀ x ∈ S, ∀ y ∈ S,
      distanceData.dist (P x) (P y) ≤ q η →
        cutDistanceData.dist (height x) (height y) ≤ q ε := by
  intro ε hε
  let K : Set (Y × Y) := {w | w.1 ∈ S ∧ w.2 ∈ S ∧
    q ε ≤ cutDistanceData.dist (height w.1) (height w.2)}
  let F : Y × Y → C := fun w => distanceData.dist (P w.1) (P w.2)
  rcases em K.Nonempty with hK | hK
  · obtain ⟨m,hm⟩ := PHI1ACFree.CompactAnalysis.continuousOn_exists_min em (cutProductDistance dy dy)
      (hCompact ε hε) hK (hCont ε hε)
    have hPos : HasPositiveLowerBound (F m) := by
      rcases em (HasPositiveLowerBound (F m)) with h | h
      · exact h
      · have hz : F m = 0 := BracketedReal.le_antisymm
          (cut_le_zero_of_not_hasPositiveLowerBound h) (distanceData.nonnegative _ _)
        have he := hUnique m.1 hm.1.1 m.2 hm.1.2.1 ((distanceData.eq_zero_iff _ _).mp hz)
        have hFar := hm.1.2.2
        rw [he,(cutDistanceData.eq_zero_iff _ _).mpr rfl] at hFar
        exact (not_le_of_gt hε (ofBase_le_iff.mp hFar)).elim
    obtain ⟨r,hr,hrF⟩ := hPos
    obtain ⟨η,hη,hDouble⟩ := UniformSimpleApproximation.exists_rational_half hr
    refine ⟨η,hη,fun x hx y hy hNear => ?_⟩
    rcases cut_le_total_of_em em (cutDistanceData.dist (height x) (height y)) (q ε) with h | h
    · exact h
    · have hxy : (x,y) ∈ K := ⟨hx,hy,h⟩
      have hb : q r ≤ q η := (ofBase_le_of_lower hrF).trans ((hm.2 (x,y) hxy).trans hNear)
      have hb' := ofBase_le_iff.mp hb
      rw [← hDouble] at hb'
      exact (not_le_of_gt (lt_add_of_pos_right η hη) hb').elim
  · refine ⟨ε,hε,fun x hx y hy _ => ?_⟩
    rcases cut_le_total_of_em em (cutDistanceData.dist (height x) (height y)) (q ε) with h | h
    · exact h
    · exact (hK ⟨(x,y),hx,hy,h⟩).elim

end PhiMeans.ChoiceFree.CutEuclidean
