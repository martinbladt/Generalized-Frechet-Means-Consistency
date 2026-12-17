module
public import PHI1Paper.NormalAtlas
public import PHI1Paper.Native.ChoiceFreeRationalEnumeration
public import Lee.Constructive.ChoiceBoundary
public import Lee.Constructive.CountableCoding
@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1.Hausdorff
open Set BracketedReal ExtendedCutIntegral
open PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational

private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2500) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2500) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2500) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2500) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H

open PHI1ACFree PHI1Paper.Specialize
set_option maxHeartbeats 1300000
variable (em : ∀ P : Prop, P ∨ ¬P)
variable {X : Type} {d : DistanceData C X} {a b x y z w : X}

open CutEuclidean
variable {n : ℕ} {p : X} {f : Tangent n → X}

open SquareIndexing LengthConverse
open Lee.Constructive.ChoiceBoundary Lee.Constructive.CountableCoding
open PHI1Paper.FiniteCoordinateCompactness

def rationalVector (n : ℕ) (k : ℕ) : Tangent n :=
  fun i => ofBase (functionAt rationalAt n k i)

theorem rationalVector_dense (u : Tangent n) (ε : Q) (pε : 0<ε) :
    ∃ k, (euclid n).dist u (rationalVector n k) ≤ ofBase ε := by
  obtain ⟨δ,pδ,small⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance (n : C) pε
  have one (i : Fin n) : ∃ t : Q, cutAbs (u i-ofBase t) ≤ ofBase δ := by
    obtain ⟨a,b,l,h,g⟩ := (u i).bracket pδ
    refine ⟨a,(cutAbs_le_iff (positive_gap pδ).le).mpr ⟨?_,?_⟩⟩
    · calc
        _ ≤ ofBase b-ofBase a := BracketedReal.add_le_add (le_ofBase_of_not_lower h) (le_rfl : -ofBase a ≤ -ofBase a)
        _ = ofBase (b-a) := by rw [sub_eq_add_neg,sub_eq_add_neg,ofBase_add,ofBase_neg]
        _ ≤ _ := ofBase_le_iff.mpr g.le
    · exact (neg_nonpos.mpr (sub_nonneg.mpr (ofBase_le_of_lower l))).trans (positive_gap pδ).le
  obtain ⟨v,hv⟩ := exists_fin_witnesses (fun _ : Fin n => Q)
    (fun i t => cutAbs (u i-ofBase t) ≤ ofBase δ) one
  obtain ⟨k,hk⟩ := functionAt_surjective rationalAt_surjective n v
  refine ⟨k,?_⟩
  change norm (u-rationalVector n k)≤ofBase ε
  have h : ∀ i, cutAbs ((u-rationalVector n k) i) ≤ ofBase δ := by
    intro i
    change cutAbs (u i-ofBase (functionAt rationalAt n k i)) ≤ ofBase δ
    rw [hk]
    exact hv i
  calc
    _ ≤ n • ofBase δ := norm_le_nsmul_of_cutAbs_coordinate_le _ h
    _ = (n:C)*ofBase δ := nsmul_eq_mul _ _
    _ ≤ cutAbs (n:C)*ofBase δ := mul_le_mul_of_nonneg_right (le_cutAbs _) (positive_gap pδ).le
    _ ≤ ofBase ε := small

/-- Countably many possibly partial coordinate parametrizations. Only the
values of a total extension near the preimage of a given point are used. -/
def ChartCover (d : DistanceData C X) (F : ℕ → Tangent n → X) :=
  ∀ y, ∃ i u, F i u=y ∧ ∀ ε : Q, 0<ε → ∃ δ : Q, 0<δ ∧
    ∀ v, (euclid n).dist u v≤ofBase δ → d.dist y (F i v)≤ofBase ε

def chartSequence (F : ℕ → Tangent n → X) (k : ℕ) :=
  F (unpair k).1 (rationalVector n (unpair k).2)

theorem ChartCover.dense {F : ℕ → Tangent n → X} (h : ChartCover d F) :
    DenseTest d (range (chartSequence F)) := by
  intro y ε pε
  obtain ⟨i,u,_,m⟩ := h y
  obtain ⟨δ,pδ,g⟩ := m ε pε
  obtain ⟨k,hk⟩ := rationalVector_dense u δ pδ
  refine ⟨_,⟨pair i k,rfl⟩,?_⟩
  rw [chartSequence,unpair_pair]
  exact g _ hk

include em in
theorem NormalData.cover (h : NormalData d p f) (opp : LocalOpposites d)
    (div : Divisible d) : ChartCover d (fun _ => f) := by
  intro y
  obtain ⟨u,hu,_⟩ := h.reach em opp div y
  refine ⟨0,u,hu,?_⟩
  intro ε pε
  obtain ⟨r,L,pr,pl,g⟩ := h.regular u
  obtain ⟨t,pt,k⟩ := divide_pos em pl (positive_gap pε)
  obtain ⟨s,a,b⟩ := CutScalars.positive_lower_of_pos em pt
  refine ⟨min r s,lt_min pr a,?_⟩
  intro v e
  have m := g u v (((euclid n).eq_zero_iff u u).mpr rfl |>.trans_le (positive_gap pr).le)
    (e.trans (ofBase_le_iff.mpr (min_le_left _ _)))
  rw [←hu]
  exact (m.trans (mul_le_mul_of_nonneg_left
    (e.trans ((ofBase_le_iff.mpr (min_le_right _ _)).trans (ofBase_le_of_lower b))) pl.le)).trans_eq k

include em in
theorem growth_of_charts (d : DistanceData C X) (p : X) (h : Intrinsic d)
    (hu : ∀ R : C, ∃ x, R ≤ d.dist p x) (hc : CompactAt d p)
    {F : ℕ → Tangent n → X} (hcvr : ChartCover d F)
    (φ : C → C) (hφ : AdmissibleLoss φ) :
    letI : MeasurableSpace X := cutBorelSpace d
    (∀ μ : CutMeasure X, μ.total = 1 → FiniteSomewhere μ d φ → ∀ x, FiniteAt μ d φ x) →
      FiniteGrowthLoss φ :=
  lemFinite_converse_dense_length em d p h hu hc _ hcvr.dense φ hφ

include em in
theorem growth_of_normal_atlas (d : DistanceData C X) (p : X) (h : Intrinsic d)
    (hu : ∀ R : C, ∃ x, R ≤ d.dist p x) (proper : BallCompact d)
    (a : NormalAtlas d n) (φ : C → C) (hφ : AdmissibleLoss φ) :
    letI : MeasurableSpace X := cutBorelSpace d
    (∀ μ : CutMeasure X, μ.total = 1 → FiniteSomewhere μ d φ → ∀ x, FiniteAt μ d φ x) →
      FiniteGrowthLoss φ := by
  obtain ⟨_,g,_⟩ := a p
  have s := ConstructiveRational.zero_lt_fraction_one
  have hc : CompactAt d p :=
    ⟨_,proper p _ (positive_gap s).le,1,s,fun _ e => e⟩
  exact growth_of_charts em d p h hu hc
    (g.cover em (opposites_of_atlas em a) (divide_chord em proper h)) φ hφ

end PhiMeans.ChoiceFree.PHI1.Hausdorff
