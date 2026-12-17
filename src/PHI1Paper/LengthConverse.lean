module

public import PHI1Paper.IntegralDomination
public import PHI1Paper.ScalarIntermediateValue

@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral
open PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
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

namespace LengthConverse
open IntegralDomination
variable {X : Type u}

/-- A finite subdivision of [a,b] with polygonal length L.
The join constructor allows any finite sequence of ordered break points. -/
inductive Polygon (d : DistanceData C X) (γ : C → X) : C → C → C → Prop where
  | chord {a b} : a ≤ b → Polygon d γ a b (d.dist (γ a) (γ b))
  | join {a b c l m} : Polygon d γ a b l → Polygon d γ b c m → Polygon d γ a c (l+m)

/-- The metric is intrinsic. For any positive rational tolerance there is
a continuous path whose every inscribed polygon meets the length bound. -/
def Intrinsic (d : DistanceData C X) : Prop :=
  ∀ x y : X, ∀ ε : Q, 0 < ε → ∃ γ : C → X, γ 0 = x ∧ γ 1 = y ∧
    (∀ r, 0 ≤ r → r ≤ 1 → ∀ η : Q, 0 < η → ∃ δ : Q, 0 < δ ∧
      ∀ t, 0 ≤ t → t ≤ 1 → cutDistanceData.dist r t ≤ q δ → d.dist (γ r) (γ t) ≤ q η) ∧
    (∀ L, Polygon d γ 0 1 L → L ≤ d.dist x y + q ε)

def CompactAt (d : DistanceData C X) (p : X) : Prop :=
  ∃ K : Set X, HasFiniteCutOpenSubcovers.{u,u} d K ∧
    ∃ r : Q, 0 < r ∧ ∀ z, d.dist p z ≤ q r → z ∈ K

def DenseTest (d : DistanceData C X) (T : Set X) : Prop :=
  ∀ y : X, ∀ ε : Q, 0 < ε → ∃ a ∈ T, d.dist y a ≤ q ε

/-- Split a near-minimal curve at the prescribed radius. -/
theorem split (em : ∀ P : Prop, P ∨ ¬ P) {d : DistanceData C X} (h : Intrinsic d)
    (p x : X) (a : C) (ha : 0 ≤ a) (hax : a ≤ d.dist p x) (ε : Q) (he : 0 < ε) :
    ∃ z, d.dist p z = a ∧ a + d.dist z x ≤ d.dist p x + q ε := by
  obtain ⟨γ,h0,h1,hcont,hlen⟩ := h p x ε he
  let g (r : C) := d.dist p (γ r)
  have hg0 : g 0 ≤ a := by
    unfold g
    rw [h0,(d.eq_zero_iff _ _).mpr rfl]
    exact ha
  have hg1 : a ≤ g 1 := by unfold g; rw [h1]; exact hax
  have hp : (0 : C) ≤ 1 := ofBase_le_iff.mpr (by decide : (0 : Q) ≤ 1)
  obtain ⟨r,hr,hr',heq⟩ := cutScalar_intermediateValue_of_localModulus em g 0 1 a hp hg0 hg1 (by
    intro r hr hr' η hη
    obtain ⟨δ,hδ,hmod⟩ := hcont r hr hr' η hη
    refine ⟨δ,hδ,fun t ht ht' hd => ?_⟩
    have hrt := hmod t ht ht' hd
    apply (cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hη.le)).mpr
    exact ⟨(d.triangle p (γ t) (γ r)).trans
      (BracketedReal.add_le_add le_rfl ((d.symmetric _ _).trans_le hrt)),
      (d.triangle p (γ r) (γ t)).trans (BracketedReal.add_le_add le_rfl hrt)⟩)
  refine ⟨γ r,heq,?_⟩
  have hpoly := hlen _ (.join (.chord hr) (.chord hr'))
  change d.dist p (γ r) = a at heq
  rwa [h0,h1,heq] at hpoly

private theorem finite_bound (L : List X) (F : X → X → C) (T : Set X) (f : X → C)
    (hn : ∀ y a, 0 ≤ F y a)
    (each : ∀ y, ∃ K : C, 0 ≤ K ∧ ∀ a ∈ T, f a ≤ K * F y a) :
    ∃ K : C, 0 ≤ K ∧ ∀ y ∈ L, ∀ a ∈ T, f a ≤ K * F y a := by
  induction L with
  | nil => exact ⟨0,le_rfl,fun _ h => (List.not_mem_nil h).elim⟩
  | cons y L ih =>
    obtain ⟨A,hA,ha⟩ := each y
    obtain ⟨B,hB,hb⟩ := ih
    refine ⟨A+B,BracketedReal.add_nonneg hA hB,fun z hz a hat => ?_⟩
    rcases List.mem_cons.mp hz with rfl|hz
    · exact (ha a hat).trans (cut_mul_le_mul_right (le_add_of_nonneg_right hB) (hn _ _))
    · exact (hb z hz a hat).trans (cut_mul_le_mul_right (le_add_of_nonneg_left hA) (hn _ _))

/-- A finite family of centers works simultaneously at all sufficiently
large real radii. The net, path points and test point are used in Prop. -/
theorem finite_centers (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X) (p : X)
    (h : Intrinsic d) (hu : ∀ R : C, ∃ x, R ≤ d.dist p x) (hc : CompactAt d p)
    (T : Set X) (hd : DenseTest d T) :
    ∃ s R : C, HasPositiveLowerBound s ∧ 0 ≤ R ∧ ∃ L : List X, ∀ t, R ≤ t →
      ∃ z ∈ L, ∃ a ∈ T, t+s ≤ d.dist p a ∧ d.dist z a ≤ t := by
  obtain ⟨K,hK,r,hr,hball⟩ := hc
  obtain ⟨v,hv,hvr⟩ := UniformSimpleApproximation.exists_rational_half hr
  obtain ⟨s,hs,hsv⟩ := UniformSimpleApproximation.exists_rational_half hv
  obtain ⟨e,he,hes⟩ := UniformSimpleApproximation.exists_rational_half hs
  have es : q e + q e = q s := by rw [← ofBase_add,hes]
  have es' : q e ≤ q s := (le_add_of_nonneg_right (ofBase_le_iff.mpr he.le)).trans_eq es
  have sr : q r = (q s + q s) + (q s + q s) := by rw [← ofBase_add,hsv,← ofBase_add,hvr]
  obtain ⟨L,hL⟩ := hK X (fun y => cutRationalOpenBall d y e)
    (fun y => isCutOpenIn_cutRationalOpenBall d K y e)
    (fun y _ => ⟨y,0,he,le_of_eq ((d.eq_zero_iff y y).mpr rfl)⟩)
  have hs0 : 0 ≤ q s := ofBase_le_iff.mpr hs.le
  have hr0 : 0 ≤ q r := ofBase_le_iff.mpr hr.le
  refine ⟨q s,q r,ofBase_hasPositiveLowerBound hs,hr0,L,fun t ht => ?_⟩
  have hrt := ht.trans (le_add_of_nonneg_right (BracketedReal.add_nonneg hs0 hs0))
  obtain ⟨x,hx⟩ := hu (t + (q s + q s))
  obtain ⟨y,hy,_⟩ := split em h p x _ (hr0.trans hrt) hx s hs
  obtain ⟨w,hw,hw'⟩ := split em h p y _ hr0 (hrt.trans_eq hy.symm) s hs
  obtain ⟨z,hz,δ,hδ,hzw⟩ := hL w (hball w (le_of_eq hw))
  obtain ⟨a,ha,hya⟩ := hd y e he
  have hz' : d.dist z w ≤ q e := hzw.trans (ofBase_le_iff.mpr hδ.le)
  refine ⟨z,hz,a,ha,?_,?_⟩
  · apply le_of_add_le_add_right (a := q s)
    calc
      _ = d.dist p y := by rw [hy]; ring
      _ ≤ d.dist p a + d.dist a y := d.triangle _ _ _
      _ ≤ _ := BracketedReal.add_le_add le_rfl ((d.symmetric _ _).trans_le (hya.trans es'))
  · rw [hy,sr] at hw'
    have short : d.dist w y + q s ≤ t := by
      have hh := BracketedReal.add_le_add hw' (le_rfl : -(q s + (q s+q s)) ≤ -(q s + (q s+q s)))
      exact (show d.dist w y + q s = _ from (by
        exact (show d.dist w y + q s = ((q s+q s)+(q s+q s)+d.dist w y) +
          -(q s+(q s+q s)) by ring))).trans_le (hh.trans_eq (by ring))
    calc
      _ ≤ d.dist z w + d.dist w a := d.triangle _ _ _
      _ ≤ q e + (d.dist w y + q e) := BracketedReal.add_le_add hz'
        ((d.triangle w y a).trans (BracketedReal.add_le_add le_rfl hya))
      _ = d.dist w y + q s := by rw [← es]; ring
      _ ≤ _ := short

/-- Only compactness at a single point is used. In particular completeness,
global properness and the existence of minimizing geodesics are unnecessary. -/
theorem growth (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X) (p : X)
    (h : Intrinsic d) (hu : ∀ R : C, ∃ x, R ≤ d.dist p x) (hc : CompactAt d p)
    (T : Set X) (hd : DenseTest d T) (tests : Tests T)
    (φ : C → C) (hφ : AdmissibleLoss φ) :
    letI : MeasurableSpace X := cutBorelSpace d
    (∀ μ : CutMeasure X, μ.total = 1 → FiniteSomewhere μ d φ → ∀ x, FiniteAt μ d φ x) →
      FiniteGrowthLoss φ := by
  letI : MeasurableSpace X := cutBorelSpace d
  intro transfer
  obtain ⟨s,R,hs,hR,L,centers⟩ := finite_centers em d p h hu hc T hd
  let F (y a : X) := φ (d.dist y a)
  have nn (y a : X) : 0 ≤ F y a := hφ.nonnegative _ (d.nonnegative _ _)
  have one : (0 : C) ≤ 1 := ofBase_le_iff.mpr (by decide : (0 : Q) ≤ 1)
  have each (y : X) : ∃ K : C, 0 ≤ K ∧ ∀ a ∈ T, F p a ≤ K * (1 + F y a) := by
    have hy : F y y = 0 := by unfold F; rw [(d.eq_zero_iff _ _).mpr rfl,hφ.zero]
    exact IntegralDomination.bound em (cutBorel_measurable_singleton d em) T tests
      (F p) (F y) (nn p) (nn y) y hy (fun μ hm hg => transfer μ hm ⟨y,hg⟩ p)
  obtain ⟨K,hK,hL⟩ := finite_bound L (fun y a => 1+F y a) T (F p)
    (fun y a => BracketedReal.add_nonneg one (nn y a)) each
  have hpos : HasPositiveLowerBound (φ s) := by
    have hp := hφ.strictlyIncreasing 0 s le_rfl (by rwa [sub_zero])
    rwa [hφ.zero,sub_zero] at hp
  let B := K + φ (R+s)
  have hr := hφ.nonnegative _ (BracketedReal.add_nonneg hR hs.nonneg)
  have hB : 0 ≤ B := BracketedReal.add_nonneg hK hr
  have aff (t : C) (ht : 0 ≤ t) : φ (t+s) ≤ K*φ t + B := by
    have ht' := BracketedReal.add_nonneg ht hs.nonneg
    rcases cut_le_total_of_em em t R with small|large
    · exact (hφ.monotone em _ _ ht' (BracketedReal.add_le_add small le_rfl)).trans
        ((le_add_of_nonneg_left hK).trans (le_add_of_nonneg_left (mul_nonneg hK (hφ.nonnegative t ht))))
    obtain ⟨z,hz,a,ha,hp,hza⟩ := centers t large
    calc
      _ ≤ F p a := hφ.monotone em _ _ ht' hp
      _ ≤ K*(1+F z a) := hL z hz a ha
      _ ≤ K*(1+φ t) := cut_mul_le_mul_left
        (BracketedReal.add_le_add le_rfl (hφ.monotone em _ _ (d.nonnegative _ _) hza)) hK
      _ = K*φ t + K := by ring
      _ ≤ _ := BracketedReal.add_le_add le_rfl (le_add_of_nonneg_right hr)
  let b := cutRatio B (φ s) hpos
  have canc : b * φ s = B := cutRatio_mul_cancel _ _ _
  have hb : 0 ≤ b := by
    apply le_of_cut_mul_le_mul_right hpos
    rw [zero_mul,canc]
    exact hB
  let A := 1+(K+b)
  have a1 : 1 ≤ A := le_add_of_nonneg_right (BracketedReal.add_nonneg hK hb)
  have ak : K ≤ A := (le_add_of_nonneg_right hb).trans (le_add_of_nonneg_left one)
  have ab : b ≤ A := (le_add_of_nonneg_left hK).trans (le_add_of_nonneg_left one)
  refine ⟨hφ,HasFiniteCutStepGrowth.changeStep hφ.nonnegative (hφ.monotone em)
    hs one hφ.positiveAtOne ⟨A,a1,fun t ht => ?_⟩⟩
  rw [mul_add]
  apply (aff t ht).trans
  exact BracketedReal.add_le_add (cut_mul_le_mul_right ak (hφ.nonnegative t ht))
    (canc.symm.trans_le (cut_mul_le_mul_right ab hpos.nonneg))

end LengthConverse

open IntegralDomination LengthConverse
variable {X : Type u}

/-- Strict version for an actual countable dense sequence, with no
countable-choice premise. -/
theorem lemFinite_converse_dense_length (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (p : X) (h : Intrinsic d)
    (hu : ∀ R : C, ∃ x, R ≤ d.dist p x) (hc : CompactAt d p)
    (a : ℕ → X) (hd : DenseTest d (range a)) (φ : C → C) (hφ : AdmissibleLoss φ) :
    letI : MeasurableSpace X := cutBorelSpace d
    (∀ μ : CutMeasure X, μ.total = 1 → FiniteSomewhere μ d φ → ∀ x, FiniteAt μ d φ x) →
      FiniteGrowthLoss φ :=
  LengthConverse.growth em d p h hu hc (range a) hd (tests_range em a) φ hφ

/-- The geometric clause of lemFinite with the explicitly stated
countable choice, restricted to sequences of sets of points of X. -/
theorem lemFinite_converse_length_of_pointCC (em : ∀ P : Prop, P ∨ ¬ P)
    (cc : PointCC X) (d : DistanceData C X) (p : X) (h : Intrinsic d)
    (hu : ∀ R : C, ∃ x, R ≤ d.dist p x) (hc : CompactAt d p)
    (φ : C → C) (hφ : AdmissibleLoss φ) :
    letI : MeasurableSpace X := cutBorelSpace d
    (∀ μ : CutMeasure X, μ.total = 1 → FiniteSomewhere μ d φ → ∀ x, FiniteAt μ d φ x) →
      FiniteGrowthLoss φ := by
  apply LengthConverse.growth em d p h hu hc univ _ (tests_univ cc) φ hφ
  intro y ε he
  exact ⟨y,trivial,((d.eq_zero_iff _ _).mpr rfl).trans_le (ofBase_le_iff.mpr he.le)⟩

end PhiMeans.ChoiceFree.PHI1
