module
public import PHI1Paper.OpenDomination
@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1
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

namespace Spread
open PHI1Paper.CutUniqueValue
open PHI1ACFree
set_option maxHeartbeats 2000000
variable (em : ∀ P : Prop, P ∨ ¬P)
variable {X : Type} {d : DistanceData C X}
open Hausdorff PHI1Paper.Specialize

open LengthConverse
variable {p : X} {T : Set X}

/-- A bounded additive gap in the set of realized radii suffices. -/
def RadialNet (d : DistanceData C X) (p : X) (T : Set X) (r : C) :=
  ∀ t : C, 0≤t → ∃ x∈T, t≤d.dist p x ∧ d.dist p x≤t+r

def Room (d : DistanceData C X) (p : X) (r : C) :=
  ∃ K : Set X, HasFiniteCutOpenSubcovers.{0,0} d K ∧
    ∀ x, d.dist p x≤(r+r)+(r+r) → x∈K

include em in
theorem loss_scalar (d : DistanceData C X) (p : X) {φ : C → C} (h : AdmissibleLoss φ) :
    Scalar d (fun x => φ (d.dist p x)) := by
  intro x ε t
  obtain ⟨r,b,g⟩ := h.localModulus em (d.dist p x) (d.nonnegative _ _) t
  exact (localAt x d.dist).imp (distance_scalar d p x r b)
    (fun y a => g _ (d.nonnegative _ _) a)

include em in
theorem centers (length : Intrinsic d) {s : Q} (hs : 0<s)
    (hc : Room d p (ofBase s)) (net : RadialNet d p T (ofBase s)) :
    ∃ r R : C, HasPositiveLowerBound r ∧ 0≤R ∧ ∃ L : List X, ∀ t, R≤t →
      ∃ z ∈ L, ∃ a∈T, t+r≤d.dist p a ∧ d.dist z a≤t := by
  obtain ⟨K,hK,hball⟩ := hc
  let r : C := ofBase s
  let R := (r+r)+(r+r)
  have f : 0≤r := ofBase_le_iff.mpr hs.le
  have g : 0≤R := BracketedReal.add_nonneg (BracketedReal.add_nonneg f f) (BracketedReal.add_nonneg f f)
  obtain ⟨L,hL⟩ := hK X (fun y => cutRationalOpenBall d y s)
    (fun y => isCutOpenIn_cutRationalOpenBall d K y s)
    (fun y _ => ⟨y,0,hs,le_of_eq ((d.eq_zero_iff y y).mpr rfl)⟩)
  refine ⟨r,R,ofBase_hasPositiveLowerBound hs,g,L,?_⟩
  intro t ht
  have u := ht.trans (le_add_of_nonneg_right f)
  obtain ⟨a,ma,v,b⟩ := net (t+r) (g.trans u)
  obtain ⟨w,e,j⟩ := LengthConverse.split em length p a R g (u.trans v) s hs
  obtain ⟨z,m,δ,pr,l⟩ := hL w (hball w e.le)
  have ez : d.dist z w≤r := l.trans (ofBase_le_iff.mpr pr.le)
  refine ⟨z,m,a,ma,v,?_⟩
  apply (d.triangle z w a).trans
  apply (BracketedReal.add_le_add ez le_rfl).trans
  apply le_of_add_le_add_left (a:=r+(r+r))
  calc
    _ = R+d.dist w a := by unfold R;ring
    _ ≤ d.dist p a+r := j
    _ ≤ t+r+r+r := BracketedReal.add_le_add b le_rfl
    _ = _ := by ring

theorem aggregate (L : List X) (F : X → X → C) (T : Set X) (f : X → C)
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


include em in
theorem growth (length : Intrinsic d) {s : Q} (hs : 0<s)
    (hc : Room d p (ofBase s)) (net : RadialNet d p T (ofBase s)) (charge : Charges d T)
    (φ : C → C) (hφ : AdmissibleLoss φ) :
    letI : MeasurableSpace X := cutBorelSpace d
    (∀ μ : CutMeasure X, μ.total = 1 → FiniteSomewhere μ d φ → ∀ x, FiniteAt μ d φ x) →
      FiniteGrowthLoss φ := by
  letI : MeasurableSpace X := cutBorelSpace d
  intro transfer
  obtain ⟨s,R,hs,hR,L,centers⟩ := centers em length hs hc net
  let F (y a : X) := φ (d.dist y a)
  have nn (y a : X) := hφ.nonnegative _ (d.nonnegative y a)
  have one : (0 : C) ≤ 1 := cutScaleBalance_onePositive.nonneg
  have each (y : X) : ∃ K : C, 0 ≤ K ∧ ∀ a ∈ T, F p a ≤ K * (1 + F y a) := by
    have hy : F y y = 0 := by unfold F; rw [(d.eq_zero_iff _ _).mpr rfl,hφ.zero]
    exact domination em charge (loss_scalar em d p hφ) (loss_scalar em d y hφ)
      (nn p) (nn y) y hy (fun μ hm hg => transfer μ hm ⟨y,hg⟩ p)
  obtain ⟨K,hK,hL⟩ := aggregate L (fun y a => 1+F y a) T (F p)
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


include em in
theorem support_charges (d : DistanceData C X) :
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ ν : CutMeasure X, Charges d (cutMeasureSupport d ν) := by
  letI : MeasurableSpace X := cutBorelSpace d
  intro ν E e hit
  refine ⟨ν,?_⟩
  intro n
  obtain ⟨x,p,m⟩ := hit n
  exact cutMeasureSupport_open_mass_positive d ν em p _ (e n) m

include em in
theorem growth_from_radial_support (proper : BallCompact d) (length : Intrinsic d)
    (p : X) (φ : C → C) (hφ : AdmissibleLoss φ) :
    letI : MeasurableSpace X := cutBorelSpace d
    (∃ ν : CutMeasure X, ∃ r : C, RadialNet d p (cutMeasureSupport d ν) r) →
    (∀ μ : CutMeasure X, μ.total=1 → FiniteSomewhere μ d φ → ∀ x, FiniteAt μ d φ x) →
    FiniteGrowthLoss φ := by
  letI : MeasurableSpace X := cutBorelSpace d
  rintro ⟨ν,r,g⟩
  obtain ⟨s,hs,l⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge r
  have f : 0≤(ofBase s:C) := ofBase_le_iff.mpr hs.le
  have a := BracketedReal.add_nonneg f f
  refine growth em length hs (p:=p) ⟨_,proper p _ (BracketedReal.add_nonneg a a),fun _ h => h⟩
    ?_ (support_charges em d ν) φ hφ
  intro t ht
  obtain ⟨x,m,u,v⟩ := g t ht
  exact ⟨x,m,u,v.trans (BracketedReal.add_le_add le_rfl l)⟩

include em in
theorem growth_from_full_support (length : Intrinsic d) (hu : ∀ R, ∃ y, R≤d.dist p y)
    (loc : CompactAt d p) (φ : C → C) (hφ : AdmissibleLoss φ) :
    letI : MeasurableSpace X := cutBorelSpace d
    (∃ ν : CutMeasure X, ∀ x, x∈cutMeasureSupport d ν) →
    (∀ μ : CutMeasure X, μ.total=1 → FiniteSomewhere μ d φ → ∀ x, FiniteAt μ d φ x) →
    FiniteGrowthLoss φ := by
  letI : MeasurableSpace X := cutBorelSpace d
  rintro ⟨ν,full⟩
  obtain ⟨K,k,r,hr,h⟩ := loc
  obtain ⟨u,b,e⟩ := UniformSimpleApproximation.exists_rational_half hr
  obtain ⟨s,l,f⟩ := UniformSimpleApproximation.exists_rational_half b
  have m : Room d p (ofBase s) := by
    refine ⟨K,k,fun x a => h x ?_⟩
    rw [←ofBase_add,f,←ofBase_add,e] at a
    exact a
  refine growth em length l m ?_ (support_charges em d ν) φ hφ
  intro t pt
  obtain ⟨x,u⟩ := hu t
  obtain ⟨y,g,_⟩ := LengthConverse.split em length p x t pt u s l
  exact ⟨y,full y,g.ge,g.le.trans (le_add_of_nonneg_right (ofBase_le_iff.mpr l.le))⟩

end Spread

end PhiMeans.ChoiceFree.PHI1
