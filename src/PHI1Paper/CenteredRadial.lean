module

public import PHI1Paper.CenteredUniform
public import PHI1Paper.LossFamilyTopology
public import PHI1Paper.ArticleSamplingCore
public import PHI1Paper.CenteredScalar
public import PHI1Paper.BorelDistanceTools

@[expose] public section

/-! Native increment envelopes and compact-uniform centered radial laws.
Source candidate: kernel and strict transitive replay required. -/
namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance (priority := 2000) : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2000) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H

private theorem one_pos : HasPositiveLowerBound (1 : C) :=
  ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one

private theorem nat_nonneg (n : ℕ) : (0 : C) ≤ q (n : Q) := by
  apply ofBase_le_iff.mpr
  induction n with
  | zero => rw [Nat.cast_zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    exact _root_.add_nonneg ih ConstructiveRational.zero_lt_fraction_one.le

/-- Compact-open compactness gives actual finite loss nets on every
bounded interval, without a common global dominating loss. -/
theorem centered_lossNet (Ψ : Set (C → C)) (hCompact : HasLossOpenSubcovers.{u} Ψ)
    (B : C) (hB : 0 ≤ B) {ε : Q} (hε : 0 < ε) :
    ∃ L : List Ψ, ∀ φ : Ψ, ∃ t ∈ L, LossWindowClose φ.val t.val B ε := by
  let U (t : ULift.{u} Ψ) : Set (C → C) :=
    {φ | ∃ b : Q, b < ε ∧ LossWindowClose φ t.down.val B b}
  have hOpen (t : ULift.{u} Ψ) : IsLossWindowOpenIn Ψ (U t) := by
    intro φ hφ hf
    obtain ⟨b,hb,hNear⟩ := hf
    obtain ⟨δ,hδ,hδb⟩ := exists_between (sub_pos.mpr hb)
    refine ⟨B,hB,δ,hδ,fun θ hθ hθφ => ⟨δ+b,lt_sub_iff_add_lt.mp hδb,?_⟩⟩
    intro r hr hrB
    calc
      _ ≤ cutDistanceData.dist (θ r) (φ r)+cutDistanceData.dist (φ r) (t.down.val r) :=
        cutDistanceData.triangle _ _ _
      _ ≤ q δ+q b := BracketedReal.add_le_add (hθφ r hr hrB) (hNear r hr hrB)
      _ = q (δ+b) := (ofBase_add _ _).symm
  have hCover : ∀ φ ∈ Ψ, ∃ t, φ ∈ U t := by
    intro φ hφ
    refine ⟨⟨⟨φ,hφ⟩⟩,0,hε,fun r _ _ => ?_⟩
    rw [(cutDistanceData.eq_zero_iff _ _).mpr rfl]
    exact le_rfl
  obtain ⟨L,hL⟩ := hCompact _ U hOpen hCover
  refine ⟨L.map ULift.down,fun φ => ?_⟩
  obtain ⟨t,ht,b,hb,hNear⟩ := hL φ.val φ.property
  exact ⟨t.down,List.mem_map.mpr ⟨t,ht,rfl⟩,
    fun r hr hrB => (hNear r hr hrB).trans (ofBase_le_iff.mpr hb.le)⟩

private theorem finite_upper {J : Type*} (L : List J) (f : J → C) :
    ∃ B : C, 0 ≤ B ∧ ∀ j ∈ L, f j ≤ B := by
  induction L with
  | nil => exact ⟨0,le_rfl,fun _ h => (List.not_mem_nil h).elim⟩
  | cons j L ih =>
    obtain ⟨B,hB,hL⟩ := ih
    refine ⟨B+cutAbs (f j),_root_.add_nonneg hB (cutAbs_nonneg _),fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact (le_cutAbs _).trans (le_add_of_nonneg_left hB)
    · exact (hL i hi).trans (le_add_of_nonneg_right (cutAbs_nonneg _))

/-- In particular, evaluations have a common finite upper bound at every
nonnegative radius. This proves boundedness of the increment suprema. -/
theorem compactLoss_evaluation_bound (Ψ : Set (C → C))
    (hCompact : HasLossOpenSubcovers.{u} Ψ) (B : C) (hB : 0 ≤ B) :
    ∃ M : C, 0 ≤ M ∧ ∀ φ : Ψ, φ.val B ≤ M := by
  obtain ⟨L,hL⟩ := centered_lossNet Ψ hCompact B hB ConstructiveRational.zero_lt_fraction_one
  obtain ⟨M,hM,hML⟩ := finite_upper L (fun t => t.val B)
  refine ⟨M+1,_root_.add_nonneg hM one_pos.nonneg,fun φ => ?_⟩
  obtain ⟨t,ht,hClose⟩ := hL φ
  exact (((cutDistanceData_dist_le_iff one_pos.nonneg).mp (hClose B hB le_rfl)).1).trans
    (BracketedReal.add_le_add (hML t ht) le_rfl)

/-- The manuscript increment envelope is an actual supremum, not a
supplied upper bound. The parameter r is restricted to the nonnegative ray. -/
def centeredEnvelope (em : ∀ P : Prop, P ∨ ¬ P) (Ψ : Set (C → C))
    (hNonempty : Ψ.Nonempty) (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ)
    (hCompact : HasLossOpenSubcovers.{u} Ψ)
    (R r : C) (hR : 0 ≤ R) (hr : 0 ≤ r) : C :=
  cutSupOfBoundedEM em (fun v => ∃ φ ∈ Ψ, v = φ (r+R)-φ r)
    (by obtain ⟨φ,hφ⟩ := hNonempty; exact ⟨_,φ,hφ,rfl⟩)
    (by
      obtain ⟨M,_,hM⟩ := compactLoss_evaluation_bound Ψ hCompact (r+R) (_root_.add_nonneg hr hR)
      refine ⟨M,?_⟩
      rintro v ⟨φ,hφ,rfl⟩
      exact (sub_le_self _ ((hΨ φ hφ).nonnegative _ hr)).trans (hM ⟨φ,hφ⟩))

theorem centeredEnvelope_spec (em : ∀ P : Prop, P ∨ ¬ P) (Ψ : Set (C → C))
    (hNonempty : Ψ.Nonempty) (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ)
    (hCompact : HasLossOpenSubcovers.{u} Ψ) (R r : C) (hR : 0 ≤ R) (hr : 0 ≤ r) :
    let H := centeredEnvelope em Ψ hNonempty hΨ hCompact R r hR hr
    (∀ φ ∈ Ψ, φ (r+R)-φ r ≤ H) ∧
      ∀ M, (∀ φ ∈ Ψ, φ (r+R)-φ r ≤ M) → H ≤ M := by
  unfold centeredEnvelope
  have h := cutSupOfBoundedEM_spec em (fun v => ∃ φ ∈ Ψ, v = φ (r+R)-φ r)
    (by obtain ⟨φ,hφ⟩ := hNonempty; exact ⟨_,φ,hφ,rfl⟩)
    (by
      obtain ⟨M,_,hM⟩ := compactLoss_evaluation_bound Ψ hCompact (r+R) (_root_.add_nonneg hr hR)
      refine ⟨M,?_⟩
      rintro v ⟨φ,hφ,rfl⟩
      exact (sub_le_self _ ((hΨ φ hφ).nonnegative _ hr)).trans (hM ⟨φ,hφ⟩))
  exact ⟨fun φ hφ => h.1 _ ⟨φ,hφ,rfl⟩,fun M hM => h.2 M (by
    rintro v ⟨φ,hφ,rfl⟩; exact hM φ hφ)⟩

theorem centeredEnvelope_nonnegative (em : ∀ P : Prop, P ∨ ¬ P) (Ψ : Set (C → C))
    (hNonempty : Ψ.Nonempty) (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ)
    (hCompact : HasLossOpenSubcovers.{u} Ψ) (R r : C) (hR : 0 ≤ R) (hr : 0 ≤ r) :
    0 ≤ centeredEnvelope em Ψ hNonempty hΨ hCompact R r hR hr := by
  obtain ⟨φ,hφ⟩ := hNonempty
  exact (sub_nonneg.mpr ((hΨ φ hφ).monotone em _ _ hr (le_add_of_nonneg_right hR))).trans
    ((centeredEnvelope_spec em Ψ ⟨φ,hφ⟩ hΨ hCompact R r hR hr).1 φ hφ)

variable {X : Type u}

/-- The centered radial integrand, defined even when the ordinary loss
integrals are infinite. -/
def centeredIntegrand (d : DistanceData C X) (φ : C → C) (z x y : X) : C :=
  φ (d.dist x y)-φ (d.dist z y)

/-- The triangle inequality and convex midpoint bound give the exact
absolute increment estimate. No derivative or finite growth is needed. -/
theorem centeredIntegrand_abs_le_increment (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {φ : C → C} (hφ : AdmissibleLoss φ) (z x y : X)
    {R : C} (hR : 0 ≤ R) (hx : d.dist z x ≤ R) :
    cutAbs (centeredIntegrand d φ z x y) ≤ φ (d.dist z y+R)-φ (d.dist z y) := by
  let r := d.dist z y
  let t := d.dist x y
  have hr : 0 ≤ r := d.nonnegative _ _
  have ht : 0 ≤ t := d.nonnegative _ _
  have htr : t ≤ r+R := calc
    _ ≤ d.dist x z+d.dist z y := d.triangle _ _ _
    _ = r+d.dist z x := by rw [d.symmetric x z]; abel
    _ ≤ r+R := BracketedReal.add_le_add le_rfl hx
  have hrt : r ≤ t+R := calc
    _ ≤ d.dist z x+d.dist x y := d.triangle _ _ _
    _ = t+d.dist z x := by abel
    _ ≤ t+R := BracketedReal.add_le_add le_rfl hx
  have hInc : 0 ≤ φ (r+R)-φ r := sub_nonneg.mpr
    (hφ.monotone em _ _ hr (le_add_of_nonneg_right hR))
  apply (cutAbs_le_iff hInc).mpr
  constructor
  · exact sub_le_sub_right (hφ.monotone em _ _ ht htr) _
  · have hmid := cutLoss_midpoint_triangle_bound hφ.convex (hφ.monotone em)
      (_root_.add_nonneg hr hr) ht (_root_.add_nonneg hr hR)
      (show r+r ≤ t+(r+R) from (BracketedReal.add_le_add hrt (le_rfl : r ≤ r)).trans_eq (by ring))
    have he : cutPopulationHalf (r+r) = r := by
      calc
        cutPopulationHalf (r+r) = cutPopulationHalf r+cutPopulationHalf r := by
          unfold cutPopulationHalf
          rw [mul_add]
        _ = r := cutPopulationHalf_add_self r
    rw [he] at hmid
    change -(φ t-φ r) ≤ φ (r+R)-φ r
    calc
      _ = (φ r+φ r)-(φ t+φ r) := by ring
      _ ≤ (φ t+φ (r+R))-(φ t+φ r) := sub_le_sub_right hmid _
      _ = _ := by ring

/-- Global negative-part control by the unit increment, the key to
localization at the weaker centered moment. -/
theorem centeredIntegrand_lower_unit (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {φ : C → C} (hφ : AdmissibleLoss φ) (z x y : X) :
    -(d.dist x z*(φ (d.dist z y+1)-φ (d.dist z y))) ≤ centeredIntegrand d φ z x y := by
  apply cutLoss_increment_lower_of_triangle hφ.convex (hφ.monotone em)
    (d.nonnegative z y) (d.nonnegative x y) (d.nonnegative x z)
  exact (d.triangle z x y).trans_eq (by rw [d.symmetric z x]; abel)

/-- Translation of the difference does not change scalar distances;
subtraction of two pairs costs at most the sum of their errors. -/
theorem centered_dist_sub_le (a b c e : C) :
    cutDistanceData.dist (a-b) (c-e) ≤ cutDistanceData.dist a c+cutDistanceData.dist b e := by
  change cutAbs ((a-b)-(c-e)) ≤ cutAbs (a-c)+cutAbs (b-e)
  rw [show (a-b)-(c-e) = (a-c)+(-(b-e)) by ring]
  exact (cutAbs_add_le _ _).trans_eq (by rw [cutAbs_neg])

private theorem radial_contracts (d : DistanceData C X) (x t y : X) :
    cutDistanceData.dist (d.dist x y) (d.dist t y) ≤ d.dist x t := by
  apply (cutDistanceData_dist_le_iff (d.nonnegative x t)).mpr
  constructor
  · exact (d.triangle x t y).trans_eq (by abel)
  · exact (d.triangle t x y).trans_eq (by rw [d.symmetric t x]; abel)

/-- Actual joint nets for centered increments on bounded distance cores.
The envelope need not grow at infinity: the compact loss window, not the
size of the increment envelope, bounds the loss arguments. -/
theorem centered_radial_localNets (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (Ψ : Set (C → C)) (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ)
    (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X) (R : C) (hR : 0 ≤ R)
    {K : Set X} (hK : ∀ x ∈ K, d.dist z x ≤ R)
    (hNet : ∀ b : Q, 0 < b → ∃ L : List K, ∀ x ∈ K, ∃ t ∈ L, d.dist x t.val ≤ q b) :
    ∀ k : ℕ, ∀ b : Q, 0 < b → ∃ L : List (Ψ × K), ∀ p : Ψ × K, ∃ t ∈ L,
      ∀ y ∈ cutIntegerClosedBall d z k,
        cutDistanceData.dist (centeredIntegrand d p.1.val z p.2.val y)
          (centeredIntegrand d t.1.val z t.2.val y) ≤ q b := by
  intro k b hb
  let B := q ((k+1 : ℕ) : Q)+R
  have hB : 0 ≤ B := _root_.add_nonneg (nat_nonneg _) hR
  have hCore (y : X) (hy : y ∈ cutIntegerClosedBall d z k) (x : K) : d.dist x.val y ≤ B := by
    calc
      _ ≤ d.dist x.val z+d.dist z y := d.triangle _ _ _
      _ = d.dist z y+d.dist z x.val := by rw [d.symmetric x.val z]; abel
      _ ≤ B := BracketedReal.add_le_add hy (hK _ x.property)
  obtain ⟨s,hs,hss⟩ := UniformSimpleApproximation.exists_rational_half hb
  obtain ⟨δ,hδ,hδs⟩ := UniformSimpleApproximation.exists_rational_half hs
  have hδle : δ ≤ s := by rw [← hδs]; exact le_add_of_nonneg_right hδ.le
  obtain ⟨L,hL⟩ := centered_lossNet Ψ hCompact B hB hδ
  obtain ⟨M,hM,hML⟩ := compactLoss_evaluation_bound Ψ hCompact (B+1) (_root_.add_nonneg hB one_pos.nonneg)
  obtain ⟨a,ha,hTol⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance M hδ
  obtain ⟨J,hJ⟩ := hNet a ha
  refine ⟨L.flatMap (fun φ => J.map (fun x => (φ,x))),fun p => ?_⟩
  obtain ⟨φ,hφ,hNear⟩ := hL p.1
  obtain ⟨x,hx,hX⟩ := hJ p.2.val p.2.property
  refine ⟨(φ,x),List.mem_flatMap.mpr ⟨φ,hφ,List.mem_map.mpr ⟨x,hx,rfl⟩⟩,fun y hy => ?_⟩
  have hFirst := hNear (d.dist p.2.val y) (d.nonnegative _ _) (hCore y hy p.2)
  have hSecond : cutDistanceData.dist (φ.val (d.dist p.2.val y)) (φ.val (d.dist x.val y)) ≤ q δ := by
    let hAd := hΨ φ.val φ.property
    have H := cutAbs_loss_sub_le_of_convex_domination hAd.convex hAd.nonnegative
      (hAd.monotone em) (hAd.monotone em) (fun _ _ => le_rfl)
      (d.nonnegative x.val y) (d.nonnegative p.2.val y) (hCore y hy x) (hCore y hy p.2)
    exact H.trans ((mul_le_mul_of_nonneg_right (hML φ) (cutAbs_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left ((radial_contracts d _ _ y).trans hX) hM).trans
        ((mul_le_mul_of_nonneg_right (le_cutAbs M) (ofBase_le_iff.mpr ha.le)).trans hTol)))
  have hThird := hNear (d.dist z y) (d.nonnegative _ _) (hy.trans (le_add_of_nonneg_right hR))
  have hBudget : q δ+q δ+q δ ≤ q b := by
    rw [← ofBase_add,← ofBase_add]
    apply ofBase_le_iff.mpr
    calc
      δ+δ+δ = s+δ := by rw [hδs]
      _ ≤ s+s := _root_.add_le_add le_rfl hδle
      _ = b := hss
  exact (centered_dist_sub_le _ _ _ _).trans
    ((BracketedReal.add_le_add ((cutDistanceData.triangle _ (φ.val (d.dist p.2.val y)) _).trans
      (BracketedReal.add_le_add hFirst hSecond)) hThird).trans hBudget)

variable [MeasurableSpace X]

theorem centeredIntegrand_measurable (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (hBorel : BorelCompatible d) {φ : C → C}
    (hφ : AdmissibleLoss φ) (z x : X) : HasMeasurableCutLowerRays (centeredIntegrand d φ z x) :=
  (measurableCutLowerRays_radial_convexLoss d hBorel x hφ.convex hφ.nonnegative (hφ.monotone em)).sub em
    (measurableCutLowerRays_radial_convexLoss d hBorel z hφ.convex hφ.nonnegative (hφ.monotone em))

/-- The actual increment supremum has a local modulus, derived from
compact-window evaluation bounds for the family. In particular its radial
composition is Borel measurable without a supplied envelope representation. -/
theorem centeredEnvelope_radial_measurable (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (hBorel : BorelCompatible d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty) (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ)
    (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X) (R : C) (hR : 0 ≤ R) :
    HasMeasurableCutLowerRays (fun y => centeredEnvelope em Ψ hne hΨ hCompact R
      (d.dist z y) hR (d.nonnegative z y)) := by
  apply measurableCutLowerRays_of_localModulus d hBorel
  intro x η hη
  let r := d.dist z x
  let B := r+R+1
  have hr := d.nonnegative z x
  have hB : 0 ≤ B := _root_.add_nonneg (_root_.add_nonneg hr hR) one_pos.nonneg
  obtain ⟨b,hb,hbb⟩ := UniformSimpleApproximation.exists_rational_half hη
  obtain ⟨M,hM,hML⟩ := compactLoss_evaluation_bound Ψ hCompact (B+1)
    (_root_.add_nonneg hB one_pos.nonneg)
  obtain ⟨a,ha,hTol⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance M hb
  let δ : Q := min a 1
  have hδ : 0 < δ := lt_min ha ConstructiveRational.zero_lt_fraction_one
  refine ⟨δ,hδ,fun y hy => ?_⟩
  let t := d.dist z y
  have ht := d.nonnegative z y
  have hRT : cutDistanceData.dist r t ≤ q a := by
    have H := radial_contracts d x y z
    rw [d.symmetric x z,d.symmetric y z] at H
    exact H.trans (hy.trans (ofBase_le_iff.mpr (min_le_left _ _)))
  have ht1 : t ≤ r+1 := by
    have H := radial_contracts d x y z
    rw [d.symmetric x z,d.symmetric y z] at H
    exact ((cutDistanceData_dist_le_iff one_pos.nonneg).mp
      (H.trans (hy.trans (ofBase_le_iff.mpr (min_le_right _ _))))).2
  have hrB : r ≤ B := (le_add_of_nonneg_right (_root_.add_nonneg hR one_pos.nonneg) : r ≤ r+(R+1)).trans_eq (by dsimp [B]; ring)
  have htB : t ≤ B := ht1.trans ((le_add_of_nonneg_right hR : r+1 ≤ r+1+R).trans_eq (by dsimp [B]; ring))
  have hrRB : r+R ≤ B := le_add_of_nonneg_right one_pos.nonneg
  have htRB : t+R ≤ B := (BracketedReal.add_le_add ht1 le_rfl).trans_eq (by dsimp [B]; ring)
  have hShift : cutDistanceData.dist (r+R) (t+R) = cutDistanceData.dist r t := by
    change cutAbs ((r+R)-(t+R)) = cutAbs (r-t)
    rw [show (r+R)-(t+R) = r-t by ring]
  have hClose (φ : Ψ) (v w : C) (hv : 0 ≤ v) (hw : 0 ≤ w)
      (hvB : v ≤ B) (hwB : w ≤ B) (hvw : cutDistanceData.dist v w ≤ q a) :
      cutDistanceData.dist (φ.val v) (φ.val w) ≤ q b := by
    let hAd := hΨ φ.val φ.property
    have H := cutAbs_loss_sub_le_of_convex_domination hAd.convex hAd.nonnegative
      (hAd.monotone em) (hAd.monotone em) (fun _ _ => le_rfl) hw hv hwB hvB
    exact H.trans ((mul_le_mul_of_nonneg_right (hML φ) (cutAbs_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left hvw hM).trans
        ((mul_le_mul_of_nonneg_right (le_cutAbs M) (ofBase_le_iff.mpr ha.le)).trans hTol)))
  have hηC : 0 ≤ q η := ofBase_le_iff.mpr hη.le
  apply (centeredEnvelope_spec em Ψ hne hΨ hCompact R r hR hr).2
  intro φ hφ
  have H := (centered_dist_sub_le (φ (r+R)) (φ r) (φ (t+R)) (φ t)).trans
    (BracketedReal.add_le_add
      (hClose ⟨φ,hφ⟩ _ _ (_root_.add_nonneg hr hR) (_root_.add_nonneg ht hR)
        hrRB htRB (hShift.trans_le hRT))
      (hClose ⟨φ,hφ⟩ r t hr ht hrB htB hRT))
  have H' : cutDistanceData.dist (φ (r+R)-φ r) (φ (t+R)-φ t) ≤ q η :=
    H.trans_eq (by rw [← ofBase_add,hbb])
  exact (((cutDistanceData_dist_le_iff hηC).mp H').1).trans
    (BracketedReal.add_le_add
      ((centeredEnvelope_spec em Ψ hne hΨ hCompact R t hR ht).1 φ hφ) le_rfl)

/-- The full centered moment assumption, at a supplied anchor. -/
def HasCenteredMoment (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    (d : DistanceData C X) (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X) : Prop :=
  ∀ R : C, ∀ hR : HasPositiveLowerBound R,
    HasFiniteValue μ (fun y => centeredEnvelope em Ψ hne hΨ hCompact R
      (d.dist z y) hR.nonneg (d.nonnegative z y))

/-- All centered criteria are absolutely integrable under the manuscript
moment condition, whether or not either uncentered objective is finite. -/
theorem centered_finiteEverywhere (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    (d : DistanceData C X) (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z) (φ : Ψ) (x : X) :
    HasFiniteAbsoluteValue μ (centeredIntegrand d φ.val z x) := by
  let R := d.dist z x+1
  have hR : HasPositiveLowerBound R := one_pos.mono (le_add_of_nonneg_left (d.nonnegative z x))
  apply hasFiniteValue_mono μ (hMoment R hR)
  intro y
  exact (centeredIntegrand_abs_le_increment em d (hΨ φ.val φ.property) z x y
    hR.nonneg (le_add_of_nonneg_right one_pos.nonneg)).trans
    ((centeredEnvelope_spec em Ψ hne hΨ hCompact R _ hR.nonneg (d.nonnegative _ _)).1 φ.val φ.property)

/-- The actual finite signed centered objective, not a subtraction of
extended-valued uncentered integrals. -/
def centeredObjective (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    (d : DistanceData C X) (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z) (φ : Ψ) (x : X) : C :=
  signedFiniteValue em μ (centeredIntegrand d φ.val z x)
    (centered_finiteEverywhere em μ d Ψ hne hΨ hCompact z hMoment φ x)

/-- Joint continuity, uniformly over bounded sets of centers. The loss
window and scalar tolerance are obtained from the finite increment moment. -/
theorem centered_population_jointModulus (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z)
    (R : C) (hR : HasPositiveLowerBound R) {ε : Q} (hε : 0 < ε) :
    ∃ B : C, 0 ≤ B ∧ ∃ δ : Q, 0 < δ ∧
      ∀ φ θ : Ψ, LossWindowClose φ.val θ.val B δ →
        ∀ x t : X, d.dist z x ≤ R → d.dist z t ≤ R → d.dist x t ≤ q δ →
        cutDistanceData.dist (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ x)
          (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment θ t) ≤ q ε := by
  let H := fun y => centeredEnvelope em Ψ hne hΨ hCompact R (d.dist z y) hR.nonneg (d.nonnegative z y)
  have hH (y : X) : 0 ≤ H y := centeredEnvelope_nonnegative em Ψ hne hΨ hCompact _ _ hR.nonneg (d.nonnegative _ _)
  have hmH : HasMeasurableCutLowerRays H := centeredEnvelope_radial_measurable em d hBorel Ψ hne hΨ hCompact z R hR.nonneg
  let W := fun y => H y+H y
  have hW (y : X) : 0 ≤ W y := _root_.add_nonneg (hH y) (hH y)
  have hmW : HasMeasurableCutLowerRays W := hmH.add em hmH
  let hFW := hasFiniteValue_add em μ hH hH (hmH.thresholds em) (hmH.thresholds em) (hMoment R hR) (hMoment R hR)
  let K := cutIntegerClosedBall d z
  have hK (n : ℕ) : MeasurableSet (K n) := measurableSet_cutIntegerClosedBall_of_borel d em
    (fun U hU => hBorel U (by
      intro x hx
      obtain ⟨r,hr,h⟩ := hU x trivial hx
      exact ⟨r,hr,fun y hy => h y trivial hy⟩)) z n
  obtain ⟨b,hb,hbb⟩ := UniformSimpleApproximation.exists_rational_half hε
  obtain ⟨s,hs,hss⟩ := UniformSimpleApproximation.exists_rational_half hb
  obtain ⟨c,hc,hcc⟩ := UniformSimpleApproximation.exists_rational_half hs
  obtain ⟨N,hN⟩ := finiteTail_small_of_exhaustion em μ hW hmW hFW K hK
    (cutIntegerClosedBall_monotone d z) (iUnion_cutIntegerClosedBall d z) hb
  let B := q ((N+1 : ℕ) : Q)+R
  have hB : 0 ≤ B := _root_.add_nonneg (nat_nonneg _) hR.nonneg
  obtain ⟨M,hM,hML⟩ := compactLoss_evaluation_bound Ψ hCompact (B+1) (_root_.add_nonneg hB one_pos.nonneg)
  obtain ⟨a,ha,hTol⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance M hc
  let δ : Q := min a c
  have hδ : 0 < δ := lt_min ha hc
  refine ⟨B,hB,δ,hδ,fun φ θ hClose x t hx ht hxt => ?_⟩
  let f := centeredIntegrand d φ.val z x
  let g := centeredIntegrand d θ.val z t
  have hDom (ψ : Ψ) (v : X) (hv : d.dist z v ≤ R) (y : X) : cutAbs (centeredIntegrand d ψ.val z v y) ≤ H y :=
    (centeredIntegrand_abs_le_increment em d (hΨ ψ.val ψ.property) z v y hR.nonneg hv).trans
      ((centeredEnvelope_spec em Ψ hne hΨ hCompact R _ hR.nonneg (d.nonnegative _ _)).1 ψ.val ψ.property)
  have hCore (v : X) (hv : d.dist z v ≤ R) (y : X) (hy : y ∈ K N) : d.dist v y ≤ B := by
    calc
      _ ≤ d.dist v z+d.dist z y := d.triangle _ _ _
      _ = d.dist z y+d.dist z v := by rw [d.symmetric v z]; abel
      _ ≤ B := BracketedReal.add_le_add hy hv
  have hLocal (y : X) (hy : y ∈ K N) : cutDistanceData.dist (f y) (g y) ≤ q b := by
    have hFirst := (hClose (d.dist x y) (d.nonnegative _ _) (hCore x hx y hy)).trans
      (ofBase_le_iff.mpr (min_le_right a c))
    have hThird := (hClose (d.dist z y) (d.nonnegative _ _) (hy.trans (le_add_of_nonneg_right hR.nonneg))).trans
      (ofBase_le_iff.mpr (min_le_right a c))
    let hAd := hΨ θ.val θ.property
    have hSecond : cutDistanceData.dist (θ.val (d.dist x y)) (θ.val (d.dist t y)) ≤ q c := by
      have H' := cutAbs_loss_sub_le_of_convex_domination hAd.convex hAd.nonnegative
        (hAd.monotone em) (hAd.monotone em) (fun _ _ => le_rfl)
        (d.nonnegative t y) (d.nonnegative x y) (hCore t ht y hy) (hCore x hx y hy)
      exact H'.trans ((mul_le_mul_of_nonneg_right (hML θ) (cutAbs_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left ((radial_contracts d x t y).trans
          (hxt.trans (ofBase_le_iff.mpr (min_le_left a c)))) hM).trans
          ((mul_le_mul_of_nonneg_right (le_cutAbs M) (ofBase_le_iff.mpr ha.le)).trans hTol)))
    have hBudget : q c+q c+q c ≤ q b := by
      rw [← ofBase_add,← ofBase_add]
      apply ofBase_le_iff.mpr
      calc
        c+c+c = s+c := by rw [hcc]
        _ ≤ s+s := _root_.add_le_add le_rfl (by rw [← hcc]; exact le_add_of_nonneg_right hc.le)
        _ = b := hss
    exact (centered_dist_sub_le _ _ _ _).trans
      ((BracketedReal.add_le_add ((cutDistanceData.triangle _ (θ.val (d.dist x y)) _).trans
        (BracketedReal.add_le_add hFirst hSecond)) hThird).trans hBudget)
  let e := cutRelationalRestrict em (K N)ᶜ (hK N).compl W
  have he (y : X) : 0 ≤ e y := (finiteRestrict_nonnegative_le em hW (K N)ᶜ (hK N).compl y).1
  have hme : HasMeasurableCutLowerRays e := hmW.restrict em (K N)ᶜ (hK N).compl
  let hFe := finiteRestrict_finite em μ hW hFW (K N)ᶜ (hK N).compl
  have H' := signedValue_dist_le_of_const_add_error em μ hProb
    (centeredIntegrand_measurable em d hBorel (hΨ φ.val φ.property) z x)
    (centeredIntegrand_measurable em d hBorel (hΨ θ.val θ.property) z t)
    hH hmH (hMoment R hR) (hDom φ x hx) (hDom θ t ht) he hme hFe
    (ofBase_le_iff.mpr hb.le) (signed_local_net_global_error em hH (hDom φ x hx)
      (hDom θ t ht) (K N) (hK N) (ofBase_le_iff.mpr hb.le) hLocal)
  exact H'.trans ((BracketedReal.add_le_add (hN N le_rfl) le_rfl).trans_eq (by rw [← ofBase_add,hbb]))

/-- The centered population objective has a scalar modulus on every
bounded set of centers; no minimizer map or moment of the distance is used. -/
theorem centeredObjective_uniformScalarModulus (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z)
    (φ : Ψ) (R : C) (hR : HasPositiveLowerBound R) {K : Set X}
    (hK : ∀ x ∈ K, d.dist z x ≤ R) :
    CutUniformScalarModulus d K (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) := by
  intro ε hε
  obtain ⟨B,_,δ,hδ,h⟩ := centered_population_jointModulus em μ hProb d hBorel Ψ hne hΨ hCompact z hMoment R hR hε
  have hSelf : LossWindowClose φ.val φ.val B δ := by
    intro r _ _
    rw [(cutDistanceData.eq_zero_iff _ _).mpr rfl]
    exact ofBase_le_iff.mpr hδ.le
  refine ⟨δ,hδ,fun x hx y hy hxy => ?_⟩
  exact ((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mp
    (h φ φ hSelf x y (hK x hx) (hK y hy) hxy)).1

/-- Radius-R uniform law using the actual finite integral of the increment
envelope. Its measurability follows from the preceding local-modulus
lemma; no unbounded representation is supplied. -/
theorem centered_compactGC (em : ∀ P : Prop, P ∨ ¬ P) {Ω : Type*} [MeasurableSpace Ω]
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (hComplete : MeasureUniqueness.IsCompleteCutMeasure ν)
    (d : DistanceData C X) (hBorel : BorelCompatible d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty) (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ)
    (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X) (R : C) (hR : 0 ≤ R)
    {K : Set X} (hK : ∀ x ∈ K, d.dist z x ≤ R)
    (hKCompact : HasFiniteCutOpenSubcovers.{u,u} d K)
    (hFH : HasFiniteValue μ (fun y => centeredEnvelope em Ψ hne hΨ hCompact R
      (d.dist z y) hR (d.nonnegative z y)))
    (T : ℕ → Ω → X) (hT : ∀ i, Measurable (T i))
    (hMap : ∀ i, ν.map (T i) (hT i) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    ∃ hFin : ∀ p : Ψ × K, HasFiniteAbsoluteValue μ (centeredIntegrand d p.1.val z p.2.val),
      ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
        ∀ ω ∉ E, CutUniformConvergenceOn univ
          (fun n (p : Ψ × K) => cutAverage (fun i => centeredIntegrand d p.1.val z p.2.val (T i ω)) n)
          (fun p => signedFiniteValue em μ (centeredIntegrand d p.1.val z p.2.val) (hFin p)) := by
  let H := fun y => centeredEnvelope em Ψ hne hΨ hCompact R (d.dist z y) hR (d.nonnegative z y)
  let f (p : Ψ × K) := centeredIntegrand d p.1.val z p.2.val
  have hmH : HasMeasurableCutLowerRays H := centeredEnvelope_radial_measurable em d hBorel Ψ hne hΨ hCompact z R hR
  have hH (y : X) : 0 ≤ H y := centeredEnvelope_nonnegative em Ψ hne hΨ hCompact _ _ hR (d.nonnegative _ _)
  have hDom (p : Ψ × K) (y : X) : cutAbs (f p y) ≤ H y :=
    (centeredIntegrand_abs_le_increment em d (hΨ p.1.val p.1.property) z p.2.val y hR
      (hK p.2.val p.2.property)).trans
      ((centeredEnvelope_spec em Ψ hne hΨ hCompact _ _ hR (d.nonnegative _ _)).1 p.1.val p.1.property)
  refine ⟨fun p => hasFiniteValue_mono μ hFH (hDom p),?_⟩
  exact uniform_signedFiniteValue_of_coreNets em μ ν hProb hComplete H hH hmH hFH f
    (fun p => centeredIntegrand_measurable em d hBorel (hΨ p.1.val p.1.property) z p.2.val)
    hDom (cutIntegerClosedBall d z)
    (fun n => measurableSet_cutIntegerClosedBall_of_borel d em
      (fun U hU => hBorel U (by
        intro x hx
        obtain ⟨r,hr,h⟩ := hU x trivial hx
        exact ⟨r,hr,fun y hy => h y trivial hy⟩)) z n)
    (cutIntegerClosedBall_monotone d z) (iUnion_cutIntegerClosedBall d z)
    (centered_radial_localNets em d Ψ hΨ hCompact z R hR hK
      (fun b hb => compact_exists_finite_net d hKCompact hb)) T hT hMap hind

/-- At every sample size the centered empirical criterion is exactly the
ordinary empirical criterion minus its value at the fixed anchor. -/
theorem centeredEmpirical_eq_sub (d : DistanceData C X) (φ : C → C)
    (z x : X) (sample : ℕ → X) (n : ℕ) :
    cutAverage (fun i => centeredIntegrand d φ z x (sample i)) n =
      cutEmpiricalRadialCost d φ sample n x-cutEmpiricalRadialCost d φ sample n z := by
  unfold centeredIntegrand cutEmpiricalRadialCost
  rw [cutAverage_sub]

/-- The anchor subtraction does not change any empirical minimizer. -/
theorem centeredEmpirical_argmin_eq (d : DistanceData C X) (φ : C → C)
    (z : X) (sample : ℕ → X) (n : ℕ) (K : Set X) :
    cutArgminSet (fun x => cutAverage (fun i => centeredIntegrand d φ z x (sample i)) n) K =
      cutArgminSet (cutEmpiricalRadialCost d φ sample n) K := by
  ext x
  constructor
  · intro hx
    refine ⟨hx.1,fun y hy => ?_⟩
    have h := hx.2 y hy
    dsimp only at h
    rw [centeredEmpirical_eq_sub,centeredEmpirical_eq_sub] at h
    have H := BracketedReal.add_le_add h (le_rfl : cutEmpiricalRadialCost d φ sample n z ≤ cutEmpiricalRadialCost d φ sample n z)
    simpa only [sub_add_cancel] using H
  · intro hx
    refine ⟨hx.1,fun y hy => ?_⟩
    dsimp only
    rw [centeredEmpirical_eq_sub,centeredEmpirical_eq_sub]
    exact sub_le_sub_right (hx.2 y hy) _

/-- The signed objective at its anchor is identically zero. -/
theorem centeredObjective_anchor_zero (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    (d : DistanceData C X) (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z) (φ : Ψ) :
    centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ z = 0 := by
  let f := centeredIntegrand d φ.val z z
  have hFin := centered_finiteEverywhere em μ d Ψ hne hΨ hCompact z hMoment φ z
  have H := finiteValue_congr em μ (fun y => posPart_nonneg (f y))
    (fun y => posPart_nonneg (-f y)) (hasFiniteValue_positivePart_of_absolute μ hFin)
    (hasFiniteValue_negativePart_of_absolute μ hFin) (fun y => by
      change posPart (φ.val (d.dist z y)-φ.val (d.dist z y)) = posPart (-(φ.val (d.dist z y)-φ.val (d.dist z y)))
      rw [sub_self,neg_zero])
  change finiteValue em μ (fun y => posPart (f y)) _ _-finiteValue em μ (fun y => posPart (-f y)) _ _ = 0
  rw [H,sub_self]

end PhiMeans.ChoiceFree.PHI1
