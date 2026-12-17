module

public import PHI1Paper.Native.ChoiceFreePHI1UniformFiniteIntegral
public import PHI1Paper.ArticleSamplingCore
public import PHI1Paper.LossFamilyTopology
public import PHI1Paper.Native.ChoiceFreeRadialLossCatalog
public import PHI1Paper.Native.ChoiceFreeCutFiniteLabelRepresentatives

@[expose] public section

/-! # Uniform radial laws from a single envelope (source candidate)
The loss class need not be compact. The rational cone catalog is used only
as a finite set of labels; finitely many actual members are obtained inside
an existential proposition. No unbounded representation is supplied.
-/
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

private theorem one_pos : HasPositiveLowerBound (1 : C) :=
  ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one

private theorem nat_nonneg (n : ℕ) : (0 : C) ≤ q (n : Q) := by
  apply ofBase_le_iff.mpr
  induction n with
  | zero => rw [Nat.cast_zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    exact _root_.add_nonneg ih ConstructiveRational.zero_lt_fraction_one.le

private theorem exists_nat_bound (a : C) : ∃ n : ℕ, a ≤ q (n : Q) := by
  obtain ⟨b, _, hab⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge a
  obtain ⟨n, hn⟩ := Archimedean.arch b ConstructiveRational.zero_lt_fraction_one
  change b ≤ n • (1 : Q) at hn
  exact ⟨n, hab.trans (ofBase_le_iff.mpr (by simpa only [nsmul_one] using hn))⟩

/-- The nonnegative ray can be bounded uniformly using a positive lower
bound on the value at one. This is also used for uniform localization. -/
theorem argument_le_of_loss_le (em : ∀ P : Prop, P ∨ ¬ P)
    {φ : C → C} (hφ : AdmissibleLoss φ) {a B t : C}
    (ha : HasPositiveLowerBound a) (haφ : a ≤ φ 1) (hB : 0 ≤ B)
    (ht : 0 ≤ t) (hφt : φ t ≤ B) : t ≤ 1+cutRatio B a ha := by
  have hRatio : 0 ≤ cutRatio B a ha := by
    apply le_of_cut_mul_le_mul_right ha
    rw [zero_mul,cutRatio_mul_cancel]
    exact hB
  rcases cut_le_total_of_em em t 1 with h | h
  · exact h.trans (le_add_of_nonneg_right hRatio)
  · have H : t*a ≤ B := (mul_le_mul_of_nonneg_left haφ ht).trans
      ((cutLoss_linear_lower hφ.convex hφ.zero h).trans hφt)
    have h' : t ≤ cutRatio B a ha := by
      apply le_of_cut_mul_le_mul_right ha
      rw [cutRatio_mul_cancel]
      exact H
    exact h'.trans (le_add_of_nonneg_left one_pos.nonneg)

/-- Finite approximations by actual loss functions, not by arbitrary
catalog entries. The only selection is over a finite list of labels. -/
theorem exists_actual_loss_net (em : ∀ P : Prop, P ∨ ¬ P)
    (Ψ : Set (C → C)) (ψ : C → C) (hψ : AdmissibleLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ)
    (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (B : C) (hB : 0 ≤ B) {ε : Q} (hε : 0 < ε) :
    ∃ L : List Ψ, ∀ φ ∈ Ψ, ∃ t ∈ L, ∀ r : C, 0 ≤ r → r ≤ B →
      cutDistanceData.dist (φ r) (t.val r) ≤ q ε := by
  obtain ⟨δ,hδ,hδε⟩ := UniformSimpleApproximation.exists_rational_half hε
  have hCatalog := hasFiniteCutLossNets_of_convex_envelope Ψ (fun φ => φ)
    (hψ.monotone em) (fun φ hφ => (hΨ φ hφ).convex)
    (fun φ hφ => (hΨ φ hφ).nonnegative) (fun φ hφ => (hΨ φ hφ).monotone em) hDom
  obtain ⟨labels,hLabels⟩ := hCatalog B hB δ hδ
  let R (i : ℕ) (φ : C → C) := ∀ r : C, 0 ≤ r → r ≤ B →
    cutDistanceData.dist (φ r) (cutRationalConeCatalog i r) ≤ q δ
  apply exists_finite_approximation_of_labels em labels Ψ R
    (fun φ θ => ∀ r : C, 0 ≤ r → r ≤ B → cutDistanceData.dist (φ r) (θ r) ≤ q ε) hLabels
  intro i φ θ _ _ hφ hθ r hr hrB
  calc
    _ ≤ cutDistanceData.dist (φ r) (cutRationalConeCatalog i r)+
          cutDistanceData.dist (cutRationalConeCatalog i r) (θ r) := cutDistanceData.triangle _ _ _
    _ ≤ q δ+q δ := BracketedReal.add_le_add (hφ r hr hrB)
      ((cutDistanceData.symmetric _ _).trans_le (hθ r hr hrB))
    _ = q ε := by rw [← ofBase_add,hδε]

variable {X : Type u} [MeasurableSpace X]

/-- Shifted radial envelope: the growth characteristic of the envelope,
not that of any loss in the class, controls its finite integral. -/
theorem shiftedEnvelope_finite (μ : CutMeasure X) (d : DistanceData C X)
    (ψ : C → C) (hψ : FiniteGrowthLoss ψ) (z : X) (R : ℕ) (hFin : FiniteAt μ d ψ z) :
    HasFiniteValue μ (fun y => ψ (d.dist z y+q (R : Q))) := by
  obtain ⟨G,hG,hStep⟩ := hψ.growth
  have hPow (n : ℕ) : (1 : C) ≤ G^n := by
    induction n with
    | zero => rw [pow_zero]
    | succ n ih =>
      rw [pow_succ]
      exact ih.trans (le_mul_of_one_le_right (one_pos.nonneg.trans ih) hG)
  have hA := one_pos.mono (hPow R)
  have hB : 0 ≤ G^R*(q (R : Q)*ψ 1) := mul_nonneg hA.nonneg
    (mul_nonneg (nat_nonneg R) (hψ.admissible.nonnegative 1 one_pos.nonneg))
  apply hasFiniteValue_of_affine_domination μ (fun y => hψ.admissible.nonnegative _ (d.nonnegative z y))
    hA hB hFin
  intro y
  have H := cutLoss_natStepGrowth one_pos.nonneg hG (hψ.admissible.nonnegative 1 one_pos.nonneg)
    hStep (d.nonnegative z y) R
  rw [mul_one, mul_add] at H
  exact H

/-- A fixed nonnegative translate of an increasing convex loss has Borel
radial lower rays. Convexity, not a supplied continuity modulus, suffices. -/
theorem shiftedEnvelope_measurable (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (z : X)
    (ψ : C → C) (hψ : AdmissibleLoss ψ) {c : C} (hc : 0 ≤ c) :
    HasMeasurableCutLowerRays (fun y => ψ (d.dist z y+c)) := by
  apply measurableCutLowerRays_radial_convexLoss d hBorel z
    (φ := fun t => ψ (t+c))
  · intro a b t ha hb ht ht1
    have H := hψ.convex (a+c) (b+c) t (_root_.add_nonneg ha hc) (_root_.add_nonneg hb hc) ht ht1
    rw [show (1-t)*(a+c)+t*(b+c) = (1-t)*a+t*b+c by ring] at H
    exact H
  · exact fun t ht => hψ.nonnegative _ (_root_.add_nonneg ht hc)
  · exact fun s t hs hst => hψ.monotone em _ _ (_root_.add_nonneg hs hc)
      (BracketedReal.add_le_add hst le_rfl)

private theorem distance_toPoint_contracts (d : DistanceData C X) (x t y : X) :
    cutDistanceData.dist (d.dist x y) (d.dist t y) ≤ d.dist x t := by
  apply (cutDistanceData_dist_le_iff (d.nonnegative x t)).mpr
  refine ⟨(d.triangle x t y).trans_eq (by ring),?_⟩
  calc
    _ ≤ d.dist t x+d.dist x y := d.triangle t x y
    _ = d.dist x y+d.dist x t := by rw [d.symmetric t x]; ring

private theorem radial_le_shift (d : DistanceData C X) {z x y : X} {S : C}
    (hx : d.dist z x ≤ S) : d.dist x y ≤ d.dist z y+S := by
  calc
    _ ≤ d.dist x z+d.dist z y := d.triangle x z y
    _ = d.dist z y+d.dist z x := by rw [d.symmetric x z]; ring
    _ ≤ _ := BracketedReal.add_le_add le_rfl hx

private theorem abs_nonneg_eq {a : C} (ha : 0 ≤ a) : cutAbs a = a := by
  have hn : -a ≤ 0 := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) ha
    rwa [_root_.add_zero,neg_add_cancel] at H
  rw [cutAbs,posPart_of_nonneg ha,posPart_of_nonpos hn,_root_.add_zero]

/-- A shifted-envelope truncation core bounds all radial arguments uniformly. -/
theorem radial_core_bound (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (ψ : C → C) (hψ : AdmissibleLoss ψ)
    (z : X) (R : ℕ) {K : Set X}
    (hK : ∀ x ∈ K, d.dist z x ≤ q (R : Q)) (N : ℕ) :
    ∃ B : C, 0 ≤ B ∧ ∀ y, y ∉ integerTruncationEvent (fun y => ψ (d.dist z y+q (R : Q))) N →
      ∀ x : K, d.dist x.val y ≤ B := by
  let S := q (R : Q)
  let U : C := ((N+1 : ℕ) : C)
  have hU : 0 ≤ U := by
    change (0 : C) ≤ ((N+1 : ℕ) : C)
    rw [← map_natCast (show Q →+* C from ofBaseRingHom) (N+1)]
    exact nat_nonneg (N+1)
  let B := 1+cutRatio U (ψ 1) hψ.positiveAtOne
  have hRatio : 0 ≤ cutRatio U (ψ 1) hψ.positiveAtOne := by
    apply le_of_cut_mul_le_mul_right hψ.positiveAtOne
    rw [zero_mul,cutRatio_mul_cancel]
    exact hU
  have hB : 0 ≤ B := _root_.add_nonneg one_pos.nonneg hRatio
  have hCore (y : X) (hy : y ∉ integerTruncationEvent (fun y => ψ (d.dist z y+S)) N)
      (x : K) : d.dist x.val y ≤ B := by
    have hr : 0 ≤ d.dist z y+S := _root_.add_nonneg (d.nonnegative z y) (nat_nonneg R)
    change ¬ U ≤ cutAbs (ψ (d.dist z y+S)) at hy
    rw [abs_nonneg_eq (hψ.nonnegative _ hr)] at hy
    have h := argument_le_of_loss_le em hψ hψ.positiveAtOne le_rfl hU hr
      (FiniteMeasurablePartition.cut_le_of_not_ge hy)
    exact (radial_le_shift d (hK x.val x.property)).trans h
  exact ⟨B,hB,hCore⟩

/-- Actual finite nets for the joint radial family on the hard-truncation
cores of the shifted envelope. Compactness of centres supplies one net;
convex domination supplies the loss net. Neither net is supplied as data
at all scales. -/
theorem radial_localNets (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (Ψ : Set (C → C)) (ψ : C → C)
    (hψ : AdmissibleLoss ψ) (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ)
    (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (z : X) (R : ℕ) {K : Set X}
    (hK : ∀ x ∈ K, d.dist z x ≤ q (R : Q))
    (hNet : ∀ r : Q, 0 < r → ∃ L : List K, ∀ x ∈ K, ∃ t ∈ L, d.dist x t.val ≤ q r) :
    ∀ N : ℕ, ∀ b : Q, 0 < b → ∃ L : List (Ψ × K), ∀ p : Ψ × K, ∃ t ∈ L,
      ∀ y, y ∉ integerTruncationEvent (fun y => ψ (d.dist z y+q (R : Q))) N →
        cutDistanceData.dist (p.1.val (d.dist p.2.val y)) (t.1.val (d.dist t.2.val y)) ≤ q b := by
  intro N b hb
  obtain ⟨B,hB,hCore⟩ := radial_core_bound em d ψ hψ z R hK N
  obtain ⟨δ,hδ,hδb⟩ := UniformSimpleApproximation.exists_rational_half hb
  obtain ⟨L,hL⟩ := exists_actual_loss_net em Ψ ψ hψ hΨ hDom B hB hδ
  let M := ψ (B+1)
  have hM : 0 ≤ M := hψ.nonnegative _ (_root_.add_nonneg hB one_pos.nonneg)
  obtain ⟨r,hr,hTol⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance M hδ
  obtain ⟨J,hJ⟩ := hNet r hr
  refine ⟨L.flatMap (fun a => J.map (fun x => (a,x))),fun p => ?_⟩
  obtain ⟨a,ha,hA⟩ := hL p.1.val p.1.property
  obtain ⟨x,hx,hX⟩ := hJ p.2.val p.2.property
  refine ⟨(a,x),List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨x,hx,rfl⟩⟩,fun y hy => ?_⟩
  have hFirst := hA (d.dist p.2.val y) (d.nonnegative _ _) (hCore y hy p.2)
  have hSecond : cutDistanceData.dist (a.val (d.dist p.2.val y)) (a.val (d.dist x.val y)) ≤ q δ := by
    have hφ := hΨ a.val a.property
    have H := cutAbs_loss_sub_le_of_convex_domination hφ.convex hφ.nonnegative (hφ.monotone em)
      (hψ.monotone em) (hDom a.val a.property) (d.nonnegative x.val y) (d.nonnegative p.2.val y)
      (hCore y hy x) (hCore y hy p.2)
    exact H.trans ((mul_le_mul_of_nonneg_left ((distance_toPoint_contracts d _ _ y).trans hX) hM).trans
      ((mul_le_mul_of_nonneg_right (le_cutAbs M) (ofBase_le_iff.mpr hr.le)).trans hTol))
  calc
    _ ≤ _ := cutDistanceData.triangle _ (a.val (d.dist p.2.val y)) _
    _ ≤ q δ+q δ := BracketedReal.add_le_add hFirst hSecond
    _ = q b := by rw [← ofBase_add,hδb]

variable {Ω : Type v} [MeasurableSpace Ω]

/-- Domination already gives every member's population objective a finite
value, even if its own growth characteristic is not assumed finite. -/
theorem family_finiteAt (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (d : DistanceData C X) (Ψ : Set (C → C)) (ψ : C → C)
    (hψ : FiniteGrowthLoss ψ) (hSome : FiniteSomewhere μ d ψ)
    (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t) :
    ∀ φ : Ψ, ∀ x, FiniteAt μ d φ.val x :=
  fun φ x => hasFiniteValue_mono μ (lemFinite_forward em μ d ψ hψ hSome x)
    (fun y => hDom φ.val φ.property _ (d.nonnegative x y))

/-- Joint uniform law for bounded centres admitting finite nets. The
centre nets are discharged by compactness in the next theorem. -/
theorem uniformRadial_of_centerNets (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (hComplete : MeasureUniqueness.IsCompleteCutMeasure ν)
    (d : DistanceData C X) (hBorel : BorelCompatible d)
    (Ψ : Set (C → C)) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) (z : X) (R : ℕ) {K : Set X}
    (hK : ∀ x ∈ K, d.dist z x ≤ q (R : Q))
    (hNet : ∀ r : Q, 0 < r → ∃ L : List K, ∀ x ∈ K, ∃ t ∈ L, d.dist x t.val ≤ q r)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    let hFin := family_finiteAt em μ d Ψ ψ hψ hSome hDom
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, CutUniformConvergenceOn (univ : Set (Ψ × K))
        (fun n p => cutEmpiricalRadialCost d p.1.val (fun i => T i ω) n p.2.val)
        (fun p => finiteObjective em μ d p.1.val (hΨ p.1.val p.1.property) (hFin p.1) p.2.val) := by
  let H := fun y => ψ (d.dist z y+q (R : Q))
  have hH (y : X) : 0 ≤ H y := hψ.admissible.nonnegative _
    (_root_.add_nonneg (d.nonnegative z y) (nat_nonneg R))
  have hmH : HasMeasurableCutLowerRays H := shiftedEnvelope_measurable em d hBorel z ψ hψ.admissible (nat_nonneg R)
  have hFH := shiftedEnvelope_finite μ d ψ hψ z R (lemFinite_forward em μ d ψ hψ hSome z)
  let f (p : Ψ × K) (y : X) := p.1.val (d.dist p.2.val y)
  have hf (p : Ψ × K) (y : X) : 0 ≤ f p y := (hΨ p.1.val p.1.property).nonnegative _ (d.nonnegative p.2.val y)
  have hmf (p : Ψ × K) : HasMeasurableCutLowerRays (f p) :=
    measurableCutLowerRays_radial_convexLoss d hBorel p.2.val
      (hΨ p.1.val p.1.property).convex (hΨ p.1.val p.1.property).nonnegative
      ((hΨ p.1.val p.1.property).monotone em)
  have hDomH (p : Ψ × K) (y : X) : f p y ≤ H y :=
    (hDom p.1.val p.1.property _ (d.nonnegative p.2.val y)).trans
      (hψ.admissible.monotone em _ _ (d.nonnegative p.2.val y) (radial_le_shift d (hK p.2.val p.2.property)))
  exact uniform_finiteValue_of_localNets em μ ν hProb hComplete H hH hmH hFH f hf hmf hDomH
    (radial_localNets em d Ψ ψ hψ.admissible hΨ hDom z R hK hNet) T hT hMap hind

/-- Article `compactGCUnif`: uniformity over all losses and compact centres,
without assuming compactness of the loss family or uniform growth of its members. -/
theorem compactGCUnif (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (hComplete : MeasureUniqueness.IsCompleteCutMeasure ν)
    (d : DistanceData C X) (hBorel : BorelCompatible d)
    (Ψ : Set (C → C)) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) {K : Set X} (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    let hFin := family_finiteAt em μ d Ψ ψ hψ hSome hDom
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, CutUniformConvergenceOn (univ : Set (Ψ × K))
        (fun n p => cutEmpiricalRadialCost d p.1.val (fun i => T i ω) n p.2.val)
        (fun p => finiteObjective em μ d p.1.val (hΨ p.1.val p.1.property) (hFin p.1) p.2.val) := by
  obtain ⟨z,hz⟩ := hSome
  obtain ⟨R,hR⟩ := compact_exists_integer_bound d hCompact z
  exact uniformRadial_of_centerNets em μ ν hProb hComplete d hBorel Ψ ψ hψ hΨ hDom
    ⟨z,hz⟩ z R hR (fun r hr => compact_exists_finite_net d hCompact hr) T hT hMap hind

/-- Article `glivenko`: specialization to one centre. Its singleton net is
explicit, so no compactness of the carrier is needed. -/
theorem glivenko (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (hComplete : MeasureUniqueness.IsCompleteCutMeasure ν)
    (d : DistanceData C X) (hBorel : BorelCompatible d)
    (Ψ : Set (C → C)) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) (z : X)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) :
    let hFin := family_finiteAt em μ d Ψ ψ hψ hSome hDom
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, CutUniformConvergenceOn (univ : Set Ψ)
        (fun n φ => cutEmpiricalRadialCost d φ.val (fun i => T i ω) n z)
        (fun φ => finiteObjective em μ d φ.val (hΨ φ.val φ.property) (hFin φ) z) := by
  let K : Set X := {z}
  let a : K := ⟨z,rfl⟩
  have hK : ∀ x ∈ K, d.dist z x ≤ q (0 : Q) := by
    intro x hx
    change x = z at hx
    subst x
    rw [(d.eq_zero_iff z z).mpr rfl]
    exact le_rfl
  have hNet : ∀ r : Q, 0 < r → ∃ L : List K, ∀ x ∈ K, ∃ t ∈ L, d.dist x t.val ≤ q r := by
    intro r hr
    refine ⟨[a],fun x hx => ⟨a,List.mem_cons_self,?_⟩⟩
    change x = z at hx
    subst x
    change d.dist z z ≤ q r
    rw [(d.eq_zero_iff z z).mpr rfl]
    exact ofBase_le_iff.mpr hr.le
  obtain ⟨E,hE,h0,hLaw⟩ := uniformRadial_of_centerNets em μ ν hProb hComplete d hBorel
    Ψ ψ hψ hΨ hDom hSome z 0 hK hNet T hT hMap hind
  refine ⟨E,hE,h0,fun ω hω ε hε => ?_⟩
  obtain ⟨N,hN⟩ := hLaw ω hω ε hε
  exact ⟨N,fun n hn φ _ => hN n hn (φ,a) trivial⟩

/-- The population map is uniformly continuous from compact-open loss
windows to the uniform topology on a compact set of centres. Its modulus
comes from the finite lower integral, with no supplied DCT representation. -/
theorem population_loss_window_modulus (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1)
    (d : DistanceData C X) (hBorel : BorelCompatible d)
    (Ψ : Set (C → C)) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) {K : Set X}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) :
    let hFin := family_finiteAt em μ d Ψ ψ hψ hSome hDom
    let F (φ : Ψ) := finiteObjective em μ d φ.val (hΨ φ.val φ.property) (hFin φ)
    ∀ η : Q, 0 < η → ∃ B : C, 0 ≤ B ∧ ∃ r : Q, 0 < r ∧
      ∀ φ θ : Ψ, LossWindowClose φ.val θ.val B r → ∀ x ∈ K,
        cutDistanceData.dist (F φ x) (F θ x) ≤ q η := by
  dsimp only
  let hFin := family_finiteAt em μ d Ψ ψ hψ hSome hDom
  obtain ⟨z,hz⟩ := hSome
  obtain ⟨R,hR⟩ := compact_exists_integer_bound d hCompact z
  let H := fun y => ψ (d.dist z y+q (R : Q))
  have hH (y : X) : 0 ≤ H y := hψ.admissible.nonnegative _
    (_root_.add_nonneg (d.nonnegative z y) (nat_nonneg R))
  have hmH : HasMeasurableCutLowerRays H := shiftedEnvelope_measurable em d hBorel z ψ hψ.admissible (nat_nonneg R)
  have hFH := shiftedEnvelope_finite μ d ψ hψ z R hz
  intro η hη
  obtain ⟨b,hb,hbb⟩ := UniformSimpleApproximation.exists_rational_half hη
  let hTail (N : ℕ) := hmH.integerTail em N
  obtain ⟨N,hN⟩ := finiteIntegerTruncation_error_small em μ hH hFH hTail b hb
  obtain ⟨B,hB,hCore⟩ := radial_core_bound em d ψ hψ.admissible z R hR N
  let e := fun y => H y-relationalIntegerTruncation H N hTail em y
  have he (y : X) : 0 ≤ e y := sub_nonneg.mpr
    (finiteIntegerTruncation_nonnegative_le em hH hTail N y).2
  have hme : HasMeasurableCutLowerRays e := hmH.sub em (hmH.integerTruncate em hTail N)
  have hFe : HasFiniteValue μ e := hasFiniteValue_integerTruncationError em μ hH hFH hTail N
  have hSmall : finiteValue em μ e he hFe ≤ q b := hN N le_rfl
  refine ⟨B,hB,b,hb,fun φ θ hClose x hx => ?_⟩
  let f (α : Ψ) (y : X) := α.val (d.dist x y)
  have hf (α : Ψ) (y : X) : 0 ≤ f α y := (hΨ α.val α.property).nonnegative _ (d.nonnegative x y)
  have hmf (α : Ψ) : HasMeasurableCutLowerRays (f α) :=
    measurableCutLowerRays_radial_convexLoss d hBorel x
      (hΨ α.val α.property).convex (hΨ α.val α.property).nonnegative
      ((hΨ α.val α.property).monotone em)
  have hDomH (α : Ψ) (y : X) : f α y ≤ H y :=
    (hDom α.val α.property _ (d.nonnegative x y)).trans
      (hψ.admissible.monotone em _ _ (d.nonnegative x y) (radial_le_shift d (hR x hx)))
  have hGlobal := local_net_global_error em hH (hf φ) (hf θ) (hDomH φ) (hDomH θ)
    hTail N (ofBase_le_iff.mpr hb.le) (fun y hy => hClose _ (d.nonnegative x y) (hCore y hy ⟨x,hx⟩))
  exact (finiteValue_dist_le_of_const_add_error em μ hProb (hf φ) (hf θ) he
    (hmf φ) (hmf θ) hme (hFin φ x) (hFin θ x) hFe (ofBase_le_iff.mpr hb.le) hGlobal).trans
      ((BracketedReal.add_le_add hSmall le_rfl).trans_eq (by rw [← ofBase_add,hbb]))

end PhiMeans.ChoiceFree.PHI1
