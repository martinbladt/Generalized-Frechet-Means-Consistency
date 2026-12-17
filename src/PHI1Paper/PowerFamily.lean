module

public import PHI1Paper.PowerLossExamples
public import PHI1Paper.CutIntervalCompactness

@[expose] public section

/-! # The complete compact family of real power losses

Uniform continuity in the exponent is proved directly from the actual
Taylor exponential. Near radius zero the common bound t^p≤t removes the
logarithmic singularity. Closed-interval compactness then gives compactness
of the entire family in the loss-window topology.
-/
namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral PHI1ACFree.CompactAnalysis CutEuclidean
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
local notation "ex" => jacobiExp
local notation "lg" => cutExponentialTaylor.equiv.symm
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

private theorem abs_nonnegative {t : C} (ht : 0 ≤ t) : cutAbs t = t := by
  rw [cutAbs,posPart_of_nonneg ht,posPart_of_nonpos (neg_nonpos.mpr ht),_root_.add_zero]

/-- A uniform modulus for the actual exponential when the first argument
has a fixed finite upper bound. -/
theorem powerFamily_exp_window_modulus (S : C) {ε : Q} (hε : 0 < ε) :
    ∃ δ : Q, 0 < δ ∧ ∀ u v : C, u ≤ S → cutDistanceData.dist u v ≤ q δ →
      cutDistanceData.dist (ex u) (ex v) ≤ q ε := by
  obtain ⟨r,hr,hDer⟩ := jacobiExp_hasScalarCutDerivAt 0 1 ConstructiveRational.zero_lt_fraction_one
  obtain ⟨s,hs,hScale⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance (ex S+ex S) hε
  refine ⟨min r s,lt_min hr hs,fun u v hu huv => ?_⟩
  let t := v-u
  have ht : cutAbs t ≤ q (min r s) := by
    change cutDistanceData.dist v u ≤ q (min r s)
    exact (cutDistanceData.symmetric _ _).trans_le huv
  have htR := ht.trans (ofBase_le_iff.mpr (min_le_left r s))
  have htS := ht.trans (ofBase_le_iff.mpr (min_le_right r s))
  have hD : cutAbs (ex t-1-t) ≤ cutAbs t := by
    simpa only [_root_.zero_add,jacobiExp_zero,show q (1 : Q) = (1 : C) from rfl,one_mul] using hDer t htR
  have hNear : cutAbs (ex t-1) ≤ cutAbs t+cutAbs t := by
    calc
      _ = cutAbs ((ex t-1-t)+t) := by congr 1; ring
      _ ≤ cutAbs (ex t-1-t)+cutAbs t := cutAbs_add_le _ _
      _ ≤ _ := BracketedReal.add_le_add hD le_rfl
  have he : ex v = ex u*ex t := by
    have H := congrArg Subtype.val (cutExponentialTaylor.map_add u t)
    exact (congrArg ex (show v = u+t by dsimp [t]; ring)).trans H
  have hEx : ex u ≤ ex S := cutExponentialTaylor.monotone_exp hu
  have h0u : 0 ≤ ex u := (cutExponentialTaylor.equiv u).2.nonneg
  have h0S : 0 ≤ ex S := (cutExponentialTaylor.equiv S).2.nonneg
  rw [cutDistanceData.symmetric (ex u) (ex v)]
  change cutAbs (ex v-ex u) ≤ _
  rw [he,show ex u*ex t-ex u = ex u*(ex t-1) by ring]
  calc
    _ ≤ cutAbs (ex u)*cutAbs (ex t-1) := cutAbs_mul_le _ _
    _ ≤ ex S*(cutAbs t+cutAbs t) := by
      rw [abs_nonnegative h0u]
      exact mul_le_mul_of_nonnegative h0u (cutAbs_nonneg _) hEx hNear
    _ = (ex S+ex S)*cutAbs t := by ring
    _ ≤ (ex S+ex S)*q s := mul_le_mul_of_nonneg_left htS (_root_.add_nonneg h0S h0S)
    _ ≤ cutAbs (ex S+ex S)*q s := mul_le_mul_of_nonneg_right (le_cutAbs _) (ofBase_le_iff.mpr hs.le)
    _ ≤ _ := hScale

theorem power_le_argument_on_unit (em : ∀ P : Prop, P ∨ ¬ P)
    (p : C) (hp : 1 ≤ p) {t : C} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    cutNonnegativePower p hp t ≤ t := by
  have H := (cutNonnegativePower_admissible em p hp).convex
    0 1 t le_rfl momentPower_one_positive.nonneg ht ht1
  rwa [mul_zero,_root_.zero_add,mul_one,cutNonnegativePower_eq_zero hp le_rfl,
    cutNonnegativePower_one,mul_zero,_root_.zero_add,mul_one] at H

/-- The native powers depend uniformly continuously on their exponent
over every compact exponent interval and bounded nonnegative radius window. -/
theorem power_parameter_window_modulus (em : ∀ A : Prop, A ∨ ¬ A)
    (P B : C) (hP : 1 ≤ P) (hB : 0 ≤ B) {ε : Q} (hε : 0 < ε) :
    ∃ δ : Q, 0 < δ ∧ ∀ p s : C, ∀ hp : 1 ≤ p, ∀ hs : 1 ≤ s,
      p ≤ P → s ≤ P → cutDistanceData.dist p s ≤ q δ →
      LossWindowClose (cutNonnegativePower p hp) (cutNonnegativePower s hs) B ε := by
  let η : Q := min ε 1
  have hη : 0 < η := lt_min hε ConstructiveRational.zero_lt_fraction_one
  let a : PositiveCut := ⟨q η,ofBase_hasPositiveLowerBound hη⟩
  let b : PositiveCut := ⟨B+1,momentPower_one_positive.mono (le_add_of_nonneg_left hB)⟩
  let M := cutAbs (lg a)+cutAbs (lg b)
  have hM : 0 ≤ M := _root_.add_nonneg (cutAbs_nonneg _) (cutAbs_nonneg _)
  obtain ⟨ζ,hζ,hExp⟩ := powerFamily_exp_window_modulus (P*M) hε
  obtain ⟨δ,hδ,hScale⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance M hζ
  refine ⟨δ,hδ,fun p s hp hs hpP _ hps t ht htB => ?_⟩
  rcases cut_le_total_of_em em t (q η) with htη | hηt
  · have ht1 : t ≤ 1 := htη.trans (ofBase_le_iff.mpr (min_le_right ε 1))
    have hpt := power_le_argument_on_unit em p hp ht ht1
    have hst := power_le_argument_on_unit em s hs ht ht1
    have H : cutDistanceData.dist (cutNonnegativePower p hp t) (cutNonnegativePower s hs t) ≤ t := by
      apply (cutDistanceData_dist_le_iff ht).mpr
      exact ⟨hpt.trans (le_add_of_nonneg_left (cutNonnegativePower_nonneg s hs t)),
        hst.trans (le_add_of_nonneg_left (cutNonnegativePower_nonneg p hp t))⟩
    exact H.trans (htη.trans (ofBase_le_iff.mpr (min_le_left ε 1)))
  · let x : PositiveCut := ⟨t,a.2.mono hηt⟩
    have hLogLower : lg a ≤ lg x := cutExponentialTaylor.monotone_log hηt
    have hLogUpper : lg x ≤ lg b := cutExponentialTaylor.monotone_log
      (htB.trans (le_add_of_nonneg_right momentPower_one_positive.nonneg))
    have hLog : cutAbs (lg x) ≤ M := by
      apply (cutAbs_le_iff hM).mpr
      constructor
      · exact hLogUpper.trans ((le_cutAbs _).trans (le_add_of_nonneg_left (cutAbs_nonneg _)))
      · exact (neg_le_neg hLogLower).trans ((le_cutAbs (-(lg a))).trans
          ((cutAbs_neg _).trans_le (le_add_of_nonneg_right (cutAbs_nonneg _))))
    have hp0 : 0 ≤ p := momentPower_one_positive.nonneg.trans hp
    have hu : p*lg x ≤ P*M := (le_cutAbs _).trans
      ((cutAbs_mul_le p (lg x)).trans (by
        rw [abs_nonnegative hp0]
        exact mul_le_mul_of_nonnegative hp0 (cutAbs_nonneg _) hpP hLog))
    have hDiff : cutDistanceData.dist (p*lg x) (s*lg x) ≤ q ζ := by
      calc
        _ = cutAbs ((p-s)*lg x) := by change cutAbs _ = _; congr 1; ring
        _ ≤ cutAbs (p-s)*cutAbs (lg x) := cutAbs_mul_le _ _
        _ ≤ q δ*M := mul_le_mul_of_nonnegative (cutAbs_nonneg _) (cutAbs_nonneg _) hps hLog
        _ = M*q δ := _root_.mul_comm _ _
        _ ≤ cutAbs M*q δ := mul_le_mul_of_nonneg_right (le_cutAbs M) (ofBase_le_iff.mpr hδ.le)
        _ ≤ _ := hScale
    rw [cutNonnegativePower_eq_of_positive p hp x,cutNonnegativePower_eq_of_positive s hs x]
    exact hExp (p*lg x) (s*lg x) hu hDiff

def powerFamily (P : C) : Set (C → C) :=
  {φ | ∃ p : {p : C // 1 ≤ p}, p.1 ≤ P ∧ φ = cutNonnegativePower p.1 p.2}

theorem powerFamily_nonempty {P : C} (hP : 1 ≤ P) : (powerFamily P).Nonempty :=
  ⟨cutNonnegativePower 1 le_rfl,⟨1,le_rfl⟩,hP,rfl⟩

theorem powerFamily_admissible (em : ∀ A : Prop, A ∨ ¬ A) (P : C) :
    ∀ φ ∈ powerFamily P, AdmissibleLoss φ := by
  rintro φ ⟨p,_,rfl⟩
  exact cutNonnegativePower_admissible em p.1 p.2

/-- Compactness of the entire real power family in the exact loss topology. -/
theorem powerFamily_compact (em : ∀ A : Prop, A ∨ ¬ A) (P : C) (hP : 1 ≤ P) :
    HasLossOpenSubcovers.{u} (powerFamily P) := by
  intro I U hOpen hCover
  let V (i : I) : Set C := {p | ∃ hp : 1 ≤ p, cutNonnegativePower p hp ∈ U i}
  have hV : ∀ i, IsCutOpenIn cutDistanceData (Icc 1 P) (V i) := by
    intro i p hp hV
    obtain ⟨hpl,hU⟩ := hV
    obtain ⟨B,hB,r,hr,hNear⟩ := hOpen i (cutNonnegativePower p hpl)
      ⟨⟨p,hpl⟩,hp.2,rfl⟩ hU
    obtain ⟨δ,hδ,hMod⟩ := power_parameter_window_modulus em P B hP hB hr
    refine ⟨δ,hδ,fun s hs hdist => ⟨hs.1,?_⟩⟩
    exact hNear (cutNonnegativePower s hs.1) ⟨⟨s,hs.1⟩,hs.2,rfl⟩
      (hMod s p hs.1 hpl hs.2 hp.2 ((cutDistanceData.symmetric _ _).trans_le hdist))
  have hVCover : ∀ p ∈ Icc 1 P, ∃ i, p ∈ V i := by
    intro p hp
    obtain ⟨i,hi⟩ := hCover (cutNonnegativePower p hp.1) ⟨⟨p,hp.1⟩,hp.2,rfl⟩
    exact ⟨i,hp.1,hi⟩
  obtain ⟨L,hL⟩ := hasFiniteCutOpenSubcovers_cutIcc25 em hP I V hV hVCover
  refine ⟨L,?_⟩
  rintro φ ⟨p,hp,rfl⟩
  obtain ⟨i,hi,hpi,hU⟩ := hL p.1 ⟨p.2,hp⟩
  exact ⟨i,hi,hU⟩

theorem powerFamily_centeredEnvelope_eq (em : ∀ A : Prop, A ∨ ¬ A)
    (P : C) (hP : 1 ≤ P) (R r : C) (hR : HasPositiveLowerBound R) (hr : 0 ≤ r) :
    centeredEnvelope em (powerFamily P) (powerFamily_nonempty hP)
      (powerFamily_admissible em P) (powerFamily_compact.{u} em P hP) R r hR.nonneg hr =
      powerIncrementEnvelope em P hP R r hR hr := by
  apply BracketedReal.le_antisymm
  · apply (centeredEnvelope_spec em (powerFamily P) (powerFamily_nonempty hP)
      (powerFamily_admissible em P) (powerFamily_compact.{u} em P hP) R r hR.nonneg hr).2
    rintro φ ⟨p,hp,rfl⟩
    exact (powerIncrementEnvelope_spec em P hP R r hR hr).1 ⟨p,hp,rfl⟩
  · apply (powerIncrementEnvelope_spec em P hP R r hR hr).2
    rintro v ⟨p,hp,rfl⟩
    exact (centeredEnvelope_spec em (powerFamily P) (powerFamily_nonempty hP)
      (powerFamily_admissible em P) (powerFamily_compact.{u} em P hP) R r hR.nonneg hr).1
      (cutNonnegativePower p.1 p.2) ⟨p,hp,rfl⟩

variable {X : Type u} [MeasurableSpace X]

/-- The actual centred theorem applies to all powers p∈[1,P] under a
finite moment of order P-1, for every real P>1. -/
theorem powerFamily_hasCenteredMoment (em : ∀ A : Prop, A ∨ ¬ A)
    (μ : CutMeasure X) (d : DistanceData C X) (z : X) (P : C)
    (hP : HasPositiveLowerBound (P-1))
    (hMoment : HasFiniteValue μ (fun y => momentPower em (P-1) hP (d.dist z y))) :
    HasCenteredMoment em μ d (powerFamily P) (powerFamily_nonempty (sub_nonneg.mp hP.nonneg))
      (powerFamily_admissible em P) (powerFamily_compact.{u} em P (sub_nonneg.mp hP.nonneg)) z := by
  intro R hR
  have he : (fun y => centeredEnvelope em (powerFamily P) (powerFamily_nonempty (sub_nonneg.mp hP.nonneg))
      (powerFamily_admissible em P) (powerFamily_compact.{u} em P (sub_nonneg.mp hP.nonneg))
      R (d.dist z y) hR.nonneg (d.nonnegative z y)) =
      (fun y => powerIncrementEnvelope em P (sub_nonneg.mp hP.nonneg) R (d.dist z y) hR (d.nonnegative z y)) := by
    funext y
    exact powerFamily_centeredEnvelope_eq em P (sub_nonneg.mp hP.nonneg) R (d.dist z y) hR (d.nonnegative z y)
  rw [he]
  exact powerIncrementEnvelope_finite_of_moment em μ d z P hP hMoment R hR

end PhiMeans.ChoiceFree.PHI1
