module

public import PHI1Paper.TwoPointGeodesic
public import PHI1Paper.CutIntervalCompactness
public import PHI1ACFree.CompactArgminCompactness

@[expose] public section

/-! # The entire two-point mean set is a nonempty closed interval -/
namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal PHI1ACFree.CompactAnalysis
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

theorem twoPoint_abs_nonnegative {t : C} (ht : 0 ≤ t) : cutAbs t=t := by
  rw [cutAbs,posPart_of_nonneg ht,posPart_of_nonpos (neg_nonpos.mpr ht),_root_.add_zero]

def twoPointScalarCriterion (φ : C → C) (w L t : C) : C := w*φ t+(1-w)*φ (L-t)

def twoPointScalarArgmin (φ : C → C) (w L : C) : Set C :=
  cutArgminSet (twoPointScalarCriterion φ w L) (Icc 0 L)

theorem twoPointScalarCriterion_lipschitz (em : ∀ P : Prop, P ∨ ¬ P)
    (φ : C → C) (hφ : AdmissibleLoss φ) (L w : PositiveCut)
    (hw : HasPositiveLowerBound (1-w.1)) {s t : C} (hs : s ∈ Icc 0 L.1) (ht : t ∈ Icc 0 L.1) :
    cutDistanceData.dist (twoPointScalarCriterion φ w.1 L.1 s)
      (twoPointScalarCriterion φ w.1 L.1 t) ≤ φ (L.1+1)*cutDistanceData.dist s t := by
  let M := φ (L.1+1)
  have hLoss (a b : C) (ha : a ∈ Icc 0 L.1) (hb : b ∈ Icc 0 L.1) :
      cutAbs (φ a-φ b) ≤ M*cutAbs (a-b) :=
    cutAbs_loss_sub_le_of_convex_domination hφ.convex hφ.nonnegative
      (hφ.monotone em) (hφ.monotone em) (fun _ _ => le_rfl) hb.1 ha.1 hb.2 ha.2
  have hRest : cutAbs (φ (L.1-s)-φ (L.1-t)) ≤ M*cutAbs (s-t) := by
    have H := hLoss (L.1-s) (L.1-t)
      ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩ ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
    rw [show (L.1-s)-(L.1-t)=-(s-t) by ring,cutAbs_neg] at H
    exact H
  change cutAbs ((w.1*φ s+(1-w.1)*φ (L.1-s))-(w.1*φ t+(1-w.1)*φ (L.1-t))) ≤ _
  rw [show (w.1*φ s+(1-w.1)*φ (L.1-s))-(w.1*φ t+(1-w.1)*φ (L.1-t)) =
    w.1*(φ s-φ t)+(1-w.1)*(φ (L.1-s)-φ (L.1-t)) by ring]
  calc
    _ ≤ cutAbs (w.1*(φ s-φ t))+cutAbs ((1-w.1)*(φ (L.1-s)-φ (L.1-t))) := cutAbs_add_le _ _
    _ ≤ cutAbs w.1*cutAbs (φ s-φ t)+cutAbs (1-w.1)*cutAbs (φ (L.1-s)-φ (L.1-t)) :=
      BracketedReal.add_le_add (cutAbs_mul_le _ _) (cutAbs_mul_le _ _)
    _ = w.1*cutAbs (φ s-φ t)+(1-w.1)*cutAbs (φ (L.1-s)-φ (L.1-t)) := by
      rw [twoPoint_abs_nonnegative w.2.nonneg,twoPoint_abs_nonnegative hw.nonneg]
    _ ≤ w.1*(M*cutAbs (s-t))+(1-w.1)*(M*cutAbs (s-t)) := BracketedReal.add_le_add
      (mul_le_mul_of_nonneg_left (hLoss s t hs ht) w.2.nonneg)
      (mul_le_mul_of_nonneg_left hRest hw.nonneg)
    _ = _ := by change _ = M*cutAbs (s-t); ring

theorem twoPointScalarCriterion_modulus (em : ∀ P : Prop, P ∨ ¬ P)
    (φ : C → C) (hφ : AdmissibleLoss φ) (L w : PositiveCut)
    (hw : HasPositiveLowerBound (1-w.1)) :
    CutUniformScalarModulus cutDistanceData (Icc 0 L.1) (twoPointScalarCriterion φ w.1 L.1) := by
  have hOne : (0 : C) ≤ 1 := ofBase_le_iff.mpr ConstructiveRational.zero_lt_fraction_one.le
  have hM : 0 ≤ φ (L.1+1) := hφ.nonnegative _ (_root_.add_nonneg L.2.nonneg hOne)
  intro ε hε
  obtain ⟨δ,hδ,hSmall⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance (φ (L.1+1)) hε
  refine ⟨δ,hδ,fun x hx y hy hxy => ?_⟩
  have H := (twoPointScalarCriterion_lipschitz em φ hφ L w hw hx hy).trans
    ((mul_le_mul_of_nonneg_left hxy hM).trans
      ((mul_le_mul_of_nonneg_right (le_cutAbs _) (ofBase_le_iff.mpr hδ.le)).trans hSmall))
  exact ((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mp H).1

theorem twoPointScalarArgmin_nonempty_compact (em : ∀ P : Prop, P ∨ ¬ P)
    (φ : C → C) (hφ : AdmissibleLoss φ) (L w : PositiveCut)
    (hw : HasPositiveLowerBound (1-w.1)) :
    (twoPointScalarArgmin φ w.1 L.1).Nonempty ∧
      HasFiniteCutOpenSubcovers.{0,0} cutDistanceData (twoPointScalarArgmin φ w.1 L.1) :=
  ⟨cutArgminSet_nonempty_of_compact_of_em cutDistanceData
      (hasFiniteCutOpenSubcovers_cutIcc25 em L.2.nonneg) ⟨0,le_rfl,L.2.nonneg⟩
      (twoPointScalarCriterion_modulus em φ hφ L w hw) em,
    cutArgminSet_compact_of_compact_of_em cutDistanceData
      (hasFiniteCutOpenSubcovers_cutIcc25 em L.2.nonneg) ⟨0,le_rfl,L.2.nonneg⟩
      (twoPointScalarCriterion_modulus em φ hφ L w hw) em⟩

theorem twoPointScalarCriterion_chord (φ : C → C) (hφ : AdmissibleLoss φ)
    (L w : PositiveCut) (hw : HasPositiveLowerBound (1-w.1))
    {x z : C} (hx : x ∈ Icc 0 L.1) (hz : z ∈ Icc 0 L.1)
    {a : C} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    twoPointScalarCriterion φ w.1 L.1 ((1-a)*x+a*z) ≤
      (1-a)*twoPointScalarCriterion φ w.1 L.1 x+a*twoPointScalarCriterion φ w.1 L.1 z := by
  have H₁ := mul_le_mul_of_nonneg_left (hφ.convex x z a hx.1 hz.1 ha ha1) w.2.nonneg
  have H₂ := mul_le_mul_of_nonneg_left
    (hφ.convex (L.1-x) (L.1-z) a (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hz.2) ha ha1) hw.nonneg
  unfold twoPointScalarCriterion
  rw [show L.1-((1-a)*x+a*z)=(1-a)*(L.1-x)+a*(L.1-z) by ring]
  exact (BracketedReal.add_le_add H₁ H₂).trans_eq (by ring)

theorem twoPointScalarArgmin_orderConvex (em : ∀ P : Prop, P ∨ ¬ P)
    (φ : C → C) (hφ : AdmissibleLoss φ) (L w : PositiveCut)
    (hw : HasPositiveLowerBound (1-w.1)) {x z : C}
    (hx : x ∈ twoPointScalarArgmin φ w.1 L.1) (hz : z ∈ twoPointScalarArgmin φ w.1 L.1)
    {y : C} (hxy : x ≤ y) (hyz : y ≤ z) : y ∈ twoPointScalarArgmin φ w.1 L.1 := by
  rcases em (HasPositiveLowerBound (z-x)) with hGap | hGap
  · let a := cutRatio (y-x) (z-x) hGap
    have ha : 0 ≤ a := mul_nonneg (sub_nonneg.mpr hxy)
      (reciprocalPositive_hasPositiveLowerBound hGap).nonneg
    have ha1 : a ≤ 1 := by
      apply le_of_cut_mul_le_mul_right hGap
      rw [cutRatio_mul_cancel,one_mul]
      exact sub_le_sub_right hyz x
    have hMix : (1-a)*x+a*z=y := by
      calc
        _ = x+a*(z-x) := by ring
        _ = y := by rw [cutRatio_mul_cancel]; ring
    have H := twoPointScalarCriterion_chord φ hφ L w hw hx.1 hz.1 ha ha1
    rw [hMix,← hx.value_eq hz] at H
    have H' : twoPointScalarCriterion φ w.1 L.1 y ≤ twoPointScalarCriterion φ w.1 L.1 x :=
      H.trans_eq (by ring)
    exact ⟨⟨hx.1.1.trans hxy,hyz.trans hz.1.2⟩,fun s hs => H'.trans (hx.2 s hs)⟩
  · have hZX : z ≤ x := sub_nonpos.mp (cut_le_zero_of_not_hasPositiveLowerBound hGap)
    have hY : y=x := BracketedReal.le_antisymm (hyz.trans hZX) hxy
    exact hY.symm ▸ hx

theorem twoPointScalarArgmin_is_interval (em : ∀ P : Prop, P ∨ ¬ P)
    (φ : C → C) (hφ : AdmissibleLoss φ) (L w : PositiveCut)
    (hw : HasPositiveLowerBound (1-w.1)) :
    ∃ l r : C, 0 ≤ l ∧ l ≤ r ∧ r ≤ L.1 ∧ twoPointScalarArgmin φ w.1 L.1=Icc l r := by
  obtain ⟨hNe,hCompact⟩ := twoPointScalarArgmin_nonempty_compact em φ hφ L w hw
  have hId : CutUniformScalarModulus cutDistanceData (twoPointScalarArgmin φ w.1 L.1) (fun t => t) := by
    intro ε hε
    exact ⟨ε,hε,fun x _ y _ hxy => ((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mp hxy).1⟩
  have hNeg : CutUniformScalarModulus cutDistanceData (twoPointScalarArgmin φ w.1 L.1) (fun t => -t) := by
    intro ε hε
    refine ⟨ε,hε,fun x _ y _ hxy => ?_⟩
    have H := neg_le_neg (((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mp hxy).2)
    exact (show -x = -(x+q ε)+q ε by ring).trans_le
      (BracketedReal.add_le_add H le_rfl)
  obtain ⟨l,hl⟩ := exists_isCutMinOn_of_compact_of_em cutDistanceData hCompact hNe hId em
  obtain ⟨r,hr⟩ := exists_isCutMinOn_of_compact_of_em cutDistanceData hCompact hNe hNeg em
  have hlr : l ≤ r := hl.2 r hr.1
  refine ⟨l,r,hl.1.1.1,hlr,hr.1.1.2,?_⟩
  ext t
  exact ⟨fun ht => ⟨hl.2 t ht,neg_le_neg_iff.mp (hr.2 t ht)⟩,
    fun ht => twoPointScalarArgmin_orderConvex em φ hφ L w hw hl.1 hr.1 ht.1 ht.2⟩

theorem normalizedTwoPointMeanSet_eq_scalar_image (em : ∀ P : Prop, P ∨ ¬ P)
    (φ : C → C) (hφ : AdmissibleLoss φ) (L w : PositiveCut)
    (hw : HasPositiveLowerBound (1-w.1)) :
    normalizedTwoPointMeanSet em L w hw φ =
      {u | ∃ t : C, t ∈ twoPointScalarArgmin φ w.1 L.1 ∧ u=cutRatio t L.1 L.2} := by
  ext u
  constructor
  · rintro ⟨t,ht,hU⟩
    have H := (twoPointInterval_mem_iff_location em L w hw φ hφ.nonnegative t).mp ht
    have hSum : t.1+(L.1-t.1)=L.1 := by ring
    refine ⟨t.1,⟨t.2,fun s hs => ?_⟩,hU⟩
    have H' := H s hs.1 (hSum.symm ▸ hs.2)
    rwa [hSum] at H'
  · rintro ⟨t,ht,hU⟩
    refine ⟨⟨t,ht.1⟩,?_,hU⟩
    apply (twoPointInterval_mem_iff_location em L w hw φ hφ.nonnegative ⟨t,ht.1⟩).mpr
    intro s hs hsSum
    have hSum : t+(L.1-t)=L.1 := by ring
    rw [hSum] at hsSum ⊢
    exact ht.2 s ⟨hs,hsSum⟩

/-- The article's actual normalized mean set A_phi(w,L) is a nonempty
closed interval, including losses with nonunique two-point means. -/
theorem normalizedTwoPointMeanSet_is_interval (em : ∀ P : Prop, P ∨ ¬ P)
    (φ : C → C) (hφ : AdmissibleLoss φ) (L w : PositiveCut)
    (hw : HasPositiveLowerBound (1-w.1)) :
    ∃ l r : C, 0 ≤ l ∧ l ≤ r ∧ r ≤ 1 ∧ normalizedTwoPointMeanSet em L w hw φ=Icc l r := by
  obtain ⟨l,r,hl,hlr,hr,hSet⟩ := twoPointScalarArgmin_is_interval em φ hφ L w hw
  have hRatio (a b : C) (hab : a ≤ b) : cutRatio a L.1 L.2 ≤ cutRatio b L.1 L.2 := by
    apply le_of_cut_mul_le_mul_right L.2
    rwa [cutRatio_mul_cancel,cutRatio_mul_cancel]
  refine ⟨cutRatio l L.1 L.2,cutRatio r L.1 L.2,?_,hRatio l r hlr,?_,?_⟩
  · apply le_of_cut_mul_le_mul_right L.2
    rwa [zero_mul,cutRatio_mul_cancel]
  · apply le_of_cut_mul_le_mul_right L.2
    rwa [cutRatio_mul_cancel,one_mul]
  · rw [normalizedTwoPointMeanSet_eq_scalar_image em φ hφ L w hw,hSet]
    ext u
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨hRatio l t ht.1,hRatio t r ht.2⟩
    · intro hu
      have hLower := mul_le_mul_of_nonneg_right hu.1 L.2.nonneg
      have hUpper := mul_le_mul_of_nonneg_right hu.2 L.2.nonneg
      rw [cutRatio_mul_cancel] at hLower hUpper
      refine ⟨u*L.1,⟨hLower,hUpper⟩,?_⟩
      apply twoPoint_mul_cancel_eq L.2
      rw [cutRatio_mul_cancel]

end PhiMeans.ChoiceFree.PHI1
