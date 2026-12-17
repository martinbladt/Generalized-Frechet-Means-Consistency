module

public import PHI1Paper.Native.ChoiceFreeCutNonnegativePower
public import PHI1Paper.Native.ChoiceFreeCutScaleBalance
public import PHI1ACFree.Native.ChoiceFreeUniformIntegral
@[expose] public section

/-! # The explicit split in the two-point power balance -/

namespace PhiMeans.ChoiceFree

open BracketedReal

set_option autoImplicit false

local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder

private def positiveOne : PositiveCut := ⟨1,ofBase_hasPositiveLowerBound (by decide : (0 : Q) < 1)⟩

private def posAdd (a b : PositiveCut) : PositiveCut :=
  ⟨a.1+b.1,a.2.mono (le_add_of_nonneg_right b.2.nonneg)⟩

private def posRatio (a b : PositiveCut) : PositiveCut :=
  ⟨cutRatio a.1 b.1 b.2,cutRatio_positive a.2 b.2⟩

private def posRecip (x : PositiveCut) : PositiveCut :=
  ⟨reciprocalPositive x.1 x.2,reciprocalPositive_hasPositiveLowerBound x.2⟩

private theorem cut_mul_cancel_pos {a b s : C} (hs : HasPositiveLowerBound s) (h : a*s = b*s) : a = b :=
  BracketedReal.le_antisymm (le_of_cut_mul_le_mul_right hs h.le) (le_of_cut_mul_le_mul_right hs h.ge)

/-- Composition of arbitrary real exponents on a positively witnessed base. -/
theorem cutPower_power (x : PositiveCut) (s t : C) :
    cutPower (cutPower x s) t = cutPower x (t*s) := by
  unfold cutPower CutExponential.power
  rw [cutExponentialTaylor.equiv.symm_apply_apply, _root_.mul_assoc]

/-- Exponentiation to a positively witnessed exponent is injective on positive bases. -/
theorem cutPower_injective_of_positive (σ : PositiveCut) : Function.Injective (fun x => cutPower x σ.1) := by
  intro x y h
  have H := congrArg (fun z => cutPower z (posRecip σ).1) h
  rw [cutPower_power,cutPower_power,show (posRecip σ).1*σ.1 = 1 from reciprocalPositive_signedMul σ.2] at H
  exact (cutExponentialTaylor.power_one x).symm.trans (H.trans (cutExponentialTaylor.power_one y))

private theorem cutPower_of_reciprocal (x σ : PositiveCut) :
    cutPower (cutPower x (posRecip σ).1) σ.1 = x := by
  rw [cutPower_power,show σ.1*(posRecip σ).1 = 1 from signedMul_reciprocalPositive σ.2]
  exact cutExponentialTaylor.power_one x

private theorem cutPower_mul_pos (a b : PositiveCut) (t : C) :
    (cutPower (positiveCutMul a b) t).1 = (cutPower a t).1*(cutPower b t).1 :=
  congrArg Subtype.val (cutExponentialTaylor.power_mul_base a b t)

private theorem cutPower_ratio_pos (a b : PositiveCut) (t : C) :
    cutPower (posRatio a b) t = posRatio (cutPower a t) (cutPower b t) := by
  have h : positiveCutMul (posRatio a b) b = a := Subtype.ext (cutRatio_mul_cancel _ _ b.2)
  have he := (cutPower_mul_pos (posRatio a b) b t).symm.trans (congrArg (fun x => (cutPower x t).1) h)
  apply Subtype.ext
  exact cut_mul_cancel_pos (cutPower b t).2 (he.trans (cutRatio_mul_cancel _ _ (cutPower b t).2).symm)

/-- The distance from the left endpoint in the displayed power split.
Here `σ` is the exponent excess `p-1` and the two weights are `a,b`. -/
def cutTwoPointPowerPart (L a b σ : PositiveCut) : PositiveCut :=
  let A := cutPower a (posRecip σ).1
  let B := cutPower b (posRecip σ).1
  positiveCutMul L (posRatio B (posAdd A B))

private theorem cutTwoPointPowerPart_mul_sum (L a b σ : PositiveCut) :
    let A := cutPower a (posRecip σ).1
    let B := cutPower b (posRecip σ).1
    (cutTwoPointPowerPart L a b σ).1*(A.1+B.1) = L.1*B.1 := by
  dsimp only
  let A := cutPower a (posRecip σ).1
  let B := cutPower b (posRecip σ).1
  let D := posAdd A B
  change (L.1*cutRatio B.1 D.1 D.2)*D.1 = L.1*B.1
  rw [_root_.mul_assoc,cutRatio_mul_cancel]

/-- The complementary explicit parts add to the original length. -/
theorem cutTwoPointPowerPart_add_swap (L a b σ : PositiveCut) :
    (cutTwoPointPowerPart L a b σ).1+(cutTwoPointPowerPart L b a σ).1 = L.1 := by
  let A := cutPower a (posRecip σ).1
  let B := cutPower b (posRecip σ).1
  apply cut_mul_cancel_pos (posAdd A B).2
  change (_+_)*(A.1+B.1) = L.1*(A.1+B.1)
  have h₀ : (cutTwoPointPowerPart L a b σ).1*(A.1+B.1) = L.1*B.1 :=
    cutTwoPointPowerPart_mul_sum L a b σ
  have h₁ := cutTwoPointPowerPart_mul_sum L b a σ
  change _*(B.1+A.1) = L.1*A.1 at h₁
  rw [_root_.add_comm B.1 A.1] at h₁
  rw [add_mul,h₀,h₁]
  ring

/-- The positive odds of the two-point split. -/
def cutTwoPointPowerOdds (a b σ : PositiveCut) : PositiveCut := cutPower (posRatio b a) (posRecip σ).1

/-- The ratio of the two explicit parts equals the power of the odds. -/
theorem cutTwoPointPowerPart_ratio (L a b σ : PositiveCut) :
    cutRatio (cutTwoPointPowerPart L a b σ).1 (cutTwoPointPowerPart L b a σ).1
      (cutTwoPointPowerPart L b a σ).2 =
      (cutTwoPointPowerOdds a b σ).1 := by
  let A := cutPower a (posRecip σ).1
  let B := cutPower b (posRecip σ).1
  let t := cutTwoPointPowerPart L a b σ
  let s := cutTwoPointPowerPart L b a σ
  rw [cutTwoPointPowerOdds,cutPower_ratio_pos]
  change cutRatio t.1 s.1 s.2 = cutRatio B.1 A.1 A.2
  apply cut_mul_cancel_pos s.2
  rw [cutRatio_mul_cancel]
  apply cut_mul_cancel_pos (posAdd A B).2
  change t.1*(A.1+B.1) = cutRatio B.1 A.1 A.2*s.1*(A.1+B.1)
  rw [cutTwoPointPowerPart_mul_sum]
  have h := cutTwoPointPowerPart_mul_sum L b a σ
  change s.1*(B.1+A.1) = L.1*A.1 at h
  rw [_root_.add_comm B.1 A.1] at h
  apply Eq.symm
  calc
    _ = L.1*(cutRatio B.1 A.1 A.2*A.1) := by
      rw [_root_.mul_assoc,h]
      ring
    _ = _ := by rw [cutRatio_mul_cancel]

/-- The ratio form also gives the displayed logistic normalization. -/
theorem cutTwoPointPowerPart_mul_one_add_odds (L a b σ : PositiveCut) :
    let r := (cutTwoPointPowerOdds a b σ).1
    (cutTwoPointPowerPart L a b σ).1*(1+r) = L.1*r := by
  dsimp only
  let t := cutTwoPointPowerPart L a b σ
  let s := cutTwoPointPowerPart L b a σ
  let r := (cutTwoPointPowerOdds a b σ).1
  have h : t.1 = r*s.1 :=
    (cutRatio_mul_cancel t.1 s.1 s.2).symm.trans
      (congrArg (fun z : C => z*s.1) (cutTwoPointPowerPart_ratio L a b σ))
  calc
    _ = t.1 + t.1*r := by change t.1*(1+r) = _; ring
    _ = (t.1+s.1)*r := by rw [h]; ring
    _ = _ := by rw [cutTwoPointPowerPart_add_swap L a b σ]

/-- The (p-1) power balance of the displayed split, proved in positive
cut arithmetic. -/
theorem cutTwoPointPowerPart_satisfies_balance (L a b σ : PositiveCut) :
    a.1*(cutPower (cutTwoPointPowerPart L a b σ) σ.1).1 =
      b.1*(cutPower (cutTwoPointPowerPart L b a σ) σ.1).1 := by
  let A := cutPower a (posRecip σ).1
  let B := cutPower b (posRecip σ).1
  let D := posAdd A B
  have hD : posAdd B A = D := Subtype.ext (_root_.add_comm _ _)
  change a.1*(cutPower (positiveCutMul L (posRatio B D)) σ.1).1 =
    b.1*(cutPower (positiveCutMul L (posRatio A (posAdd B A))) σ.1).1
  rw [hD,cutPower_mul_pos,cutPower_mul_pos,cutPower_ratio_pos,cutPower_ratio_pos]
  change a.1*((cutPower L σ.1).1*cutRatio (cutPower B σ.1).1 _ _) =
    b.1*((cutPower L σ.1).1*cutRatio (cutPower A σ.1).1 _ _)
  rw [show cutPower B σ.1 = b from cutPower_of_reciprocal b σ,
    show cutPower A σ.1 = a from cutPower_of_reciprocal a σ]
  unfold cutRatio
  ring

/-- Each positively witnessed split of the given length satisfies the
balance exactly when it is the explicit split. -/
theorem cutTwoPointPowerBalance_iff (L a b σ t s : PositiveCut) (hLen : t.1+s.1 = L.1) :
    a.1*(cutPower t σ.1).1 = b.1*(cutPower s σ.1).1 ↔
      t = cutTwoPointPowerPart L a b σ ∧ s = cutTwoPointPowerPart L b a σ := by
  constructor
  · intro h
    let A := cutPower a (posRecip σ).1
    let B := cutPower b (posRecip σ).1
    have hAB : positiveCutMul t A = positiveCutMul s B := by
      apply cutPower_injective_of_positive σ
      apply Subtype.ext
      rw [cutPower_mul_pos,cutPower_mul_pos,show cutPower A σ.1 = a from cutPower_of_reciprocal a σ,
        show cutPower B σ.1 = b from cutPower_of_reciprocal b σ, _root_.mul_comm _ a.1, _root_.mul_comm _ b.1]
      exact h
    have hCross : t.1*A.1 = s.1*B.1 := congrArg Subtype.val hAB
    have ht : t = cutTwoPointPowerPart L a b σ := by
      apply Subtype.ext
      apply cut_mul_cancel_pos (posAdd A B).2
      change t.1*(A.1+B.1) = (cutTwoPointPowerPart L a b σ).1*(A.1+B.1)
      have H : (cutTwoPointPowerPart L a b σ).1*(A.1+B.1) = L.1*B.1 :=
        cutTwoPointPowerPart_mul_sum L a b σ
      rw [H,mul_add,hCross,← add_mul,_root_.add_comm s.1 t.1,hLen]
    have hs : s = cutTwoPointPowerPart L b a σ := by
      apply Subtype.ext
      have H : t.1+s.1 = t.1+(cutTwoPointPowerPart L b a σ).1 :=
        hLen.trans ((congrArg Subtype.val ht).symm ▸ (cutTwoPointPowerPart_add_swap L a b σ).symm)
      exact add_left_cancel H
    exact ⟨ht,hs⟩
  · rintro ⟨rfl,rfl⟩
    exact cutTwoPointPowerPart_satisfies_balance L a b σ

/-- An interior solution to the two-point power balance exists and is unique. -/
theorem existsUnique_cutTwoPointPowerBalance (L a b σ : PositiveCut) :
    ∃! x : PositiveCut × PositiveCut, x.1.1+x.2.1 = L.1 ∧
      a.1*(cutPower x.1 σ.1).1 = b.1*(cutPower x.2 σ.1).1 := by
  refine ⟨(cutTwoPointPowerPart L a b σ,cutTwoPointPowerPart L b a σ),
    ⟨cutTwoPointPowerPart_add_swap L a b σ,cutTwoPointPowerPart_satisfies_balance L a b σ⟩,?_⟩
  intro x hx
  exact Prod.ext ((cutTwoPointPowerBalance_iff L a b σ x.1 x.2 hx.1).mp hx.2).1
    ((cutTwoPointPowerBalance_iff L a b σ x.1 x.2 hx.1).mp hx.2).2

private theorem cutExp_near_zero {u : Q} (hu : 0 < u) :
    ∃ δ > (0 : Q), ∀ z : C, -(q δ) ≤ z → z ≤ q δ →
      1-q u ≤ (cutExponentialTaylor.equiv z).1 ∧ (cutExponentialTaylor.equiv z).1 ≤ 1+q u := by
  obtain ⟨σ,hσ,hOsc⟩ := expTaylorLimit_hasSmallBaseOscillation (-1) 1 u hu
  obtain ⟨δ,hδ,hδσ⟩ := exists_between (lt_min (by decide : (0 : Q) < 1) hσ)
  have hδ₁ := hδσ.le.trans (min_le_left _ _)
  have hδσ' := hδσ.trans_le (min_le_right _ _)
  have hTop := hOsc (a := 0) (b := δ) (by decide) hδ₁ hδ.le (by rwa [sub_zero])
  have hBot := hOsc (a := -δ) (b := 0) (neg_le_neg_iff.mpr hδ₁) (by decide)
    (neg_nonpos.mpr hδ.le) (by rwa [zero_sub,neg_neg])
  rw [expTaylorLimit_zero] at hTop hBot
  refine ⟨δ,hδ,fun z hz₁ hz₂ => ⟨?_,?_⟩⟩
  · have H : q (-δ) ≤ z := (ofBase_neg δ).trans_le hz₁
    have H' := cutExponentialTaylor.monotone_exp H
    rw [cutExponentialTaylor_ofBase] at H'
    exact (sub_le_iff_le_add.mpr hBot).trans H'
  · exact (cutExponentialTaylor.monotone_exp hz₂).trans
      ((cutExponentialTaylor_ofBase δ).trans_le hTop)

/-- The odds of the two-point split approach one as the exponent tends
to infinity. The estimate is given by a rational lower threshold on `p-1`. -/
theorem cutTwoPointPowerOdds_at_infinity (a b : PositiveCut) {u : Q} (hu : 0 < u) :
    ∃ M > (0 : Q), ∀ σ : PositiveCut, q M ≤ σ.1 →
      1-q u ≤ (cutTwoPointPowerOdds a b σ).1 ∧ (cutTwoPointPowerOdds a b σ).1 ≤ 1+q u := by
  let ℓ := cutExponentialTaylor.equiv.symm (posRatio b a)
  obtain ⟨δ,hδ,hExp⟩ := cutExp_near_zero hu
  obtain ⟨B,hB,hAbs⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge (cutAbs ℓ)
  let M := fieldRatio B δ
  have hM : 0 < M := fieldRatio_pos hB hδ
  refine ⟨M,hM,fun σ hσ => ?_⟩
  let R := (posRecip σ).1
  have hR : 0 ≤ R := (posRecip σ).2.nonneg
  have hInv : R*σ.1 = 1 := reciprocalPositive_signedMul σ.2
  have hBound : R*cutAbs ℓ ≤ q δ := by
    apply le_of_cut_mul_le_mul_right σ.2
    rw [show (R*cutAbs ℓ)*σ.1 = (R*σ.1)*cutAbs ℓ by ring,hInv,one_mul]
    calc
      _ ≤ q B := hAbs
      _ = q δ * q M := by
        rw [← ofBase_mul,_root_.mul_comm δ M]
        exact congrArg ofBase (fieldRatio_mul_cancel _ _ hδ.ne').symm
      _ ≤ _ := cut_mul_le_mul_left hσ (ofBase_le_iff.mpr hδ.le)
  have hTop : R*ℓ ≤ q δ := (cut_mul_le_mul_left (le_cutAbs ℓ) hR).trans hBound
  have hBot : -(q δ) ≤ R*ℓ := by
    have H := (cut_mul_le_mul_left ((le_cutAbs (-ℓ)).trans_eq (cutAbs_neg ℓ)) hR).trans hBound
    rw [show R*(-ℓ) = -(R*ℓ) by ring] at H
    exact neg_le.mp H
  exact hExp (R*ℓ) hBot hTop

/-- In the infinite-exponent limit the left distance tends to the midpoint. -/
theorem cutTwoPointPowerPart_at_infinity (L a b : PositiveCut) {ε : Q} (hε : 0 < ε) :
    ∃ M > (0 : Q), ∀ σ : PositiveCut, q M ≤ σ.1 →
      cutDistanceData.dist (cutTwoPointPowerPart L a b σ).1 (L.1*q (natReciprocal 1)) ≤ q ε := by
  let c := L.1*q (natReciprocal 1)
  have hc : 0 ≤ c := mul_nonneg L.2.nonneg (ofBase_le_iff.mpr (natReciprocal_pos 1).le)
  have hcc : c+c = L.1 := by
    unfold c
    rw [← mul_add, ← ofBase_add, show natReciprocal 1+natReciprocal 1 = (1 : Q) by decide]
    have hOne : q (1 : Q) = (1 : C) := map_one (ofBaseRingHom : Q →+* C)
    rw [hOne,mul_one]
  obtain ⟨u,hu,hScale⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance c hε
  obtain ⟨M,hM,hOdds⟩ := cutTwoPointPowerOdds_at_infinity a b hu
  refine ⟨M,hM,fun σ hσ => ?_⟩
  let t := (cutTwoPointPowerPart L a b σ).1
  let r := cutTwoPointPowerOdds a b σ
  let D := posAdd positiveOne r
  have hD : 1 ≤ D.1 := le_add_of_nonneg_right r.2.nonneg
  have hNum : (t-c)*D.1 = c*(r.1-1) := by
    have h : t*(1+r.1) = L.1*r.1 := cutTwoPointPowerPart_mul_one_add_odds L a b σ
    change (t-c)*(1+r.1) = _
    rw [sub_mul,h,← hcc]
    ring
  have hScale' : c*q u ≤ q ε := (cut_mul_le_mul_right (le_cutAbs c) (ofBase_le_iff.mpr hu.le)).trans hScale
  obtain ⟨hLo,hHi⟩ := hOdds σ hσ
  have hA : c*(r.1-1) ≤ q ε :=
    (cut_mul_le_mul_left (sub_le_iff_le_add.mpr (hHi.trans_eq (_root_.add_comm _ _))) hc).trans hScale'
  have hB : c*(1-r.1) ≤ q ε :=
    (cut_mul_le_mul_left (sub_le_iff_le_add.mpr ((sub_le_iff_le_add.mp hLo).trans_eq (_root_.add_comm _ _))) hc).trans hScale'
  have hBudget : q ε ≤ q ε*D.1 := (mul_one _).symm.trans_le
    (cut_mul_le_mul_left hD (ofBase_le_iff.mpr hε.le))
  have he₁ : t-c ≤ q ε := le_of_cut_mul_le_mul_right D.2 (hNum.trans_le (hA.trans hBudget))
  have hNum' : (c-t)*D.1 = c*(1-r.1) := by
    rw [show (c-t)*D.1 = -((t-c)*D.1) by ring,hNum]
    ring
  have he₂ : c-t ≤ q ε := le_of_cut_mul_le_mul_right D.2 (hNum'.trans_le (hB.trans hBudget))
  exact (cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mpr
    ⟨(sub_le_iff_le_add.mp he₁).trans_eq (_root_.add_comm _ _),
      (sub_le_iff_le_add.mp he₂).trans_eq (_root_.add_comm _ _)⟩

/-- If the left weight is positively larger, the split tends to the
left endpoint as the positive exponent excess tends to zero. -/
theorem cutTwoPointPowerPart_at_one_of_leftWeight (L a b : PositiveCut)
    (hWeight : HasPositiveLowerBound (a.1-b.1)) {ε : Q} (hε : 0 < ε) :
    ∃ δ > (0 : Q), ∀ σ : PositiveCut, σ.1 ≤ q δ → (cutTwoPointPowerPart L a b σ).1 ≤ q ε := by
  let base := posRatio b a
  let ℓ := cutExponentialTaylor.equiv.symm base
  have hGap : HasPositiveLowerBound (1-base.1) := by
    have H := hasPositiveLowerBound_mul hWeight (posRecip a).2
    change HasPositiveLowerBound (1-b.1*(posRecip a).1)
    have h : a.1*(posRecip a).1 = 1 := signedMul_reciprocalPositive a.2
    rwa [sub_mul,h] at H
  obtain ⟨u,hu,hOne⟩ := hGap
  obtain ⟨η,hη,hExp⟩ := cutExp_near_zero hu
  have hη₀ : 0 ≤ q η := ofBase_le_iff.mpr hη.le
  have hArg : ℓ ≤ -(q η) := by
    have hBase : base.1 ≤ 1-q u := by
      have H := ofBase_le_of_lower hOne
      apply le_sub_iff_add_le.mpr
      rw [_root_.add_comm base.1]
      exact le_sub_iff_add_le.mp H
    have h := hExp (-(q η)) le_rfl ((neg_nonpos.mpr hη₀).trans hη₀)
    exact (cutExponentialTaylor.monotone_log (hBase.trans h.1)).trans_eq
      (cutExponentialTaylor.equiv.symm_apply_apply _)
  obtain ⟨v,hv,hScale⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance L.1 hε
  let p : PositiveCut := ⟨q v,ofBase_hasPositiveLowerBound hv⟩
  obtain ⟨l,_,hExpLow,_⟩ := expTaylorLimit_brackets_positive p
  let M := max 1 (-l)
  have hM : 0 < M := (by decide : (0 : Q) < 1).trans_le (le_max_left _ _)
  let δ := fieldRatio η M
  have hδ : 0 < δ := fieldRatio_pos hη hM
  refine ⟨δ,hδ,fun σ hσ => ?_⟩
  let R := (posRecip σ).1
  have hR : 0 ≤ R := (posRecip σ).2.nonneg
  have hMul : q M*q δ = q η := by
    rw [← ofBase_mul,_root_.mul_comm M δ,fieldRatio_mul_cancel _ _ hM.ne']
  have hBound : q M ≤ R*q η := by
    apply le_of_cut_mul_le_mul_right σ.2
    rw [show (R*q η)*σ.1 = (R*σ.1)*q η by ring,
      show R*σ.1 = 1 from reciprocalPositive_signedMul σ.2,one_mul]
    exact (cut_mul_le_mul_left hσ (ofBase_le_iff.mpr hM.le)).trans_eq hMul
  have hTime : R*ℓ ≤ q l := by
    have h := cut_mul_le_mul_left hArg hR
    rw [show R*(-q η) = -(R*q η) by ring] at h
    exact (h.trans (neg_le_neg hBound)).trans
      ((ofBase_neg M).symm.trans_le (ofBase_le_iff.mpr (neg_le.mp (le_max_right (1 : Q) (-l)))))
  have hOdds : (cutTwoPointPowerOdds a b σ).1 ≤ q v :=
    (cutExponentialTaylor.monotone_exp hTime).trans ((cutExponentialTaylor_ofBase l).trans_le hExpLow.le)
  let t := cutTwoPointPowerPart L a b σ
  let s := cutTwoPointPowerPart L b a σ
  let r := cutTwoPointPowerOdds a b σ
  have hS : s.1 ≤ L.1 := (le_add_of_nonneg_left t.2.nonneg).trans_eq (cutTwoPointPowerPart_add_swap L a b σ)
  have hTS : t.1 = r.1*s.1 :=
    (cutRatio_mul_cancel t.1 s.1 s.2).symm.trans
      (congrArg (fun z : C => z*s.1) (cutTwoPointPowerPart_ratio L a b σ))
  calc
    _ = r.1*s.1 := hTS
    _ ≤ q v*L.1 := mul_le_mul_of_nonnegative r.2.nonneg s.2.nonneg hOdds hS
    _ = L.1*q v := _root_.mul_comm _ _
    _ ≤ cutAbs L.1*q v := cut_mul_le_mul_right (le_cutAbs _) (ofBase_le_iff.mpr hv.le)
    _ ≤ _ := hScale

/-- If the right weight is positively larger, the split tends to the
right endpoint as the positive exponent excess tends to zero. -/
theorem cutTwoPointPowerPart_at_one_of_rightWeight (L a b : PositiveCut)
    (hWeight : HasPositiveLowerBound (b.1-a.1)) {ε : Q} (hε : 0 < ε) :
    ∃ δ > (0 : Q), ∀ σ : PositiveCut, σ.1 ≤ q δ →
      L.1-(cutTwoPointPowerPart L a b σ).1 ≤ q ε := by
  obtain ⟨δ,hδ,hLimit⟩ := cutTwoPointPowerPart_at_one_of_leftWeight L b a hWeight hε
  refine ⟨δ,hδ,fun σ hσ => ?_⟩
  rw [← cutTwoPointPowerPart_add_swap L a b σ,add_sub_cancel_left]
  exact hLimit σ hσ

/-- The nonnegative real-power loss with exponent one is the linear loss. -/
theorem cutNonnegativePower_one_of_nonnegative (x : C) (hx : 0 ≤ x) :
    cutNonnegativePower (1 : C) le_rfl x = x := by
  apply BracketedReal.eq_of_not_not_eq
  intro hNot
  have hPos : ¬ HasPositiveLowerBound x := by
    intro h
    apply hNot
    exact (cutNonnegativePower_eq_of_positive 1 le_rfl ⟨x,h⟩).trans
      (congrArg Subtype.val (cutExponentialTaylor.power_one ⟨x,h⟩))
  have h0 := cut_le_zero_of_not_hasPositiveLowerBound hPos
  exact hNot ((cutNonnegativePower_eq_zero le_rfl h0).trans (BracketedReal.le_antisymm h0 hx).symm)

/-- The two-atom objective minimized on the interval of length `L`. -/
def IsCutTwoPointPowerMinimizer (L a b p : C) (hp : 1 ≤ p) (t : C) : Prop :=
  0 ≤ t ∧ t ≤ L ∧ ∀ u : C, 0 ≤ u → u ≤ L →
    a*cutNonnegativePower p hp t+b*cutNonnegativePower p hp (L-t) ≤
      a*cutNonnegativePower p hp u+b*cutNonnegativePower p hp (L-u)

private theorem cutLinearTwoPointMinimizer_iff (L a b t : C) :
    IsCutTwoPointPowerMinimizer L a b 1 le_rfl t ↔
    0 ≤ t ∧ t ≤ L ∧ ∀ u : C, 0 ≤ u → u ≤ L → (a-b)*t ≤ (a-b)*u := by
  have hEq (u : C) (hu : 0 ≤ u) (hL : u ≤ L) :
      a*cutNonnegativePower 1 le_rfl u+b*cutNonnegativePower 1 le_rfl (L-u) = (a-b)*u+b*L := by
    rw [cutNonnegativePower_one_of_nonnegative u hu,
      cutNonnegativePower_one_of_nonnegative (L-u) (sub_nonneg.mpr hL)]
    ring
  refine ⟨?_,?_⟩
  · rintro ⟨ht₀,htL,h⟩
    refine ⟨ht₀,htL,fun u hu huL => ?_⟩
    have H := h u hu huL
    rw [hEq t ht₀ htL,hEq u hu huL] at H
    have H' := BracketedReal.add_le_add H (le_rfl : -(b*L) ≤ -(b*L))
    simpa only [_root_.add_assoc,add_neg_cancel,_root_.add_zero] using H'
  · rintro ⟨ht₀,htL,h⟩
    refine ⟨ht₀,htL,fun u hu huL => ?_⟩
    rw [hEq t ht₀ htL,hEq u hu huL]
    exact BracketedReal.add_le_add (h u hu huL) le_rfl

/-- For the linear loss a positively larger left weight makes the left
endpoint the unique minimizer. -/
theorem cutTwoPointPowerMinimizer_one_of_leftWeight {L a b t : C}
    (hL : 0 ≤ L) (h : HasPositiveLowerBound (a-b)) :
    IsCutTwoPointPowerMinimizer L a b 1 le_rfl t ↔ t = 0 := by
  rw [cutLinearTwoPointMinimizer_iff]
  constructor
  · rintro ⟨ht,_,hMin⟩
    have H := hMin 0 le_rfl hL
    rw [mul_zero,_root_.mul_comm (a-b) t,← zero_mul (a-b)] at H
    exact BracketedReal.le_antisymm (le_of_cut_mul_le_mul_right h H) ht
  · rintro rfl
    exact ⟨le_rfl,hL,fun u hu _ => (mul_zero _).trans_le (mul_nonneg h.nonneg hu)⟩

/-- For the linear loss a positively larger right weight makes the
right endpoint the unique minimizer. -/
theorem cutTwoPointPowerMinimizer_one_of_rightWeight {L a b t : C}
    (hL : 0 ≤ L) (h : HasPositiveLowerBound (b-a)) :
    IsCutTwoPointPowerMinimizer L a b 1 le_rfl t ↔ t = L := by
  rw [cutLinearTwoPointMinimizer_iff]
  constructor
  · rintro ⟨_,ht,hMin⟩
    have H := sub_nonpos.mpr (hMin L hL le_rfl)
    rw [show (a-b)*t-(a-b)*L = (L-t)*(b-a) by ring,← zero_mul (b-a)] at H
    exact BracketedReal.le_antisymm ht (sub_nonpos.mp (le_of_cut_mul_le_mul_right h H))
  · intro ht
    subst t
    refine ⟨hL,le_rfl,fun u _ hu => sub_nonneg.mp ?_⟩
    rw [show (a-b)*u-(a-b)*L = (L-u)*(b-a) by ring]
    exact mul_nonneg (sub_nonneg.mpr hu) h.nonneg

/-- Every point of the interval minimizes the linear loss at equal weights. -/
theorem cutTwoPointPowerMinimizer_one_of_equalWeight {L a b t : C} (h : a = b) :
    IsCutTwoPointPowerMinimizer L a b 1 le_rfl t ↔ 0 ≤ t ∧ t ≤ L := by
  rw [cutLinearTwoPointMinimizer_iff,h,sub_self]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,fun u _ _ => by rw [zero_mul,zero_mul]⟩⟩

end PhiMeans.ChoiceFree
