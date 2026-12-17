module

public import PHI1Paper.Native.ChoiceFreeCutNonnegativePower
public import PHI1Paper.IntervalScalarCalculus
public import PHI1Paper.LossElementary
public import PHI1Paper.Native.ChoiceFreeCutScaleBalance

@[expose] public section

/-! # Supporting lines of nonnegative cut powers -/

namespace PhiMeans.ChoiceFree

open BracketedReal Set CutEuclidean

set_option autoImplicit false

local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
local notation "ex" => jacobiExp
local notation "lg" => cutExponentialTaylor.equiv.symm

private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2500) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc,neg_add_cancel,_root_.zero_add] using H

private theorem abs_nonnegative {x : C} (h : 0 ≤ x) : cutAbs x = x := by
  rw [cutAbs,posPart_of_nonneg h,posPart_of_nonpos (neg_nonpos.mpr h),_root_.add_zero]

private theorem ex_nonneg (x : C) : 0 ≤ ex x := (cutExponentialTaylor.equiv x).2.nonneg

private theorem ex_add (x y : C) : ex (x+y) = ex x*ex y :=
  congrArg Subtype.val (cutExponentialTaylor.map_add x y)

private theorem small_scale (c : C) {ε : Q} (hε : 0 < ε) :
    ∃ η : Q, 0 < η ∧ c*q η ≤ q ε := by
  obtain ⟨η,hη,h⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance c hε
  exact ⟨η,hη,(cut_mul_le_mul_right (le_cutAbs _) (ofBase_le_iff.mpr hη.le)).trans h⟩

private theorem ex_from_zero (ε : Q) (hε : 0 < ε) :
    ∃ δ : Q, 0 < δ ∧ ∀ x : C, cutAbs x ≤ q δ → cutAbs (ex x-1-x) ≤ q ε*cutAbs x := by
  obtain ⟨δ,hδ,hd⟩ := jacobiExp_hasScalarCutDerivAt 0 ε hε
  exact ⟨δ,hδ,fun x hx => by simpa only [_root_.zero_add,jacobiExp_zero,one_mul] using hd x hx⟩

private theorem exMode_uniformDerivative (k : C) (hk : 0 ≤ k) (a b : C) :
    HasUniformCutDerivativeOnInterval (fun t => ex (k*t)) (fun t => k*ex (k*t)) a b := by
  intro ε hε
  obtain ⟨η,hη,hscale⟩ := small_scale (ex (k*b)*k) hε
  obtain ⟨r,hr,hnear⟩ := ex_from_zero η hη
  obtain ⟨δ,hδ,hδr⟩ := small_scale k hr
  refine ⟨δ,hδ,fun x y _ hxy hyb hd => ?_⟩
  let t := y-x
  have ht : 0 ≤ t := sub_nonneg.mpr hxy
  change cutAbs t ≤ q δ at hd
  rw [abs_nonnegative ht] at hd
  have hstep : cutAbs (k*t) ≤ q r := by
    rw [abs_nonnegative (mul_nonneg hk ht)]
    exact (cut_mul_le_mul_left hd hk).trans hδr
  have hLe : ex (k*x) ≤ ex (k*b) :=
    cutExponentialTaylor.monotone_exp (cut_mul_le_mul_left (hxy.trans hyb) hk)
  change cutAbs (ex (k*y)-ex (k*x)-k*ex (k*x)*t) ≤ q ε*cutAbs t
  rw [show k*y = k*x+k*t by unfold t; ring,ex_add,
    show ex (k*x)*ex (k*t)-ex (k*x)-k*ex (k*x)*t = ex (k*x)*(ex (k*t)-1-k*t) by ring]
  calc
    _ ≤ cutAbs (ex (k*x))*cutAbs (ex (k*t)-1-k*t) := cutAbs_mul_le _ _
    _ ≤ ex (k*b)*(q η*(k*t)) := by
      rw [abs_nonnegative (ex_nonneg _)]
      refine mul_le_mul_of_nonnegative (ex_nonneg _) (cutAbs_nonneg _) hLe ?_
      simpa only [abs_nonnegative (mul_nonneg hk ht)] using hnear _ hstep
    _ = (ex (k*b)*k*q η)*t := by ring
    _ ≤ q ε*cutAbs t := by rw [abs_nonnegative ht]; exact cut_mul_le_mul_right hscale ht

private theorem uniformDerivative_nonneg_smul {f df : C → C} {a b k : C}
    (hk : 0 ≤ k) (h : HasUniformCutDerivativeOnInterval f df a b) :
    HasUniformCutDerivativeOnInterval (fun x => k*f x) (fun x => k*df x) a b := by
  intro ε hε
  obtain ⟨η,hη,hscale⟩ := small_scale k hε
  obtain ⟨δ,hδ,hlocal⟩ := h η hη
  refine ⟨δ,hδ,fun x y hxa hxy hyb hd => ?_⟩
  change cutAbs (k*f y-k*f x-k*df x*(y-x)) ≤ _
  rw [show k*f y-k*f x-k*df x*(y-x) = k*(f y-f x-df x*(y-x)) by ring]
  calc
    _ ≤ cutAbs k*cutAbs (f y-f x-df x*(y-x)) := cutAbs_mul_le _ _
    _ ≤ k*(q η*cutDistanceData.dist y x) := by
      rw [abs_nonnegative hk]
      exact cut_mul_le_mul_left (hlocal x y hxa hxy hyb hd) hk
    _ ≤ _ := by
      rw [← mul_assoc]
      exact cut_mul_le_mul_right hscale (cutDistanceData.nonnegative _ _)

private theorem endpoint_le_of_nonnegative_uniformDerivative {f df : C → C} {a b : C}
    (hab : a ≤ b) (h : HasUniformCutDerivativeOnInterval f df a b)
    (hs : ∀ t, a ≤ t → t ≤ b → 0 ≤ df t) : f a ≤ f b := by
  apply le_of_forall_le_add_ofBase
  intro ε hε
  obtain ⟨η,hη,hscale⟩ := small_scale (b-a) hε
  obtain ⟨δ,hδ,hlocal⟩ := h η hη
  have hEnd := cut_interval_induction_of_uniform_step hab hδ
    (P := fun t => f a ≤ f t.1+q η*(t.1-a))
    (by change f a ≤ f a+q η*(a-a); rw [sub_self,mul_zero,_root_.add_zero]) (by
      intro s t hst hshort hss
      let length := t.1-s.1
      have hlen : 0 ≤ length := sub_nonneg.mpr hst
      have hdist : cutDistanceData.dist t.1 s.1 = length := abs_nonnegative hlen
      have hr := hlocal s.1 t.1 s.2.1 hst t.2.2 (hdist.symm ▸ hshort)
      rw [hdist] at hr
      have hOne := (le_cutAbs (-(f t.1-f s.1-df s.1*length))).trans
        ((cutAbs_neg _).trans_le hr)
      have hd : 0 ≤ df s.1*length := mul_nonneg (hs _ s.2.1 s.2.2) hlen
      have hStep : f s.1 ≤ f t.1+q η*length := by
        have hH := BracketedReal.add_le_add hOne (le_rfl : f t.1 ≤ f t.1)
        have hL : f s.1 ≤ -(f t.1-f s.1-df s.1*length)+f t.1 :=
          (le_add_of_nonneg_right hd).trans_eq (by ring)
        exact (hL.trans hH).trans_eq (_root_.add_comm _ _)
      exact hss.trans ((BracketedReal.add_le_add hStep le_rfl).trans_eq (by
        change (f t.1+q η*length)+q η*(s.1-a) = f t.1+q η*(t.1-a)
        unfold length
        ring)))
  exact hEnd.trans (BracketedReal.add_le_add le_rfl ((_root_.mul_comm _ _).trans_le hscale))

/-- The Taylor cut exponential satisfies the Bernoulli tangent inequality
in its exponent, at every cut argument and every exponent at least one. -/
theorem one_add_mul_exp_sub_one_le_exp_mul (p z : C) (hp : 1 ≤ p) :
    1+p*(ex z-1) ≤ ex (p*z) := by
  have hOne : (0 : C) ≤ 1 := ofBase_le_iff.mpr (by decide : (0 : Q) ≤ 1)
  have hp₀ : 0 ≤ p := hOne.trans hp
  let f (t : C) := ex (p*t)-p*ex t
  let df (t : C) := p*ex (p*t)-p*ex t
  have hD (a b : C) : HasUniformCutDerivativeOnInterval f df a b := by
    have h₁ := exMode_uniformDerivative 1 hOne a b
    simp only [one_mul] at h₁
    exact (exMode_uniformDerivative p hp₀ a b).subPaths (uniformDerivative_nonneg_smul hp₀ h₁)
  have hI : f 0 ≤ f z := by
    apply BracketedReal.le_of_not_not_le
    intro hn
    apply cut_le_total_not_not 0 z
    intro h
    rcases h with hz | hz
    · exact hn (endpoint_le_of_nonnegative_uniformDerivative hz (hD 0 z) (fun t ht _ =>
        sub_nonneg.mpr (cut_mul_le_mul_left (cutExponentialTaylor.monotone_exp
          ((one_mul t).symm.trans_le (cut_mul_le_mul_right hp ht))) hp₀)))
    · have hneg : -f z ≤ -f 0 :=
        endpoint_le_of_nonnegative_uniformDerivative (f := fun t => -f t) (df := fun t => -df t) (a := z) (b := 0) hz (hD z 0).negate (fun t _ ht => by
          apply neg_nonneg.mpr
          apply sub_nonpos.mpr
          have h := cut_mul_le_mul_right hp (neg_nonneg.mpr ht)
          rw [show 1*(-t) = -(1*t) by ring,show p*(-t) = -(p*t) by ring,neg_le_neg_iff,one_mul] at h
          exact cut_mul_le_mul_left (cutExponentialTaylor.monotone_exp h) hp₀)
      exact hn (neg_le_neg_iff.mp hneg)
  change ex (p*0)-p*ex 0 ≤ ex (p*z)-p*ex z at hI
  rw [mul_zero,jacobiExp_zero,mul_one] at hI
  exact (show 1+p*(ex z-1) = 1-p+p*ex z by ring).trans_le (le_sub_iff_add_le.mp hI)

private theorem ex_log (x : PositiveCut) : ex (lg x) = x.1 :=
  congrArg Subtype.val (cutExponentialTaylor.equiv.apply_symm_apply x)

private theorem power_tangent_of_positive (p : C) (hp : 1 ≤ p) (x y : PositiveCut) :
    (cutPower x p).1+p*(cutPower x (p-1)).1*(y.1-x.1) ≤ (cutPower y p).1 := by
  let z := lg y-lg x
  have h := cut_mul_le_mul_left (one_add_mul_exp_sub_one_le_exp_mul p z hp) (ex_nonneg (p*lg x))
  have hright : ex (p*lg x)*ex (p*z) = (cutPower y p).1 := by
    rw [← ex_add,show p*lg x+p*z = p*lg y by unfold z; ring]
    rfl
  have hprod : ex (p*lg x)*ex z = (cutPower x (p-1)).1*y.1 := by
    rw [← ex_add,show p*lg x+z = (p-1)*lg x+lg y by unfold z; ring,ex_add,ex_log]
    rfl
  have hself : ex (p*lg x) = (cutPower x (p-1)).1*x.1 := by
    rw [← ex_log x]
    change ex (p*lg x) = ex ((p-1)*lg x)*ex (lg x)
    rw [← ex_add,show (p-1)*lg x+lg x = p*lg x by ring]
  rw [hright] at h
  calc
    _ = ex (p*lg x)+p*(ex (p*lg x)*ex z-ex (p*lg x)) := by
      rw [hprod]
      change ex (p*lg x)+p*(cutPower x (p-1)).1*(y.1-x.1) =
        ex (p*lg x)+p*((cutPower x (p-1)).1*y.1-ex (p*lg x))
      rw [hself]
      ring
    _ = ex (p*lg x)*(1+p*(ex z-1)) := by ring
    _ ≤ _ := h

/-- The nonnegative cut power lies above the supporting line of slope
p*x^(p-1) at each positively witnessed base x. The comparison point
may be zero or a cut whose equality to zero is undecided. -/
theorem cutNonnegativePower_tangent_le (p : C) (hp : 1 ≤ p) (x : PositiveCut)
    {y : C} (hy : 0 ≤ y) :
    (cutPower x p).1+p*(cutPower x (p-1)).1*(y-x.1) ≤ cutNonnegativePower p hp y := by
  apply BracketedReal.le_of_not_not_le
  intro hn
  have hNo : ¬ HasPositiveLowerBound y := by
    intro hy'
    apply hn
    rw [← show (cutPower (⟨y,hy'⟩ : PositiveCut) p).1 = cutNonnegativePower p hp y from
      (cutNonnegativePower_eq_of_positive p hp ⟨y,hy'⟩).symm]
    exact power_tangent_of_positive p hp x ⟨y,hy'⟩
  have hEq : y = 0 := BracketedReal.le_antisymm (cut_le_zero_of_not_hasPositiveLowerBound hNo) hy
  subst y
  apply hn
  rw [cutNonnegativePower_eq_zero hp le_rfl]
  have hx : (cutPower x p).1 = (cutPower x (p-1)).1*x.1 := by
    have H := cutPower_add_exponent x (p-1) 1
    rwa [sub_add_cancel,show cutPower x 1 = x from cutExponentialTaylor.power_one x] at H
  rw [hx,show (cutPower x (p-1)).1*x.1+p*(cutPower x (p-1)).1*(0-x.1) =
    (1-p)*((cutPower x (p-1)).1*x.1) by ring]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp)
    (mul_nonneg (cutPower x (p-1)).2.nonneg x.2.nonneg)

private theorem powerSplit_tangent (p : C) (hp : 1 ≤ p) (w : C)
    (hw : 0 ≤ w) (hcomp : 0 ≤ 1-w) (x y : PositiveCut)
    {t : C} (ht : 0 ≤ t) (ht' : t ≤ x.1+y.1) :
    w*cutNonnegativePower p hp x.1+(1-w)*cutNonnegativePower p hp y.1+
      p*(w*(cutPower x (p-1)).1-(1-w)*(cutPower y (p-1)).1)*(t-x.1) ≤
      w*cutNonnegativePower p hp t+(1-w)*cutNonnegativePower p hp (x.1+y.1-t) := by
  let u := x.1+y.1-t
  have hu : 0 ≤ u := sub_nonneg.mpr ht'
  have hx := cut_mul_le_mul_left (cutNonnegativePower_tangent_le p hp x ht) hw
  have hy := cut_mul_le_mul_left (cutNonnegativePower_tangent_le p hp y hu) hcomp
  rw [cutNonnegativePower_eq_of_positive p hp x,cutNonnegativePower_eq_of_positive p hp y]
  refine Eq.trans_le ?_ (BracketedReal.add_le_add hx hy)
  unfold u
  ring

/-- A positive split satisfying the explicit power balance minimizes
the full interval objective, including comparisons with its endpoints. -/
theorem isCutTwoPointLocation_of_power_balance (p : C) (hp : 1 ≤ p)
    (w : C) (hw : 0 ≤ w) (hcomp : 0 ≤ 1-w) (x y : PositiveCut)
    (hBalance : w*(cutPower x (p-1)).1 = (1-w)*(cutPower y (p-1)).1) :
    IsCutTwoPointLocation (cutNonnegativePower p hp) w x.1 y.1 := by
  intro t ht ht'
  have h := powerSplit_tangent p hp w hw hcomp x y ht ht'
  rwa [hBalance,sub_self,mul_zero,zero_mul,_root_.add_zero] at h

/-- A positively witnessed exponent makes the positive cut power
reflect weak order, without deciding equality of either base. -/
theorem le_of_cutPower_le_of_positive_exp {p : C} (hp : HasPositiveLowerBound p)
    {x y : PositiveCut} (h : (cutPower x p).1 ≤ (cutPower y p).1) : x.1 ≤ y.1 := by
  have H := cutExponentialTaylor.monotone_log h
  change lg (cutExponentialTaylor.equiv (p*lg x)) ≤ lg (cutExponentialTaylor.equiv (p*lg y)) at H
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at H
  rw [_root_.mul_comm p (lg x),_root_.mul_comm p (lg y)] at H
  have hLog := cutExponentialTaylor.monotone_exp (le_of_cut_mul_le_mul_right hp H)
  rwa [← ex_log x,← ex_log y]

private theorem noMinimizer_to_right_of_power_balance (p : C) (hp : 1 ≤ p)
    (hExp : HasPositiveLowerBound (p-1)) {w : C}
    (hw : HasPositiveLowerBound w) (hcomp : HasPositiveLowerBound (1-w))
    (x y : PositiveCut) (hBalance : w*(cutPower x (p-1)).1 = (1-w)*(cutPower y (p-1)).1)
    {t : C} (ht : 0 ≤ t) (hEnd : t ≤ x.1+y.1)
    (hBetter : w*cutNonnegativePower p hp t+(1-w)*cutNonnegativePower p hp (x.1+y.1-t) ≤
      w*cutNonnegativePower p hp x.1+(1-w)*cutNonnegativePower p hp y.1) :
    ¬ HasPositiveLowerBound (t-x.1) := by
  intro hRight
  have hHalf : HasPositiveLowerBound cutHalf := ofBase_hasPositiveLowerBound (natReciprocal_pos 1)
  let δ := cutHalf*(t-x.1)
  have hδ : HasPositiveLowerBound δ := hasPositiveLowerBound_mul hHalf hRight
  have hTwice : δ+δ = t-x.1 := cutHalf_mul_add_self _
  let m := x.1+δ
  let r := x.1+y.1-m
  have hDiff : t-m = δ := by
    have H := congrArg (fun u : C => u-δ) hTwice
    simpa only [m, sub_add_eq_sub_sub,add_sub_cancel_right] using H.symm
  have hm : HasPositiveLowerBound m := x.2.mono (le_add_of_nonneg_right hδ.nonneg)
  have hmt : m ≤ t := sub_nonneg.mp (hDiff.symm ▸ hδ.nonneg)
  have hml : m ≤ x.1+y.1 := hmt.trans hEnd
  have hr : HasPositiveLowerBound r := by
    have h := sub_nonneg.mpr hEnd
    exact hδ.mono ((le_add_of_nonneg_left h).trans_eq (by unfold r; rw [← hDiff]; ring))
  let M : PositiveCut := ⟨m,hm⟩
  let R : PositiveCut := ⟨r,hr⟩
  let f (z : C) := w*cutNonnegativePower p hp z+(1-w)*cutNonnegativePower p hp (x.1+y.1-z)
  let g := w*(cutPower M (p-1)).1-(1-w)*(cutPower R (p-1)).1
  have hL : M.1+R.1 = x.1+y.1 := by change m+r = _; unfold r; ring
  have hloc := isCutTwoPointLocation_of_power_balance p hp w hw.nonneg hcomp.nonneg x y hBalance
  have hFM : f x.1 ≤ f m := by
    unfold f
    rw [add_sub_cancel_left]
    exact hloc m hm.nonneg hml
  have hCut := powerSplit_tangent p hp w hw.nonneg hcomp.nonneg M R ht (hL.symm ▸ hEnd)
  rw [hL] at hCut
  have hStep : f m+p*g*(t-m) ≤ f t := hCut
  have hZero : p*g*(t-m) ≤ 0 := by
    have h : f m+p*g*(t-m) ≤ f m := hStep.trans (hBetter.trans_eq
      (show w*cutNonnegativePower p hp x.1+(1-w)*cutNonnegativePower p hp y.1 = f x.1 by
        unfold f; rw [add_sub_cancel_left]) |>.trans hFM)
    exact AddLeftReflectLE.le_of_add_le_add_left (by simpa only [_root_.add_zero] using h)
  have hg0 : g ≤ 0 := by
    have hp' : HasPositiveLowerBound p :=
      (ofBase_hasPositiveLowerBound (by decide : (0 : Q) < 1)).mono hp
    apply le_of_cut_mul_le_mul_right (hasPositiveLowerBound_mul hp' hδ)
    rw [zero_mul]
    exact (show g*(p*δ) = p*g*(t-m) by rw [hDiff]; ring).trans_le hZero
  have hRy : R.1 ≤ y.1 := by
    change x.1+y.1-m ≤ _
    unfold m
    exact (show x.1+y.1-(x.1+δ) = y.1-δ by ring).trans_le (sub_le_self _ hδ.nonneg)
  have hMx : (cutPower M (p-1)).1 ≤ (cutPower x (p-1)).1 := by
    apply le_of_cut_mul_le_mul_right hw
    rw [mul_comm _ w,mul_comm _ w,hBalance]
    exact (sub_nonpos.mp hg0).trans (cut_mul_le_mul_left (cutPower_monotone_base hExp.nonneg hRy) hcomp.nonneg)
  have hmx := le_of_cutPower_le_of_positive_exp hExp hMx
  change x.1+δ ≤ x.1 at hmx
  have hz : δ ≤ 0 := AddLeftReflectLE.le_of_add_le_add_left
    (by simpa only [_root_.add_zero] using hmx)
  obtain ⟨r₀,hr₀,hBelow⟩ := hδ
  exact (not_le_of_gt hr₀) (ofBase_le_iff.mp ((ofBase_le_of_lower hBelow).trans hz))

/-- The balanced power split is the only minimizer for a witnessed
positive exponent difference and positive weights on both atoms. -/
theorem eq_of_le_power_balance (p : C) (hp : 1 ≤ p) (hExp : HasPositiveLowerBound (p-1))
    {w : C} (hw : HasPositiveLowerBound w) (hcomp : HasPositiveLowerBound (1-w))
    (x y : PositiveCut) (hBalance : w*(cutPower x (p-1)).1 = (1-w)*(cutPower y (p-1)).1)
    {t : C} (ht : 0 ≤ t) (hEnd : t ≤ x.1+y.1)
    (hBetter : w*cutNonnegativePower p hp t+(1-w)*cutNonnegativePower p hp (x.1+y.1-t) ≤
      w*cutNonnegativePower p hp x.1+(1-w)*cutNonnegativePower p hp y.1) : t = x.1 := by
  have hRight := noMinimizer_to_right_of_power_balance p hp hExp hw hcomp x y hBalance ht hEnd hBetter
  let u := x.1+y.1-t
  have hu : 0 ≤ u := sub_nonneg.mpr hEnd
  have hul : u ≤ y.1+x.1 := (sub_le_self _ ht).trans_eq (_root_.add_comm _ _)
  have hc : 1-(1-w) = w := by ring
  have hBalance' : (1-w)*(cutPower y (p-1)).1 = (1-(1-w))*(cutPower x (p-1)).1 := by
    rw [hc]
    exact hBalance.symm
  have hBetter' : (1-w)*cutNonnegativePower p hp u+(1-(1-w))*cutNonnegativePower p hp (y.1+x.1-u) ≤
      (1-w)*cutNonnegativePower p hp y.1+(1-(1-w))*cutNonnegativePower p hp x.1 := by
    rw [hc,show y.1+x.1-u = t by unfold u; ring,_root_.add_comm _ (w*cutNonnegativePower p hp t),
      _root_.add_comm _ (w*cutNonnegativePower p hp x.1)]
    exact hBetter
  have hLeft := noMinimizer_to_right_of_power_balance p hp hExp hcomp (hc.symm ▸ hw)
    y x hBalance' hu hul hBetter'
  rw [show u-y.1 = x.1-t by unfold u; ring] at hLeft
  exact BracketedReal.le_antisymm (sub_nonpos.mp (cut_le_zero_of_not_hasPositiveLowerBound hRight))
    (sub_nonpos.mp (cut_le_zero_of_not_hasPositiveLowerBound hLeft))



end PhiMeans.ChoiceFree
