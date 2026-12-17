module

public import PHI1Paper.Native.ChoiceFreePHI1UniformFiniteIntegral
public import PHI1Paper.MeasureTailExhaustion

@[expose] public section

/-! Native signed finite-integral calculus and absolute continuity.
Source candidate: kernel and strict transitive axiom replay required. -/
namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2000) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H

variable {X : Type*} [MeasurableSpace X]

private theorem one_pos : HasPositiveLowerBound (1 : C) :=
  ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one

/-- The actual signed integral is independent of the decomposition into
nonnegative integrable summands. In particular centering finite radial
objectives agrees with subtraction of their ordinary objective values. -/
theorem signedValue_of_difference (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f p n : X → C} (hfm : HasMeasurableCutLowerRays f)
    (hp : ∀ x, 0 ≤ p x) (hn : ∀ x, 0 ≤ n x)
    (hpm : HasMeasurableCutLowerRays p) (hnm : HasMeasurableCutLowerRays n)
    (hP : HasFiniteValue μ p) (hN : HasFiniteValue μ n)
    (hF : HasFiniteAbsoluteValue μ f) (hEq : ∀ x, f x = p x-n x) :
    signedFiniteValue em μ f hF = finiteValue em μ p hp hP-finiteValue em μ n hn hN := by
  let u := fun x => posPart (f x)
  let v := fun x => posPart (-f x)
  have hu : ∀ x, 0 ≤ u x := fun x => posPart_nonneg _
  have hv : ∀ x, 0 ≤ v x := fun x => posPart_nonneg _
  have hum := (hfm.positivePart em).thresholds em
  have hvm := ((hfm.neg em).positivePart em).thresholds em
  let hU := hasFiniteValue_positivePart_of_absolute μ hF
  let hV := hasFiniteValue_negativePart_of_absolute μ hF
  let hL := hasFiniteValue_add em μ hu hn hum (hnm.thresholds em) hU hN
  let hR := hasFiniteValue_add em μ hv hp hvm (hpm.thresholds em) hV hP
  have he (x : X) : u x+n x = v x+p x := by
    have H : u x-v x = f x := by
      change posPart (f x)-posPart (-f x) = f x
      rw [sub_eq_add_neg,posPart_add_neg_posPart_neg]
    calc
      u x+n x = (u x-v x)+v x+n x := by ring
      _ = v x+p x := by rw [H,hEq x]; ring
  have H := finiteValue_congr em μ (fun x => _root_.add_nonneg (hu x) (hn x))
    (fun x => _root_.add_nonneg (hv x) (hp x)) hL hR he
  rw [finiteValue_add em μ hu hn hum (hnm.thresholds em) hU hN hL,
      finiteValue_add em μ hv hp hvm (hpm.thresholds em) hV hP hR] at H
  change finiteValue em μ u hu hU-finiteValue em μ v hv hV = _
  calc
    _ = (finiteValue em μ u hu hU+finiteValue em μ n hn hN)-
      (finiteValue em μ v hv hV+finiteValue em μ n hn hN) := by ring
    _ = _ := by rw [H]; ring

/-- Finite absolute value is closed under differences. -/
theorem finiteAbsoluteValue_sub (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f g : X → C} (hf : HasMeasurableCutLowerRays f) (hg : HasMeasurableCutLowerRays g)
    (hF : HasFiniteAbsoluteValue μ f) (hG : HasFiniteAbsoluteValue μ g) :
    HasFiniteAbsoluteValue μ (fun x => f x-g x) := by
  apply hasFiniteValue_mono μ (hasFiniteValue_add em μ (fun x => cutAbs_nonneg (f x))
    (fun x => cutAbs_nonneg (g x)) ((hf.absolute em).thresholds em)
    ((hg.absolute em).thresholds em) hF hG)
  intro x
  change cutAbs (f x-g x) ≤ cutAbs (f x)+cutAbs (g x)
  rw [sub_eq_add_neg]
  exact (cutAbs_add_le _ _).trans_eq (by rw [cutAbs_neg])

/-- Monotonicity of the actual signed integral needs no representation. -/
theorem signedValue_mono (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f g : X → C} (hf : HasMeasurableCutLowerRays f) (hg : HasMeasurableCutLowerRays g)
    (hF : HasFiniteAbsoluteValue μ f) (hG : HasFiniteAbsoluteValue μ g)
    (h : ∀ x, f x ≤ g x) : signedFiniteValue em μ f hF ≤ signedFiniteValue em μ g hG := by
  let fp := fun x => posPart (f x)
  let fn := fun x => posPart (-f x)
  let gp := fun x => posPart (g x)
  let gn := fun x => posPart (-g x)
  have hfp : ∀ x, 0 ≤ fp x := fun x => posPart_nonneg _
  have hfn : ∀ x, 0 ≤ fn x := fun x => posPart_nonneg _
  have hgp : ∀ x, 0 ≤ gp x := fun x => posPart_nonneg _
  have hgn : ∀ x, 0 ≤ gn x := fun x => posPart_nonneg _
  have hfpm := (hf.positivePart em).thresholds em
  have hfnm := ((hf.neg em).positivePart em).thresholds em
  have hgpm := (hg.positivePart em).thresholds em
  have hgnm := ((hg.neg em).positivePart em).thresholds em
  let hFP := hasFiniteValue_positivePart_of_absolute μ hF
  let hFN := hasFiniteValue_negativePart_of_absolute μ hF
  let hGP := hasFiniteValue_positivePart_of_absolute μ hG
  let hGN := hasFiniteValue_negativePart_of_absolute μ hG
  let hL := hasFiniteValue_add em μ hfp hgn hfpm hgnm hFP hGN
  let hR := hasFiniteValue_add em μ hgp hfn hgpm hfnm hGP hFN
  have hPoint (x : X) : fp x+gn x ≤ gp x+fn x := by
    have Hf : fp x-fn x = f x := by
      change posPart (f x)-posPart (-f x) = _
      rw [sub_eq_add_neg,posPart_add_neg_posPart_neg]
    have Hg : gp x-gn x = g x := by
      change posPart (g x)-posPart (-g x) = _
      rw [sub_eq_add_neg,posPart_add_neg_posPart_neg]
    calc
      _ = (fp x-fn x)+(fn x+gn x) := by ring
      _ ≤ (gp x-gn x)+(fn x+gn x) :=
        BracketedReal.add_le_add (by rw [Hf,Hg]; exact h x) le_rfl
      _ = _ := by ring
  have H := finiteValue_mono em μ (fun x => _root_.add_nonneg (hfp x) (hgn x))
    (fun x => _root_.add_nonneg (hgp x) (hfn x)) hL hR hPoint
  rw [finiteValue_add em μ hfp hgn hfpm hgnm hFP hGN hL,
    finiteValue_add em μ hgp hfn hgpm hfnm hGP hFN hR] at H
  change finiteValue em μ fp hfp hFP-finiteValue em μ fn hfn hFN ≤
    finiteValue em μ gp hgp hGP-finiteValue em μ gn hgn hGN
  calc
    _ = (finiteValue em μ fp hfp hFP+finiteValue em μ gn hgn hGN)-
      (finiteValue em μ fn hfn hFN+finiteValue em μ gn hgn hGN) := by ring
    _ ≤ (finiteValue em μ gp hgp hGP+finiteValue em μ fn hfn hFN)-
      (finiteValue em μ fn hfn hFN+finiteValue em μ gn hgn hGN) := sub_le_sub_right H _
    _ = _ := by ring

/-- A positive shift turns a signed observable into a nonnegative one.
The upper bound is twice the envelope, not the uncentred loss. -/
theorem shiftedSigned_finite (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f H : X → C} (hH : ∀ x, 0 ≤ H x) (hmH : HasMeasurableCutLowerRays H)
    (hFH : HasFiniteValue μ H) (hBound : ∀ x, cutAbs (f x) ≤ H x) :
    HasFiniteValue μ (fun x => f x+H x) :=
  hasFiniteValue_mono μ (hasFiniteValue_add em μ hH hH (hmH.thresholds em)
    (hmH.thresholds em) hFH hFH) (fun x =>
      BracketedReal.add_le_add ((le_cutAbs (f x)).trans (hBound x)) le_rfl)

theorem shiftedSigned_nonnegative {f H : X → C} (hH : ∀ x, 0 ≤ H x)
    (hBound : ∀ x, cutAbs (f x) ≤ H x) (x : X) : 0 ≤ f x+H x := by
  have h := (cutAbs_le_iff (hH x)).mp (hBound x)
  calc
    0 = f x+(-f x) := by ring
    _ ≤ f x+H x := BracketedReal.add_le_add le_rfl h.2

theorem signedValue_shift (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f H : X → C} (hfm : HasMeasurableCutLowerRays f)
    (hH : ∀ x, 0 ≤ H x) (hmH : HasMeasurableCutLowerRays H)
    (hFH : HasFiniteValue μ H) (hBound : ∀ x, cutAbs (f x) ≤ H x) :
    signedFiniteValue em μ f (hasFiniteValue_mono μ hFH hBound) =
      finiteValue em μ (fun x => f x+H x) (shiftedSigned_nonnegative hH hBound)
        (shiftedSigned_finite em μ hH hmH hFH hBound)-finiteValue em μ H hH hFH :=
  signedValue_of_difference em μ hfm (shiftedSigned_nonnegative hH hBound) hH
    (hfm.add em hmH) hmH (shiftedSigned_finite em μ hH hmH hFH hBound) hFH
    (hasFiniteValue_mono μ hFH hBound) (fun _ => by ring)

/-- Finite-integral distance bound for signed observables with a common
absolute envelope. Shift both by the same H; the shift cancels exactly. -/
theorem signedValue_dist_le_of_const_add_error
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (hProb : μ.total = 1)
    {f g H e : X → C} (hfm : HasMeasurableCutLowerRays f) (hgm : HasMeasurableCutLowerRays g)
    (hH : ∀ x, 0 ≤ H x) (hmH : HasMeasurableCutLowerRays H) (hFH : HasFiniteValue μ H)
    (hf : ∀ x, cutAbs (f x) ≤ H x) (hg : ∀ x, cutAbs (g x) ≤ H x)
    (he : ∀ x, 0 ≤ e x) (hme : HasMeasurableCutLowerRays e) (hE : HasFiniteValue μ e)
    {b : C} (hb : 0 ≤ b) (hClose : ∀ x, cutDistanceData.dist (f x) (g x) ≤ e x+b) :
    cutDistanceData.dist (signedFiniteValue em μ f (hasFiniteValue_mono μ hFH hf))
      (signedFiniteValue em μ g (hasFiniteValue_mono μ hFH hg)) ≤ finiteValue em μ e he hE+b := by
  rw [signedValue_shift em μ hfm hH hmH hFH hf,signedValue_shift em μ hgm hH hmH hFH hg]
  change cutAbs ((_ - finiteValue em μ H hH hFH)-(_ - finiteValue em μ H hH hFH)) ≤ _
  rw [show ∀ a c d : C, (a-d)-(c-d) = a-c from fun a c d => by ring]
  apply finiteValue_dist_le_of_const_add_error em μ hProb
    (shiftedSigned_nonnegative hH hf) (shiftedSigned_nonnegative hH hg) he
    (hfm.add em hmH) (hgm.add em hmH) hme
    (shiftedSigned_finite em μ hH hmH hFH hf) (shiftedSigned_finite em μ hH hmH hFH hg) hE hb
  intro x
  change cutAbs ((f x+H x)-(g x+H x)) ≤ _
  rw [show (f x+H x)-(g x+H x) = f x-g x by ring]
  exact hClose x

/-- A simple nonnegative function is its own greatest simple minorant. -/
theorem simple_hasFiniteValue (μ : CutMeasure X) (s : CutSimpleFunction X) :
    HasFiniteValue μ s.toFun := ⟨s.integral μ,fun t ht => CutSimpleFunction.integral_mono μ (fun x => (ht x).2)⟩

theorem finiteValue_simple (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    (s : CutSimpleFunction X) (hs : ∀ x, 0 ≤ s.toFun x) :
    finiteValue em μ s.toFun hs (simple_hasFiniteValue μ s) = s.integral μ := by
  apply BracketedReal.le_antisymm
  · exact (finiteValue_spec em μ hs (simple_hasFiniteValue μ s)).2 _
      (fun t ht => CutSimpleFunction.integral_mono μ (fun x => (ht x).2))
  · exact (finiteValue_spec em μ hs (simple_hasFiniteValue μ s)).1 s (fun x => ⟨hs x,le_rfl⟩)

/-- Restriction to an arbitrary measurable event preserves finiteness.
The construction uses relational indicators, not membership decisions. -/
theorem finiteRestrict_nonnegative_le (em : ∀ P : Prop, P ∨ ¬ P)
    {H : X → C} (hH : ∀ x, 0 ≤ H x) (E : Set X) (hE : MeasurableSet E) (x : X) :
    0 ≤ cutRelationalRestrict em E hE H x ∧ cutRelationalRestrict em E hE H x ≤ H x := by
  rcases em (x ∈ E) with hx | hx
  · rw [cutRelationalRestrict_mem em E hE H hx]; exact ⟨hH x,le_rfl⟩
  · rw [cutRelationalRestrict_not_mem em E hE H hx]; exact ⟨le_rfl,hH x⟩

theorem finiteRestrict_finite (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {H : X → C} (hH : ∀ x, 0 ≤ H x) (hFH : HasFiniteValue μ H) (E : Set X) (hE : MeasurableSet E) :
    HasFiniteValue μ (cutRelationalRestrict em E hE H) :=
  hasFiniteValue_mono μ hFH (fun x => (finiteRestrict_nonnegative_le em hH E hE x).2)

/-- Absolute continuity of the actual finite lower integral.  First
truncate H at a single integer chosen for the current tolerance; then
bound its restriction by the truncation residual plus a bounded indicator. -/
theorem finiteRestrict_small_of_small_mass
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {H : X → C} (hH : ∀ x, 0 ≤ H x) (hmH : HasMeasurableCutLowerRays H)
    (hFH : HasFiniteValue μ H) {ε : Q} (hε : 0 < ε) :
    ∃ η : Q, 0 < η ∧ ∀ (E : Set X) (hE : MeasurableSet E), μ.value E hE ≤ q η →
      finiteValue em μ (cutRelationalRestrict em E hE H)
        (fun x => (finiteRestrict_nonnegative_le em hH E hE x).1)
        (finiteRestrict_finite em μ hH hFH E hE) ≤ q ε := by
  obtain ⟨δ,hδ,hδε⟩ := UniformSimpleApproximation.exists_rational_half hε
  let hTail (n : ℕ) := hmH.integerTail em n
  obtain ⟨N,hN⟩ := finiteIntegerTruncation_error_small em μ hH hFH hTail δ hδ
  let g := relationalIntegerTruncation H N hTail em
  let e := fun x => H x-g x
  have he (x : X) : 0 ≤ e x := sub_nonneg.mpr (finiteIntegerTruncation_nonnegative_le em hH hTail N x).2
  have hme : HasMeasurableCutLowerRays e := hmH.sub em (hmH.integerTruncate em hTail N)
  let hFe := hasFiniteValue_integerTruncationError em μ hH hFH hTail N
  let B : C := ((N+1 : ℕ) : C)
  have hB (x : X) : g x ≤ B := (le_cutAbs _).trans (cutAbs_relationalIntegerTruncation_le H N hTail em x)
  -- Positivity of the cap is obtained independently of the carrier.
  have hB0 : 0 ≤ B := by
    change (0 : C) ≤ ((N+1 : ℕ) : C)
    rw [← map_natCast (show Q →+* C from ofBaseRingHom) (N+1)]
    apply ofBase_le_iff.mpr
    have hnat : ∀ n : ℕ, (0 : Q) ≤ (n : Q) := by
      intro n
      induction n with
      | zero => rw [Nat.cast_zero]
      | succ n ih => rw [Nat.cast_succ]; exact _root_.add_nonneg ih ConstructiveRational.zero_lt_fraction_one.le
    exact hnat (N+1)
  obtain ⟨η,hη,hTol⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance B hδ
  refine ⟨η,hη,fun E hE hMass => ?_⟩
  let s := CutSimpleFunction.relationalIndicator em E hE B
  let j := cutRelationalRestrict em E hE (fun _ : X => B)
  have hJ (x : X) : j x = s.toFun x := by
    dsimp only [j,s]
    rcases em (x ∈ E) with hx | hx
    · rw [cutRelationalRestrict_mem em E hE (fun _ : X => B) hx,
        CutSimpleFunction.relationalIndicator_mem em E hE B hx]
    · rw [cutRelationalRestrict_not_mem em E hE (fun _ : X => B) hx,
        CutSimpleFunction.relationalIndicator_not_mem em E hE B hx]
  have hj (x : X) : 0 ≤ j x := (finiteRestrict_nonnegative_le em (fun _ => hB0) E hE x).1
  have hmj : HasMeasurableCutLowerRays j := (HasMeasurableCutLowerRays.const em B).restrict em E hE
  have hs (x : X) : 0 ≤ s.toFun x := (hJ x) ▸ hj x
  have hFj : HasFiniteValue μ j := hasFiniteValue_mono μ (simple_hasFiniteValue μ s) (fun x => (hJ x).le)
  have hIj : finiteValue em μ j hj hFj ≤ q δ := by
    rw [finiteValue_congr em μ hj hs hFj (simple_hasFiniteValue μ s) hJ,
      finiteValue_simple em μ s hs]
    change (CutSimpleFunction.relationalIndicator em E hE B).integral μ ≤ _
    rw [CutSimpleFunction.relationalIndicator_integral]
    exact (mul_le_mul_of_nonneg_left hMass hB0).trans
      ((mul_le_mul_of_nonneg_right (le_cutAbs B) (ofBase_le_iff.mpr hη.le)).trans hTol)
  let hSum := hasFiniteValue_add em μ he hj (hme.thresholds em) (hmj.thresholds em) hFe hFj
  have hPoint (x : X) : cutRelationalRestrict em E hE H x ≤ e x+j x := by
    rcases em (x ∈ E) with hx | hx
    · rw [cutRelationalRestrict_mem em E hE H hx]
      have hjx : j x = B := cutRelationalRestrict_mem em E hE (fun _ : X => B) hx
      rw [hjx]
      calc
        H x = e x+g x := by dsimp [e]; ring
        _ ≤ e x+B := BracketedReal.add_le_add le_rfl (hB x)
    · rw [cutRelationalRestrict_not_mem em E hE H hx]
      exact _root_.add_nonneg (he x) (hj x)
  have Hle := finiteValue_mono em μ
    (fun x => (finiteRestrict_nonnegative_le em hH E hE x).1)
    (fun x => _root_.add_nonneg (he x) (hj x))
    (finiteRestrict_finite em μ hH hFH E hE) hSum hPoint
  rw [finiteValue_add em μ he hj (hme.thresholds em) (hmj.thresholds em) hFe hFj hSum] at Hle
  exact Hle.trans ((BracketedReal.add_le_add (hN N le_rfl) hIj).trans_eq (by rw [← ofBase_add,hδε]))

/-- Canonical measurable exhaustion gives integrable tails with no chosen
subsequence of cores. -/
theorem finiteTail_small_of_exhaustion
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {H : X → C} (hH : ∀ x, 0 ≤ H x) (hmH : HasMeasurableCutLowerRays H)
    (hFH : HasFiniteValue μ H) (K : ℕ → Set X) (hK : ∀ n, MeasurableSet (K n))
    (hMono : ∀ ⦃i j : ℕ⦄, i ≤ j → K i ⊆ K j) (hExhaust : (⋃ n, K n) = univ)
    {ε : Q} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      finiteValue em μ (cutRelationalRestrict em (K n)ᶜ (hK n).compl H)
        (fun x => (finiteRestrict_nonnegative_le em hH (K n)ᶜ (hK n).compl x).1)
        (finiteRestrict_finite em μ hH hFH (K n)ᶜ (hK n).compl) ≤ q ε := by
  obtain ⟨η,hη,hSmall⟩ := finiteRestrict_small_of_small_mass em μ hH hmH hFH hε
  obtain ⟨N,hN⟩ := μ.eventually_complement_le_of_exhaustion_of_excludedMiddle em K hK hMono hExhaust hη
  exact ⟨N,fun n hn => hSmall (K n)ᶜ (hK n).compl (hN n hn)⟩

/-- Integrating a pointwise inlier/outlier score estimate requires only the
actual signed lower integral. In particular no represented L1 tail score
is needed. The inlier score is the relational indicator of a measurable set. -/
theorem signedValue_lower_of_inlierTailScore
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (hProb : μ.total = 1)
    {f W : X → C} (hfm : HasMeasurableCutLowerRays f) (hF : HasFiniteAbsoluteValue μ f)
    (hW : ∀ y, 0 ≤ W y) (hmW : HasMeasurableCutLowerRays W) (hFW : HasFiniteValue μ W)
    (E : Set X) (hE : MeasurableSet E) {k D s : C}
    (hk : 0 ≤ k) (hD : 0 ≤ D) (hs : HasPositiveLowerBound s)
    (hPoint : ∀ y, cutRelationalRestrict em E hE (fun _ : X => k) y-D-s*W y ≤ f y) :
    k*μ.value E hE-D-s*finiteValue em μ W hW hFW ≤ signedFiniteValue em μ f hF := by
  let p := cutRelationalRestrict em E hE (fun _ : X => k)
  let n := fun y => s*W y+D
  let g := fun y => p y-n y
  let S := CutSimpleFunction.relationalIndicator em E hE k
  have hp (y : X) : 0 ≤ p y := (finiteRestrict_nonnegative_le em (fun _ => hk) E hE y).1
  have hpm : HasMeasurableCutLowerRays p := (HasMeasurableCutLowerRays.const em k).restrict em E hE
  have hpEq (y : X) : p y = S.toFun y := by
    dsimp only [p,S]
    rcases em (y ∈ E) with hy | hy
    · rw [cutRelationalRestrict_mem em E hE (fun _ : X => k) hy,
        CutSimpleFunction.relationalIndicator_mem em E hE k hy]
    · rw [cutRelationalRestrict_not_mem em E hE (fun _ : X => k) hy,
        CutSimpleFunction.relationalIndicator_not_mem em E hE k hy]
  have hpS (y : X) : 0 ≤ S.toFun y := (hpEq y) ▸ hp y
  have hP : HasFiniteValue μ p := hasFiniteValue_mono μ (simple_hasFiniteValue μ S) (fun y => (hpEq y).le)
  have hIp : finiteValue em μ p hp hP = k*μ.value E hE := by
    rw [finiteValue_congr em μ hp hpS hP (simple_hasFiniteValue μ S) hpEq,
      finiteValue_simple em μ S hpS]
    exact CutSimpleFunction.relationalIndicator_integral em μ E hE k
  have hn (y : X) : 0 ≤ n y := _root_.add_nonneg (mul_nonneg hs.nonneg (hW y)) hD
  have hnm : HasMeasurableCutLowerRays n :=
    ((HasMeasurableCutLowerRays.const em s).mul em hmW).add em (HasMeasurableCutLowerRays.const em D)
  have hN : HasFiniteValue μ n := hasFiniteValue_of_affine_domination μ hW hs hD hFW (fun _ => le_rfl)
  have hIn := finiteValue_le_affine em μ hW hn hFW hN hs hD (fun _ => le_rfl)
  rw [hProb,mul_one] at hIn
  have hG : HasFiniteAbsoluteValue μ g := by
    apply hasFiniteValue_mono μ (hasFiniteValue_add em μ hp hn (hpm.thresholds em) (hnm.thresholds em) hP hN)
    intro y
    apply (cutAbs_le_iff (_root_.add_nonneg (hp y) (hn y))).mpr
    constructor
    · exact (sub_le_self _ (hn y)).trans (le_add_of_nonneg_right (hn y))
    · rw [neg_sub]
      exact (sub_le_self _ (hp y)).trans (le_add_of_nonneg_left (hp y))
  have hgm : HasMeasurableCutLowerRays g := hpm.sub em hnm
  have hI := signedValue_of_difference em μ hgm hp hn hpm hnm hP hN hG (fun _ => rfl)
  rw [hIp] at hI
  have hLe := signedValue_mono em μ hgm hfm hG hF (fun y => by
    change p y-(s*W y+D) ≤ f y
    rw [show p y-(s*W y+D) = p y-D-s*W y by ring]
    exact hPoint y)
  calc
    _ = k*μ.value E hE-(s*finiteValue em μ W hW hFW+D) := by ring
    _ ≤ k*μ.value E hE-finiteValue em μ n hn hN := sub_le_sub_left hIn _
    _ = signedFiniteValue em μ g hG := hI.symm
    _ ≤ _ := hLe

end PhiMeans.ChoiceFree.PHI1
