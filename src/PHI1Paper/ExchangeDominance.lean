module

public import PHI1Paper.Native.ChoiceFreeCutFiniteIntegralApproximation
public import PHI1Paper.Native.ChoiceFreeCutMetricExchange
public import PHI1Paper.BorelDistanceTools

@[expose] public section

/-! # Exchange dominance for actual finite lower integrals
Candidate source. The eventwise comparison avoids introducing a global
integral representation for the two radial losses. The geometric/density
hypotheses needed to supply event domination and a positive gap are separate.
-/
namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2500) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2500) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H

variable {X : Type*} [MeasurableSpace X]

/-- On a region, every measurable event has at least as much mass under μ
as under ν. The region itself need not be supplied as measurable. -/
def EventDominatesOn (μ ν : CutMeasure X) (A : Set X) : Prop :=
  ∀ E : Set X, ∀ hE : MeasurableSet E, E ⊆ A → ν.value E hE ≤ μ.value E hE

/-- Event domination transfers to every nonnegative simple function
vanishing off the comparison region. Empty cells cause no problem. -/
theorem simpleIntegral_le_of_eventDomination (em : ∀ P : Prop, P ∨ ¬ P)
    (μ ν : CutMeasure X) (A : Set X) (hDom : EventDominatesOn μ ν A)
    (s : CutSimpleFunction X) (hs : ∀ x, 0 ≤ s.toFun x)
    (hZero : ∀ x, x ∉ A → s.toFun x = 0) : s.integral ν ≤ s.integral μ := by
  unfold CutSimpleFunction.integral FiniteMeasurablePartition.integral
  apply sumFin_le_sumFin
  intro i
  let E := s.partition.cell i
  let hE := s.partition.measurable_cell i
  change s.coeff i * ν.value E hE ≤ s.coeff i * μ.value E hE
  rcases em (∃ x : X, x ∈ E ∧ x ∉ A) with hOutside | hOutside
  · obtain ⟨x,hx,hxA⟩ := hOutside
    have he : s.coeff i = 0 := (s.represents i x hx).symm.trans (hZero x hxA)
    rw [he,zero_mul,zero_mul]
  · have hEA : E ⊆ A := by
      intro x hx
      exact (em (x ∈ A)).elim id (fun hn => (hOutside ⟨x,hx,hn⟩).elim)
    rcases em (∃ x : X, x ∈ E) with hNonempty | hEmpty
    · obtain ⟨x,hx⟩ := hNonempty
      have hc : 0 ≤ s.coeff i := (s.represents i x hx) ▸ hs x
      exact cut_mul_le_mul_left (hDom E hE hEA) hc
    · have he : E = ∅ := Set.ext (fun x => ⟨fun hx => (hEmpty ⟨x,hx⟩).elim,False.elim⟩)
      have hn := (ν.value_congr he hE MeasurableSet.empty).trans ν.value_empty
      have hm := (μ.value_congr he hE MeasurableSet.empty).trans μ.value_empty
      rw [hn,hm]

/-- Quantitative comparison of actual lower integrals. A single event B
with a strict mass gap and a positive lower bound for g suffices. -/
theorem finiteValue_gap_of_eventDomination (em : ∀ P : Prop, P ∨ ¬ P)
    (μ ν : CutMeasure X) (A B : Set X) (hB : MeasurableSet B) (hBA : B ⊆ A)
    (hDom : EventDominatesOn μ ν A) {g : X → C} (hg : ∀ x, 0 ≤ g x)
    (hZero : ∀ x, x ∉ A → g x = 0) (hμ : HasFiniteValue μ g) (hν : HasFiniteValue ν g)
    {c : C} (hc : 0 ≤ c) (hCore : ∀ x ∈ B, c ≤ g x) :
    finiteValue em ν g hg hν + c*(μ.value B hB-ν.value B hB) ≤ finiteValue em μ g hg hμ := by
  let J := CutSimpleFunction.relationalIndicator em B hB c
  have hJ0 (x : X) : 0 ≤ J.toFun x := by
    rcases em (x ∈ B) with hx | hx
    · rw [show J.toFun x = c from CutSimpleFunction.relationalIndicator_mem em B hB c hx]
      exact hc
    · rw [show J.toFun x = 0 from CutSimpleFunction.relationalIndicator_not_mem em B hB c hx]
  have hJg (x : X) : J.toFun x ≤ g x := by
    rcases em (x ∈ B) with hx | hx
    · rw [show J.toFun x = c from CutSimpleFunction.relationalIndicator_mem em B hB c hx]
      exact hCore x hx
    · rw [show J.toFun x = 0 from CutSimpleFunction.relationalIndicator_not_mem em B hB c hx]
      exact hg x
  let D := c*(μ.value B hB-ν.value B hB)
  have hBound : finiteValue em ν g hg hν ≤ finiteValue em μ g hg hμ-D := by
    apply (finiteValue_spec em ν hg hν).2
    intro s hs
    let T := (s.add (J.smul (-1))).map posPart
    have ht (x : X) : T.toFun x = posPart (s.toFun x-J.toFun x) := by
      change posPart (s.toFun x+(-1)*J.toFun x) = _
      congr 1
      ring
    have ht0 (x : X) : 0 ≤ T.toFun x := by rw [ht]; exact posPart_nonneg _
    have htZero (x : X) (hx : x ∉ A) : T.toFun x = 0 := by
      rw [ht]
      apply posPart_of_nonpos
      apply sub_nonpos.mpr
      exact ((hs x).2.trans_eq (hZero x hx)).trans (hJ0 x)
    have hMinor : Minorant g (J.add T) := by
      intro x
      change 0 ≤ J.toFun x+T.toFun x ∧ J.toFun x+T.toFun x ≤ g x
      refine ⟨BracketedReal.add_nonneg (hJ0 x) (ht0 x),?_⟩
      have h := (posPart_le_iff.mpr ⟨sub_le_sub_right (hs x).2 _,sub_nonneg.mpr (hJg x)⟩ :
        posPart (s.toFun x-J.toFun x) ≤ g x-J.toFun x)
      have H := BracketedReal.add_le_add (le_rfl : J.toFun x ≤ J.toFun x) h
      rw [← ht] at H
      exact H.trans_eq (by ring)
    have hPoint (x : X) : s.toFun x ≤ (J.add T).toFun x := by
      change s.toFun x ≤ J.toFun x+T.toFun x
      rw [ht]
      have H := BracketedReal.add_le_add (le_rfl : J.toFun x ≤ J.toFun x)
        (le_posPart (s.toFun x-J.toFun x))
      have he : J.toFun x+(s.toFun x-J.toFun x) = s.toFun x := by ring
      rwa [he] at H
    have h1 := CutSimpleFunction.integral_mono ν hPoint
    have h2 := simpleIntegral_le_of_eventDomination em μ ν A hDom T ht0 htZero
    have h3 := (finiteValue_spec em μ hg hμ).1 (J.add T) hMinor
    rw [CutSimpleFunction.integral_add] at h1 h3
    have hJν : J.integral ν = c*ν.value B hB := CutSimpleFunction.relationalIndicator_integral em ν B hB c
    have hJμ : J.integral μ = c*μ.value B hB := CutSimpleFunction.relationalIndicator_integral em μ B hB c
    rw [hJν] at h1
    rw [hJμ] at h3
    have H := (BracketedReal.add_le_add h1 (le_rfl : D ≤ D)).trans_eq
      (show c*ν.value B hB+T.integral ν+D = c*μ.value B hB+T.integral ν by dsimp [D]; ring)
    exact le_sub_iff_add_le.mpr (H.trans ((BracketedReal.add_le_add le_rfl h2).trans h3))
  exact le_sub_iff_add_le.mp hBound

/-- Actual finite lower-integral change of variables, even when no
simple L1 representation is supplied. -/
theorem finiteValue_map_of_comp (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    (e : X ≃ X) (he : Measurable e) (hi : Measurable e.symm)
    {g h : X → C} (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    (hComp : ∀ x, g (e x) = h x) (hH : HasFiniteValue μ h) :
    ∃ hG : HasFiniteValue (μ.map e he) g,
      finiteValue em (μ.map e he) g hg hG = finiteValue em μ h hh hH := by
  have hG : HasFiniteValue (μ.map e he) g := by
    refine ⟨finiteValue em μ h hh hH,fun s hs => ?_⟩
    change (s.pullback e he).integral μ ≤ _
    exact (finiteValue_spec em μ hh hH).1 _ (fun x => by
      change 0 ≤ s.toFun (e x) ∧ s.toFun (e x) ≤ h x
      rw [← hComp x]
      exact hs (e x))
  refine ⟨hG,?_⟩
  have H := (lowerIntegral_map_equiv μ e he hi g).trans (lowerIntegral_congr μ hComp)
  rw [finiteValue_lower em (μ.map e he) hg hG,finiteValue_lower em μ hh hH] at H
  exact BracketedReal.le_antisymm (fun r hr => (Set.ext_iff.mp H r).mp hr)
    (fun r hr => (Set.ext_iff.mp H r).mpr hr)

/-- Analytic exchange step for actual finite objectives. This theorem uses
only measurability of a and b, not continuity or convexity. The density
and geometry part of PHI1 must supply the event domination and gap. -/
theorem finiteValue_exchange_gap (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    (e : X ≃ X) (he : Measurable e) (hi : Measurable e.symm)
    {a b : X → C} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (ham : HasMeasurableCutLowerRays a) (hbm : HasMeasurableCutLowerRays b)
    (hA : HasFiniteValue μ a) (hB : HasFiniteValue μ b)
    (hSwapA : ∀ x, a (e x) = b x) (hSwapB : ∀ x, b (e x) = a x)
    (S E : Set X) (hE : MeasurableSet E) (hES : E ⊆ S)
    (hDom : EventDominatesOn μ (μ.map e he) S)
    (hZero : ∀ x, x ∉ S → b x ≤ a x)
    {c : C} (hc : 0 ≤ c) (hCore : ∀ x ∈ E, c ≤ posPart (b x-a x)) :
    finiteValue em μ a ha hA + c*(μ.value E hE-(μ.map e he).value E hE) ≤
      finiteValue em μ b hb hB := by
  let g := fun x => posPart (b x-a x)
  let h := fun x => posPart (a x-b x)
  have hg (x : X) : 0 ≤ g x := posPart_nonneg _
  have hh (x : X) : 0 ≤ h x := posPart_nonneg _
  have hG := hasFiniteValue_mono μ hB (fun x =>
    posPart_le_iff.mpr ⟨sub_le_self _ (ha x),hb x⟩ : ∀ x, g x ≤ b x)
  have hH := hasFiniteValue_mono μ hA (fun x =>
    posPart_le_iff.mpr ⟨sub_le_self _ (hb x),ha x⟩ : ∀ x, h x ≤ a x)
  obtain ⟨hGν,hEq⟩ := finiteValue_map_of_comp em μ e he hi hg hh
    (fun x => by dsimp [g,h]; rw [hSwapA,hSwapB]) hH
  have hGap := finiteValue_gap_of_eventDomination em μ (μ.map e he) S E hE hES hDom hg
    (fun x hx => posPart_of_nonpos (sub_nonpos.mpr (hZero x hx))) hG hGν hc hCore
  rw [hEq] at hGap
  have hgm := ((hbm.sub em ham).positivePart em).thresholds em
  have hhm := ((ham.sub em hbm).positivePart em).thresholds em
  let hL := hasFiniteValue_add em μ ha hg (ham.thresholds em) hgm hA hG
  let hR := hasFiniteValue_add em μ hb hh (hbm.thresholds em) hhm hB hH
  have heq (x : X) : a x+g x = b x+h x := by
    have H : g x-h x = b x-a x := by
      change posPart (b x-a x)-posPart (a x-b x) = _
      rw [show a x-b x = -(b x-a x) by ring,sub_eq_add_neg,posPart_add_neg_posPart_neg]
    calc
      a x+g x = a x+(g x-h x)+h x := by ring
      _ = b x+h x := by rw [H]; ring
  have H := finiteValue_congr em μ (fun x => BracketedReal.add_nonneg (ha x) (hg x))
    (fun x => BracketedReal.add_nonneg (hb x) (hh x)) hL hR heq
  rw [finiteValue_add em μ ha hg (ham.thresholds em) hgm hA hG hL,
      finiteValue_add em μ hb hh (hbm.thresholds em) hhm hB hH hR] at H
  have hI := BracketedReal.add_le_add (le_rfl : finiteValue em μ a ha hA ≤ finiteValue em μ a ha hA) hGap
  rw [H] at hI
  apply le_of_add_le_add_right (a := finiteValue em μ h hh hH)
  exact (show (finiteValue em μ a ha hA+c*(μ.value E hE-(μ.map e he).value E hE))+
      finiteValue em μ h hh hH ≤ finiteValue em μ b hb hB+finiteValue em μ h hh hH from by
    convert hI using 1 <;> ring)

/-- Unbounded monotone radial profiles have measurable thresholds. For one
threshold choose a single cap where the threshold is reached, or prove that
the threshold event is empty. No continuity of the profile is needed. -/
theorem measurableCutThresholds_monotone_nonnegative_ray
    (em : ∀ P : Prop, P ∨ ¬ P) {r : X → C}
    (hr : ∀ x, 0 ≤ r x) (hrm : HasMeasurableCutSublevels r)
    (φ : C → C) (hMono : ∀ a b, 0 ≤ a → a ≤ b → φ a ≤ φ b) :
    HasMeasurableCutThresholds (fun x => φ (r x)) := by
  intro q₀
  let q := (ofBase : Q → C)
  rcases em (∃ A : C, 0 ≤ A ∧ q q₀ ≤ φ A) with hFound | hNone
  · obtain ⟨A,hA,hAt⟩ := hFound
    let rA := fun x => cutWindowCap A (r x)
    have hRange (x : X) : rA x ∈ Icc (0 : C) A :=
      ⟨le_cutWindowCap (hr x) hA,cutWindowCap_le_ceiling _ _⟩
    have hM : HasMeasurableCutThresholds (fun x => φ (rA x)) :=
      HasMeasurableCutSublevels.monotoneThresholds em
        (HasMeasurableCutSublevels.windowCap em hrm A) A hRange φ
        (fun _ ha _ _ hab => hMono _ _ ha.1 hab)
    have he : {x | q q₀ ≤ φ (r x)} = {x | q q₀ ≤ φ (rA x)} := by
      apply Set.ext
      intro x
      constructor
      · intro hx
        rcases em (r x ≤ A) with h | h
        · change q q₀ ≤ φ (cutWindowCap A (r x))
          rwa [cutWindowCap_eq_input h]
        · change q q₀ ≤ φ (cutWindowCap A (r x))
          rw [cutWindowCap_eq_ceiling (FiniteMeasurablePartition.cut_le_of_not_ge h)]
          exact hAt
      · intro hx
        exact hx.trans (hMono _ _ (hRange x).1 (cutWindowCap_le_input A (r x)))
    rw [he]
    exact hM q₀
  · have he : {x | q q₀ ≤ φ (r x)} = ∅ :=
      Set.ext (fun x => ⟨fun hx => (hNone ⟨r x,hr x,hx⟩).elim,False.elim⟩)
    rw [he]
    exact MeasurableSet.empty

/-- The nonconvex monotone radial measurability needed in the symmetry proof. -/
theorem measurableCutLowerRays_radial_monotone_nonnegative_ray
    (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X)
    (hBorel : CutBorelMeasurable d) (z : X) (φ : C → C)
    (hMono : ∀ a b, 0 ≤ a → a ≤ b → φ a ≤ φ b) :
    HasMeasurableCutLowerRays (fun x => φ (d.dist z x)) :=
  (measurableCutThresholds_monotone_nonnegative_ray em
    (fun x => d.nonnegative z x)
    (fun r => measurableSet_cutClosedBall_of_borel d em hBorel z r) φ hMono).lowerRays em

/-- The geometric comparison region and the positive mass gap needed for
an exchange proof. These are stated for the actual probability measure. -/
def ExchangeEventGap (μ : CutMeasure X) (d : DistanceData C X) (φ : C → C)
    (p y : X) : Prop :=
  ∃ R : CutMetricExchange d p y, ∃ hT : Measurable R.equiv,
    let S : Set X := {x | d.dist p x ≤ d.dist y x}
    EventDominatesOn μ (μ.map R.equiv hT) S ∧
      ∃ (E : Set X) (hE : MeasurableSet E) (c : C), E ⊆ S ∧
        HasPositiveLowerBound c ∧
        HasPositiveLowerBound (μ.value E hE-(μ.map R.equiv hT).value E hE) ∧
        ∀ x ∈ E, c ≤ posPart (φ (d.dist y x)-φ (d.dist p x))

private theorem exchange_pos_not_le_zero {a : C} (ha : HasPositiveLowerBound a) : ¬ a ≤ 0 := by
  obtain ⟨η,hη,hl⟩ := ha
  exact fun h => (not_le_of_gt hη) (ofBase_le_iff.mp ((ofBase_le_of_lower hl).trans h))

/-- Once event domination and the strict local gap have been supplied,
the entire actual radial mean set is the singleton p. The loss is only
nonnegative and nondecreasing. This is the analytic reduction of symm,
not the as-yet-unproved unrestricted Riemannian density theorem. -/
theorem symm_of_exchange_eventGap (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (d : DistanceData C X) (hBorel : CutBorelMeasurable d)
    (φ : C → C) (hφ : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hMono : ∀ a b, 0 ≤ a → a ≤ b → φ a ≤ φ b)
    (hF : ∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) (p : X)
    (hEx : ∀ y, y ≠ p → ExchangeEventGap μ d φ p y) :
    radialMinimizers μ d φ = {p} := by
  let V (y : X) := finiteValue em μ (fun x => φ (d.dist y x))
    (fun x => hφ _ (d.nonnegative y x)) (hF y)
  have hVal (y : X) : radialObjective μ d φ y = {r : Q | (V y).lower r} :=
    finiteValue_lower em μ (fun x => hφ _ (d.nonnegative y x)) (hF y)
  have hStrict (y : X) (hy : y ≠ p) : HasPositiveLowerBound (V y-V p) := by
    obtain ⟨R,hT,hDom,E,hE,c,hES,hc,hMass,hCore⟩ := hEx y hy
    have hi : Measurable R.equiv.symm := hT
    have hA (x : X) : φ (d.dist p (R.equiv x)) = φ (d.dist y x) := by
      change φ (d.dist p (R.map x)) = _
      rw [d.symmetric p (R.map x),R.radius_center,d.symmetric x y]
    have hB (x : X) : φ (d.dist y (R.equiv x)) = φ (d.dist p x) := by
      change φ (d.dist y (R.map x)) = _
      rw [d.symmetric y (R.map x),R.radius_competitor,d.symmetric x p]
    have hZero (x : X) (hx : x ∉ {x | d.dist p x ≤ d.dist y x}) :
        φ (d.dist y x) ≤ φ (d.dist p x) :=
      hMono _ _ (d.nonnegative y x) (FiniteMeasurablePartition.cut_le_of_not_ge hx)
    have H := finiteValue_exchange_gap em μ R.equiv hT hi
      (fun x => hφ _ (d.nonnegative p x)) (fun x => hφ _ (d.nonnegative y x))
      (measurableCutLowerRays_radial_monotone_nonnegative_ray em d hBorel p φ hMono)
      (measurableCutLowerRays_radial_monotone_nonnegative_ray em d hBorel y φ hMono)
      (hF p) (hF y) hA hB _ E hE hES hDom hZero hc.nonneg hCore
    have H' : c*(μ.value E hE-(μ.map R.equiv hT).value E hE) ≤ V y-V p := by
      apply le_sub_iff_add_le.mpr
      change c*(μ.value E hE-(μ.map R.equiv hT).value E hE)+V p ≤ V y
      rw [_root_.add_comm]
      exact H
    exact (hasPositiveLowerBound_mul hc hMass).mono H'
  have hMin (y : X) : V p ≤ V y := by
    rcases em (y = p) with he | hn
    · rw [he]
    · exact sub_nonneg.mp (hStrict y hn).nonneg
  apply Set.ext
  intro x
  constructor
  · intro hx
    rcases em (x=p) with he | hn
    · exact he
    · have h := hx p
      rw [hVal x,hVal p] at h
      exact (exchange_pos_not_le_zero (hStrict x hn) (sub_nonpos.mpr h)).elim
  · intro hx
    have he : x=p := hx
    subst x
    intro y
    rw [hVal p,hVal y]
    exact hMin y

end PhiMeans.ChoiceFree.PHI1
