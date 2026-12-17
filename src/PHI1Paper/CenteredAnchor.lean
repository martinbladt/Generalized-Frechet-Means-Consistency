module

public import PHI1Paper.CenteredRadial
public import PHI1Paper.UniformRadial

@[expose] public section

/-! Native signed subtraction, transport of the actual centered moment,
and independence of population minimizers from the anchor. -/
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

variable {X : Type u} [MeasurableSpace X]

/-- The actual signed integral respects pointwise equality; the supplied
finiteness proofs do not enter its value. -/
theorem signedValue_congr (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f g : X → C} (hF : HasFiniteAbsoluteValue μ f) (hG : HasFiniteAbsoluteValue μ g)
    (hEq : ∀ x, f x = g x) : signedFiniteValue em μ f hF = signedFiniteValue em μ g hG := by
  have h := funext hEq
  cases h
  rfl

/-- Subtraction is linear for the actual signed lower integral, with
absolute integrability of the difference derived rather than assumed. -/
theorem signedValue_sub (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f g : X → C} (hf : HasMeasurableCutLowerRays f) (hg : HasMeasurableCutLowerRays g)
    (hF : HasFiniteAbsoluteValue μ f) (hG : HasFiniteAbsoluteValue μ g) :
    signedFiniteValue em μ (fun x => f x-g x) (finiteAbsoluteValue_sub em μ hf hg hF hG) =
      signedFiniteValue em μ f hF-signedFiniteValue em μ g hG := by
  let fp := fun x => posPart (f x)
  let fn := fun x => posPart (-f x)
  let gp := fun x => posPart (g x)
  let gn := fun x => posPart (-g x)
  have hfp : ∀ x, 0 ≤ fp x := fun x => posPart_nonneg _
  have hfn : ∀ x, 0 ≤ fn x := fun x => posPart_nonneg _
  have hgp : ∀ x, 0 ≤ gp x := fun x => posPart_nonneg _
  have hgn : ∀ x, 0 ≤ gn x := fun x => posPart_nonneg _
  have hfpm := hf.positivePart em
  have hfnm := (hf.neg em).positivePart em
  have hgpm := hg.positivePart em
  have hgnm := (hg.neg em).positivePart em
  let hFP := hasFiniteValue_positivePart_of_absolute μ hF
  let hFN := hasFiniteValue_negativePart_of_absolute μ hF
  let hGP := hasFiniteValue_positivePart_of_absolute μ hG
  let hGN := hasFiniteValue_negativePart_of_absolute μ hG
  let p := fun x => fp x+gn x
  let n := fun x => fn x+gp x
  have hp : ∀ x, 0 ≤ p x := fun x => _root_.add_nonneg (hfp x) (hgn x)
  have hn : ∀ x, 0 ≤ n x := fun x => _root_.add_nonneg (hfn x) (hgp x)
  let hP := hasFiniteValue_add em μ hfp hgn (hfpm.thresholds em) (hgnm.thresholds em) hFP hGN
  let hN := hasFiniteValue_add em μ hfn hgp (hfnm.thresholds em) (hgpm.thresholds em) hFN hGP
  have hEq (x : X) : f x-g x = p x-n x := by
    have Hf : fp x-fn x = f x := by
      change posPart (f x)-posPart (-f x) = f x
      rw [sub_eq_add_neg,posPart_add_neg_posPart_neg]
    have Hg : gp x-gn x = g x := by
      change posPart (g x)-posPart (-g x) = g x
      rw [sub_eq_add_neg,posPart_add_neg_posPart_neg]
    calc
      _ = (fp x-fn x)-(gp x-gn x) := by rw [Hf,Hg]
      _ = _ := by dsimp only [p,n]; ring
  have H := signedValue_of_difference em μ (hf.sub em hg) hp hn
    (hfpm.add em hgnm) (hfnm.add em hgpm) hP hN
    (finiteAbsoluteValue_sub em μ hf hg hF hG) hEq
  have HP := finiteValue_add em μ hfp hgn (hfpm.thresholds em) (hgnm.thresholds em) hFP hGN hP
  have HN := finiteValue_add em μ hfn hgp (hfnm.thresholds em) (hgpm.thresholds em) hFN hGP hN
  change finiteValue em μ p hp hP = _ at HP
  change finiteValue em μ n hn hN = _ at HN
  rw [HP,HN] at H
  calc
    _ = _ := H
    _ = _ := by unfold signedFiniteValue; dsimp only [fp,fn,gp,gn]; ring

/-- Finite absolute value is unchanged by negation. -/
theorem finiteAbsoluteValue_neg (μ : CutMeasure X) {f : X → C}
    (hF : HasFiniteAbsoluteValue μ f) : HasFiniteAbsoluteValue μ (fun x => -f x) := by
  apply hasFiniteValue_mono μ hF
  intro x
  change cutAbs (-f x) ≤ cutAbs (f x)
  rw [cutAbs_neg]

/-- Negation is linear for the actual signed integral. -/
theorem signedValue_neg (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f : X → C} (hF : HasFiniteAbsoluteValue μ f) :
    signedFiniteValue em μ (fun x => -f x) (finiteAbsoluteValue_neg μ hF) =
      -signedFiniteValue em μ f hF := by
  unfold signedFiniteValue
  simp only [neg_neg]
  ring

/-- Finite absolute value is closed under addition. -/
theorem finiteAbsoluteValue_add (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f g : X → C} (hf : HasMeasurableCutLowerRays f) (hg : HasMeasurableCutLowerRays g)
    (hF : HasFiniteAbsoluteValue μ f) (hG : HasFiniteAbsoluteValue μ g) :
    HasFiniteAbsoluteValue μ (fun x => f x+g x) := by
  apply hasFiniteValue_mono μ (hasFiniteValue_add em μ (fun x => cutAbs_nonneg (f x))
    (fun x => cutAbs_nonneg (g x)) ((hf.absolute em).thresholds em)
    ((hg.absolute em).thresholds em) hF hG)
  intro x
  exact cutAbs_add_le (f x) (g x)

/-- Additivity follows from the subtraction and negation laws, with no
selected signed integral representation. -/
theorem signedValue_add (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    {f g : X → C} (hf : HasMeasurableCutLowerRays f) (hg : HasMeasurableCutLowerRays g)
    (hF : HasFiniteAbsoluteValue μ f) (hG : HasFiniteAbsoluteValue μ g) :
    signedFiniteValue em μ (fun x => f x+g x) (finiteAbsoluteValue_add em μ hf hg hF hG) =
      signedFiniteValue em μ f hF+signedFiniteValue em μ g hG := by
  let hNeg := finiteAbsoluteValue_neg μ hG
  let hSub := finiteAbsoluteValue_sub em μ hf (hg.neg em) hF hNeg
  calc
    _ = signedFiniteValue em μ (fun x => f x-(-g x)) hSub := by
      apply signedValue_congr
      intro x
      rw [sub_neg_eq_add]
    _ = signedFiniteValue em μ f hF-signedFiniteValue em μ (fun x => -g x) hNeg :=
      signedValue_sub em μ hf (hg.neg em) hF hNeg
    _ = _ := by rw [signedValue_neg,sub_neg_eq_add]

/-- Nonnegative finite summands give an absolutely integrable difference;
no centered envelope moment is needed for this elementary implication. -/
theorem finiteAbsoluteValue_nonnegative_sub
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) {p n : X → C}
    (hp : ∀ x, 0 ≤ p x) (hn : ∀ x, 0 ≤ n x)
    (hpm : HasMeasurableCutLowerRays p) (hnm : HasMeasurableCutLowerRays n)
    (hP : HasFiniteValue μ p) (hN : HasFiniteValue μ n) :
    HasFiniteAbsoluteValue μ (fun x => p x-n x) := by
  apply hasFiniteValue_mono μ (hasFiniteValue_add em μ hp hn (hpm.thresholds em) (hnm.thresholds em) hP hN)
  intro x
  change cutAbs (p x-n x) ≤ p x+n x
  apply (cutAbs_le_iff (_root_.add_nonneg (hp x) (hn x))).mpr
  constructor
  · exact (sub_le_self _ (hn x)).trans (le_add_of_nonneg_right (hn x))
  · rw [neg_sub]
    exact (sub_le_self _ (hp x)).trans (le_add_of_nonneg_left (hp x))

/-- Moving the anchor by distance b costs at most twice the old envelope
at radius b+R. The all-positive-radius moment condition is consequently
invariant under a change of anchor. -/
theorem centeredEnvelope_changeAnchor_le
    (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty) (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ)
    (hCompact : HasLossOpenSubcovers.{u} Ψ) (z w y : X)
    (R : C) (hR : 0 ≤ R) :
    centeredEnvelope em Ψ hne hΨ hCompact R (d.dist w y) hR (d.nonnegative w y) ≤
      centeredEnvelope em Ψ hne hΨ hCompact (d.dist z w+R) (d.dist z y)
        (_root_.add_nonneg (d.nonnegative z w) hR) (d.nonnegative z y)+
      centeredEnvelope em Ψ hne hΨ hCompact (d.dist z w+R) (d.dist z y)
        (_root_.add_nonneg (d.nonnegative z w) hR) (d.nonnegative z y) := by
  let A := d.dist z w+R
  have hA : 0 ≤ A := _root_.add_nonneg (d.nonnegative z w) hR
  let H := centeredEnvelope em Ψ hne hΨ hCompact A (d.dist z y) hA (d.nonnegative z y)
  change _ ≤ H+H
  apply (centeredEnvelope_spec em Ψ hne hΨ hCompact R (d.dist w y) hR (d.nonnegative w y)).2
  intro φ hφ
  let hAd := hΨ φ hφ
  have hInc : φ (d.dist z y+A)-φ (d.dist z y) ≤ H :=
    (centeredEnvelope_spec em Ψ hne hΨ hCompact A _ hA (d.nonnegative z y)).1 φ hφ
  have hFirst : φ (d.dist w y+R)-φ (d.dist z y) ≤ H := by
    have harg : d.dist w y+R ≤ d.dist z y+A := by
      calc
        _ ≤ (d.dist w z+d.dist z y)+R := BracketedReal.add_le_add (d.triangle w z y) le_rfl
        _ = _ := by rw [d.symmetric w z]; dsimp only [A]; ring
    exact (sub_le_sub_right (hAd.monotone em _ _
      (_root_.add_nonneg (d.nonnegative w y) hR) harg) _).trans hInc
  have hAbs := (centeredIntegrand_abs_le_increment em d hAd z w y hA
    (le_add_of_nonneg_right hR)).trans hInc
  have hSecond : φ (d.dist z y)-φ (d.dist w y) ≤ H := by
    have HH := (le_cutAbs (-(centeredIntegrand d φ z w y))).trans
      ((by rw [cutAbs_neg] : cutAbs (-(centeredIntegrand d φ z w y)) = cutAbs (centeredIntegrand d φ z w y)).trans_le hAbs)
    simpa only [centeredIntegrand,neg_sub] using HH
  calc
    φ (d.dist w y+R)-φ (d.dist w y) =
        (φ (d.dist w y+R)-φ (d.dist z y))+(φ (d.dist z y)-φ (d.dist w y)) := by ring
    _ ≤ H+H := BracketedReal.add_le_add hFirst hSecond

/-- No additional moment at the new anchor is assumed: it follows from
the actual envelope moment and the metric triangle inequality. -/
theorem centeredMoment_changeAnchor (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    (d : DistanceData C X) (hBorel : BorelCompatible d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty) (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ)
    (hCompact : HasLossOpenSubcovers.{u} Ψ) (z w : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z) :
    HasCenteredMoment em μ d Ψ hne hΨ hCompact w := by
  intro R hR
  let A := d.dist z w+R
  have hA : HasPositiveLowerBound A := hR.mono (le_add_of_nonneg_left (d.nonnegative z w))
  let H := fun y => centeredEnvelope em Ψ hne hΨ hCompact A (d.dist z y) hA.nonneg (d.nonnegative z y)
  have hH (y : X) : 0 ≤ H y := centeredEnvelope_nonnegative em Ψ hne hΨ hCompact A _ hA.nonneg (d.nonnegative z y)
  have hmH : HasMeasurableCutLowerRays H := centeredEnvelope_radial_measurable em d hBorel Ψ hne hΨ hCompact z A hA.nonneg
  apply hasFiniteValue_mono μ (hasFiniteValue_add em μ hH hH (hmH.thresholds em) (hmH.thresholds em)
    (hMoment A hA) (hMoment A hA))
  intro y
  exact centeredEnvelope_changeAnchor_le em d Ψ hne hΨ hCompact z w y R hR.nonneg

/-- Changing the anchor subtracts the old criterion evaluated at the new
anchor, a finite constant independent of x. -/
theorem centeredObjective_changeAnchor (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    (d : DistanceData C X) (hBorel : BorelCompatible d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty) (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ)
    (hCompact : HasLossOpenSubcovers.{u} Ψ) (z w : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z) (φ : Ψ) (x : X) :
    centeredObjective em μ d Ψ hne hΨ hCompact w
      (centeredMoment_changeAnchor em μ d hBorel Ψ hne hΨ hCompact z w hMoment) φ x =
      centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ x-
      centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ w := by
  let f := centeredIntegrand d φ.val z x
  let g := centeredIntegrand d φ.val z w
  have hf := centeredIntegrand_measurable em d hBorel (hΨ φ.val φ.property) z x
  have hg := centeredIntegrand_measurable em d hBorel (hΨ φ.val φ.property) z w
  let hF := centered_finiteEverywhere em μ d Ψ hne hΨ hCompact z hMoment φ x
  let hG := centered_finiteEverywhere em μ d Ψ hne hΨ hCompact z hMoment φ w
  have H := signedValue_sub em μ hf hg hF hG
  calc
    _ = signedFiniteValue em μ (fun y => f y-g y) (finiteAbsoluteValue_sub em μ hf hg hF hG) := by
      apply signedValue_congr
      intro y
      dsimp only [f,g,centeredIntegrand]
      ring
    _ = _ := H

private theorem argmin_sub_constant (f : X → C) (c : C) (K : Set X) :
    cutArgminSet (fun x => f x-c) K = cutArgminSet f K := by
  ext x
  constructor
  · intro hx
    refine ⟨hx.1,fun y hy => ?_⟩
    have H := BracketedReal.add_le_add (hx.2 y hy) (le_rfl : c ≤ c)
    dsimp only at H
    simpa only [sub_add_cancel] using H
  · intro hx
    exact ⟨hx.1,fun y hy => sub_le_sub_right (hx.2 y hy) c⟩

/-- The entire population minimizer relation is independent of the
anchor, even when both ordinary objectives are infinite. -/
theorem centeredObjective_anchor_argmin_eq (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    (d : DistanceData C X) (hBorel : BorelCompatible d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty) (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ)
    (hCompact : HasLossOpenSubcovers.{u} Ψ) (z w : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z) (φ : Ψ) (K : Set X) :
    cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact w
      (centeredMoment_changeAnchor em μ d hBorel Ψ hne hΨ hCompact z w hMoment) φ) K =
      cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) K := by
  have h := funext (centeredObjective_changeAnchor em μ d hBorel Ψ hne hΨ hCompact z w hMoment φ)
  rw [h]
  exact argmin_sub_constant _ _ K

/-- When the ordinary radial objective is finite, centering agrees with
subtraction of its actual finite value at the anchor. -/
theorem centeredObjective_eq_finiteObjective_sub
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z) (φ : Ψ)
    (hFin : ∀ x, FiniteAt μ d φ.val x) (x : X) :
    centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ x =
      finiteObjective em μ d φ.val (hΨ φ.val φ.property) hFin x-
      finiteObjective em μ d φ.val (hΨ φ.val φ.property) hFin z := by
  let hAd := hΨ φ.val φ.property
  exact signedValue_of_difference em μ (centeredIntegrand_measurable em d hBorel hAd z x)
    (fun y => hAd.nonnegative _ (d.nonnegative x y))
    (fun y => hAd.nonnegative _ (d.nonnegative z y))
    (measurableCutLowerRays_radial_convexLoss d hBorel x hAd.convex hAd.nonnegative (hAd.monotone em))
    (measurableCutLowerRays_radial_convexLoss d hBorel z hAd.convex hAd.nonnegative (hAd.monotone em))
    (hFin x) (hFin z) (centered_finiteEverywhere em μ d Ψ hne hΨ hCompact z hMoment φ x) (fun _ => rfl)

/-- Agreement of the full argmin sets of the centered and finite ordinary
criteria, with no minimizer selected. -/
theorem centeredObjective_finite_argmin_eq
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z) (φ : Ψ)
    (hFin : ∀ x, FiniteAt μ d φ.val x) (K : Set X) :
    cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) K =
      cutArgminSet (finiteObjective em μ d φ.val (hΨ φ.val φ.property) hFin) K := by
  have h := funext (centeredObjective_eq_finiteObjective_sub em μ d hBorel Ψ hne hΨ hCompact z hMoment φ hFin)
  rw [h]
  exact argmin_sub_constant _ _ K

/-- The signed centered criterion can also be constructed directly from
finite ordinary objectives, without assuming the family moment condition. -/
def finiteOrdinaryCenteredObjective (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X)
    (d : DistanceData C X) (hBorel : BorelCompatible d) (φ : C → C) (hφ : AdmissibleLoss φ)
    (hFin : ∀ x, FiniteAt μ d φ x) (z x : X) : C :=
  signedFiniteValue em μ (centeredIntegrand d φ z x)
    (finiteAbsoluteValue_nonnegative_sub em μ
      (fun y => hφ.nonnegative _ (d.nonnegative x y))
      (fun y => hφ.nonnegative _ (d.nonnegative z y))
      (measurableCutLowerRays_radial_convexLoss d hBorel x hφ.convex hφ.nonnegative (hφ.monotone em))
      (measurableCutLowerRays_radial_convexLoss d hBorel z hφ.convex hφ.nonnegative (hφ.monotone em))
      (hFin x) (hFin z))

/-- Centering a finite ordinary criterion subtracts its value at the
anchor. This statement has no centered-moment premise. -/
theorem finiteOrdinaryCenteredObjective_eq_sub
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (φ : C → C) (hφ : AdmissibleLoss φ)
    (hFin : ∀ x, FiniteAt μ d φ x) (z x : X) :
    finiteOrdinaryCenteredObjective em μ d hBorel φ hφ hFin z x =
      finiteObjective em μ d φ hφ hFin x-finiteObjective em μ d φ hφ hFin z := by
  apply signedValue_of_difference em μ (centeredIntegrand_measurable em d hBorel hφ z x)
    (fun y => hφ.nonnegative _ (d.nonnegative x y))
    (fun y => hφ.nonnegative _ (d.nonnegative z y))
    (measurableCutLowerRays_radial_convexLoss d hBorel x hφ.convex hφ.nonnegative (hφ.monotone em))
    (measurableCutLowerRays_radial_convexLoss d hBorel z hφ.convex hφ.nonnegative (hφ.monotone em))
    (hFin x) (hFin z)
  intro y
  rfl

/-- Full argmin invariance for finite ordinary criteria, requiring
neither a centered envelope nor a selected minimizer. -/
theorem finiteOrdinaryCenteredObjective_argmin_eq
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (φ : C → C) (hφ : AdmissibleLoss φ)
    (hFin : ∀ x, FiniteAt μ d φ x) (z : X) (K : Set X) :
    cutArgminSet (finiteOrdinaryCenteredObjective em μ d hBorel φ hφ hFin z) K =
      cutArgminSet (finiteObjective em μ d φ hφ hFin) K := by
  have h := funext (finiteOrdinaryCenteredObjective_eq_sub em μ d hBorel φ hφ hFin z)
  rw [h]
  exact argmin_sub_constant _ _ K

/-- The ordinary finite-growth envelope hypothesis implies the actual
centered moment condition at every anchor. No common growth constant for
the members of the family is required. -/
theorem dominated_envelope_hasCenteredMoment
    (em : ∀ P : Prop, P ∨ ¬ P) (μ : CutMeasure X) (d : DistanceData C X)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty) (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ)
    (hCompact : HasLossOpenSubcovers.{u} Ψ) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) (z : X) :
    HasCenteredMoment em μ d Ψ hne hΨ hCompact z := by
  intro R hR
  obtain ⟨b,_,hRb⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge R
  obtain ⟨N,hN⟩ := Archimedean.arch b ConstructiveRational.zero_lt_fraction_one
  change b ≤ N • (1 : Q) at hN
  have hRN : R ≤ q (N : Q) := hRb.trans
    (ofBase_le_iff.mpr (by simpa only [nsmul_one] using hN))
  apply hasFiniteValue_mono μ (shiftedEnvelope_finite μ d ψ hψ z N
    (lemFinite_forward em μ d ψ hψ hSome z))
  intro y
  apply (centeredEnvelope_spec em Ψ hne hΨ hCompact R (d.dist z y) hR.nonneg (d.nonnegative z y)).2
  intro φ hφ
  have harg : 0 ≤ d.dist z y+R := _root_.add_nonneg (d.nonnegative z y) hR.nonneg
  exact (sub_le_self _ ((hΨ φ hφ).nonnegative _ (d.nonnegative z y))).trans
    ((hDom φ hφ _ harg).trans (hψ.admissible.monotone em _ _ harg
      (BracketedReal.add_le_add le_rfl hRN)))

end PhiMeans.ChoiceFree.PHI1
