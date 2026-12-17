module

public import PHI1Paper.Native.ChoiceFreeCutSymmetric
public import PHI1Paper.Native.ChoiceFreeCutMetricExchange
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic

@[expose] public section

/-!
# Radial uniqueness from a positive integral functional

The reference integral is a positive linear functional on its actual
domain of integrable observables. Constant one need not belong to that
domain, so no finite total reference volume is required. No value is
assigned to an arbitrary measurable event.

An actual radius-exchanging involution preserves this functional on its
domain. Pairing the two weighted losses proves weak comparison. Strict
radial gaps and a positive local integrable test give a witnessed strict
loss gap. Stable metric equality then gives literal uniqueness without
deciding whether two arbitrary points are positively separated.

These are integral-functional theorems. Constructing the functional and
the preserving exchanges for a geometric model remains a separate task.
-/

namespace PhiMeans.ChoiceFree

open BracketedReal Set

set_option autoImplicit false

local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)

private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder

/-- A positive linear integral on a supplied vector space of integrable
observables. There is no integrability assumption on constant one and
no all-event measure-value field. -/
structure CutPositiveIntegral (X : Type*) where
  domain : Submodule C (X → C)
  integral : domain →ₗ[C] C
  integral_mono : ∀ f g : domain, (∀ x, f.1 x ≤ g.1 x) → integral f ≤ integral g

namespace CutPositiveIntegral

variable {X : Type*} (I : CutPositiveIntegral X)

/-- Membership in the supplied integrable-observable domain. -/
def Integrable (f : X → C) : Prop := f ∈ I.domain

/-- Evaluate the integral of an observable with its integrability proof. -/
def value (f : X → C) (hf : I.Integrable f) : C := I.integral ⟨f,hf⟩

theorem integrable_zero : I.Integrable (fun _ => 0) := I.domain.zero_mem

theorem integrable_add {f g : X → C} (hf : I.Integrable f) (hg : I.Integrable g) :
    I.Integrable (fun x => f x + g x) := I.domain.add_mem hf hg

theorem integrable_sub {f g : X → C} (hf : I.Integrable f) (hg : I.Integrable g) :
    I.Integrable (fun x => f x - g x) := I.domain.sub_mem hf hg

theorem integrable_smul (c : C) {f : X → C} (hf : I.Integrable f) :
    I.Integrable (fun x => c * f x) := I.domain.smul_mem c hf

theorem integrable_congr {f g : X → C} (hf : I.Integrable f) (h : ∀ x, f x = g x) :
    I.Integrable g := (funext h) ▸ hf

theorem value_zero : I.value (fun _ => 0) I.integrable_zero = 0 := by
  change I.integral 0 = 0
  exact I.integral.map_zero

theorem value_add {f g : X → C} (hf : I.Integrable f) (hg : I.Integrable g) :
    I.value (fun x => f x + g x) (I.integrable_add hf hg) = I.value f hf + I.value g hg := by
  change I.integral ((⟨f,hf⟩ : I.domain) + ⟨g,hg⟩) = _
  exact I.integral.map_add _ _

theorem value_sub {f g : X → C} (hf : I.Integrable f) (hg : I.Integrable g) :
    I.value (fun x => f x - g x) (I.integrable_sub hf hg) = I.value f hf - I.value g hg := by
  have hEq : (⟨fun x => f x-g x,I.integrable_sub hf hg⟩ : I.domain) =
      (⟨f,hf⟩ : I.domain) + (-1 : C) • (⟨g,hg⟩ : I.domain) := by
    apply Subtype.ext
    funext x
    change f x-g x = f x+(-1 : C)*g x
    ring
  change I.integral (⟨fun x => f x-g x,I.integrable_sub hf hg⟩ : I.domain) = _
  rw [hEq,I.integral.map_add,I.integral.map_smul]
  change I.value f hf + (-1 : C)*I.value g hg = I.value f hf-I.value g hg
  ring

theorem value_smul (c : C) {f : X → C} (hf : I.Integrable f) :
    I.value (fun x => c * f x) (I.integrable_smul c hf) = c * I.value f hf := by
  change I.integral (c • (⟨f,hf⟩ : I.domain)) = _
  exact I.integral.map_smul c _

theorem value_congr {f g : X → C} (hf : I.Integrable f) (hg : I.Integrable g)
    (h : ∀ x, f x = g x) : I.value f hf = I.value g hg := by
  have hfg : f = g := funext h
  subst g
  rfl

theorem value_mono {f g : X → C} (hf : I.Integrable f) (hg : I.Integrable g)
    (h : ∀ x, f x ≤ g x) : I.value f hf ≤ I.value g hg :=
  I.integral_mono ⟨f,hf⟩ ⟨g,hg⟩ h

theorem value_nonnegative {f : X → C} (hf : I.Integrable f) (h : ∀ x, 0 ≤ f x) :
    0 ≤ I.value f hf := by
  have hMono := I.value_mono I.integrable_zero hf h
  rwa [I.value_zero] at hMono

/-- Preservation acts on the actual integrable-observable domain.
It neither asserts nor needs preservation of arbitrary event masses. -/
structure Preserves (T : X → X) : Prop where
  integrable_comp : ∀ f : X → C, I.Integrable f → I.Integrable (fun x => f (T x))
  value_comp : ∀ (f : X → C) (hf : I.Integrable f),
    I.value (fun x => f (T x)) (integrable_comp f hf) = I.value f hf

end CutPositiveIntegral

variable {X : Type*}

/-- An actual involution exchanging two radius functions and preserving
the supplied positive integral functional. -/
structure CutIntegralRadiusExchange (I : CutPositiveIntegral X) (r s : X → C) where
  exchange : X → X
  preserves : I.Preserves exchange
  involutive : Function.Involutive exchange
  exchange_center : ∀ x, r (exchange x) = s x

namespace CutIntegralRadiusExchange

variable {I : CutPositiveIntegral X} {r s : X → C}

theorem exchange_competitor (A : CutIntegralRadiusExchange I r s) (x : X) :
    s (A.exchange x) = r x := by
  have h := A.exchange_center (A.exchange x)
  rw [A.involutive x] at h
  exact h.symm

/-- A functional-preserving isometric involution exchanging the centers
gives the radius exchange needed by the comparison theorem. -/
def ofDistance (I : CutPositiveIntegral X) (d : DistanceData C X) (p q₀ : X)
    (T : X → X) (hPres : I.Preserves T) (hInv : Function.Involutive T)
    (hp : T p = q₀) (hDist : ∀ x y, d.dist (T x) (T y) = d.dist x y) :
    CutIntegralRadiusExchange I (fun x => d.dist x p) (fun x => d.dist x q₀) where
  exchange := T
  preserves := hPres
  involutive := hInv
  exchange_center x := by
    have hq : T q₀ = p := by rw [← hp,hInv]
    rw [← hq,hDist]

end CutIntegralRadiusExchange

/-- The pure geometric exchange becomes an integral radius exchange
once its actual map is proved to preserve the observable functional. -/
def CutMetricExchange.toIntegralRadiusExchange {d : DistanceData C X} {p y : X}
    (R : CutMetricExchange d p y) (I : CutPositiveIntegral X) (hPres : I.Preserves R.map) :
    CutIntegralRadiusExchange I (fun x => d.dist x p) (fun x => d.dist x y) where
  exchange := R.map
  preserves := hPres
  involutive := R.involutive
  exchange_center := R.radius_center

namespace CutPositiveIntegral

variable (I : CutPositiveIntegral X) {r s : X → C} {density loss : C → C}

/-- The paired gap is integrable whenever the two weighted losses are.
This follows from linear closure and preservation under the exchange. -/
theorem pairedGap_integrable (A : CutIntegralRadiusExchange I r s)
    (h₀ : I.Integrable (cutWeightedLoss density loss r r))
    (h₁ : I.Integrable (cutWeightedLoss density loss r s)) :
    I.Integrable (fun x => cutPairedLossGap density loss (r x) (s x)) := by
  let D := fun x => cutWeightedLoss density loss r s x - cutWeightedLoss density loss r r x
  have hD : I.Integrable D := I.integrable_sub h₁ h₀
  have hComp : I.Integrable (fun x => D (A.exchange x)) := A.preserves.integrable_comp D hD
  apply I.integrable_congr (I.integrable_add hD hComp)
  intro x
  simp only [D,cutWeightedLoss,A.exchange_center,A.exchange_competitor,cutPairedLossGap]
  ring

/-- Pairing computes the integral of the nonnegative product as twice
the competitor-minus-center objective difference. -/
theorem pairedGap_value (A : CutIntegralRadiusExchange I r s)
    (h₀ : I.Integrable (cutWeightedLoss density loss r r))
    (h₁ : I.Integrable (cutWeightedLoss density loss r s)) :
    I.value (fun x => cutPairedLossGap density loss (r x) (s x))
        (I.pairedGap_integrable A h₀ h₁) =
      (I.value (cutWeightedLoss density loss r s) h₁ - I.value (cutWeightedLoss density loss r r) h₀) +
      (I.value (cutWeightedLoss density loss r s) h₁ - I.value (cutWeightedLoss density loss r r) h₀) := by
  let D := fun x => cutWeightedLoss density loss r s x - cutWeightedLoss density loss r r x
  have hD : I.Integrable D := I.integrable_sub h₁ h₀
  have hComp : I.Integrable (fun x => D (A.exchange x)) := A.preserves.integrable_comp D hD
  have hSum := I.integrable_add hD hComp
  have hEq := I.value_congr hSum (I.pairedGap_integrable A h₀ h₁) (fun x => by
    simp only [D,cutWeightedLoss,A.exchange_center,A.exchange_competitor,cutPairedLossGap]
    ring)
  rw [← hEq,I.value_add hD hComp,A.preserves.value_comp D hD]
  change I.value (fun x => cutWeightedLoss density loss r s x - cutWeightedLoss density loss r r x)
      (I.integrable_sub h₁ h₀) +
    I.value (fun x => cutWeightedLoss density loss r s x - cutWeightedLoss density loss r r x)
      (I.integrable_sub h₁ h₀) = _
  rw [I.value_sub]

private theorem twoPositive : HasPositiveLowerBound ((1 : C)+1) := by
  have hOne : HasPositiveLowerBound (1 : C) := ofBase_hasPositiveLowerBound (by decide : (0 : Q) < 1)
  exact hOne.mono (le_add_of_nonneg_right hOne.nonneg)

/-- The paired product gives weak radial comparison without any
null-bisector premise or order decision on the two radii. -/
theorem symmetric_comparison (A : CutIntegralRadiusExchange I r s)
    (hDensity : Antitone density) (hLoss : Monotone loss)
    (h₀ : I.Integrable (cutWeightedLoss density loss r r))
    (h₁ : I.Integrable (cutWeightedLoss density loss r s)) :
    I.value (cutWeightedLoss density loss r r) h₀ ≤ I.value (cutWeightedLoss density loss r s) h₁ := by
  have hNonnegative := I.value_nonnegative (I.pairedGap_integrable A h₀ h₁)
    (fun x => cutPairedLossGap_nonneg hDensity hLoss (r x) (s x))
  rw [I.pairedGap_value A h₀ h₁] at hNonnegative
  apply sub_nonneg.mp
  apply le_of_cut_mul_le_mul_right twoPositive
  simpa only [zero_mul,mul_add,mul_one,_root_.zero_add] using hNonnegative

/-- Positive local integral tests express the open-positivity input
without asking for a decision or a located mass for a metric ball. -/
def HasPositiveLocalTests (d : DistanceData C X) (p : X) : Prop :=
  ∀ r : Q, 0 < r → ∃ ψ : X → C, ∃ hψ : I.Integrable ψ,
    (∀ x, ψ x ≤ 1) ∧
    (∀ x, ¬ d.dist x p ≤ q r → ψ x ≤ 0) ∧
    HasPositiveLowerBound (I.value ψ hψ)

/-- Quantitative radial strict monotonicity and a positive local test
derive a witnessed strictly positive objective gap. No integral-gap or
nullity hypothesis is assumed. -/
theorem symmetric_strict_gap_of_local_test (d : DistanceData C X) (p y : X)
    (hSep : HasPositiveLowerBound (d.dist p y))
    (A : CutIntegralRadiusExchange I (fun x => d.dist x p) (fun x => d.dist x y))
    (hDensity : Antitone density) (hLoss : Monotone loss)
    (hDensityGap : ∀ {a b : Q}, 0 ≤ a → a < b → q b ≤ d.dist p y →
      HasPositiveLowerBound (density (q a) - density (q b)))
    (hLossGap : ∀ {a b : Q}, 0 ≤ a → a < b → q b ≤ d.dist p y →
      HasPositiveLowerBound (loss (q b) - loss (q a)))
    (h₀ : I.Integrable (cutWeightedLoss density loss (fun x => d.dist x p) (fun x => d.dist x p)))
    (h₁ : I.Integrable (cutWeightedLoss density loss (fun x => d.dist x p) (fun x => d.dist x y)))
    (hLocal : I.HasPositiveLocalTests d p) :
    HasPositiveLowerBound
      (I.value (cutWeightedLoss density loss (fun x => d.dist x p) (fun x => d.dist x y)) h₁ -
       I.value (cutWeightedLoss density loss (fun x => d.dist x p) (fun x => d.dist x p)) h₀) := by
  obtain ⟨r,hr,c,hc,hGap⟩ :=
    exists_cutPairedLossGap_lower_on_center_ball d p y hSep hDensity hLoss hDensityGap hLossGap
  obtain ⟨ψ,hψ,hOne,hOutside,hPositive⟩ := hLocal r hr
  have hPaired := I.pairedGap_integrable A h₀ h₁
  have hIntegral : c * I.value ψ hψ ≤
      I.value (fun x => cutPairedLossGap density loss (d.dist x p) (d.dist x y)) hPaired := by
    rw [← I.value_smul c hψ]
    apply I.value_mono (I.integrable_smul c hψ) hPaired
    intro x
    apply BracketedReal.le_of_not_not_le
    intro hNot
    have hOutside' : ¬ d.dist x p ≤ q r := fun hx =>
      hNot (((cut_mul_le_mul_left (hOne x) hc.nonneg).trans_eq (mul_one c)).trans (hGap x hx))
    exact hNot (((cut_mul_le_mul_left (hOutside x hOutside') hc.nonneg).trans_eq (mul_zero c)).trans
      (cutPairedLossGap_nonneg hDensity hLoss _ _))
  have hp := (hasPositiveLowerBound_mul hc hPositive).mono hIntegral
  rw [I.pairedGap_value A h₀ h₁] at hp
  exact hp.add_cases.elim id id

/-- Exact exchange is needed only for positively separated competitors.
Stable metric equality gives literal uniqueness for every competitor,
without turning bare inequality of points into a positive witness. -/
theorem symmetric_unique_minimum (d : DistanceData C X) (p : X)
    (hExchange : ∀ y, HasPositiveLowerBound (d.dist p y) →
      Nonempty (CutIntegralRadiusExchange I (fun x => d.dist x p) (fun x => d.dist x y)))
    (hDensity : Antitone density) (hLoss : Monotone loss)
    (hDensityGap : ∀ y : X, ∀ {a b : Q}, 0 ≤ a → a < b → q b ≤ d.dist p y →
      HasPositiveLowerBound (density (q a) - density (q b)))
    (hLossGap : ∀ y : X, ∀ {a b : Q}, 0 ≤ a → a < b → q b ≤ d.dist p y →
      HasPositiveLowerBound (loss (q b) - loss (q a)))
    (h₀ : I.Integrable (cutWeightedLoss density loss (fun x => d.dist x p) (fun x => d.dist x p)))
    (hLocal : I.HasPositiveLocalTests d p) (y : X)
    (h₁ : I.Integrable (cutWeightedLoss density loss (fun x => d.dist x p) (fun x => d.dist x y))) :
    I.value (cutWeightedLoss density loss (fun x => d.dist x p) (fun x => d.dist x p)) h₀ ≤
      I.value (cutWeightedLoss density loss (fun x => d.dist x p) (fun x => d.dist x y)) h₁ ∧
    (I.value (cutWeightedLoss density loss (fun x => d.dist x p) (fun x => d.dist x y)) h₁ ≤
      I.value (cutWeightedLoss density loss (fun x => d.dist x p) (fun x => d.dist x p)) h₀ → y = p) := by
  have eq_of_noSep (h : ¬ HasPositiveLowerBound (d.dist p y)) : y = p :=
    ((d.eq_zero_iff p y).mp (BracketedReal.le_antisymm (cut_le_zero_of_not_hasPositiveLowerBound h)
      (d.nonnegative _ _))).symm
  have hGap (h : HasPositiveLowerBound (d.dist p y)) :
      HasPositiveLowerBound
        (I.value (cutWeightedLoss density loss (fun x => d.dist x p) (fun x => d.dist x y)) h₁ -
         I.value (cutWeightedLoss density loss (fun x => d.dist x p) (fun x => d.dist x p)) h₀) := by
    obtain ⟨A⟩ := hExchange y h
    exact I.symmetric_strict_gap_of_local_test d p y h A hDensity hLoss
      (hDensityGap y) (hLossGap y) h₀ h₁ hLocal
  have hCenter (h : y = p) :
      I.value (cutWeightedLoss density loss (fun x => d.dist x p) (fun x => d.dist x p)) h₀ ≤
        I.value (cutWeightedLoss density loss (fun x => d.dist x p) (fun x => d.dist x y)) h₁ := by
    subst y
    exact I.value_mono h₀ h₁ (fun _ => le_rfl)
  constructor
  · apply BracketedReal.le_of_not_not_le
    intro hn
    have hNoSep : ¬ HasPositiveLowerBound (d.dist p y) :=
      fun h => hn (sub_nonneg.mp (hGap h).nonneg)
    exact hn (hCenter (eq_of_noSep hNoSep))
  · intro hMin
    apply eq_of_noSep
    intro h
    obtain ⟨a,ha,hBelow⟩ := hGap h
    exact (not_le_of_gt ha) (ofBase_le_iff.mp
      ((ofBase_le_of_lower hBelow).trans (sub_nonpos.mpr hMin)))

/-- On a bounded metric space, the radial profiles need be monotone
only on the actual nonnegative distance interval. Clipping outside
that interval is explicit and leaves every weighted observable unchanged.
No strict radial gap outside the diameter bound is required. -/
theorem symmetric_unique_minimum_on_boundedMetric (d : DistanceData C X) (p : X)
    (cap : C) (hBound : ∀ x y, d.dist x y ≤ cap)
    (hExchange : ∀ y, HasPositiveLowerBound (d.dist p y) →
      Nonempty (CutIntegralRadiusExchange I (fun x => d.dist x p) (fun x => d.dist x y)))
    (hDensity : AntitoneOn density (Icc 0 cap)) (hLoss : MonotoneOn loss (Icc 0 cap))
    (hDensityGap : ∀ {a b : Q}, 0 ≤ a → a < b → q b ≤ cap →
      HasPositiveLowerBound (density (q a) - density (q b)))
    (hLossGap : ∀ {a b : Q}, 0 ≤ a → a < b → q b ≤ cap →
      HasPositiveLowerBound (loss (q b) - loss (q a)))
    (h₀ : I.Integrable (cutWeightedLoss density loss (fun x => d.dist x p) (fun x => d.dist x p)))
    (hLocal : I.HasPositiveLocalTests d p) (y : X)
    (h₁ : I.Integrable (cutWeightedLoss density loss (fun x => d.dist x p) (fun x => d.dist x y))) :
    I.value (cutWeightedLoss density loss (fun x => d.dist x p) (fun x => d.dist x p)) h₀ ≤
      I.value (cutWeightedLoss density loss (fun x => d.dist x p) (fun x => d.dist x y)) h₁ ∧
    (I.value (cutWeightedLoss density loss (fun x => d.dist x p) (fun x => d.dist x y)) h₁ ≤
      I.value (cutWeightedLoss density loss (fun x => d.dist x p) (fun x => d.dist x p)) h₀ → y = p) := by
  have hCap : 0 ≤ cap := (d.nonnegative p p).trans (hBound p p)
  let clip := fun r : C => -((-posPart r) ⊔ (-cap))
  have hClip (r : C) : clip r ∈ Icc 0 cap := by
    constructor
    · exact neg_nonneg.mpr (sup_le (neg_nonpos.mpr (posPart_nonneg r)) (neg_nonpos.mpr hCap))
    · have h := neg_le_neg (show -cap ≤ (-posPart r) ⊔ (-cap) from le_sup_right)
      simpa only [neg_neg] using h
  have hClipMono : Monotone clip := by
    intro a b hab
    exact neg_le_neg (sup_le_sup (neg_le_neg (posPart_mono hab)) le_rfl)
  have hFix (r : C) (hr : r ∈ Icc 0 cap) : clip r = r := by
    dsimp only [clip]
    rw [posPart_of_nonneg hr.1,sup_eq_left.mpr (neg_le_neg hr.2),neg_neg]
  let den := fun r => density (clip r)
  let ell := fun r => loss (clip r)
  have hDen : Antitone den := fun a b h => hDensity (hClip a) (hClip b) (hClipMono h)
  have hEll : Monotone ell := fun a b h => hLoss (hClip a) (hClip b) (hClipMono h)
  have hDenGap (z : X) {a b : Q} (ha : 0 ≤ a) (hab : a < b) (hb : q b ≤ d.dist p z) :
      HasPositiveLowerBound (den (q a)-den (q b)) := by
    have ha' : q a ∈ Icc 0 cap :=
      ⟨ofBase_le_iff.mpr ha,(ofBase_le_iff.mpr hab.le).trans (hb.trans (hBound p z))⟩
    have hb' : q b ∈ Icc 0 cap := ⟨ofBase_le_iff.mpr (ha.trans hab.le),hb.trans (hBound p z)⟩
    simpa only [den,hFix _ ha',hFix _ hb'] using hDensityGap ha hab hb'.2
  have hEllGap (z : X) {a b : Q} (ha : 0 ≤ a) (hab : a < b) (hb : q b ≤ d.dist p z) :
      HasPositiveLowerBound (ell (q b)-ell (q a)) := by
    have ha' : q a ∈ Icc 0 cap :=
      ⟨ofBase_le_iff.mpr ha,(ofBase_le_iff.mpr hab.le).trans (hb.trans (hBound p z))⟩
    have hb' : q b ∈ Icc 0 cap := ⟨ofBase_le_iff.mpr (ha.trans hab.le),hb.trans (hBound p z)⟩
    simpa only [ell,hFix _ ha',hFix _ hb'] using hLossGap ha hab hb'.2
  have hSame (z x : X) :
      cutWeightedLoss den ell (fun w => d.dist w p) (fun w => d.dist w z) x =
      cutWeightedLoss density loss (fun w => d.dist w p) (fun w => d.dist w z) x := by
    dsimp only [cutWeightedLoss,den,ell]
    rw [hFix _ ⟨d.nonnegative x p,hBound x p⟩,hFix _ ⟨d.nonnegative x z,hBound x z⟩]
  have h₀' := I.integrable_congr h₀ (fun x => (hSame p x).symm)
  have h₁' := I.integrable_congr h₁ (fun x => (hSame y x).symm)
  have hResult := I.symmetric_unique_minimum d p hExchange hDen hEll hDenGap hEllGap h₀' hLocal y h₁'
  rw [I.value_congr h₀' h₀ (hSame p),I.value_congr h₁' h₁ (hSame y)] at hResult
  exact hResult

end CutPositiveIntegral

end PhiMeans.ChoiceFree
