module

public import PHI1Paper.Native.ChoiceFreeUniformStrongLaw
public import PHI1Paper.Native.ChoiceFreeCutConvexBalance
@[expose] public section

/-! # Integrable brackets from local uniform approximation

A single integrable envelope controls the contribution outside a
measurable core. A finite uniform approximation on the core gives
pointwise brackets everywhere, indexed by a fixed natural number catalog.
-/

namespace PhiMeans.ChoiceFree

open Set BracketedReal

local notation "C" => CutReal
local notation "Q" => ConstructiveRational

variable {X Θ : Type*} [MeasurableSpace X] {μ : CutMeasure X}

private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder

private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

namespace SimpleL1Representation

theorem cutDistance_posPart_le (x y : C) :
    cutDistanceData.dist (posPart x) (posPart y) ≤ cutDistanceData.dist x y := by
  let r := cutDistanceData.dist x y
  have hr : 0 ≤ r := cutDistanceData.nonnegative _ _
  obtain ⟨hxy, hyx⟩ := (cutDistanceData_dist_le_iff hr).mp (le_rfl : cutDistanceData.dist x y ≤ r)
  apply (cutDistanceData_dist_le_iff hr).mpr
  exact ⟨posPart_le_iff.mpr ⟨hxy.trans (BracketedReal.add_le_add (le_posPart _) le_rfl),
      BracketedReal.add_nonneg (posPart_nonneg _) hr⟩,
    posPart_le_iff.mpr ⟨hyx.trans (BracketedReal.add_le_add (le_posPart _) le_rfl),
      BracketedReal.add_nonneg (posPart_nonneg _) hr⟩⟩

/-- Composition with a scalar contraction preserves the L¹ representation. -/
def mapNonexpansive {f : X → C} (A : SimpleL1Representation μ f)
    (F : C → C) (hF : ∀ a b, cutDistanceData.dist (F a) (F b) ≤ cutDistanceData.dist a b) :
    SimpleL1Representation μ (F ∘ f) where
  approximation :=
    { step := fun n => (A.approximation.step n).map F
      cauchy := by
        intro ε hε
        obtain ⟨N, hN⟩ := A.approximation.cauchy ε hε
        refine ⟨N, fun m hm n hn => ?_⟩
        apply BracketedReal.le_trans _ (hN m hm n hn)
        apply CutSimpleFunction.integral_mono μ
        intro x
        rw [CutSimpleFunction.pointwiseDistance_apply, CutSimpleFunction.pointwiseDistance_apply]
        exact hF _ _ }
  approaches := by
    intro ε hε η hη
    obtain ⟨N, hN⟩ := A.approaches ε hε η hη
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨E, hE, hdec, hm, hεE⟩ := hN n hn
    exact ⟨E, hE, hdec, hm, fun x hx => (hF _ _).trans (hεE x hx)⟩

/-- The nonnegative part of an integrable function is integrable. -/
def positivePart {f : X → C} (A : SimpleL1Representation μ f) :
    SimpleL1Representation μ (fun x => posPart (f x)) :=
  A.mapNonexpansive posPart cutDistance_posPart_le

private def constant (c : C) : SimpleL1Representation μ (fun _ : X => c) :=
  (UniformSimpleApproximation.const c).toSimpleL1Representation μ

private theorem integral_constant (c : C) : (constant (μ := μ) c).integral = c * μ.total := by
  rw [constant, UniformSimpleApproximation.integral_toSimpleL1Representation,
    UniformSimpleApproximation.integral_const]

/-- An integrable function has small integral on events of small measure.
The mass tolerance depends on the function and the prescribed integral
error, and works for all explicitly decidable events. -/
theorem integral_restrict_small_of_small_mass {f : X → C} (A : SimpleL1Representation μ f)
    {ε : Q} (hε : 0 < ε) :
    ∃ η : Q, 0 < η ∧ ∀ (E : Set X) (hE : MeasurableSet E)
      (dE : ∀ x, Decidable (x ∈ E)), μ.value E hE ≤ ofBase η →
      (A.restrict E hE dE).integral ≤ ofBase ε := by
  obtain ⟨δ, hδ, hδε⟩ := UniformSimpleApproximation.exists_rational_half hε
  obtain ⟨m, hm⟩ := A.exists_step_absoluteResidual_le hδ
  let s := A.approximation.step m
  obtain ⟨B, hB, hBs⟩ := s.exists_rational_upper_bound
  obtain ⟨η, hη, hηB⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance (ofBase B) hδ
  refine ⟨η, hη, fun E hE dE hmass => ?_⟩
  let I := CutSimpleFunction.indicator E hE dE (ofBase B)
  let J := (UniformSimpleApproximation.ofSimple I).toSimpleL1Representation μ
  have hB₀ : (0 : C) ≤ ofBase B := ofBase_le_iff.mpr hB.le
  have hterm : J.integral ≤ ofBase δ := by
    change ((UniformSimpleApproximation.ofSimple I).toSimpleL1Representation μ).integral ≤ _
    rw [UniformSimpleApproximation.integral_toSimpleL1Representation,
      UniformSimpleApproximation.integral_ofSimple, CutSimpleFunction.integral_indicator]
    exact (mul_le_mul_of_nonneg_left hmass hB₀).trans
      ((mul_le_mul_of_nonneg_right (le_cutAbs _) (ofBase_le_iff.mpr hη.le)).trans hηB)
  have hcomp : (A.restrict E hE dE).integral ≤ ((A.absoluteResidual s).add J).integral := by
    apply integral_mono
    intro x
    change cutEventRestrict E dE f x ≤ cutAbs (f x + (-1) * s.toFun x) + I.toFun x
    cases dE x with
    | isTrue hx =>
      rw [cutEventRestrict_of_mem _ _ hx, CutSimpleFunction.indicator_apply_mem _ _ _ _ hx]
      calc
        f x = (f x + (-1) * s.toFun x) + s.toFun x := by ring
        _ ≤ _ := BracketedReal.add_le_add (le_cutAbs _) (hBs x)
    | isFalse hx =>
      rw [cutEventRestrict_of_not_mem _ _ hx, CutSimpleFunction.indicator_apply_not_mem _ _ _ _ hx,
        _root_.add_zero]
      exact cutAbs_nonneg _
  rw [integral_add] at hcomp
  exact hcomp.trans (by
    calc
      _ ≤ ofBase δ + ofBase δ := BracketedReal.add_le_add hm hterm
      _ = _ := by rw [← ofBase_add, hδε])

end SimpleL1Representation

private def decideComplement {E : Set X} (dE : ∀ x, Decidable (x ∈ E))
    (x : X) : Decidable (x ∈ Eᶜ) :=
  @instDecidableNot _ (dE x)

/-- Every core and precision admit a finite list from the fixed catalog.
Only pointwise approximation on the core is required. -/
def HasFiniteCutLocalizedApproximations (active : Set Θ) (E : ℕ → Set X)
    (f : Θ → X → C) (g : ℕ → X → C) : Prop :=
  ∀ k n : ℕ, ∃ L : List ℕ, ∀ θ ∈ active, ∃ i ∈ L,
    ∀ x ∈ E k, cutDistanceData.dist (f θ x) (g i x) ≤ ofBase (natReciprocal n)

section LocalizedBrackets

variable (E : ℕ → Set X) (hE : ∀ k, MeasurableSet (E k))
  (dE : ∀ k x, Decidable (x ∈ E k))
variable (H : X → C) (A : SimpleL1Representation μ H)
  (g : ℕ → X → C) (G : ∀ i, SimpleL1Representation μ (g i))

private def bracketRadius (n : ℕ) : C := ofBase (natReciprocal n)

private theorem bracketRadius_nonneg (n : ℕ) : 0 ≤ bracketRadius n :=
  ofBase_le_iff.mpr (natReciprocal_pos n).le

/-- The lower endpoint is the nonnegative part of the shifted catalog
function on the core and zero outside it. -/
def cutLocalizedLower (k n i : ℕ) : X → C :=
  cutEventRestrict (E k) (dE k) (fun x => posPart (g i x + -bracketRadius n))

/-- The upper endpoint is the shifted catalog function on the core and
the common envelope outside it. -/
def cutLocalizedUpper (k n i : ℕ) : X → C :=
  fun x => cutEventRestrict (E k) (dE k) (fun y => g i y + bracketRadius n) x +
    cutEventRestrict (E k)ᶜ (decideComplement (dE k)) H x

def cutLocalizedLowerRepresentation (k n i : ℕ) :
    SimpleL1Representation μ (cutLocalizedLower E dE g k n i) :=
  ((G i).add (SimpleL1Representation.constant (-bracketRadius n))).positivePart.restrict
    (E k) (hE k) (dE k)

def cutLocalizedUpperRepresentation (k n i : ℕ) :
    SimpleL1Representation μ (cutLocalizedUpper E dE H g k n i) :=
  (((G i).add (SimpleL1Representation.constant (bracketRadius n))).restrict
    (E k) (hE k) (dE k)).add
      (A.restrict (E k)ᶜ (hE k).compl (decideComplement (dE k)))

private def localizedIndexNext : ℕ × ℕ → ℕ × ℕ
  | (a, 0) => (0, a + 1)
  | (a, b + 1) => (a + 1, b)

/-- Decode an index by enumerating the pairs on successive diagonals. -/
def localizedIndexSplit : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 => localizedIndexNext (localizedIndexSplit n)

private def localizedDiagonalStart : ℕ → ℕ
  | 0 => 0
  | n + 1 => localizedDiagonalStart n + n + 1

private theorem localizedIndex_onDiagonal {start n : ℕ}
    (hstart : localizedIndexSplit start = (0, n)) (i : ℕ) (hi : i ≤ n) :
    localizedIndexSplit (start + i) = (i, n - i) := by
  induction i with
  | zero => simpa only [Nat.add_zero, Nat.sub_zero] using hstart
  | succ i ih =>
    have h := ih (Nat.le_of_succ_le hi)
    have hsub : n - i = (n - (i + 1)) + 1 := by omega
    change localizedIndexNext (localizedIndexSplit (start + i)) = (i + 1, n - (i + 1))
    rw [h, hsub]
    rfl

private theorem localizedIndex_atStart (n : ℕ) :
    localizedIndexSplit (localizedDiagonalStart n) = (0, n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change localizedIndexNext (localizedIndexSplit (localizedDiagonalStart n + n)) = (0, n + 1)
    rw [localizedIndex_onDiagonal ih n (le_refl n), Nat.sub_self]
    rfl

/-- Encode a pair of indices into the diagonal catalog. -/
def localizedIndexPair (a b : ℕ) : ℕ := localizedDiagonalStart (a + b) + a

theorem localizedIndex_split_pair (a b : ℕ) :
    localizedIndexSplit (localizedIndexPair a b) = (a, b) := by
  rw [localizedIndexPair, localizedIndex_onDiagonal (localizedIndex_atStart (a + b)) a
      (Nat.le_add_right a b), Nat.add_sub_cancel_left]

private def localizedBracketCode (k n i side : ℕ) : ℕ := localizedIndexPair k (localizedIndexPair n (localizedIndexPair i side))

/-- A fixed natural index for the lower and upper localization endpoints. -/
def cutLocalizedBracketCatalog (j : ℕ) : X → C :=
  let (k, r) := localizedIndexSplit j
  let (n, v) := localizedIndexSplit r
  let (i, side) := localizedIndexSplit v
  if side = 0 then cutLocalizedLower E dE g k n i else cutLocalizedUpper E dE H g k n i

def cutLocalizedBracketRepresentation (j : ℕ) :
    SimpleL1Representation μ (cutLocalizedBracketCatalog E dE H g j) := by
  unfold cutLocalizedBracketCatalog
  dsimp only
  split
  · exact cutLocalizedLowerRepresentation E hE dE g G _ _ _
  · exact cutLocalizedUpperRepresentation E hE dE H A g G _ _ _

omit [MeasurableSpace X] in
private theorem cutLocalizedBracketCatalog_lower (k n i : ℕ) :
    cutLocalizedBracketCatalog E dE H g (localizedBracketCode k n i 0) =
      cutLocalizedLower E dE g k n i := by
  simp only [cutLocalizedBracketCatalog, localizedBracketCode, localizedIndex_split_pair, ite_true]

omit [MeasurableSpace X] in
private theorem cutLocalizedBracketCatalog_upper (k n i : ℕ) :
    cutLocalizedBracketCatalog E dE H g (localizedBracketCode k n i 1) =
      cutLocalizedUpper E dE H g k n i := by
  simp only [cutLocalizedBracketCatalog, localizedBracketCode, localizedIndex_split_pair, Nat.one_ne_zero, ite_false]

omit [MeasurableSpace X] in
theorem cutLocalizedBracketCatalog_nonnegative (hH : ∀ x, 0 ≤ H x)
    (hg : ∀ i x, 0 ≤ g i x) (j : ℕ) (x : X) :
    0 ≤ cutLocalizedBracketCatalog E dE H g j x := by
  unfold cutLocalizedBracketCatalog
  dsimp only
  split
  · unfold cutLocalizedLower
    cases (dE (localizedIndexSplit j).1 x) with
    | isTrue hx => rw [cutEventRestrict_of_mem _ _ hx]; exact posPart_nonneg _
    | isFalse hx => rw [cutEventRestrict_of_not_mem _ _ hx]
  · unfold cutLocalizedUpper
    cases (dE (localizedIndexSplit j).1 x) with
    | isTrue hx =>
      rw [cutEventRestrict_of_mem _ _ hx, cutEventRestrict_of_not_mem _ _ (show x ∉ (E (localizedIndexSplit j).1)ᶜ from fun h => h hx),
        _root_.add_zero]
      exact BracketedReal.add_nonneg (hg _ _) (bracketRadius_nonneg _)
    | isFalse hx =>
      rw [cutEventRestrict_of_not_mem _ _ hx, cutEventRestrict_of_mem _ _ hx, _root_.zero_add]
      exact hH x

omit [MeasurableSpace X] in
private theorem localizedCore_encloses {f : X → C} (hH : ∀ x, 0 ≤ f x ∧ f x ≤ H x)
    {k n i : ℕ}
    (hprox : ∀ x ∈ E k, cutDistanceData.dist (f x) (g i x) ≤ bracketRadius n) :
    ∀ x, cutLocalizedLower E dE g k n i x ≤ f x ∧
      f x ≤ cutLocalizedUpper E dE H g k n i x := by
  intro x
  unfold cutLocalizedLower cutLocalizedUpper
  cases (dE k x) with
  | isTrue hx =>
    rw [cutEventRestrict_of_mem _ _ hx, cutEventRestrict_of_mem _ _ hx,
      cutEventRestrict_of_not_mem _ _ (show x ∉ (E k)ᶜ from fun h => h hx), _root_.add_zero]
    obtain ⟨hul, hlu⟩ := (cutDistanceData_dist_le_iff (bracketRadius_nonneg n)).mp (hprox x hx)
    exact ⟨posPart_le_iff.mpr ⟨sub_le_iff_le_add.mpr hlu, (hH x).1⟩, hul⟩
  | isFalse hx =>
    rw [cutEventRestrict_of_not_mem _ _ hx, cutEventRestrict_of_not_mem _ _ hx,
      cutEventRestrict_of_mem _ _ hx, _root_.zero_add]
    exact hH x

private theorem localizedCore_width (k n i : ℕ) :
    (cutLocalizedUpperRepresentation E hE dE H A g G k n i).integral ≤
      (cutLocalizedLowerRepresentation E hE dE g G k n i).integral +
        (bracketRadius n + bracketRadius n) * μ.total +
        (A.restrict (E k)ᶜ (hE k).compl (decideComplement (dE k))).integral := by
  let L := cutLocalizedLowerRepresentation E hE dE g G k n i
  let U := cutLocalizedUpperRepresentation E hE dE H A g G k n i
  let T := A.restrict (E k)ᶜ (hE k).compl (decideComplement (dE k))
  let r := bracketRadius n
  let B := SimpleL1Representation.constant (μ := μ) (r + r)
  have h := U.integral_mono ((L.add B).add T) (fun x => by
    unfold cutLocalizedUpper cutLocalizedLower
    cases (dE k x) with
    | isTrue hx =>
      rw [cutEventRestrict_of_mem _ _ hx, cutEventRestrict_of_mem _ _ hx]
      apply BracketedReal.add_le_add _ le_rfl
      calc
        g i x + r = (g i x + -r) + (r + r) := by abel
        _ ≤ _ := BracketedReal.add_le_add (le_posPart _) le_rfl
    | isFalse hx =>
      rw [cutEventRestrict_of_not_mem _ _ hx, cutEventRestrict_of_not_mem _ _ hx]
      apply BracketedReal.add_le_add _ le_rfl
      simpa only [_root_.zero_add] using
        BracketedReal.add_nonneg (bracketRadius_nonneg n) (bracketRadius_nonneg n))
  rwa [SimpleL1Representation.integral_add, SimpleL1Representation.integral_add,
    SimpleL1Representation.integral_constant] at h

set_option maxHeartbeats 900000 in
/-- Finite local approximations and a common integrable envelope give
global integral brackets of arbitrarily small width. The measurable
cores need only have arbitrarily small complement masses. -/
theorem hasFiniteCutIntegralBrackets_of_localizedApproximations {active : Set Θ} {f : Θ → X → C}
    (hbound : ∀ θ ∈ active, ∀ x, 0 ≤ f θ x ∧ f θ x ≤ H x)
    (hmass : ∀ η : Q, 0 < η → ∃ k : ℕ, μ.value (E k)ᶜ (hE k).compl ≤ ofBase η)
    (hlocal : HasFiniteCutLocalizedApproximations active E f g) :
    HasFiniteCutIntegralBrackets (f := f) active (cutLocalizedBracketRepresentation E hE dE H A g G) := by
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := UniformSimpleApproximation.exists_rational_half hε
  obtain ⟨η, hη, htail⟩ := A.integral_restrict_small_of_small_mass hδ
  obtain ⟨k, hk⟩ := hmass η hη
  have htail' := htail (E k)ᶜ (hE k).compl (decideComplement (dE k)) hk
  obtain ⟨ρ, hρ, hρt⟩ := UniformSimpleApproximation.exists_twice_mul_total_tolerance μ hδ
  obtain ⟨n, hn⟩ := exists_mul_natReciprocal_lt 1 hρ
  have hnρ : bracketRadius n ≤ ofBase ρ :=
    ofBase_le_iff.mpr (by simpa only [one_mul] using (hn n le_rfl).le)
  have hcost : (bracketRadius n + bracketRadius n) * μ.total ≤ ofBase δ := by
    apply BracketedReal.le_trans _ hρt
    rw [ofBase_add]
    exact mul_le_mul_of_nonneg_right (BracketedReal.add_le_add hnρ hnρ)
      (μ.nonnegative univ measurableSet_univ)
  obtain ⟨L, hL⟩ := hlocal k n
  let code i := (localizedBracketCode k n i 0, localizedBracketCode k n i 1)
  refine ⟨L.map code, fun θ hθ => ?_⟩
  obtain ⟨i, hi, hnear⟩ := hL θ hθ
  refine ⟨code i, List.mem_map.mpr ⟨i, hi, rfl⟩, ?_, ?_⟩
  · simpa only [code, cutLocalizedBracketCatalog_lower, cutLocalizedBracketCatalog_upper] using
      localizedCore_encloses E dE H g (hbound θ hθ) hnear
  · let GL := cutLocalizedBracketRepresentation E hE dE H A g G (code i).1
    let GU := cutLocalizedBracketRepresentation E hE dE H A g G (code i).2
    have hL' := GL.integral_congr_target (cutLocalizedLowerRepresentation E hE dE g G k n i)
      (congrFun (cutLocalizedBracketCatalog_lower E dE H g k n i))
    have hU' := GU.integral_congr_target (cutLocalizedUpperRepresentation E hE dE H A g G k n i)
      (congrFun (cutLocalizedBracketCatalog_upper E dE H g k n i))
    let IL := (cutLocalizedLowerRepresentation E hE dE g G k n i).integral
    have hIL : IL = GL.integral := Eq.symm hL'
    have hshift : IL + ofBase ε = GL.integral + ofBase ε :=
      congrArg (fun c : C => c + ofBase ε) hIL
    have hfinal : GU.integral ≤ GL.integral + ofBase ε := calc
      GU.integral = (cutLocalizedUpperRepresentation E hE dE H A g G k n i).integral := hU'
      _ ≤ IL + (bracketRadius n + bracketRadius n) * μ.total +
          (A.restrict (E k)ᶜ (hE k).compl (decideComplement (dE k))).integral :=
        localizedCore_width E hE dE H A g G k n i
      _ ≤ IL + ofBase δ + ofBase δ :=
        BracketedReal.add_le_add (BracketedReal.add_le_add le_rfl hcost) htail'
      _ = IL + ofBase ε := by rw [_root_.add_assoc, ← ofBase_add, hδε]
      _ = GL.integral + ofBase ε := hshift
    with_reducible exact hfinal

/-- If the complements escape to infinity in an integrable gauge, the
core mass condition follows from Markov's inequality. -/
theorem exists_small_complement_of_integrableGauge {r : X → C}
    (decideCore : ∀ k x, Decidable (x ∈ E k))
    (R : SimpleL1Representation μ r)
    (hescape : ∀ (k : ℕ) (x : X), x ∉ E k → ofBase (((k + 1 : ℕ) : Q)) ≤ cutAbs (r x))
    {η : Q} (hη : 0 < η) :
    ∃ k : ℕ, μ.value (E k)ᶜ (hE k).compl ≤ ofBase η := by
  obtain ⟨B, _, hB⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge R.absolute.integral
  obtain ⟨k, hk⟩ := exists_mul_natReciprocal_lt B hη
  have hOne := ConstructiveRational.zero_lt_fraction_one
  have hnat (j : ℕ) : (0 : Q) ≤ (j : Q) := by
    induction j with
    | zero => rw [Nat.cast_zero]
    | succ j ih => rw [Nat.cast_succ]; exact add_nonneg ih hOne.le
  have hK : 0 < (((k + 1 : ℕ) : Q)) := by
    rw [Nat.cast_succ]
    exact add_pos_of_nonneg_of_pos (hnat k) hOne
  have hηB : B ≤ η * (((k + 1 : ℕ) : Q)) := by
    have h := mul_le_mul_of_nonneg_right (hk k le_rfl).le hK.le
    rwa [mul_assoc, natReciprocal_mul_cast, mul_one] at h
  let c : C := ofBase (((k + 1 : ℕ) : Q))
  let p := ofBase (natReciprocal k)
  have hc : 0 ≤ c := ofBase_le_iff.mpr hK.le
  have hp : 0 ≤ p := ofBase_le_iff.mpr (natReciprocal_pos k).le
  have hcp : p * c = 1 := by rw [← ofBase_mul, natReciprocal_mul_cast]; rfl
  have hmarkov := R.markov (hE k).compl (decideComplement (decideCore k)) hc (hescape k)
  have hm : μ.value (E k)ᶜ (hE k).compl * c ≤ ofBase η * c := calc
    _ = c * μ.value (E k)ᶜ (hE k).compl := mul_comm _ _
    _ ≤ _ := hmarkov
    _ ≤ _ := hB
    _ ≤ _ := by rw [← ofBase_mul]; exact ofBase_le_iff.mpr hηB
  have he := mul_le_mul_of_nonneg_right hm hp
  rw [mul_assoc, mul_assoc, mul_comm c p, hcp, mul_one, mul_one] at he
  exact ⟨k, he⟩

/-- Uniform strong law for a nonnegative integrable class localized to
measurable cores and approximated on each core by finite catalog lists. -/
theorem uniform_cutAverage_almostSure_converges_of_localizedApproximations
    {Ω : Type*} [MeasurableSpace Ω] (ν : CutMeasure Ω) (hprob : μ.total = 1)
    {active : Set Θ} {f : Θ → X → C} (F : ∀ θ, SimpleL1Representation μ (f θ))
    (hbound : ∀ θ ∈ active, ∀ x, 0 ≤ f θ x ∧ f θ x ≤ H x)
    (hH : ∀ x, 0 ≤ H x) (hg : ∀ i x, 0 ≤ g i x)
    (hmass : ∀ η : Q, 0 < η → ∃ k : ℕ, μ.value (E k)ᶜ (hE k).compl ≤ ofBase η)
    (hlocal : HasFiniteCutLocalizedApproximations active E f g)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j))
    (htr : ∀ i k, MeasurableSet (integerTruncationEvent (cutLocalizedBracketCatalog E dE H g i) k))
    (dtr : ∀ i k x, Decidable (x ∈ integerTruncationEvent (cutLocalizedBracketCatalog E dE H g i) k))
    (decideEvent : ∀ s : Set Ω, MeasurableSet s → ∀ ω, Decidable (ω ∈ s))
    (hmeas : ∀ i s j k, MeasurableSet (dyadicAverageDeviation
      (truncatedCutSamples (cutLocalizedBracketCatalog E dE H g i) T (dtr i))
      (truncatedCutExpectedAverage (cutLocalizedBracketRepresentation E hE dE H A g G i)
        (htr i) (dtr i)) (natReciprocal s) j k)) :
    ∃ (bad : Set Ω) (hbad : MeasurableSet bad), ν.value bad hbad = 0 ∧
      ∀ ω ∉ bad, CutUniformConvergenceOn active
        (fun n θ => cutAverage (fun j => f θ (T j ω)) n) (fun θ => (F θ).integral) :=
  uniform_cutAverage_almostSure_converges_of_integrable_brackets ν hprob F
    (cutLocalizedBracketRepresentation E hE dE H A g G)
    (hasFiniteCutIntegralBrackets_of_localizedApproximations E hE dE H A g G hbound hmass hlocal)
    (cutLocalizedBracketCatalog_nonnegative E dE H g hH hg)
    T hT hMap hind htr dtr decideEvent hmeas

end LocalizedBrackets

/-- A fixed center catalog supplies finite nets at every positive rational
accuracy. The finite lists themselves need not be chosen in advance. -/
def HasFiniteCutCenterNets (d : DistanceData C X) (active : Set X) (c : ℕ → X) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ L : List ℕ, ∀ θ ∈ active, ∃ i ∈ L, d.dist θ (c i) ≤ ofBase ε

omit [MeasurableSpace X] in
/-- Finite center nets approximate the radial costs for each fixed convex
loss on every core of bounded distance from the reference point. -/
theorem hasFiniteCutLocalizedApproximations_of_centerNets
    (d : DistanceData C X) (E : ℕ → Set X) {active : Set X} {c : ℕ → X}
    (hnets : HasFiniteCutCenterNets d active c)
    (z : X) (S : C) (R : ℕ → C)
    (hcenters : ∀ i, d.dist (c i) z ≤ S)
    (hactive : ∀ θ ∈ active, d.dist θ z ≤ S)
    (hcore : ∀ k x, x ∈ E k → d.dist z x ≤ R k)
    {φ : C → C} (hφ : HasNonnegativeCutChordConvexity φ)
    (hn : ∀ t, 0 ≤ t → 0 ≤ φ t)
    (hm : ∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t) :
    HasFiniteCutLocalizedApproximations active E (fun θ x => φ (d.dist θ x))
      (fun i x => φ (d.dist (c i) x)) := by
  intro k n
  let B := S + R k
  let L := φ (B + 1)
  obtain ⟨δ, hδ, ht⟩ :=
    UniformSimpleApproximation.exists_scalar_mul_tolerance L (natReciprocal_pos n)
  obtain ⟨I, hI⟩ := hnets δ hδ
  refine ⟨I, fun θ hθ => ?_⟩
  obtain ⟨i, hi, hnear⟩ := hI θ hθ
  refine ⟨i, hi, fun x hx => ?_⟩
  have Ha : d.dist θ x ≤ B := (d.triangle θ z x).trans
    (BracketedReal.add_le_add (hactive θ hθ) (hcore k x hx))
  have Hb : d.dist (c i) x ≤ B := (d.triangle (c i) z x).trans
    (BracketedReal.add_le_add (hcenters i) (hcore k x hx))
  have hdiff : cutAbs (d.dist θ x - d.dist (c i) x) ≤ d.dist θ (c i) := by
    apply (cutDistanceData_dist_le_iff (d.nonnegative θ (c i))).mpr
    exact ⟨(d.triangle θ (c i) x).trans_eq (_root_.add_comm _ _),
      by rw [← d.symmetric (c i) θ, _root_.add_comm]; exact d.triangle (c i) θ x⟩
  have hφLip := cutAbs_loss_sub_le_of_convex_domination hφ hn hm hm (fun _ _ => le_rfl)
    (d.nonnegative (c i) x) (d.nonnegative θ x) Hb Ha
  have hOne : (0 : C) ≤ 1 := ofBase_le_iff.mpr (by decide : (0 : Q) ≤ 1)
  have hL : 0 ≤ L := hn _ ((d.nonnegative θ x).trans
    (Ha.trans (le_add_of_nonneg_right hOne)))
  have hδ₀ : (0 : C) ≤ ofBase δ := ofBase_le_iff.mpr hδ.le
  exact hφLip.trans ((mul_le_mul_of_nonneg_left (hdiff.trans hnear) hL).trans
    ((mul_le_mul_of_nonneg_right (le_cutAbs L) hδ₀).trans ht))

end PhiMeans.ChoiceFree
