module

public import PHI1Paper.Native.ChoiceFreeCutRelationalSimple
public import PHI1Paper.Native.ChoiceFreeIntegrableStrongLaw
@[expose] public section

/-! # Relational restrictions and first/second moment tails

UNVERIFIED CANDIDATE. This is a conservative proposition-level EM port
of the existing verified integer-truncation estimates. The actual restriction
is a product with the relational indicator, so no event membership decision
is extracted. Existing L¹ representations (including their local exceptional
witnesses) remain inputs. -/
namespace PhiMeans.ChoiceFree

open Set BracketedReal

private local instance (priority := 2000) : IsOrderedRing ConstructiveRational :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance : IsOrderedRing CutReal := FiniteMeasurablePartition.cutOrderedRing

variable {X : Type*} [MeasurableSpace X]

/-- A function restricted to an event, using the relational indicator. -/
def cutRelationalRestrict (em : ∀ P : Prop, P ∨ ¬ P) (E : Set X)
    (hE : MeasurableSet E) (f : X → CutReal) (x : X) : CutReal :=
  f x * (CutSimpleFunction.relationalIndicator em E hE 1).toFun x

theorem cutRelationalRestrict_mem (em : ∀ P : Prop, P ∨ ¬ P) (E : Set X)
    (hE : MeasurableSet E) (f : X → CutReal) {x : X} (hx : x ∈ E) :
    cutRelationalRestrict em E hE f x = f x := by
  unfold cutRelationalRestrict
  rw [CutSimpleFunction.relationalIndicator_mem em E hE 1 hx, mul_one]

theorem cutRelationalRestrict_not_mem (em : ∀ P : Prop, P ∨ ¬ P) (E : Set X)
    (hE : MeasurableSet E) (f : X → CutReal) {x : X} (hx : x ∉ E) :
    cutRelationalRestrict em E hE f x = 0 := by
  unfold cutRelationalRestrict
  rw [CutSimpleFunction.relationalIndicator_not_mem em E hE 1 hx, mul_zero]

theorem cutDistance_relationalRestrict_le (em : ∀ P : Prop, P ∨ ¬ P)
    (E : Set X) (hE : MeasurableSet E) (f g : X → CutReal) (x : X) :
    cutDistanceData.dist (cutRelationalRestrict em E hE f x) (cutRelationalRestrict em E hE g x) ≤
      cutDistanceData.dist (f x) (g x) := by
  rcases em (x ∈ E) with hx | hx
  · rw [cutRelationalRestrict_mem em E hE f hx, cutRelationalRestrict_mem em E hE g hx]
  · rw [cutRelationalRestrict_not_mem em E hE f hx, cutRelationalRestrict_not_mem em E hE g hx,
      (cutDistanceData.eq_zero_iff _ _).mpr rfl]
    exact cutDistanceData.nonnegative _ _

namespace CutSimpleFunction

def restrictOfEM (s : CutSimpleFunction X) (E : Set X) (hE : MeasurableSet E)
    (em : ∀ P : Prop, P ∨ ¬ P) : CutSimpleFunction X :=
  s.mul (relationalIndicator em E hE 1)

theorem l1Distance_restrictOfEM_le (μ : CutMeasure X) (s t : CutSimpleFunction X)
    (E : Set X) (hE : MeasurableSet E) (em : ∀ P : Prop, P ∨ ¬ P) :
    l1Distance μ (s.restrictOfEM E hE em) (t.restrictOfEM E hE em) ≤ l1Distance μ s t := by
  apply integral_mono μ
  intro x
  rw [pointwiseDistance_apply, pointwiseDistance_apply]
  exact cutDistance_relationalRestrict_le em E hE s.toFun t.toFun x

end CutSimpleFunction

namespace SimpleL1Representation

variable {μ : CutMeasure X} {f : X → CutReal}

/-- Restrict a supplied integrable representation without a decision function for the event.
The original representation's exceptional witnesses are reused unchanged. -/
def restrictOfEM (A : SimpleL1Representation μ f) (E : Set X) (hE : MeasurableSet E)
    (em : ∀ P : Prop, P ∨ ¬ P) : SimpleL1Representation μ (cutRelationalRestrict em E hE f) where
  approximation :=
    { step := fun n => (A.approximation.step n).restrictOfEM E hE em
      cauchy := by
        intro ε hε
        obtain ⟨N, hN⟩ := A.approximation.cauchy ε hε
        exact ⟨N, fun m hm n hn => (CutSimpleFunction.l1Distance_restrictOfEM_le _ _ _ E hE em).trans
          (hN m hm n hn)⟩ }
  approaches := by
    intro ε hε η hη
    obtain ⟨N, hN⟩ := A.approaches ε hε η hη
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨F, hF, dF, hηF, hεF⟩ := hN n hn
    exact ⟨F, hF, dF, hηF, fun x hx =>
      (cutDistance_relationalRestrict_le em E hE _ _ x).trans (hεF x hx)⟩

end SimpleL1Representation

/-- Hard diagonal truncation is an actual function of the cut and event,
not an extraction of a membership decision. -/
def relationalIntegerTruncation (f : X → CutReal) (n : ℕ)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (em : ∀ P : Prop, P ∨ ¬ P) : X → CutReal :=
  cutRelationalRestrict em (integerTruncationEvent f n)ᶜ (hE n).compl f

theorem relationalIntegerTruncation_of_mem (f : X → CutReal) (n : ℕ)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k)) (em : ∀ P : Prop, P ∨ ¬ P)
    {x : X} (hx : x ∈ integerTruncationEvent f n) : relationalIntegerTruncation f n hE em x = 0 :=
  cutRelationalRestrict_not_mem em _ _ f (fun h => h hx)

theorem relationalIntegerTruncation_of_not_mem (f : X → CutReal) (n : ℕ)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k)) (em : ∀ P : Prop, P ∨ ¬ P)
    {x : X} (hx : x ∉ integerTruncationEvent f n) : relationalIntegerTruncation f n hE em x = f x :=
  cutRelationalRestrict_mem em _ _ f hx

private theorem cutAbs_of_nonneg {x : CutReal} (hx : 0 ≤ x) : cutAbs x = x := by
  have hn : -x ≤ 0 := by
    have h := BracketedReal.add_le_add (BracketedReal.le_refl (-x)) hx
    rwa [_root_.add_zero, neg_add_cancel] at h
  have hpart : posPart (-x) = 0 := by
    apply BracketedReal.le_antisymm _ (posPart_nonneg _)
    exact posPart_le_iff.mpr ⟨hn, BracketedReal.le_refl _⟩
  rw [cutAbs, posPart_of_nonneg hx, hpart, _root_.add_zero]

private theorem cut_le_of_not_ofBase_le {x : CutReal} {q : ConstructiveRational}
    (h : ¬ ofBase q ≤ x) : x ≤ ofBase q := by
  intro r hr
  change r < q
  by_cases hlt : r < q
  · exact hlt
  · exact (h (ofBase_le_of_lower (x.downward (le_of_not_gt hlt) hr))).elim

private theorem rationalNatCast_le {m n : ℕ} (hmn : m ≤ n) :
    (m : ConstructiveRational) ≤ n := by
  induction hmn with
  | refl => exact le_rfl
  | @step n _ ih =>
    apply ih.trans
    rw [Nat.cast_succ]
    exact le_add_of_nonneg_right (by decide : (0 : ConstructiveRational) ≤ 1)

/-- Each truncated value is bounded by the chosen integer threshold in absolute value. -/
theorem cutAbs_relationalIntegerTruncation_le (f : X → CutReal) (n : ℕ)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (em : ∀ P : Prop, P ∨ ¬ P) (x : X) :
    cutAbs (relationalIntegerTruncation f n hE em x) ≤ ((n + 1 : ℕ) : CutReal) := by
  have he (m : ℕ) : (ofBase (m : ConstructiveRational) : CutReal) = (m : CutReal) :=
    map_natCast (ofBaseRingHom (Q := ConstructiveRational)) m
  rcases em (x ∈ integerTruncationEvent f n) with hx | hx
  ·
    rw [relationalIntegerTruncation_of_mem f n hE em hx, cutAbs_of_nonneg (BracketedReal.le_refl (0 : CutReal)), ← he]
    exact ofBase_le_iff.mpr (by
      rw [← Nat.cast_zero]
      exact rationalNatCast_le (Nat.zero_le (n + 1)))
  ·
    rw [relationalIntegerTruncation_of_not_mem f n hE em hx, ← he]
    apply cut_le_of_not_ofBase_le
    rw [he]
    exact hx

namespace SimpleL1Representation

variable {μ : CutMeasure X} {f : X → CutReal}

/-- Diagonal truncation preserves the represented integral's domain. -/
def integerTruncateOfEM (A : SimpleL1Representation μ f) (n : ℕ)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (em : ∀ P : Prop, P ∨ ¬ P) :
    SimpleL1Representation μ (relationalIntegerTruncation f n hE em) :=
  A.restrictOfEM (integerTruncationEvent f n)ᶜ (hE n).compl em

private theorem integer_bound (C : ConstructiveRational) :
    ∃ N : ℕ, (ofBase C : CutReal) ≤ N := by
  have h1 : (0 : ConstructiveRational) < 1 := by decide
  obtain ⟨N, hN⟩ := Archimedean.arch C h1
  rw [nsmul_eq_mul, mul_one] at hN
  refine ⟨N, ?_⟩
  rw [← map_natCast (ofBaseRingHom (Q := ConstructiveRational)) N]
  exact ofBase_le_iff.mpr hN

private theorem cutAbs_le_twice_residual_of_twoBound {u v : CutReal}
    (h : cutAbs v + cutAbs v ≤ cutAbs u) :
    cutAbs u ≤ (2 : CutReal) * cutAbs (u + (-1) * v) := by
  let r := cutAbs (u + (-1) * v)
  have htri : cutAbs u ≤ r + cutAbs v := by
    rw [show cutAbs u = cutAbs ((u + (-1) * v) + v) by congr 1; ring]
    exact cutAbs_add_le _ _
  have hComp : cutAbs v ≤ r := by
    have hp := BracketedReal.add_le_add (h.trans htri) (BracketedReal.le_refl (-cutAbs v))
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using hp
  exact htri.trans (by simpa only [two_mul] using BracketedReal.add_le_add (BracketedReal.le_refl r) hComp)

/-- The integral of the absolute error of diagonal truncation tends to zero. -/
theorem integerTruncateOfEM_error_small (A : SimpleL1Representation μ f)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (em : ∀ P : Prop, P ∨ ¬ P) :
    ∀ ε : ConstructiveRational, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      (A.absoluteDifference (A.integerTruncateOfEM n hE em)).integral ≤ ofBase ε := by
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := UniformSimpleApproximation.exists_rational_half hε
  obtain ⟨m, hm⟩ := A.exists_step_absoluteResidual_le hδ
  let s := A.approximation.step m
  let R := A.absoluteResidual s
  obtain ⟨B, _hB, hBnd⟩ := (s.map cutAbs).exists_rational_upper_bound
  obtain ⟨N, hN⟩ := integer_bound (B + B)
  have hb (x : X) : cutAbs (s.toFun x) + cutAbs (s.toFun x) ≤ (N : CutReal) := by
    calc
      _ ≤ ofBase B + ofBase B := BracketedReal.add_le_add (hBnd x) (hBnd x)
      _ = ofBase (B + B) := (ofBase_add _ _).symm
      _ ≤ _ := hN
  have h₂ : (0 : CutReal) ≤ 2 := by
    have hp : (0 : CutReal) ≤ ofBase (2 : ConstructiveRational) :=
      ofBase_le_iff.mpr (by decide : (0 : ConstructiveRational) ≤ 2)
    have he : (ofBase (2 : ConstructiveRational) : CutReal) = 2 :=
      map_natCast (ofBaseRingHom (Q := ConstructiveRational)) 2
    rwa [he] at hp
  refine ⟨N, fun n hn => ?_⟩
  have hmono : (A.absoluteDifference (A.integerTruncateOfEM n hE em)).integral ≤ (smul 2 R).integral := by
    apply integral_mono
    intro x
    change cutAbs (f x + (-1) * relationalIntegerTruncation f n hE em x) ≤ 2 * cutAbs (f x + (-1) * s.toFun x)
    rcases em (x ∈ integerTruncationEvent f n) with hx | hx
    ·
      rw [relationalIntegerTruncation_of_mem f n hE em hx, mul_zero, _root_.add_zero]
      apply cutAbs_le_twice_residual_of_twoBound
      apply (hb x).trans
      apply BracketedReal.le_trans _ (show ((n + 1 : ℕ) : CutReal) ≤ cutAbs (f x) from hx)
      have hn' : (N : ConstructiveRational) ≤ (n + 1 : ℕ) := rationalNatCast_le (Nat.le_succ_of_le hn)
      have hp := (ofBase_le_iff.mpr hn' : (ofBase (N : ConstructiveRational) : CutReal) ≤
        ofBase ((n + 1 : ℕ) : ConstructiveRational))
      simpa only [← ofBaseRingHom_apply, map_natCast] using hp
    ·
      rw [relationalIntegerTruncation_of_not_mem f n hE em hx, show f x + (-1) * f x = 0 by ring]
      rw [(cutAbs_eq_zero_iff (0 : CutReal)).mpr rfl]
      exact mul_nonneg h₂ (cutAbs_nonneg _)
  calc
    _ ≤ (smul 2 R).integral := hmono
    _ = 2 * R.integral := integral_smul _ _
    _ ≤ 2 * ofBase δ := mul_le_mul_of_nonneg_left hm h₂
    _ = ofBase ε := by rw [two_mul, ← ofBase_add, hδε]

/-- The expectations of the diagonal truncations converge to the original expectation. -/
theorem integral_integerTruncateOfEM_converges (A : SimpleL1Representation μ f)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (em : ∀ P : Prop, P ∨ ¬ P) :
    CutConvergesTo (fun n => (A.integerTruncateOfEM n hE em).integral) A.integral := by
  apply cutConvergesTo_iff_dist.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := A.integerTruncateOfEM_error_small hE em ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [cutDistanceData.symmetric]
  exact (A.integral_dist_le_absoluteDifference _).trans (hN n hn)

end SimpleL1Representation

private theorem ofBase_natCast (n : ℕ) : (ofBase (n : ConstructiveRational) : CutReal) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, ofBase_add, ih]; rfl

private theorem nat_le_cut_of_nat_le {m n : ℕ} (h : m ≤ n) : (m : CutReal) ≤ n := by
  have hp : 0 ≤ (1 : CutReal) := ofBase_le_iff.mpr (by decide : (0 : ConstructiveRational) ≤ 1)
  induction h with
  | refl => exact BracketedReal.le_refl _
  | @step n _ ih =>
    apply ih.trans
    rw [Nat.cast_succ]
    simpa only [_root_.add_zero] using BracketedReal.add_le_add (BracketedReal.le_refl (n : CutReal)) hp

private theorem simple_exists_nat_upper_bound (s : CutSimpleFunction X) :
    ∃ N : ℕ, ∀ x, s.toFun x ≤ N := by
  obtain ⟨C, _, hC⟩ := s.exists_rational_upper_bound
  have h1 : (0 : ConstructiveRational) < 1 := by decide
  obtain ⟨N, hN⟩ := Archimedean.arch C h1
  rw [nsmul_eq_mul, mul_one] at hN
  refine ⟨N, fun x => (hC x).trans ?_⟩
  rw [← ofBase_natCast]
  exact ofBase_le_iff.mpr hN

namespace CutSimpleFunction

variable (E : ℕ → Set X) (hE : ∀ k, MeasurableSet (E k))
    (em : ∀ P : Prop, P ∨ ¬ P)

/-- The sum of the first n indicator functions in an explicitly presented event sequence. -/
def partialIndicatorsOfEM : ℕ → CutSimpleFunction X
  | 0 => const 0
  | n + 1 => add (partialIndicatorsOfEM n) (relationalIndicator em (E n) (hE n) 1)

theorem integral_partialIndicatorsOfEM (μ : CutMeasure X) (n : ℕ) :
    (partialIndicatorsOfEM E hE em n).integral μ = partialSum (fun k => μ.value (E k) (hE k)) n := by
  induction n with
  | zero => rw [partialIndicatorsOfEM, CutSimpleFunction.integral_const, zero_mul, partialSum]
  | succ n ih =>
    rw [partialIndicatorsOfEM, CutSimpleFunction.integral_add, relationalIndicator_integral, one_mul, ih, partialSum]

private theorem partialIndicatorsOfEM_le_nat (n : ℕ) (x : X) :
    (partialIndicatorsOfEM E hE em n).toFun x ≤ (n : CutReal) := by
  induction n with
  | zero => exact BracketedReal.le_refl (0 : CutReal)
  | succ n ih =>
    change (partialIndicatorsOfEM E hE em n).toFun x + (relationalIndicator em (E n) (hE n) 1).toFun x ≤
      ((n + 1 : ℕ) : CutReal)
    rw [Nat.cast_succ]
    apply BracketedReal.add_le_add ih
    rcases em (x ∈ E n) with hx | hx
    · rw [relationalIndicator_mem em _ _ _ hx]
    ·
      rw [relationalIndicator_not_mem em _ _ _ hx]
      exact ofBase_le_iff.mpr (by decide : (0 : ConstructiveRational) ≤ 1)

/-- Above a cutoff `N`, the count of integer exceedances is bounded by the absolute residual
of any value below the cutoff. The events need only imply the corresponding threshold. -/
theorem partialIndicatorsOfEM_le_absoluteResidual (N n : ℕ) (x : X) {u v : CutReal}
    (hv : v ≤ (N : CutReal)) (hTail : ∀ k, x ∈ E k → ((N + k + 1 : ℕ) : CutReal) ≤ u) :
    (partialIndicatorsOfEM E hE em n).toFun x ≤ cutAbs (u + (-1) * v) := by
  induction n with
  | zero => exact cutAbs_nonneg _
  | succ n ih =>
    change (partialIndicatorsOfEM E hE em n).toFun x + (relationalIndicator em (E n) (hE n) 1).toFun x ≤ _
    rcases em (x ∈ E n) with hx | hx
    ·
      rw [relationalIndicator_mem em _ _ _ hx]
      have hp : ((n + 1 : ℕ) : CutReal) + v ≤ u := calc
        _ ≤ ((n + 1 : ℕ) : CutReal) + (N : CutReal) := BracketedReal.add_le_add (BracketedReal.le_refl _) hv
        _ = ((N + n + 1 : ℕ) : CutReal) := by rw [← Nat.cast_add, show n + 1 + N = N + n + 1 by omega]
        _ ≤ _ := hTail n hx
      have hp' : ((n + 1 : ℕ) : CutReal) ≤ u + (-1) * v := by
        have hs := BracketedReal.add_le_add hp (BracketedReal.le_refl (-v))
        have he : u + (-1) * v = u + -v := by ring
        rw [he]
        simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using hs
      calc
        _ ≤ ((n + 1 : ℕ) : CutReal) := by
          rw [Nat.cast_succ]
          exact BracketedReal.add_le_add (partialIndicatorsOfEM_le_nat E hE em n x) (BracketedReal.le_refl _)
        _ ≤ u + (-1) * v := hp'
        _ ≤ _ := le_cutAbs _
    · rwa [relationalIndicator_not_mem em _ _ _ hx, _root_.add_zero]

end CutSimpleFunction

namespace SimpleL1Representation

variable {μ : CutMeasure X} {f : X → CutReal}

/-- The integer exceedance probabilities of an integrable function have uniformly small block
sums far enough in the tail. This is the Cauchy tail condition for first Borel–Cantelli. -/
theorem integerTailOfEM_small (A : SimpleL1Representation μ f)
    (E : ℕ → Set X) (hE : ∀ k, MeasurableSet (E k)) (em : ∀ P : Prop, P ∨ ¬ P)
    (hTail : ∀ k x, x ∈ E k → ((k + 1 : ℕ) : CutReal) ≤ cutAbs (f x)) :
    ∀ ε : ConstructiveRational, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => μ.value (E (N + k)) (hE (N + k))) n ≤ ofBase ε := by
  intro ε hε
  obtain ⟨m, hm⟩ := A.absolute.exists_step_absoluteResidual_le hε
  let s := A.absolute.approximation.step m
  let R := A.absolute.absoluteResidual s
  obtain ⟨N, hN⟩ := simple_exists_nat_upper_bound s
  refine ⟨N, fun n => ?_⟩
  let t := CutSimpleFunction.partialIndicatorsOfEM (fun k => E (N + k))
    (fun k => hE (N + k)) em n
  have ht : t.integral μ ≤ R.integral := by
    apply R.simple_integral_le (A.absolute.absoluteResidual_step_nonneg s)
    intro x
    exact CutSimpleFunction.partialIndicatorsOfEM_le_absoluteResidual _ _ _ N n x (hN x)
      (fun k hx => hTail (N + k) x hx)
  rw [← CutSimpleFunction.integral_partialIndicatorsOfEM μ (E := fun k => E (N + k))
    (hE := fun k => hE (N + k)) (em := em) n]
  exact ht.trans hm

end SimpleL1Representation

section Marginals

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Identically distributed samples inherit the Cauchy tail bound under diagonal integer
truncation. Independence is unnecessary for this estimate. -/
theorem diagonal_relationalIntegerTruncation_small {μ : CutMeasure X} {ν : CutMeasure Ω} {f : X → CutReal}
    (A : SimpleL1Representation μ f) (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (em : ∀ P : Prop, P ∨ ¬ P) :
    ∀ ε : ConstructiveRational, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => ν.value ((T (N + k)) ⁻¹' integerTruncationEvent f (N + k))
        (hT (N + k) (hE (N + k)))) n ≤ ofBase ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := A.integerTailOfEM_small (integerTruncationEvent f) hE em (fun _ _ h => h) ε hε
  refine ⟨N, fun n => ?_⟩
  have he (k : ℕ) : ν.value ((T k) ⁻¹' integerTruncationEvent f k) (hT k (hE k)) =
      μ.value (integerTruncationEvent f k) (hE k) :=
    congrArg (fun m : CutMeasure X => m.value (integerTruncationEvent f k) (hE k)) (hMap k)
  rw [show (fun k => ν.value ((T (N + k)) ⁻¹' integerTruncationEvent f (N + k))
      (hT (N + k) (hE (N + k)))) = (fun k => μ.value (integerTruncationEvent f (N + k)) (hE (N + k)))
      from funext (fun k => he (N + k))]
  exact hN n

end Marginals

local notation "𝓇[" n "]" => (ofBase (natReciprocal n) : CutReal)

private theorem cutReciprocal_nonneg (n : ℕ) : 0 ≤ 𝓇[n] :=
  ofBase_le_iff.mpr (natReciprocal_pos n).le

private theorem cutTwo_nonneg : (0 : CutReal) ≤ 2 := by
  have h₁ : (0 : CutReal) ≤ 1 := ofBase_le_iff.mpr (by decide : (0 : ConstructiveRational) ≤ 1)
  rw [show (2 : CutReal) = 1 + 1 by ring]
  exact BracketedReal.add_nonneg h₁ h₁

namespace SimpleL1Representation

variable {μ : CutMeasure X} {f : X → CutReal}

/-- Second moment of diagonal truncation. No square integrability of the original function
is required. -/
def integerTruncateSquareOfEM (A : SimpleL1Representation μ f) (n : ℕ)
    (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (em : ∀ P : Prop, P ∨ ¬ P) :
    SimpleL1Representation μ (fun x => relationalIntegerTruncation f n hE em x ^ 2) :=
  (A.integerTruncateOfEM n hE em).squareBounded (natCastCut_nonneg (n + 1)) (cutAbs_relationalIntegerTruncation_le f n hE em)

private def normalizedSquareBlock (g : ℕ → X → CutReal)
    (S : ∀ i, SimpleL1Representation μ (fun x => g i x ^ 2)) (N : ℕ) :
    ∀ n : ℕ, SimpleL1Representation μ
      (fun x => partialSum (fun k => ofBase (natReciprocal (N + k) ^ 2) * g (N + k) x ^ 2) n)
  | 0 => (UniformSimpleApproximation.const 0).toSimpleL1Representation μ
  | n + 1 => (normalizedSquareBlock g S N n).add
      (smul (ofBase (natReciprocal (N + n) ^ 2)) (S (N + n)))

private theorem integral_normalizedSquareBlock (g : ℕ → X → CutReal)
    (S : ∀ i, SimpleL1Representation μ (fun x => g i x ^ 2)) (N n : ℕ) :
    (normalizedSquareBlock g S N n).integral = partialSum
      (fun k => ofBase (natReciprocal (N + k) ^ 2) * (S (N + k)).integral) n := by
  induction n with
  | zero =>
    change ((UniformSimpleApproximation.const (X := X) 0).toSimpleL1Representation μ).integral = 0
    rw [UniformSimpleApproximation.integral_toSimpleL1Representation, UniformSimpleApproximation.integral_const, zero_mul]
  | succ n ih =>
    change ((normalizedSquareBlock g S N n).add
      (smul (ofBase (natReciprocal (N + n) ^ 2)) (S (N + n)))).integral = _
    rw [integral_add, integral_smul, ih, partialSum]

private theorem cutIntegerThreshold_ge (C : ConstructiveRational) :
    ∃ K : ℕ, (ofBase C : CutReal) ≤ ((K + 1 : ℕ) : CutReal) := by
  have h1 : (0 : ConstructiveRational) < 1 := by decide
  obtain ⟨K, hK⟩ := Archimedean.arch C h1
  rw [nsmul_eq_mul, mul_one] at hK
  refine ⟨K, ?_⟩
  rw [← map_natCast (ofBaseRingHom (Q := ConstructiveRational)) (K + 1)]
  apply ofBase_le_iff.mpr (hK.trans ?_)
  rw [Nat.cast_succ]
  exact le_add_of_nonneg_right h1.le

private theorem cutSq_mono {x y : CutReal} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x ^ 2 ≤ y ^ 2 := by
  simpa only [pow_two] using mul_le_mul_of_nonnegative hx hx hxy hxy

/-- The weighted square tail is bounded by the error of one bounded
simple approximation and the reciprocal of the tail's starting index. -/
theorem truncations_weighted_secondMomentOfEM_bound (A : SimpleL1Representation μ f)
    (hprob : μ.total = 1) (E : ℕ → Set X) (em : ∀ P : Prop, P ∨ ¬ P)
    (g : ℕ → X → CutReal) (S : ∀ k, SimpleL1Representation μ (fun x => g k x ^ 2))
    (hzero : ∀ k x, x ∈ E k → g k x = 0)
    (hretain : ∀ k x, x ∉ E k → g k x = f x)
    (hhigh : ∀ k x, x ∈ E k → (k : CutReal) ≤ cutAbs (f x))
    (hlow : ∀ k x, x ∉ E k → cutAbs (f x) ≤ ((k + 1 : ℕ) : CutReal))
    (s : CutSimpleFunction X) (K N n : ℕ)
    (hS : ∀ x : X, cutAbs (s.toFun x) + cutAbs (s.toFun x) ≤ ((K + 1 : ℕ) : CutReal)) :
    partialSum (fun k => ofBase (natReciprocal (N + k) ^ 2) * (S (N + k)).integral) n ≤
      4 * (A.absoluteResidual s).integral +
        ofBase ((((K + 2 : ℕ) : ConstructiveRational) ^ 2 +
          ((K + 2 : ℕ) : ConstructiveRational) ^ 2) * natReciprocal N) := by
  let R := A.absoluteResidual s
  let C := ((K + 2 : ℕ) : ConstructiveRational) ^ 2
  let c : CutReal := ofBase ((C + C) * natReciprocal N)
  have hc : 0 ≤ c := ofBase_le_iff.mpr (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (natReciprocal_pos N).le)
  let U : SimpleL1Representation μ (fun _ : X => c) :=
    (UniformSimpleApproximation.const c).toSimpleL1Representation μ
  have hU : U.integral = c := by
    change ((UniformSimpleApproximation.const (X := X) c).toSimpleL1Representation μ).integral = c
    rw [UniformSimpleApproximation.integral_toSimpleL1Representation, UniformSimpleApproximation.integral_const,
      hprob, mul_one]
  have h4 : (0 : CutReal) ≤ 4 := by
    rw [show (4 : CutReal) = 2 + 2 by ring]
    exact BracketedReal.add_nonneg cutTwo_nonneg cutTwo_nonneg
  have hIntegral : (normalizedSquareBlock g S N n).integral ≤ ((smul 4 R).add U).integral := by
    apply integral_mono
    intro x
    change partialSum (fun k => ofBase (natReciprocal (N + k) ^ 2) * g (N + k) x ^ 2) n ≤
      4 * cutAbs (f x + (-1) * s.toFun x) + c
    have H (k : ℕ) (y : X) : g k y = 0 ∨ (g k y = f y ∧
        cutAbs (f y) ≤ ((k + 1 : ℕ) : CutReal)) := by
      rcases em (y ∈ E k) with hy | hy
      · exact Or.inl (hzero k y hy)
      · exact Or.inr ⟨hretain k y hy, hlow k y hy⟩
    obtain ⟨h₁, h₂⟩ := partialSum_normalizedSquare_le f g H N n x
    rcases em (x ∈ E (K + 1)) with hx | hx
    ·
      have hp := cutAbs_le_twice_absSub ((hS x).trans (hhigh (K + 1) x hx))
      calc
        _ ≤ 2 * cutAbs (f x) := h₁
        _ ≤ 2 * (2 * cutAbs (f x + (-1) * s.toFun x)) := mul_le_mul_of_nonneg_left hp cutTwo_nonneg
        _ = 4 * cutAbs (f x + (-1) * s.toFun x) := by ring
        _ ≤ _ := by
          have he := BracketedReal.add_le_add (BracketedReal.le_refl (4 * cutAbs (f x + (-1) * s.toFun x))) hc
          rwa [_root_.add_zero] at he
    ·
      have hp : cutAbs (f x) ≤ ((K + 2 : ℕ) : CutReal) := hlow (K + 1) x hx
      have hCast : (ofBase (((K + 2 : ℕ) : ConstructiveRational)) : CutReal) = ((K + 2 : ℕ) : CutReal) :=
        map_natCast (ofBaseRingHom (Q := ConstructiveRational)) (K + 2)
      have he : (((K + 2 : ℕ) : CutReal) ^ 2) = ofBase C := by
        rw [← hCast, pow_two, ← ofBase_mul]
        exact congrArg ofBase (pow_two _).symm
      calc
        _ ≤ 2 * (cutAbs (f x) ^ 2 * 𝓇[N]) := h₂
        _ ≤ 2 * ((((K + 2 : ℕ) : CutReal) ^ 2) * 𝓇[N]) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (cutSq_mono (cutAbs_nonneg _) hp) (cutReciprocal_nonneg N)) cutTwo_nonneg
        _ = c := by rw [he]; dsimp [c]; rw [ofBase_mul, ofBase_add]; ring
        _ ≤ _ := by
          have hp := BracketedReal.add_le_add (mul_nonneg h4 (cutAbs_nonneg (f x + (-1) * s.toFun x)))
            (BracketedReal.le_refl c)
          rwa [_root_.zero_add] at hp
  rw [integral_normalizedSquareBlock, integral_add, integral_smul, hU] at hIntegral
  exact hIntegral

/-- Weighted second moments of measured diagonal truncations with a unit-width
transition band have uniformly small tails under the original first absolute moment. -/
theorem truncations_weighted_secondMomentOfEM_small (A : SimpleL1Representation μ f)
    (hprob : μ.total = 1) (E : ℕ → Set X) (em : ∀ P : Prop, P ∨ ¬ P)
    (g : ℕ → X → CutReal) (S : ∀ k, SimpleL1Representation μ (fun x => g k x ^ 2))
    (hzero : ∀ k x, x ∈ E k → g k x = 0)
    (hretain : ∀ k x, x ∉ E k → g k x = f x)
    (hhigh : ∀ k x, x ∈ E k → (k : CutReal) ≤ cutAbs (f x))
    (hlow : ∀ k x, x ∉ E k → cutAbs (f x) ≤ ((k + 1 : ℕ) : CutReal)) :
    ∀ ε : ConstructiveRational, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => ofBase (natReciprocal (N + k) ^ 2) * (S (N + k)).integral) n ≤ ofBase ε := by
  intro ε hε
  obtain ⟨half, hhalf, hhalfε⟩ := UniformSimpleApproximation.exists_rational_half hε
  obtain ⟨quarter, hquarter, hquarterHalf⟩ := UniformSimpleApproximation.exists_rational_half hhalf
  obtain ⟨δ, hδ, hδquarter⟩ := UniformSimpleApproximation.exists_rational_half hquarter
  obtain ⟨m, hm⟩ := A.exists_step_absoluteResidual_le hδ
  let s := A.approximation.step m
  let R := A.absoluteResidual s
  obtain ⟨B, _hB, hBnd⟩ := (s.map cutAbs).exists_rational_upper_bound
  obtain ⟨K, hK⟩ := cutIntegerThreshold_ge (B + B)
  let C := ((K + 2 : ℕ) : ConstructiveRational) ^ 2
  have hC : 0 ≤ C := sq_nonneg _
  obtain ⟨N, hN⟩ := exists_mul_natReciprocal_lt (C + C) hhalf
  let c : CutReal := ofBase ((C + C) * natReciprocal N)
  have hc : 0 ≤ c := ofBase_le_iff.mpr (mul_nonneg (add_nonneg hC hC) (natReciprocal_pos N).le)
  let U : SimpleL1Representation μ (fun _ : X => c) :=
    (UniformSimpleApproximation.const c).toSimpleL1Representation μ
  have hU : U.integral = c := by
    change ((UniformSimpleApproximation.const (X := X) c).toSimpleL1Representation μ).integral = c
    rw [UniformSimpleApproximation.integral_toSimpleL1Representation, UniformSimpleApproximation.integral_const,
      hprob, mul_one]
  have hS (x : X) : cutAbs (s.toFun x) + cutAbs (s.toFun x) ≤ ((K + 1 : ℕ) : CutReal) := by
    calc
      _ ≤ ofBase B + ofBase B := BracketedReal.add_le_add (hBnd x) (hBnd x)
      _ = ofBase (B + B) := (ofBase_add _ _).symm
      _ ≤ _ := hK
  refine ⟨N, fun n => ?_⟩
  have h4 : (0 : CutReal) ≤ 4 := by
    rw [show (4 : CutReal) = 2 + 2 by ring]
    exact BracketedReal.add_nonneg cutTwo_nonneg cutTwo_nonneg
  have hIntegral := truncations_weighted_secondMomentOfEM_bound A hprob E em g S
    hzero hretain hhigh hlow s K N n hS
  have hS' : 4 * R.integral ≤ ofBase half := by
    calc
      _ ≤ 4 * ofBase δ := mul_le_mul_of_nonneg_left hm h4
      _ = (ofBase δ + ofBase δ) + (ofBase δ + ofBase δ) := by ring
      _ = _ := by rw [← ofBase_add, hδquarter, ← ofBase_add, hquarterHalf]
  have hc' : c ≤ ofBase half := ofBase_le_iff.mpr (hN N le_rfl).le
  calc
    _ ≤ 4 * R.integral + c := hIntegral
    _ ≤ ofBase half + ofBase half := BracketedReal.add_le_add hS' hc'
    _ = _ := by rw [← ofBase_add, hhalfε]

/-- Diagonal relational truncation has summable weighted second moments. -/
theorem integerTruncateOfEM_weighted_secondMoment_small (A : SimpleL1Representation μ f)
    (hprob : μ.total = 1) (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (em : ∀ P : Prop, P ∨ ¬ P) :
    ∀ ε : ConstructiveRational, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => ofBase (natReciprocal (N+k) ^ 2) *
        (A.integerTruncateSquareOfEM (N+k) hE em).integral) n ≤ ofBase ε := by
  apply truncations_weighted_secondMomentOfEM_small A hprob (integerTruncationEvent f) em
    (fun k => relationalIntegerTruncation f k hE em) (fun k => A.integerTruncateSquareOfEM k hE em)
  · intro k x hx
    exact relationalIntegerTruncation_of_mem f k hE em hx
  · intro k x hx
    exact relationalIntegerTruncation_of_not_mem f k hE em hx
  · intro k x hx
    have he : (k : CutReal) ≤ ((k + 1 : ℕ) : CutReal) := by
      rw [Nat.cast_succ]
      have h₁ : (0 : CutReal) ≤ 1 := ofBase_le_iff.mpr (by decide : (0 : ConstructiveRational) ≤ 1)
      simpa only [BracketedReal.add_zero] using
        BracketedReal.add_le_add (BracketedReal.le_refl (k : CutReal)) h₁
    exact he.trans hx
  · intro k x hx
    have h := cutAbs_relationalIntegerTruncation_le f k hE em x
    rw [relationalIntegerTruncation_of_not_mem f k hE em hx] at h
    exact h

/-- Centering cannot increase the already summable weighted second moments. -/
theorem integerTruncateOfEM_weighted_variance_small (A : SimpleL1Representation μ f)
    (hprob : μ.total = 1) (hE : ∀ k, MeasurableSet (integerTruncationEvent f k))
    (em : ∀ P : Prop, P ∨ ¬ P) :
    ∀ ε : ConstructiveRational, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      partialSum (fun k => ofBase (natReciprocal (N+k) ^ 2) *
        ((A.integerTruncateOfEM (N+k) hE em).centeredSquare
          (A.integerTruncateSquareOfEM (N+k) hE em)).integral) n ≤ ofBase ε :=
  weighted_centeredVariance_small_of_secondMoment (fun k => A.integerTruncateOfEM k hE em)
    (fun k => A.integerTruncateSquareOfEM k hE em) hprob
    (A.integerTruncateOfEM_weighted_secondMoment_small hprob hE em)

end SimpleL1Representation
end PhiMeans.ChoiceFree
