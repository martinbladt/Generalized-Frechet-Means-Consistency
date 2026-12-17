module

public import PHI1Paper.Native.ChoiceFreeCutRelationalQuantization
public import PHI1Paper.Native.ChoiceFreeLocalizedBrackets
@[expose] public section

/-! # Dominated integrability from measurable thresholds
UNVERIFIED CANDIDATE. Uses only the exceptional-event witnesses already
contained in a supplied integrable envelope, not decisions for the exact
threshold events of the observable to be represented. -/
namespace PhiMeans.ChoiceFree
open Set BracketedReal FiniteMeasurablePartition
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q := BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h

variable {X : Type*} [MeasurableSpace X]

namespace HasMeasurableCutThresholds

variable {f : X → C} (em : ∀ P : Prop, P ∨ ¬ P)

private theorem natCast_nonneg_dom (n : ℕ) : (0 : Q) ≤ n := by
  induction n with
  | zero => rw [Nat.cast_zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    exact _root_.add_nonneg ih ConstructiveRational.zero_lt_fraction_one.le

private theorem natCast_mono_dom {n m : ℕ} (h : n ≤ m) : (n : Q) ≤ m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.cast_add]
  exact le_add_of_nonneg_right (natCast_nonneg_dom k)

private def domHeight (n : ℕ) : C := ofBase (((n+1 : ℕ) : Q))

private theorem domHeight_mono {n m : ℕ} (h : n ≤ m) : domHeight n ≤ domHeight m :=
  ofBase_le_iff.mpr (natCast_mono_dom (Nat.succ_le_succ h))

private theorem exists_domHeight_ge (b : C) : ∃ n, b ≤ domHeight n := by
  obtain ⟨B,hB,hb⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge b
  obtain ⟨n,hn⟩ := Archimedean.arch B ConstructiveRational.zero_lt_fraction_one
  rw [nsmul_eq_mul] at hn
  change B ≤ (n : Q)*1 at hn
  rw [mul_one] at hn
  exact ⟨n,hb.trans (ofBase_le_iff.mpr (hn.trans (natCast_mono_dom (Nat.le_succ n))))⟩

private def domQuantization (hm : HasMeasurableCutThresholds f) (hn : ∀ x, 0 ≤ f x)
    (n : ℕ) : CutSimpleFunction X :=
  relationalStaircase em hm hn (natReciprocal n) (natReciprocal_pos n).le ((n+1)*(n+1))

theorem domQuantization_nonneg_le (hm : HasMeasurableCutThresholds f) (hn : ∀ x, 0 ≤ f x)
    (n : ℕ) (x : X) :
    0 ≤ (domQuantization em hm hn n).toFun x ∧ (domQuantization em hm hn n).toFun x ≤ f x := by
  let S := domQuantization em hm hn n
  obtain ⟨i,hi⟩ := S.partition.covers x
  have he : S.toFun x = ofBase ((i.val : Q) * natReciprocal n) := S.represents i x hi
  have hlo : ofBase ((i.val : Q) * natReciprocal n) ≤ f x := by
    change ofBase ((i.val : Q) * natReciprocal n) ≤ f x ∧ _ at hi
    exact hi.1
  change 0 ≤ S.toFun x ∧ S.toFun x ≤ f x
  rw [he]
  exact ⟨ofBase_le_iff.mpr (mul_nonneg (natCast_nonneg_dom i.val) (natReciprocal_pos n).le),hlo⟩

private theorem domQuantization_dist (hm : HasMeasurableCutThresholds f) (hn : ∀ x, 0 ≤ f x)
    (n : ℕ) (x : X) (hTop : f x ≤ domHeight n) :
    cutDistanceData.dist ((domQuantization em hm hn n).toFun x) (f x) ≤ ofBase (natReciprocal n) := by
  have he : ofBase (((((n+1)*(n+1) : ℕ) : Q)) * natReciprocal n) = domHeight n := by
    rw [domHeight,Nat.cast_mul,mul_assoc,mul_comm _ (natReciprocal n),natReciprocal_mul_cast,mul_one]
  have hTop' : f x ≤ ofBase (((((n+1)*(n+1) : ℕ) : Q)) * natReciprocal n) := he.symm ▸ hTop
  obtain ⟨hlo,hhi⟩ := relationalStaircase_bounds em hm hn (natReciprocal n)
    (natReciprocal_pos n).le ((n+1)*(n+1)) x hTop'
  have hδ : (0 : C) ≤ ofBase (natReciprocal n) := ofBase_le_iff.mpr (natReciprocal_pos n).le
  exact (cutDistanceData_dist_le_iff hδ).mpr ⟨hlo.trans (le_add_of_nonneg_right hδ),hhi⟩

/-- A represented envelope has an almost-everywhere bound outside one
measurable event of any prescribed small mass, with a local decision witness.
This does not use Markov on an arbitrary exact threshold event. -/
theorem representedEnvelope_hasCutObservationTails {μ : CutMeasure X} {H : X → C}
    (A : SimpleL1Representation μ H) (hdom : ∀ x, f x ≤ H x) : HasCutObservationTails μ f := by
  intro η hη
  obtain ⟨N,hN⟩ := A.approaches 1 ConstructiveRational.zero_lt_fraction_one η hη
  obtain ⟨E,hE,hD,hMass,hNear⟩ := hN N le_rfl
  obtain ⟨B,hB,hBound⟩ := (A.approximation.step N).exists_rational_upper_bound
  refine ⟨E,hE,hD,hMass,ofBase B + ofBase 1,fun x hx => ?_⟩
  have hOne : (0 : C) ≤ ofBase (1 : Q) := ofBase_le_iff.mpr ConstructiveRational.zero_lt_fraction_one.le
  have h := ((cutDistanceData_dist_le_iff hOne).mp (hNear x hx)).2
  exact (hdom x).trans (h.trans (BracketedReal.add_le_add (hBound x) (BracketedReal.le_refl _)))

theorem domQuantization_approaches {μ : CutMeasure X}
    (hm : HasMeasurableCutThresholds f) (hn : ∀ x, 0 ≤ f x)
    (hTail : HasCutObservationTails μ f) : ApproachesInMeasure μ (domQuantization em hm hn) f := by
  intro ε hε η hη
  obtain ⟨E,hE,hD,hMass,B,hB⟩ := hTail η hη
  obtain ⟨k,hk⟩ := exists_domHeight_ge B
  obtain ⟨N,hN⟩ := exists_mul_natReciprocal_lt 1 hε
  refine ⟨max k N,fun n hn' => ⟨E,hE,hD,hMass,fun x hx => ?_⟩⟩
  have h := domQuantization_dist em hm hn n x ((hB x hx).trans (hk.trans
    (domHeight_mono ((le_max_left _ _).trans hn'))))
  exact h.trans (ofBase_le_iff.mpr (by simpa only [one_mul] using (hN n ((le_max_right _ _).trans hn')).le))

/-- Domination by a supplied represented envelope suffices for an actual
nonnegative L¹ representation with measurable (not decidable) thresholds. -/
def dominatedL1OfEM (hm : HasMeasurableCutThresholds f) {μ : CutMeasure X} {H : X → C}
    (A : SimpleL1Representation μ H) (hn : ∀ x, 0 ≤ f x) (hdom : ∀ x, f x ≤ H x) :
    SimpleL1Representation μ f :=
  A.ofDominatedSimpleApproximation (domQuantization em hm hn)
    (fun n x => (domQuantization_nonneg_le em hm hn n x).1)
    (fun n x => ((domQuantization_nonneg_le em hm hn n x).2).trans (hdom x))
    (domQuantization_approaches em hm hn (representedEnvelope_hasCutObservationTails A hdom))

end HasMeasurableCutThresholds

/-- Signed dominated representation, without measurable threshold decisions.
We state threshold measurability of both nonnegative parts explicitly. -/
def signedDominatedL1OfEM (em : ∀ P : Prop, P ∨ ¬ P) {μ : CutMeasure X}
    {f H : X → C} (A : SimpleL1Representation μ H)
    (hp : HasMeasurableCutThresholds (fun x => posPart (f x)))
    (hn : HasMeasurableCutThresholds (fun x => posPart (-f x)))
    (hdomp : ∀ x, posPart (f x) ≤ H x) (hdomn : ∀ x, posPart (-f x) ≤ H x) :
    SimpleL1Representation μ f := by
  let P := HasMeasurableCutThresholds.dominatedL1OfEM em hp A (fun x => posPart_nonneg (f x)) hdomp
  let N := HasMeasurableCutThresholds.dominatedL1OfEM em hn A (fun x => posPart_nonneg (-f x)) hdomn
  have he : (fun x => posPart (f x) + (-1 : C) * posPart (-f x)) = f := by
    funext x
    rw [show (-1 : C) * posPart (-f x) = -posPart (-f x) by ring,
      posPart_add_neg_posPart_neg]
  exact he ▸ P.add (SimpleL1Representation.smul (-1) N)

end PhiMeans.ChoiceFree
