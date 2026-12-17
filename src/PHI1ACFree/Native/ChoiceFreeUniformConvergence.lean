module

public import PHI1ACFree.Native.ChoiceFreeCutDistance
public import PHI1ACFree.Native.ChoiceFreeMeasureLimits
@[expose] public section

/-! # Uniform convergence from countable tests without Choice

The pointwise tests are supplied with a common indexing. Both the finite net and the
finite collection of convergence thresholds are obtained inside propositions.
-/

open Set

namespace PhiMeans.ChoiceFree

open BracketedReal

variable {X Q : Type*} [AddCommGroup Q] [LinearOrder Q] [IsOrderedCancelAddMonoid Q]
  [DenselyOrdered Q]

private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h

private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h

/-- Uniform convergence of cut-valued objectives over a domain. -/
def CutUniformConvergenceOn (active : Set X) (F : ℕ → X → BracketedReal Q)
    (limit : X → BracketedReal Q) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ active,
    (cutDistanceData (Q := Q)).dist (F n x) (limit x) ≤ ofBase ε

private theorem thirds {ε : Q} (hε : 0 < ε) : ∃ η : Q, 0 < η ∧ η + η + η ≤ ε := by
  obtain ⟨a, ha, haε⟩ := exists_between hε
  obtain ⟨b, hb, hba⟩ := exists_between ha
  let η := min b (min (a - b) (ε - a))
  have h₁ : η ≤ b := min_le_left _ _
  have h₂ : η ≤ a - b := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : η ≤ ε - a := (min_le_right _ _).trans (min_le_right _ _)
  have h₁₂ : η + η ≤ b + (a - b) :=
    (IsOrderedAddMonoid.add_le_add_left _ _ h₁ η).trans
      (IsOrderedAddMonoid.add_le_add_right _ _ h₂ b)
  refine ⟨η, lt_min hb (lt_min (sub_pos.mpr hba) (sub_pos.mpr haε)), ?_⟩
  calc
    η + η + η ≤ (b + (a - b)) + η := IsOrderedAddMonoid.add_le_add_left _ _ h₁₂ η
    _ ≤ (b + (a - b)) + (ε - a) := IsOrderedAddMonoid.add_le_add_right _ _ h₃ _
    _ = ε := by abel

private theorem eventually_all_list {ι : Type*} {P : ℕ → ι → Prop} (indices : List ι)
    (h : ∀ i ∈ indices, ∃ N : ℕ, ∀ n ≥ N, P n i) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ i ∈ indices, P n i := by
  induction indices with
  | nil => exact ⟨0, fun _ _ _ hi => False.elim (List.not_mem_nil hi)⟩
  | cons i rest ih =>
    obtain ⟨A, hA⟩ := h i List.mem_cons_self
    obtain ⟨B, hB⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    refine ⟨max A B, fun n hn j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hA n ((le_max_left A B).trans hn)
    · exact hB n ((le_max_right A B).trans hn) j hj

/-- Pointwise convergence at anchors gives uniform convergence when the anchors have finite
nets and the approximations and the limit share an eventual modulus on the domain. -/
theorem uniform_cut_limit_of_anchor_limits
    (d : DistanceData (BracketedReal Q) X) (anchor : ℕ → X) {active : Set X}
    {F : ℕ → X → BracketedReal Q} {limit : X → BracketedReal Q}
    (hnets : ∀ δ : Q, 0 < δ → ∃ L : List ℕ,
      ∀ x ∈ active, ∃ i ∈ L, d.dist x (anchor i) ≤ ofBase δ)
    (hmodulus : ∀ η : Q, 0 < η → ∃ δ : Q, 0 < δ ∧
      ∃ M : ℕ, ∀ n ≥ M, ∀ x ∈ active, ∀ i,
        d.dist x (anchor i) ≤ ofBase δ →
        (cutDistanceData (Q := Q)).dist (F n x) (F n (anchor i)) ≤ ofBase η ∧
        (cutDistanceData (Q := Q)).dist (limit (anchor i)) (limit x) ≤ ofBase η)
    (hpoint : ∀ i, CutConvergesTo (fun n => F n (anchor i)) (limit (anchor i))) :
    CutUniformConvergenceOn active F limit := by
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := thirds hε
  obtain ⟨δ, hδ, M, hM⟩ := hmodulus η hη
  obtain ⟨L, hL⟩ := hnets δ hδ
  let D := cutDistanceData (Q := Q)
  obtain ⟨B, hB⟩ := eventually_all_list L
    (P := fun n i => D.dist (F n (anchor i)) (limit (anchor i)) ≤ ofBase η)
    (fun i _ => cutConvergesTo_iff_dist.mp (hpoint i) η hη)
  refine ⟨max M B, fun n hn x hx => ?_⟩
  obtain ⟨i, hiL, hnear⟩ := hL x hx
  obtain ⟨hleft, hright⟩ := hM n ((le_max_left M B).trans hn) x hx i hnear
  have hmid := hB n ((le_max_right M B).trans hn) i hiL
  calc
    D.dist (F n x) (limit x) ≤
        (D.dist (F n x) (F n (anchor i)) + D.dist (F n (anchor i)) (limit (anchor i))) +
          D.dist (limit (anchor i)) (limit x) :=
      (D.triangle _ (limit (anchor i)) _).trans
        (BracketedReal.add_le_add (D.triangle _ (F n (anchor i)) _) (BracketedReal.le_refl _))
    _ ≤ (ofBase η + ofBase η) + ofBase η :=
      BracketedReal.add_le_add (BracketedReal.add_le_add hleft hmid) hright
    _ = ofBase (η + η + η) := by rw [ofBase_add, ofBase_add]
    _ ≤ ofBase ε := ofBase_le_iff.mpr hηε

/-- Finite brackets of arbitrarily small limiting width turn pointwise convergence of
countably indexed tests into uniform convergence over the bracketed class. -/
theorem uniform_cut_limit_of_bracket_limits
    {active : Set X} {F : ℕ → X → BracketedReal Q} {limit : X → BracketedReal Q}
    {test : ℕ → ℕ → BracketedReal Q} {target : ℕ → BracketedReal Q}
    (hbrackets : ∀ η : Q, 0 < η → ∃ L : List (ℕ × ℕ), ∀ x ∈ active,
      ∃ (p : ℕ × ℕ), p ∈ L ∧
        target p.1 ≤ limit x ∧ limit x ≤ target p.2 ∧
        target p.2 ≤ target p.1 + ofBase η ∧
        ∀ n, test n p.1 ≤ F n x ∧ F n x ≤ test n p.2)
    (hpoint : ∀ i, CutConvergesTo (fun n => test n i) (target i)) :
    CutUniformConvergenceOn active F limit := by
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := thirds hε
  obtain ⟨L, hL⟩ := hbrackets η hη
  have hη₀ : (0 : BracketedReal Q) ≤ ofBase η := ofBase_le_iff.mpr hη.le
  let D := cutDistanceData (Q := Q)
  let close := fun n i => D.dist (test n i) (target i) ≤ ofBase η
  have htests (i : ℕ) : ∃ N : ℕ, ∀ n ≥ N, close n i :=
    cutConvergesTo_iff_dist.mp (hpoint i) η hη
  obtain ⟨N, hN⟩ := eventually_all_list L
    (P := fun n p => close n p.1 ∧ close n p.2) (fun p _ => by
      obtain ⟨A, hA⟩ := htests p.1
      obtain ⟨B, hB⟩ := htests p.2
      exact ⟨max A B, fun n hn =>
        ⟨hA n ((le_max_left A B).trans hn), hB n ((le_max_right A B).trans hn)⟩⟩)
  have hbudget : ofBase η + ofBase η ≤ ofBase ε := by
    have h₃ : η + η ≤ η + η + η := by
      simpa only [_root_.add_zero] using
        IsOrderedAddMonoid.add_le_add_right _ _ hη.le (η + η)
    rw [← ofBase_add]
    exact ofBase_le_iff.mpr (h₃.trans hηε)
  refine ⟨N, fun n hn x hx => ?_⟩
  obtain ⟨p, hp, hlo, hhi, hwidth, hF⟩ := hL x hx
  obtain ⟨hl, hu⟩ := hN n hn p hp
  have hl' := (cutDistanceData_dist_le_iff hη₀).mp hl
  have hu' := (cutDistanceData_dist_le_iff hη₀).mp hu
  apply (cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mpr
  constructor
  · calc
      F n x ≤ test n p.2 := (hF n).2
      _ ≤ target p.2 + ofBase η := hu'.1
      _ ≤ (target p.1 + ofBase η) + ofBase η :=
        BracketedReal.add_le_add hwidth (BracketedReal.le_refl _)
      _ ≤ (limit x + ofBase η) + ofBase η :=
        BracketedReal.add_le_add (BracketedReal.add_le_add hlo (BracketedReal.le_refl _))
          (BracketedReal.le_refl _)
      _ = limit x + (ofBase η + ofBase η) := BracketedReal.add_assoc _ _ _
      _ ≤ limit x + ofBase ε := BracketedReal.add_le_add (BracketedReal.le_refl _) hbudget
  · calc
      limit x ≤ target p.2 := hhi
      _ ≤ target p.1 + ofBase η := hwidth
      _ ≤ (test n p.1 + ofBase η) + ofBase η :=
        BracketedReal.add_le_add hl'.2 (BracketedReal.le_refl _)
      _ ≤ (F n x + ofBase η) + ofBase η :=
        BracketedReal.add_le_add (BracketedReal.add_le_add (hF n).1 (BracketedReal.le_refl _))
          (BracketedReal.le_refl _)
      _ = F n x + (ofBase η + ofBase η) := BracketedReal.add_assoc _ _ _
      _ ≤ F n x + ofBase ε := BracketedReal.add_le_add (BracketedReal.le_refl _) hbudget

section Probability

variable {Ω R : Type*} [MeasurableSpace Ω] [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]

/-- Countably many measurable decidable null exceptions can be put in one measurable
null set, without selecting event witnesses by countable choice. -/
theorem FiniteOrderedMeasure.value_iUnion_eq_zero (μ : FiniteOrderedMeasure Ω R)
    (E : ℕ → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (decideE : ∀ i ω, Decidable (ω ∈ E i))
    (hnull : ∀ i, μ.value (E i) (hE i) = 0) :
    μ.value (⋃ i, E i) (MeasurableSpace.measurableSet_iUnion _ E hE) = 0 := by
  apply le_antisymm _ (μ.nonnegative _ _)
  apply μ.value_iUnion_le_of_partialSum_le E hE decideE
  have hs (n : ℕ) : partialSum (fun i => μ.value (E i) (hE i)) n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [partialSum, ih, hnull, _root_.add_zero]
  exact fun n => (hs n).le

/-- The finite-net step for the uniform strong law. Each anchor has a supplied null
exception. Only the individual exceptions require membership decisions. -/
theorem uniform_cut_limit_outside_null
    (μ : FiniteOrderedMeasure Ω R) (E : ℕ → Set Ω)
    (hE : ∀ i, MeasurableSet (E i)) (decideE : ∀ i ω, Decidable (ω ∈ E i))
    (hnull : ∀ i, μ.value (E i) (hE i) = 0)
    (d : DistanceData (BracketedReal Q) X) (anchor : ℕ → X) {active : Set X}
    {F : Ω → ℕ → X → BracketedReal Q} {limit : X → BracketedReal Q}
    (hnets : ∀ δ : Q, 0 < δ → ∃ L : List ℕ,
      ∀ x ∈ active, ∃ i ∈ L, d.dist x (anchor i) ≤ ofBase δ)
    (hmodulus : ∀ ω, ω ∉ (⋃ i, E i) → ∀ η : Q, 0 < η → ∃ δ : Q, 0 < δ ∧
      ∃ M : ℕ, ∀ n ≥ M, ∀ x ∈ active, ∀ i,
        d.dist x (anchor i) ≤ ofBase δ →
        (cutDistanceData (Q := Q)).dist (F ω n x) (F ω n (anchor i)) ≤ ofBase η ∧
        (cutDistanceData (Q := Q)).dist (limit (anchor i)) (limit x) ≤ ofBase η)
    (hpoint : ∀ i ω, ω ∉ E i → CutConvergesTo (fun n => F ω n (anchor i)) (limit (anchor i))) :
    ∃ (bad : Set Ω) (hbad : MeasurableSet bad), μ.value bad hbad = 0 ∧
      ∀ ω ∉ bad, CutUniformConvergenceOn active (F ω) limit := by
  refine ⟨⋃ i, E i, MeasurableSpace.measurableSet_iUnion _ E hE,
    μ.value_iUnion_eq_zero E hE decideE hnull, fun ω hω => ?_⟩
  exact uniform_cut_limit_of_anchor_limits d anchor hnets (hmodulus ω hω)
    (fun i => hpoint i ω (fun hi => hω (mem_iUnion.mpr ⟨i, hi⟩)))

end Probability

end PhiMeans.ChoiceFree
