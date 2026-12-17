module

public import PHI1ACFree.Native.ChoiceFreeCutAdditiveLinear
public import PHI1ACFree.Native.ChoiceFreeScaleBalance
@[expose] public section

/-! # Extending monotone scalar maps to bracketed cuts -/

namespace PhiMeans.ChoiceFree.BracketedReal

variable {Q : Type*} [Field Q] [LinearOrder Q] [IsStrictOrderedRing Q] [DenselyOrdered Q]

attribute [local instance 2000] orderedRingOfStrictLinearOrder

private local instance (priority := 2000) : Nontrivial Q := IsStrictOrderedRing.toNontrivial

private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h

private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right {a b c} h := by
    rw [_root_.add_comm b a, _root_.add_comm c a] at h
    exact IsOrderedCancelAddMonoid.le_of_add_le_add_left a b c h

/-- On every bounded base interval the oscillation of the map tends uniformly to zero. -/
def HasSmallBaseOscillation (f : Q → BracketedReal Q) : Prop :=
  ∀ A B ε : Q, 0 < ε → ∃ δ > 0, ∀ {a b : Q}, A ≤ a → b ≤ B → a ≤ b →
    b - a < δ → f b ≤ f a + ofBase ε

omit [DenselyOrdered Q] in
/-- Bracket a cut inside any already known lower and upper witness. -/
theorem exists_bracket_between (x : BracketedReal Q) {A B δ : Q}
    (hA : x.lower A) (hB : ¬ x.lower B) (hδ : 0 < δ) :
    ∃ a b : Q, A ≤ a ∧ b ≤ B ∧ x.lower a ∧ ¬ x.lower b ∧ b - a < δ := by
  obtain ⟨a, b, ha, hb, hw⟩ := x.bracket hδ
  refine ⟨max A a, min B b, le_max_left _ _, min_le_left _ _, ?_, ?_, ?_⟩
  · rcases le_total A a with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  · rcases le_total B b with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  · exact (sub_le_sub (min_le_right B b) (le_max_right A a)).trans_lt hw

theorem bracketImage (f : Q → BracketedReal Q) (hm : Monotone f)
    (hu : HasSmallBaseOscillation f) (x : BracketedReal Q) :
    ∀ ε : Q, 0 < ε → ∃ (l u : Q) (z : BracketedReal Q),
      (∃ a : Q, x.lower a ∧ f a = z) ∧ z.lower l ∧
      (∀ y : BracketedReal Q, (∃ a : Q, x.lower a ∧ f a = y) → ¬ y.lower u) ∧ u - l < ε := by
  intro ε hε
  let η := fieldRatio ε (1 + 1)
  have htwo : 0 < (1 + 1 : Q) := add_pos zero_lt_one zero_lt_one
  have hη : 0 < η := fieldRatio_pos hε htwo
  have hη₂ : η + η = ε := by
    simpa only [mul_add, mul_one] using fieldRatio_mul_cancel ε (1 + 1) htwo.ne'
  obtain ⟨A, B, hA, hB, _⟩ := x.bracket (show (0 : Q) < 1 from zero_lt_one)
  obtain ⟨δ, hδ, hosc⟩ := hu A B η hη
  obtain ⟨a, b, haA, hbB, ha, hb, hgap⟩ := x.exists_bracket_between hA hB hδ
  have hab := x.lt_of_lower_of_not_lower ha hb
  obtain ⟨l, u, hl, hupper, hwidth⟩ := (f a).bracket hη
  refine ⟨l, u + η, f a, ⟨a, ha, rfl⟩, hl, ?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩ hbad
    have hcb : c < b := x.lt_of_lower_of_not_lower hc hb
    have hf : f c ≤ ofBase (u + η) := calc
      f c ≤ f b := hm hcb.le
      _ ≤ f a + ofBase η := hosc haA hbB hab.le hgap
      _ ≤ ofBase u + ofBase η := BracketedReal.add_le_add (le_ofBase_of_not_lower hupper)
        (BracketedReal.le_refl _)
      _ = _ := (ofBase_add _ _).symm
    exact (lt_irrefl (u + η)) (hf _ hbad)
  · have eq : u + η - l = (u - l) + η := by abel
    exact eq ▸ (hη₂ ▸ add_lt_add_left hwidth η)

/-- A monotone map with small oscillation extends by taking the supremum of
its values strictly below the argument. Each bracket uses finitely many
supplied witnesses. -/
def extendMonotone (f : Q → BracketedReal Q) (hm : Monotone f)
    (hu : HasSmallBaseOscillation f) (x : BracketedReal Q) : BracketedReal Q :=
  supOfBrackets (fun y => ∃ a : Q, x.lower a ∧ f a = y) (bracketImage f hm hu x)

theorem extendMonotone_lower_iff (f : Q → BracketedReal Q) (hm : Monotone f)
    (hu : HasSmallBaseOscillation f) (x : BracketedReal Q) (q : Q) :
    (extendMonotone f hm hu x).lower q ↔ ∃ a : Q, x.lower a ∧ (f a).lower q := by
  change (∃ y : BracketedReal Q, (∃ a : Q, x.lower a ∧ f a = y) ∧ y.lower q) ↔ _
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hq⟩
    exact ⟨a, ha, hq⟩
  · rintro ⟨a, ha, hq⟩
    exact ⟨f a, ⟨a, ha, rfl⟩, hq⟩

theorem extendMonotone_mono (f : Q → BracketedReal Q) (hm : Monotone f)
    (hu : HasSmallBaseOscillation f) : Monotone (extendMonotone f hm hu) := by
  intro x y hxy q hq
  obtain ⟨a, ha, hh⟩ := (extendMonotone_lower_iff f hm hu x q).mp hq
  exact (extendMonotone_lower_iff f hm hu y q).mpr ⟨a, hxy _ ha, hh⟩

theorem le_extendMonotone_of_lower (f : Q → BracketedReal Q) (hm : Monotone f)
    (hu : HasSmallBaseOscillation f) {x : BracketedReal Q} {a : Q} (ha : x.lower a) :
    f a ≤ extendMonotone f hm hu x :=
  fun q hq => (extendMonotone_lower_iff f hm hu x q).mpr ⟨a, ha, hq⟩

theorem extendMonotone_le_of_not_lower (f : Q → BracketedReal Q) (hm : Monotone f)
    (hu : HasSmallBaseOscillation f) {x : BracketedReal Q} {b : Q} (hb : ¬ x.lower b) :
    extendMonotone f hm hu x ≤ f b := by
  intro q hq
  obtain ⟨a, ha, hh⟩ := (extendMonotone_lower_iff f hm hu x q).mp hq
  exact hm (x.lt_of_lower_of_not_lower ha hb).le _ hh

theorem extendMonotone_ofBase (f : Q → BracketedReal Q) (hm : Monotone f)
    (hu : HasSmallBaseOscillation f) (b : Q) : extendMonotone f hm hu (ofBase b) = f b := by
  apply BracketedReal.le_antisymm (extendMonotone_le_of_not_lower f hm hu (lt_irrefl b))
  apply le_of_forall_le_add_ofBase
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hu (b - 1) b ε hε
  obtain ⟨a, ha, hab⟩ := exists_between (max_lt (sub_lt_self b zero_lt_one) (sub_lt_self b hδ))
  have ha₁ : b - 1 ≤ a := (le_max_left _ _).trans ha.le
  have ha₂ : b - a < δ := sub_lt_comm.mp ((le_max_right _ _).trans_lt ha)
  exact (hd ha₁ le_rfl hab.le ha₂).trans (BracketedReal.add_le_add
    (le_extendMonotone_of_lower f hm hu (ofBase_lower b a |>.mpr hab)) (BracketedReal.le_refl _))

end PhiMeans.ChoiceFree.BracketedReal
