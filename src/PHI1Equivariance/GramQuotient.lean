module

public import PHI1Choice.FiniteGram
public import Mathlib.Data.Quot

@[expose] public section

/-! # Gram-kernel quotients without choices of representatives

The quotient is made directly from finite coefficient vectors. Equal Gram
families induce a canonical equivalence using the same coefficients in both
directions. Gram-preserving coefficient actions descend without a basis or
representative-selection function. The separate permutation module derives
such actions from finite entrywise Gram invariance.
-/

namespace PHI1Equivariance.GramQuotient

open PHI1Choice.FiniteGram

variable {K : Type*} [CommRing K]
variable {r d e f : ℕ}

def coefficientSetoid (v : Fin r → Fin d → K) : Setoid (Fin r → K) where
  r a b := combine v a = combine v b
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

abbrev GramSpan (v : Fin r → Fin d → K) := Quotient (coefficientSetoid v)

def classOf (v : Fin r → Fin d → K) (a : Fin r → K) : GramSpan v :=
  Quotient.mk (coefficientSetoid v) a

/-- Evaluate a quotient class. No representative is selected. -/
def realize (v : Fin r → Fin d → K) : GramSpan v → Fin d → K :=
  Quotient.lift (combine v) (fun _ _ h => h)

theorem realize_classOf (v : Fin r → Fin d → K) (a : Fin r → K) :
    realize v (classOf v a) = combine v a := rfl

theorem realize_injective (v : Fin r → Fin d → K) : Function.Injective (realize v) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro a b hab
  exact Quotient.sound hab

/-- The range is exactly the finite-combination span, expressed without a
chosen coefficient function for arbitrary represented vectors. -/
theorem realize_range_iff (v : Fin r → Fin d → K) (x : Fin d → K) :
    (∃ q : GramSpan v, realize v q = x) ↔ ∃ a : Fin r → K, combine v a = x := by
  constructor
  · rintro ⟨q, hq⟩
    revert hq
    refine Quotient.inductionOn q ?_
    intro a ha
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨classOf v a, ha⟩

def inner (v : Fin r → Fin d → K) (x y : GramSpan v) : K :=
  dot (realize v x) (realize v y)

theorem inner_classOf (v : Fin r → Fin d → K) (a b : Fin r → K) :
    inner v (classOf v a) (classOf v b) = dot (combine v a) (combine v b) := rfl

section Ordered
variable [LinearOrder K] [IsStrictOrderedRing K]

/-- A canonical equal-Gram equivalence with explicit inverse. -/
def equalGramEquiv (v : Fin r → Fin d → K) (w : Fin r → Fin e → K)
    (h : ∀ i j, gram v i j = gram w i j) : GramSpan v ≃ GramSpan w where
  toFun := Quotient.lift (fun a => classOf w a)
    (fun a b hab => Quotient.sound ((gram_equal_combinations_iff v w h a b).mp hab))
  invFun := Quotient.lift (fun a => classOf v a)
    (fun a b hab => Quotient.sound ((gram_equal_combinations_iff v w h a b).mpr hab))
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro a
    rfl
  right_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro a
    rfl

theorem equalGramEquiv_classOf (v : Fin r → Fin d → K) (w : Fin r → Fin e → K)
    (h : ∀ i j, gram v i j = gram w i j) (a : Fin r → K) :
    equalGramEquiv v w h (classOf v a) = classOf w a := rfl

theorem equalGramEquiv_preserves_inner
    (v : Fin r → Fin d → K) (w : Fin r → Fin e → K)
    (h : ∀ i j, gram v i j = gram w i j) (x y : GramSpan v) :
    inner w (equalGramEquiv v w h x) (equalGramEquiv v w h y) = inner v x y := by
  refine Quotient.inductionOn₂ x y ?_
  intro a b
  exact (gram_preserves_combinations v w h a b).symm

theorem equalGramEquiv_refl (v : Fin r → Fin d → K) (q : GramSpan v) :
    equalGramEquiv v v (fun _ _ => rfl) q = q := by
  refine Quotient.inductionOn q ?_
  intro a
  rfl

theorem equalGramEquiv_trans
    (v : Fin r → Fin d → K) (w : Fin r → Fin e → K) (u : Fin r → Fin f → K)
    (hvw : ∀ i j, gram v i j = gram w i j)
    (hwu : ∀ i j, gram w i j = gram u i j) (q : GramSpan v) :
    equalGramEquiv w u hwu (equalGramEquiv v w hvw q) =
      equalGramEquiv v u (fun i j => (hvw i j).trans (hwu i j)) q := by
  refine Quotient.inductionOn q ?_
  intro a
  rfl

/-- A coefficient transformation preserves the represented bilinear form. -/
def PreservesGramForm (v : Fin r → Fin d → K) (T : (Fin r → K) → Fin r → K) : Prop :=
  ∀ a b, dot (combine v (T a)) (combine v (T b)) = dot (combine v a) (combine v b)

theorem preserves_relation (v : Fin r → Fin d → K) (T : (Fin r → K) → Fin r → K)
    (hT : PreservesGramForm v T) {a b : Fin r → K} (hab : combine v a = combine v b) :
    combine v (T a) = combine v (T b) := by
  have hz : dot (combine v (T a) - combine v (T b))
      (combine v (T a) - combine v (T b)) = 0 := by
    rw [dot_sub_self, hT, hT, hT, hT, hab]
    ring
  exact sub_eq_zero.mp ((dot_self_eq_zero_iff _).mp hz)

def descend (v : Fin r → Fin d → K) (T : (Fin r → K) → Fin r → K)
    (hT : PreservesGramForm v T) : GramSpan v → GramSpan v :=
  Quotient.lift (fun a => classOf v (T a))
    (fun _ _ hab => Quotient.sound (preserves_relation v T hT hab))

theorem descend_classOf (v : Fin r → Fin d → K) (T : (Fin r → K) → Fin r → K)
    (hT : PreservesGramForm v T) (a : Fin r → K) :
    descend v T hT (classOf v a) = classOf v (T a) := rfl

theorem descend_preserves_inner
    (v : Fin r → Fin d → K) (T : (Fin r → K) → Fin r → K)
    (hT : PreservesGramForm v T) (x y : GramSpan v) :
    inner v (descend v T hT x) (descend v T hT y) = inner v x y := by
  refine Quotient.inductionOn₂ x y ?_
  intro a b
  exact hT a b

/-- Coefficient actions are supplied as explicit functions and laws. The
well-defined action on the represented space is constructed, not assumed. -/
structure CoefficientAction (G : Type*) [Monoid G] (v : Fin r → Fin d → K) where
  act : G → (Fin r → K) → Fin r → K
  one_act : ∀ a, act 1 a = a
  mul_act : ∀ g h a, act (g*h) a = act g (act h a)
  gram_invariant : ∀ g, PreservesGramForm v (act g)

variable {G : Type*} [Monoid G] {v : Fin r → Fin d → K}

def action (A : CoefficientAction G v) (g : G) : GramSpan v → GramSpan v :=
  descend v (A.act g) (A.gram_invariant g)

theorem action_one (A : CoefficientAction G v) (q : GramSpan v) : action A 1 q = q := by
  refine Quotient.inductionOn q ?_
  intro a
  change classOf v (A.act 1 a) = classOf v a
  rw [A.one_act]

theorem action_mul (A : CoefficientAction G v) (g h : G) (q : GramSpan v) :
    action A (g*h) q = action A g (action A h q) := by
  refine Quotient.inductionOn q ?_
  intro a
  change classOf v (A.act (g*h) a) = classOf v (A.act g (A.act h a))
  rw [A.mul_act]

theorem action_preserves_inner (A : CoefficientAction G v) (g : G) (x y : GramSpan v) :
    inner v (action A g x) (action A g y) = inner v x y :=
  descend_preserves_inner _ _ _ _ _

end Ordered
end PHI1Equivariance.GramQuotient
