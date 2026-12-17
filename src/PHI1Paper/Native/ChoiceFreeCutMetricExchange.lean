module

public import PHI1Paper.Native.ChoiceFreeCutScaleBalance
@[expose] public section

/-!
# Metric exchanges without an all-event measure

An explicit isometric involution exchanges two supplied centers. Its
radius identities and inverse are derived. Approximate exchanges retain
any stated property of the actual maps, such as invariance of a positive
integral on its integrable observable domain.
-/

namespace PhiMeans.ChoiceFree

open BracketedReal

set_option autoImplicit false

local notation "C" => CutReal
local notation "Q" => ConstructiveRational

variable {X : Type*}

/-- A supplied isometric involution interchanging two physical points. -/
structure CutMetricExchange (d : DistanceData C X) (p q : X) where
  map : X → X
  involutive : Function.Involutive map
  isometry : ∀ x y, d.dist (map x) (map y) = d.dist x y
  center : map p = q

namespace CutMetricExchange

variable {d : DistanceData C X} {p q : X} (R : CutMetricExchange d p q)

theorem competitor : R.map q = p := by
  exact (congrArg R.map R.center.symm).trans (R.involutive p)

/-- Distances from the two centers are genuinely interchanged. -/
theorem radius_center (x : X) : d.dist (R.map x) p = d.dist x q := by
  exact (congrArg (d.dist (R.map x)) R.competitor.symm).trans (R.isometry x q)

theorem radius_competitor (x : X) : d.dist (R.map x) q = d.dist x p := by
  exact (congrArg (d.dist (R.map x)) R.center.symm).trans (R.isometry x p)

/-- The inverse is the same map, with no selected inverse function. -/
def equiv : X ≃ X where
  toFun := R.map
  invFun := R.map
  left_inv := R.involutive
  right_inv := R.involutive

def symm : CutMetricExchange d q p where
  map := R.map
  involutive := R.involutive
  isometry := R.isometry
  center := R.competitor

/-- The same-center exchange is the identity. -/
def refl (d : DistanceData C X) (p : X) : CutMetricExchange d p p where
  map := id
  involutive := fun _ => rfl
  isometry := fun _ _ => rfl
  center := rfl

end CutMetricExchange

/-- At every requested accuracy a nearby competitor admits a genuine
exchange whose actual map has the displayed invariant property. -/
def HasApproximateCutMetricExchanges (d : DistanceData C X) (p y : X)
    (good : (X → X) → Prop) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ z : X, d.dist z y ≤ ofBase ε ∧
    ∃ R : CutMetricExchange d p z, good R.map

theorem HasApproximateCutMetricExchanges.of_exact
    {d : DistanceData C X} {p y : X} {good : (X → X) → Prop}
    (R : CutMetricExchange d p y) (hR : good R.map) :
    HasApproximateCutMetricExchanges d p y good := by
  intro ε hε
  refine ⟨y,?_,R,hR⟩
  rw [(d.eq_zero_iff y y).mpr rfl]
  exact ofBase_le_iff.mpr hε.le

theorem HasApproximateCutMetricExchanges.mono
    {d : DistanceData C X} {p y : X} {good₀ good₁ : (X → X) → Prop}
    (h : HasApproximateCutMetricExchanges d p y good₀)
    (hGood : ∀ T, good₀ T → good₁ T) :
    HasApproximateCutMetricExchanges d p y good₁ := by
  intro ε hε
  obtain ⟨z,hz,R,hR⟩ := h ε hε
  exact ⟨z,hz,R,hGood R.map hR⟩

end PhiMeans.ChoiceFree
