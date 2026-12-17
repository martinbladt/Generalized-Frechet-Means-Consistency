module
public import PHI1Paper.NormalRoutes
public import PHI1Paper.IntervalScalarCalculus
@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1.Hausdorff
open Set BracketedReal ExtendedCutIntegral
open PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational

private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2500) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2500) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2500) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2500) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H
open PHI1ACFree PHI1Paper.Specialize
set_option maxHeartbeats 1300000
variable (em : ∀ P : Prop, P ∨ ¬P)
variable {X : Type} {d : DistanceData C X} {a b x y z w : X}


namespace LocalFlow
open Track
variable {p q : X} {R L s t a₀ b₀ : C} {n : ℕ}

open CutEuclidean PHI1Paper.FiniteCoordinateCompactness
variable {f : Tangent n → X} {g : X → Tangent n}
variable {F : X → Tangent n → X} {G : X → X → Tangent n} {r : Q}

variable {A : (C → X) → C → Prop} {J : Tangent n → Tangent n → Tangent n}

/-- J maps tangent coordinates into an orthonormal frame. -/
def Gauss (J : Tangent n → Tangent n → Tangent n) (R : C) :=
  ∀ v, norm v≤R → ∀ w, dot (J v v) (J v w)=dot v w

theorem radial_norm (h : Gauss J R) {v : Tangent n} (l : norm v≤R) :
    norm (J v v)=norm v := by
  have e : norm (J v v)*norm (J v v)=norm v*norm v := by
    rw [norm_mul_self,norm_mul_self]
    exact h v l v
  exact BracketedReal.le_antisymm (le_of_cutMul_self_le_cutMul_self (norm_nonnegative _) e.le)
    (le_of_cutMul_self_le_cutMul_self (norm_nonnegative _) e.ge)

/- Compare the radial increase with the chord in the metric frozen at
the terminal coordinate. This also handles a terminal point at the origin. -/
include em in
theorem radial_step (h : Gauss J R) (u v : Tangent n) (l : norm v≤R) :
    norm v≤norm u+norm (J v (v-u)) := by
  rcases em (norm v=0) with z|z
  · rw [z];exact BracketedReal.add_nonneg (norm_nonnegative _) (norm_nonnegative _)
  have p := CutScalars.positive_lower_of_pos em (lt_of_le_of_ne (norm_nonnegative _) (Ne.symm z))
  have a := (le_cutAbs _).trans (abs_dot_le_norm_mul (J v v) (J v (v-u)))
  rw [h _ l,radial_norm h l] at a
  have b := (le_cutAbs _).trans (abs_dot_le_norm_mul v u)
  apply le_of_cut_mul_le_mul_right p
  calc
    _ = dot v u+dot v (v-u) := by
      rw [norm_mul_self,dot_comm v (v-u),dot_sub,dot_comm u v,normSq];ring
    _ ≤ _ := BracketedReal.add_le_add b a
    _ = _ := by ring

/-- Uniform short-chord approximation along a path. The estimate uses
the pulled-back tensor, with an arbitrarily small speed error. -/
def FrozenSpeed (J : Tangent n → Tangent n → Tangent n) (u : C → Tangent n) (l : C) :=
  ∀ ε : Q, 0<ε → ∃ δ : Q, 0<δ ∧ ∀ s t : C, 0≤s → s≤t → t≤1 → t-s≤ofBase δ →
    norm (J (u t) (u t-u s))≤(l+ofBase ε)*(t-s)

include em in
theorem radial_length (h : Gauss J R) (u : C → Tangent n) (l : C)
    (zero : norm (u 0)=0) (inside : ∀ t, 0≤t → t≤1 → norm (u t)≤R)
    (speed : FrozenSpeed J u l) : norm (u 1)≤l := by
  apply BracketedReal.le_of_forall_le_add_ofBase
  intro ε p
  obtain ⟨δ,q,g⟩ := speed ε p
  let P := fun t : Icc (0:C) 1 => norm (u t.val)≤(l+ofBase ε)*t.val
  have start : P ⟨0,le_rfl,CutAtomCompletion.one_positive.le⟩ := by
    change norm (u 0)≤(l+ofBase ε)*0
    rw [zero,mul_zero]
  have step (s t : Icc (0:C) 1) (a : s.val≤t.val) (b : t.val-s.val≤ofBase δ)
      (j : P s) : P t := by
    have m := g s.val t.val s.property.1 a t.property.2 b
    change norm (u t.val)≤(l+ofBase ε)*t.val
    exact (radial_step em h (u s.val) _ (inside _ t.property.1 t.property.2)).trans
      ((BracketedReal.add_le_add j m).trans_eq (by ring))
  have y := cut_interval_induction_of_uniform_step (P:=P) CutAtomCompletion.one_positive.le q start step
  exact (show norm (u 1)≤(l+ofBase ε)*1 from y).trans_eq (mul_one _)

/-- Data local to one normal coordinate neighborhood. A larger outer
coordinate ball accommodates short curves before radial optimality is proved. -/
structure Pullback (A : (C → X) → C → Prop) (p : X) (R : C)
    (f : Tangent n → X) (g : X → Tangent n) (J : Tangent n → Tangent n → Tangent n) : Prop where
  positive : 0<R
  base : f 0=p
  inverse : ∀ v, norm v≤R → g (f v)=v
  tensor : ∃ S, Gauss J S ∧ ∀ γ l, A γ l → γ 0=p → l≤R →
    (∀ t, 0≤t → t≤1 → f (g (γ t))=γ t ∧ norm (g (γ t))≤S) ∧ FrozenSpeed J (fun t => g (γ t)) l
  radial : ∀ v, norm v≤R → ∀ t : C, 0≤t → t≤1 → Trip A (f (t • v)) (f v) ((1-t)*norm v)
  upper : ∀ ε : C, 0<ε → ∃ s : C, 0<s ∧ ∀ u, norm u≤s → ∀ v, norm v≤s →
    ∃ l, Trip A (f u) (f v) l ∧ l≤(1+ε)*(euclid n).dist u v

theorem zero_norm : norm (0 : Tangent n)=0 := by
  rw [←rad_eq];exact ((euclid n).eq_zero_iff _ _).mpr rfl

include em in
theorem gauss_ball (h : Pullback A p R f g J) : GaussBall A p f g R := by
  refine ⟨h.positive,h.base,?_,h.radial,h.upper⟩
  rintro y l ⟨γ,w,u,v⟩ a
  obtain ⟨S,j,c⟩ := h.tensor
  obtain ⟨k,s⟩ := c γ l w u a
  have z : norm (g (γ 0))=0 := by
    rw [u,←h.base,h.inverse _ (zero_norm.le.trans h.positive.le),zero_norm]
  rw [←v]
  exact ⟨(k 1 CutAtomCompletion.one_positive.le le_rfl).1,
    radial_length em j _ _ z (fun t b r => (k t b r).2) s⟩

def PullbackCharts (A : (C → X) → C → Prop) (n : ℕ) :=
  ∀ p, ∃ R : C, 0<R ∧ ∀ x, Hausdorff.Nearby A p x R →
    ∃ (f : Tangent n → X), ∃ g J, Pullback A x R f g J

include em in
theorem pullback_normal (h : PullbackCharts A n) : NormalRoutes A n := by
  constructor
  intro p
  obtain ⟨R,a,w⟩ := h p
  refine ⟨R,a,?_⟩
  intro x u
  obtain ⟨f,g,J,t⟩ := w x u
  exact ⟨f,g,gauss_ball em t,t.inverse⟩

theorem pullback_symmetry (h : PullbackCharts A n) (r : Routes A) (s : RouteSymmetries A)
    (z : X) (c : C) :
    BallCompact (distanceOfRoutes em r (pullback_normal em h)) ∧
    CenterConclusion (distanceOfRoutes em r (pullback_normal em h)) z n c :=
  symmetric_routes em r (pullback_normal em h) s z c

end LocalFlow

end PhiMeans.ChoiceFree.PHI1.Hausdorff
