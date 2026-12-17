module
public import PHI1Paper.RadialJacobi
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

/-- Local radial variation form of the normal chart hypotheses. -/
structure Variation (A : (C → X) → C → Prop) (p : X) (R : C)
    (f : Tangent n → X) (g : X → Tangent n) (J : Tangent n → Tangent n → Tangent n) : Prop where
  positive : 0<R
  base : f 0=p
  inverse : ∀ v, norm v≤R → g (f v)=v
  tensor : ∃ S, JacobiData J S ∧ ∀ γ l, A γ l → γ 0=p → l≤R →
    (∀ t, 0≤t → t≤1 → f (g (γ t))=γ t ∧ norm (g (γ t))≤S) ∧ FrozenSpeed J (fun t => g (γ t)) l
  radial : ∀ v, norm v≤R → ∀ t : C, 0≤t → t≤1 → Trip A (f (t • v)) (f v) ((1-t)*norm v)
  upper : ∀ ε : C, 0<ε → ∃ s : C, 0<s ∧ ∀ u, norm u≤s → ∀ v, norm v≤s →
    ∃ l, Trip A (f u) (f v) l ∧ l≤(1+ε)*(euclid n).dist u v

def VariationRoutes (A : (C → X) → C → Prop) (n : ℕ) :=
  ∀ p, ∃ (R L : C) (F : X → Tangent n → X) (G : X → X → Tangent n), 0<R ∧ 0<L ∧
    (∀ x, Hausdorff.Nearby A p x R → ∃ J, Variation A x R (F x) (G x) J) ∧
    (∀ b y, Hausdorff.Nearby A p b R → Hausdorff.Nearby A p y R →
      ∀ u v, norm u≤R → norm v≤R → ∀ l, Trip A b y l →
      ∃ s, Trip A (F b u) (F y v) s ∧ s≤L*(l+(euclid n).dist u v)) ∧
    (∀ b y, Hausdorff.Nearby A p b R → Hausdorff.Nearby A p y R →
      ∀ a w, Hausdorff.Nearby A b a R → Hausdorff.Nearby A y w R →
      ∀ l k, Trip A a w l → Trip A b y k →
      (euclid n).dist (G b a) (G y w)≤L*(l+k))



theorem from_variation (m : Variation A p R f g J) : Pullback A p R f g J := by
  obtain ⟨S,h,t⟩ := m.tensor
  exact ⟨m.positive,m.base,m.inverse,⟨S,jacobi_gauss h,t⟩,m.radial,m.upper⟩

theorem from_variations (h : VariationRoutes A n) : RegularPullback A n := by
  intro p
  obtain ⟨R,L,F,G,a,b,m,i,j⟩ := h p
  refine ⟨R,L,F,G,a,b,?_,i,j⟩
  intro x l
  obtain ⟨J,g⟩ := m x l
  exact ⟨J,from_variation g⟩

def variationMetric (r : Routes A) (a : VariationRoutes A n) :=
  pullDistance em r (from_variations a)

theorem variation_bisector [MeasurableSpace X] (r : Routes A) (a : VariationRoutes A n)
    (borel : CutBorelMeasurable (variationMetric em r a)) {c : C}
    (H : Supplied (variationMetric em r a) n c)
    (proper : BallCompact (variationMetric em r a)) (ne : p≠q) (hc : 0≤c) :
    MeasurableSet (bisector (variationMetric em r a) p q) ∧
    H.mass (bisector (variationMetric em r a) p q)=some 0 :=
  pullback_bisector em r (from_variations a) borel H proper ne hc

theorem variation_symmetric (r : Routes A) (a : VariationRoutes A n)
    (sy : RouteSymmetries A) (z : X) (c : C) (hc : 0≤c) :
    BallCompact (variationMetric em r a) ∧ CenterConclusion (variationMetric em r a) z n c ∧
    ∀ x y, x≠y → ¬Lower (variationMetric em r a) n c (bisector (variationMetric em r a) x y) 0 :=
  pullback_results em r (from_variations a) sy z c hc

theorem euclidean_jacobi (n : ℕ) (R : C) : JacobiData (n:=n) (fun _ w => w) R := by
  intro v _
  refine ⟨rfl,fun _ _ => 0,?_,?_⟩
  · intro _ _ _
    exact ⟨rfl,fun x y => by rw [dot_comm x 0,pair_zero,pair_zero]⟩
  intro w
  refine ⟨fun t => t • w,fun _ => w,zeroScale _,rfl,unitScale _,?_⟩
  intro z
  have a (t) : dot z (t • w)=t*dot z w := by rw [dot_comm,dot_smul,dot_comm]
  constructor
  · intro ε p
    refine ⟨ε,p,?_⟩
    intro x y _ _ _ _
    have e : dot z (y • w)-dot z (x • w)-dot z w*(y-x)=0 := by rw [a,a];ring
    change cutAbs (dot z (y • w)-dot z (x • w)-dot z w*(y-x))≤_
    rw [e,(cutAbs_eq_zero_iff _).mpr rfl]
    exact mul_nonneg (ofBase_le_iff.mpr p.le) (cutDistanceData.nonnegative _ _)
  intro ε p
  refine ⟨ε,p,?_⟩
  intro x y _ _ _ _
  change cutAbs (dot z w-dot z w- -dot z 0*(y-x))≤_
  rw [dot_comm z 0,pair_zero,neg_zero,zero_mul,sub_self,sub_zero,(cutAbs_eq_zero_iff _).mpr rfl]
  exact mul_nonneg (ofBase_le_iff.mpr p.le) (cutDistanceData.nonnegative _ _)

theorem flat_variation (x : Tangent n) (p : 0<R) :
    Variation (flatPaths n) x R (fun v => x+v) (fun y => y-x) (fun _ w => w) := by
  have q := euclidean_pull x p
  obtain ⟨S,_,j⟩ := q.tensor
  exact ⟨q.positive,q.base,q.inverse,⟨S,euclidean_jacobi _ _,j⟩,q.radial,q.upper⟩

theorem euclidean_variations (n : ℕ) : VariationRoutes (flatPaths n) n := by
  intro p
  have o := CutAtomCompletion.one_positive
  refine ⟨1,1,fun b v => b+v,fun b x => x-b,o,o,fun b _ => ⟨_,flat_variation b o⟩,?_,?_⟩
  · intro b y _ _ u v _ _ l h
    exact ⟨_,flat_trip.mpr le_rfl,(add_dist b y u v).trans
      ((BracketedReal.add_le_add (flat_trip.mp h) le_rfl).trans_eq (one_mul _).symm)⟩
  intro b y _ _ a w _ _ l k i j
  exact (sub_dist a w b y).trans
    ((BracketedReal.add_le_add (flat_trip.mp i) (flat_trip.mp j)).trans_eq (one_mul _).symm)


end LocalFlow

end PhiMeans.ChoiceFree.PHI1.Hausdorff
