module
public import PHI1Paper.JointCoordinates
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

variable {A : (C → X) → C → Prop}

structure NormalRoutes (A : (C → X) → C → Prop) (n : ℕ) : Prop where
  charts : ∀ p, ∃ R : C, 0<R ∧ ∀ x, Hausdorff.Nearby A p x R →
    ∃ (f : Tangent n → X) (g : X → Tangent n), GaussBall A x f g R ∧
      ∀ v, norm v≤R → g (f v)=v

theorem gauss_charts (m : NormalRoutes A n) (h : Routes A) : GaussCharts A n := by
  intro p
  obtain ⟨R,k,w⟩ := m.charts p
  obtain ⟨f,g,a,_⟩ := w p ⟨_,h.constant p,k.le⟩
  exact ⟨f,g,R,a⟩

theorem gauss_to_coordinates (h : Routes A) (sep : SeparatedRoutes A)
    (b : GaussBall A p f g R) (inv : ∀ v, norm v≤R → g (f v)=v) :
    CoordinatesAt (pathMetric em h sep) p (cutHalf*R) f g := by
  obtain ⟨pt,t⟩ := half_inside em b.positive
  have q (x) (u : (pathMetric em h sep).dist p x≤cutHalf*R) :=
    b.realized em h sep (near_of_lt em h sep (u.trans_lt t))
  refine ⟨⟨pt,?_,?_,?_⟩,fun x u => ⟨(q x u).1,(q x u).2.1⟩,?_⟩
  · intro x u
    exact ⟨g x,(q x u).1,(q x u).2.1⟩
  · intro v u r a k
    exact (h.glb em _ _).2 _ (b.radial v (u.trans t.le) r a k)
  · intro ε e
    obtain ⟨s,ps,w⟩ := b.chords ε e
    refine ⟨s,ps,?_⟩
    intro x l y i
    obtain ⟨v,j,k⟩ := w _ l _ i
    exact ((h.glb em _ _).2 _ j).trans k
  intro v u
  have j := u.trans t.le
  have k := b.realized em h sep (y:=f v) ⟨norm v,b.ray j,j⟩
  exact k.2.1.symm.trans (congrArg norm (inv _ j))

theorem uniform_routes (h : Routes A) (sep : SeparatedRoutes A) (m : NormalRoutes A n) :
    UniformCharts (pathMetric em h sep) n := by
  intro p
  obtain ⟨R,k,l⟩ := m.charts p
  obtain ⟨pt,t⟩ := half_inside em k
  obtain ⟨r,u,b⟩ := CutScalars.positive_lower_of_pos em pt
  refine ⟨r,cutHalf*R,u,pt,?_⟩
  intro x a
  obtain ⟨f,g,v,w⟩ := l x (near_of_lt em h sep ((a.trans (ofBase_le_of_lower b)).trans_lt t))
  exact ⟨f,g,gauss_to_coordinates em h sep v w⟩

def distanceOfRoutes (h : Routes A) (m : NormalRoutes A n) :=
  pathMetric em h ((gauss_charts m h).separated em)

/-- Isolated fixed points and the short normal charts now suffice.
No equality case for a pair of broken radial trips is required. -/
theorem symmetric_routes (h : Routes A) (m : NormalRoutes A n)
    (s : RouteSymmetries A) (p : X) (c : C) :
    BallCompact (distanceOfRoutes em h m) ∧ CenterConclusion (distanceOfRoutes em h m) p n c := by
  have sep := (gauss_charts m h).separated em
  have u := uniform_routes em h sep m
  have i := s.isolated em h sep
  have l := path_intrinsic em h sep
  exact ⟨local_symmetric_proper em l (neighborhoods u) (local_midpoints em u) i,
    mean_of_charts em u l i p c⟩

/-- Uniform local dependence in the route presentation. The forward
comparison supplies a trip. The inverse comparison tests arbitrary trips. -/
def RegularRoutes (A : (C → X) → C → Prop) (n : ℕ) :=
  ∀ p, ∃ (R L : C) (F : X → Tangent n → X) (G : X → X → Tangent n), 0<R ∧ 0<L ∧
    (∀ x, Hausdorff.Nearby A p x R → GaussBall A x (F x) (G x) R ∧
      ∀ v, norm v≤R → G x (F x v)=v) ∧
    (∀ b y, Hausdorff.Nearby A p b R → Hausdorff.Nearby A p y R →
      ∀ u v, norm u≤R → norm v≤R → ∀ l, Trip A b y l →
      ∃ s, Trip A (F b u) (F y v) s ∧ s≤L*(l+(euclid n).dist u v)) ∧
    (∀ b y, Hausdorff.Nearby A p b R → Hausdorff.Nearby A p y R →
      ∀ a w, Hausdorff.Nearby A b a R → Hausdorff.Nearby A y w R →
      ∀ l k, Trip A a w l → Trip A b y k →
      (euclid n).dist (G b a) (G y w)≤L*(l+k))

theorem to_normal (m : RegularRoutes A n) : NormalRoutes A n := by
  constructor
  intro p
  obtain ⟨R,L,F,G,a,_,f,_⟩ := m p
  exact ⟨R,a,fun x e => ⟨F x,G x,f x e⟩⟩

theorem regular_routes (h : Routes A) (sep : SeparatedRoutes A) (m : RegularRoutes A n) :
    RegularCharts (pathMetric em h sep) n := by
  let d := pathMetric em h sep
  intro p
  obtain ⟨R,L,F,G,a,l,w,i,j⟩ := m p
  obtain ⟨u,t⟩ := half_inside em a
  obtain ⟨r,pr,b⟩ := CutScalars.positive_lower_of_pos em u
  have near (x : X) (q : d.dist p x≤ofBase r) :=
    near_of_lt em h sep ((q.trans (ofBase_le_of_lower b)).trans_lt t)
  refine ⟨r,cutHalf*R,L,F,G,pr,u,⟨l,?_,?_⟩,?_⟩
  · intro x y g k v z sv sz
    apply close_le em l
    intro ε e
    obtain ⟨m',hm,up⟩ := h.near em x y (positive_gap e)
    obtain ⟨r',q',v'⟩ := i x y (near x g) (near y k) _ _ (sv.trans t.le) (sz.trans t.le) _ hm
    exact (((h.glb em _ _).2 _ q').trans v').trans
      ((mul_le_mul_of_nonneg_left (BracketedReal.add_le_add up le_rfl) l.le).trans_eq (by dsimp only [pathMetric];ring))
  · intro x y g k z v sz sv
    apply close_le em (add_pos l l)
    intro ε e
    obtain ⟨i₁,h₁,u₁⟩ := h.near em z v (positive_gap e)
    obtain ⟨i₂,h₂,u₂⟩ := h.near em x y (positive_gap e)
    have z' := near_of_lt em h sep (((d.symmetric _ _).trans_le sz).trans_lt t)
    have v' := near_of_lt em h sep (((d.symmetric _ _).trans_le sv).trans_lt t)
    apply (j x y (near x g) (near y k) _ _ z' v' i₁ i₂ h₁ h₂).trans
    exact (mul_le_mul_of_nonneg_left (BracketedReal.add_le_add u₁ u₂) l.le).trans_eq (by dsimp only [pathMetric];ring)
  intro x g
  exact gauss_to_coordinates em h sep (w x (near x g)).1 (w x (near x g)).2

theorem route_bisector [MeasurableSpace X] (h : Routes A) (m : RegularRoutes A n)
    (borel : CutBorelMeasurable (distanceOfRoutes em h (to_normal m))) {c : C}
    (H : Supplied (distanceOfRoutes em h (to_normal m)) n c)
    (proper : BallCompact (distanceOfRoutes em h (to_normal m))) (ne : p≠q) (hc : 0≤c) :
    MeasurableSet (bisector (distanceOfRoutes em h (to_normal m)) p q) ∧
    H.mass (bisector (distanceOfRoutes em h (to_normal m)) p q)=some 0 :=
  regular_bisector em borel H proper (path_intrinsic em h _) (regular_routes em h _ m) ne hc

end LocalFlow

end PhiMeans.ChoiceFree.PHI1.Hausdorff
