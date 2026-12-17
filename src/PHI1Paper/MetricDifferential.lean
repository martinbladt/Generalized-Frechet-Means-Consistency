module
public import PHI1Paper.ReversalExchange
public import PHI1Paper.NormalProperness
public import PHI1Paper.ChartDensity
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

open CutEuclidean
variable {n : ℕ} {p : X} {f : Tangent n → X}

/-- Convergence of the rescaled distances in normal coordinates at the origin. -/
def MetricDifferential (d : DistanceData C X) (f : Tangent n → X) : Prop :=
  ∀ u v, ∀ ε : Q, 0<ε → ∃ δ : C, 0<δ ∧ ∀ t : C, 0<t → t≤δ →
    d.dist (f (t • u)) (f (t • v)) ≤ t*(norm (u-v)+ofBase ε) ∧
    t*norm (u-v) ≤ d.dist (f (t • u)) (f (t • v)) + t*ofBase ε

/-- The displacement between a reflected ray and the ray in direction -u
is little-o of the parameter. -/
def MinusIdentity (d : DistanceData C X) (f : Tangent n → X) (R : X ≃ X) : Prop :=
  ∀ u, ∀ ε : Q, 0<ε → ∃ δ : C, 0<δ ∧ ∀ t : C, 0<t → t≤δ →
    d.dist (R (f (t • u))) (f (t • (-u))) ≤ t*ofBase ε

include em in
theorem MetricDifferential.upper (h : MetricDifferential d f) : TangentEstimate d f := by
  intro u v ε e
  obtain ⟨δ,pδ,g⟩ := h u v ε e
  obtain ⟨t,a,b,c,_⟩ := smaller em pδ CutAtomCompletion.one_positive pδ
  exact ⟨t,a,c,(g t a b).1⟩

include em in
theorem MetricDifferential.reverse {R : X ≃ X} (h : MetricDifferential d f)
    (m : MinusIdentity d f R) : ReversingDerivative d f R := by
  intro u v ε e
  obtain ⟨a,pa,eq⟩ := UniformSimpleApproximation.exists_rational_half e
  obtain ⟨δ,pδ,g⟩ := h v (-u) a pa
  obtain ⟨r,pr,l⟩ := m u a pa
  obtain ⟨t,pt,b,c,k⟩ := smaller em pδ pr CutAtomCompletion.one_positive
  refine ⟨t,pt,k,?_⟩
  have j := (g t pt b).2
  rw [sub_neg_eq_add] at j
  have y := (d.triangle (f (t • v)) (R (f (t • u))) (f (t • (-u)))).trans
    (BracketedReal.add_le_add (d.symmetric _ _).le (l t pt c))
  exact (j.trans (BracketedReal.add_le_add y le_rfl)).trans_eq (by rw [←eq,ofBase_add];ring)

def DifferentialSymmetry (d : DistanceData C X) (n : ℕ) :=
  ∀ z, ∃ (f : Tangent n → X) (R : X ≃ X), NormalData d z f ∧ MetricDifferential d f ∧
    (∀ a b, d.dist (R a) (R b)=d.dist a b) ∧ R z=z ∧ MinusIdentity d f R

include em in
theorem DifferentialSymmetry.reflections (s : DifferentialSymmetry d n) :
    PointReflections d n := by
  intro z
  obtain ⟨f,R,h,e,i,r,m⟩ := s z
  exact ⟨f,R,h,e.upper em,i,r,e.reverse em m⟩

include em in
theorem DifferentialSymmetry.exchange (s : DifferentialSymmetry d n)
    (length : LengthConverse.Intrinsic d) (p y : X) (ne : y≠p) :
    Nonempty (CutMetricSwap d p y) :=
  (s.reflections em).swap em (proper_of_atlas em (s.reflections em).atlas length) length p y ne

include em in
theorem atlas_growth (h : LengthConverse.Intrinsic d) (a : NormalAtlas d n)
    (hu : ∀ R : C, ∃ x, R ≤ d.dist p x)
    (φ : C → C) (hφ : AdmissibleLoss φ) :
    letI : MeasurableSpace X := cutBorelSpace d
    (∀ μ : CutMeasure X, μ.total = 1 → FiniteSomewhere μ d φ → ∀ x, FiniteAt μ d φ x) →
      FiniteGrowthLoss φ :=
  growth_of_normal_atlas em d p h hu (proper_of_atlas em a h) a φ hφ

include em in
theorem intrinsic_bisector {q : X} {c : C} [MeasurableSpace X] [MeasurableSpace (Tangent n)]
    (length : LengthConverse.Intrinsic d) (a : NormalAtlas d n) (borel : CutBorelMeasurable d)
    (tBorel : CutBorelMeasurable (euclid n)) (H : Supplied d n c)
    (V : Volume (euclid n) 0 n c) (ne : p≠q) :
    MeasurableSet (bisector d p q) ∧ H.mass (bisector d p q)=some 0 :=
  atlas_bisector em (proper_of_atlas em a length) length a borel tBorel H V ne

include em in
theorem intrinsic_symm {c : C} [MeasurableSpace (Tangent n)] (z : X)
    (length : LengthConverse.Intrinsic d)
    (s : DifferentialSymmetry d n)
    (tBorel : CutBorelMeasurable (euclid n)) (V : Volume (euclid n) 0 n c) :
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ (H : Supplied d n c) (μ : CutMeasure X) (ρ φ : C → C),
    HasPositiveLowerBound μ.total →
    (∀ t, 0≤t → 0≤ρ t) → (∀ t, 0≤t → 0≤φ t) →
    StrictAntiOn ρ (metricDistanceInterval d) → StrictMonoOn φ (Ici 0) →
    HasCoherentWindowDensity μ (H.volume em (atlas_windows em (proper_of_atlas em (s.reflections em).atlas length) length (s.reflections em).atlas tBorel V H z)).windows
      (fun x => ρ (d.dist z x)) →
    (∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) →
    radialMinimizers μ d φ = {z} := by
  exact derivative_symm em z (proper_of_atlas em (s.reflections em).atlas length)
    length (s.reflections em) tBorel V

end PhiMeans.ChoiceFree.PHI1.Hausdorff
