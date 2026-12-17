module
public import PHI1Paper.NormalContinuation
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

/-- Two-point regularity in a single local trivialization. The base point
may vary and only short tangent vectors and nearby endpoints are used. -/
structure Joint (d : DistanceData C X) (p : X) (r : Q) (R L : C)
    (F : X → Tangent n → X) (G : X → X → Tangent n) : Prop where
  scale : 0<L
  forward : ∀ b y, d.dist p b≤ofBase r → d.dist p y≤ofBase r →
    ∀ u v, norm u≤R → norm v≤R →
    d.dist (F b u) (F y v)≤L*(d.dist b y+(euclid n).dist u v)
  backward : ∀ b y, d.dist p b≤ofBase r → d.dist p y≤ofBase r →
    ∀ a w, d.dist a b≤R → d.dist w y≤R →
    (euclid n).dist (G b a) (G y w)≤L*(d.dist a w+d.dist b y)

def RegularCharts (d : DistanceData C X) (n : ℕ) :=
  ∀ p, ∃ (r : Q) (R L : C) (F : X → Tangent n → X) (G : X → X → Tangent n),
    0<r ∧ 0<R ∧ Joint d p r R L F G ∧
    ∀ b, d.dist p b≤ofBase r → CoordinatesAt d b R (F b) (G b)

theorem weaker (h : RegularCharts d n) : UniformCharts d n := by
  intro p
  obtain ⟨r,R,_,F,G,a,b,_,e⟩ := h p
  exact ⟨r,R,a,b,fun y l => ⟨F y,G y,e y l⟩⟩

theorem flip_distance {t : C} (pt : 0≤t) (lt : t≤1) (u v : Tangent n) :
    (euclid n).dist (-(t • u)) (-(t • v)) ≤ (euclid n).dist u v := by
  have e : (euclid n).dist (-(t • u)) (-(t • v))=(euclid n).dist (t • v) (t • u) := by
    change norm (-(t • u) - -(t • v))=norm (t • v-t • u)
    rw [neg_sub_neg]
  rw [e,scaled_dist pt,(euclid n).symmetric v u]
  exact (mul_le_mul_of_nonneg_right lt ((euclid n).nonnegative u v)).trans_eq (one_mul _)

include em in
theorem comparison (h : RegularCharts d n) : LocalEstimate d := by
  intro p
  obtain ⟨r,R,L,F,G,pr,rp,m,c⟩ := h p
  have pl := m.scale
  refine ⟨r,R,L*(1+L),pr,rp,CutScalars.product_positive em _ _ pl
    (add_pos CutAtomCompletion.one_positive pl),?_⟩
  intro b y u v a w x z t t0 t1 e j i k
  have bound {b a} (b' : d.dist p b≤ofBase r) (h : d.dist a b≤R) :
      norm (-(t • G b a))≤R := by
    rw [norm_neg,scaled_norm t0,((c b b').inverse a ((d.symmetric _ _).trans_le h)).2,d.symmetric b a]
    exact (mul_le_mul_of_nonneg_right t1 (d.nonnegative a b)).trans ((one_mul _).trans_le h)
  rw [continuation em (c b u) e t0 t1 i,continuation em (c y v) j t0 t1 k]
  apply (m.forward _ _ u v _ _ (bound u e) (bound v j)).trans
  rw [mul_assoc,add_mul (1:C),one_mul]
  exact mul_le_mul_of_nonneg_left (BracketedReal.add_le_add (le_add_of_nonneg_left (d.nonnegative _ _))
    ((flip_distance t0 t1 _ _).trans (m.backward _ _ u v a w e j))) pl.le

include em in
theorem regular_bisector [MeasurableSpace X] (borel : CutBorelMeasurable d)
    {c : C} (H : Supplied d n c) (proper : BallCompact d) (length : LengthConverse.Intrinsic d)
    (h : RegularCharts d n) (ne : p≠q) (hc : 0≤c) :
    MeasurableSet (bisector d p q) ∧ H.mass (bisector d p q)=some 0 :=
  local_bisector em borel H proper length (comparison em h)
    ((neighborhoods (weaker h)).patch em p) ne hc

include em in
theorem regular_symmetric (length : LengthConverse.Intrinsic d) (h : RegularCharts d n)
    (sym : IsolatedSymmetries d) (z : X) (c : C) (hc : 0≤c) :
    BallCompact d ∧ CenterConclusion d z n c ∧
    ∀ a b, a≠b → ¬Lower d n c (bisector d a b) 0 := by
  have m := weaker h
  have a := neighborhoods m
  have j := local_midpoints em m
  have pr := local_symmetric_proper em length a j sym
  exact ⟨pr,mean_of_charts em m length sym z c,
    fun x _ ne => (local_bisector_outer em pr length (comparison em h) (a.patch em x) ne hc).2.2⟩

end LocalFlow

end PhiMeans.ChoiceFree.PHI1.Hausdorff
