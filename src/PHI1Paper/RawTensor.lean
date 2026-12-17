module
public import PHI1Paper.OrthoChange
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




namespace AtlasConstruction
open CoordinateAtlas Energy CutEuclidean Track LocalFlow LengthConverse
set_option maxHeartbeats 4900000
set_option maxRecDepth 8200
variable {n : ℕ} {p q : X} {r s t u h l k δ σ τ ε : C}
local notation "E" => Tangent n

/-- A chart may have any open coordinate range. Values of the coordinate
functions outside the patch do not enter the length formula. The tensor
may be extended by a constant inner product off the coordinate range. -/
structure LocalChart (X : Type) (n : ℕ) where
  region : Set (Tangent n)
  put : Tangent n → X
  get : X → Tangent n
  metric : Tangent n → Tangent n → Tangent n → C
  product : ∀ x, Positive (metric x)
  nn : ∀ x v, 0≤metric x v v

def RegularFamily {V : Type} (U : Set E) (w : V → C) (F : E → V → C) :=
  ∀ x∈U, (∃ K : C, 0<K ∧ ∀ a, cutAbs (F x a)≤K*w a) ∧
    ∀ ε : C, 0<ε → ∃ δ : C, 0<δ ∧ ∀ y∈U, norm (y-x)≤δ →
      ∀ a, cutAbs (F y a-F x a)≤ε*w a

/-- Local C² assumptions in the original coordinates, with no common
radius and no normalization of the metric matrix at any point. -/
structure SmoothTensor (F : LocalChart X n)
    (D : E → E → E → E → C) (H : E → E → E → C) : Prop where
  opposite : ∀ x∈F.region, ∀ a v, D x (-a) v v= -D x a v v
  first : ∀ x a v b, (∀ t, UnitTime t → x+t • a∈F.region) →
    StrictJet (fun t => F.metric (x+t • a) v b) (fun t => D (x+t • a) a v b)
  second : ∀ x a v, (∀ t, UnitTime t → x+t • a∈F.region) →
    StrictJet (fun t => D (x+t • a) a v v) (fun t => H (x+t • a) a v)
  d_cont : RegularFamily F.region (fun t : E × E × E => norm t.1*norm t.2.1*norm t.2.2)
    (fun x t => D x t.1 t.2.1 t.2.2)
  h_cont : RegularFamily F.region (fun t : E × E => normSq t.1*normSq t.2)
    (fun x t => H x t.1 t.2)

structure OpenChart (F : LocalChart X n) (O : Set X → Prop) : Prop where
  open_range : ∀ x∈F.region, ∃ ε : C, 0<ε ∧ ∀ y, norm (y-x)≤ε → y∈F.region
  inverse : ∀ x∈F.region, F.get (F.put x)=x
  continuous : ∀ V, O V → IsCutOpenIn (euclid n) F.region (F.put ⁻¹' V)
  interior : ∀ x∈F.region, ∀ ε : C, 0<ε →
    ∃ V, O V ∧ F.put x∈V ∧ ∀ y∈V, ∃ z∈F.region, norm (z-x)≤ε ∧ F.put z=y


variable {F B : LocalChart X n} {O : Set X → Prop}
  {S : X → X} {x₀ y₀ : Tangent n} {T U : Tangent n ≃ₗ[C] Tangent n} {R r₁ : C}

def LocalChart.speed (F : LocalChart X n) (x v : E) := cutSqrt _ (F.nn x v)
def shift (x : E) (T : Tangent n ≃ₗ[C] Tangent n) (z : E) := x+T z
def unshift (x : E) (T : Tangent n ≃ₗ[C] Tangent n) (z : E) := T.symm (z-x)
theorem shift_zero (x : E) (T : Tangent n ≃ₗ[C] Tangent n) : shift x T 0=x := by
  rw [shift,map_zero,_root_.add_zero]
theorem unshift_shift (x : E) (T : Tangent n ≃ₗ[C] Tangent n) (z : E) :
    unshift x T (shift x T z)=z := by
  rw [unshift,shift,add_sub_cancel_left,T.symm_apply_apply]
theorem shift_unshift (x : E) (T : Tangent n ≃ₗ[C] Tangent n) (z : E) :
    shift x T (unshift x T z)=z := by
  rw [shift,unshift,T.apply_symm_apply,add_sub_cancel]
theorem equ_neg (T : Tangent n ≃ₗ[C] Tangent n) (x : E) : T (-x)= -T x := by
  rw [←neg_one_smul C x,map_smul,neg_one_smul]
theorem equ_sub (T : Tangent n ≃ₗ[C] Tangent n) (x y : E) : T (x-y)=T x-T y := by
  rw [sub_eq_add_neg,map_add,equ_neg,sub_eq_add_neg]
theorem shift_sub (x : E) (T : Tangent n ≃ₗ[C] Tangent n) (z w : E) :
    shift x T z-shift x T w=T (z-w) := by
  rw [shift,shift,equ_sub,add_sub_add_left_eq_sub]
theorem unshift_sub (x : E) (T : Tangent n ≃ₗ[C] Tangent n) (z w : E) :
    unshift x T z-unshift x T w=T.symm (z-w) := by
  rw [unshift,unshift,←equ_sub,sub_sub_sub_cancel_right]

def adapted (F : LocalChart X n) (x : E) (T : Tangent n ≃ₗ[C] Tangent n)
    (R : C) : Frame X n :=
  ⟨F.put ∘ shift x T,unshift x T ∘ F.get,R,fun z v => F.speed (shift x T z) (T v)⟩

structure Adaptation (F : LocalChart X n) (x : E) (T : Tangent n ≃ₗ[C] Tangent n)
    (R : C) : Prop where
  positive : 0<R
  inside : ∀ z, norm z≤R → shift x T z∈F.region
  unit : ∀ v, F.metric x (T v) (T v)=normSq v

theorem bound (T : Tangent n ≃ₗ[C] Tangent n) :
    ∃ K : C, 0<K ∧ ∀ z, norm (T z)≤K*norm z := linear_bound T.toLinearMap

include em in
theorem little (T : Tangent n ≃ₗ[C] Tangent n) (p : 0<ε) :
    ∃ δ : C, 0<δ ∧ ∀ z, norm z≤δ → norm (T z)≤ε := by
  obtain ⟨K,h,k⟩ := bound T
  obtain ⟨d,l,e⟩ := divide_pos em h p
  exact ⟨d,l,fun z i => (k z).trans ((mul_le_mul_of_nonneg_left i h.le).trans_eq e)⟩

include em in
theorem adapt (a : OpenChart F O) (p : x₀∈F.region) :
    ∃ T R, Adaptation F x₀ T R := by
  obtain ⟨T,h⟩ := orthonormal em (F.product x₀)
  obtain ⟨e,q,k⟩ := a.open_range _ p
  obtain ⟨R,w,u⟩ := little em T q
  refine ⟨T,R,w,?_,h⟩
  intro z i
  apply k
  rw [shift,add_sub_cancel_left]
  exact u z i

include em in
theorem RegularFamily.transform {V : Type} {f : E → V → C} {w : V → C} {J : Set E}
    (a : RegularFamily J w f) (p : ∀ z, norm z≤R → shift x₀ T z∈J)
    (u : V → V) {M : C} (m : 0<M) (v : ∀ z, w (u z)≤M*w z) :
    ContinuousFamily R w (fun x t => f (shift x₀ T x) (u t)) := by
  intro x hx
  obtain ⟨⟨K,q,h⟩,b⟩ := a _ (p _ hx)
  constructor
  · refine ⟨_,CutScalars.product_positive em _ _ q m,?_⟩
    intro z
    exact (h _).trans ((mul_le_mul_of_nonneg_left (v z) q.le).trans_eq (by ring))
  intro ε e
  obtain ⟨l,t,j⟩ := divide_pos em m e
  obtain ⟨d,g,k⟩ := b l t
  obtain ⟨δ,r,s⟩ := little em T g
  refine ⟨δ,r,?_⟩
  intro y hy i z
  have b₀ : norm (shift x₀ T y-shift x₀ T x)≤d := by rw [shift_sub];exact s _ i
  exact (k _ (p _ hy) b₀ _).trans ((mul_le_mul_of_nonneg_left (v z) t.le).trans_eq
    (by rw [←j];ring))

theorem shift_line (x : E) (T : Tangent n ≃ₗ[C] Tangent n) (v a : E) (t : C) :
    shift x T (v+t • a)=shift x T v+t • T a := by
  rw [shift,shift,map_add,map_smul,_root_.add_assoc]

include em in
theorem Adaptation.field (a : Adaptation F x₀ T R)
    {D : E → E → E → E → C} {H : E → E → E → C} (q : SmoothTensor F D H) :
    ∃ G D H, Field (adapted F x₀ T R) G D H := by
  have m (x u : E) (i : norm x≤R) (j : norm (x+u)≤R) (t : C) (w : UnitTime t) :
      shift x₀ T x+t • T u∈F.region := by
    rw [←shift_line]
    apply a.inside
    rw [show x+t • u=blend x (x+u) t by unfold blend;module]
    exact norm_blend i j w.1 w.2
  obtain ⟨K,p,k⟩ := bound T
  have k₂ := CutScalars.product_positive em _ _ p p
  refine ⟨fun x v b => F.metric (shift x₀ T x) (T v) (T b),
    fun x u v b => D (shift x₀ T x) (T u) (T v) (T b),
    fun x u v => H (shift x₀ T x) (T u) (T v),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro v;rw [shift_zero,a.unit]
  · intro x v b w;rw [map_add,(F.product _).add]
  · intro x c v b;rw [map_smul,(F.product _).hom]
  · intro x v b;exact (F.product _).sym _ _
  · intro x v _;exact cutSqrt_mul_self (F.nn _ _)
  · intro x v _ h
    exact (F.product _).definite _ (fun e => h (T.injective (e.trans (map_zero T).symm)))
  · intro x v _;exact cutSqrt_nonnegative (F.nn _ _)
  · intro x u v i;rw [equ_neg,q.opposite _ (a.inside _ i)]
  · intro x u v b i j
    simp only [shift_line]
    exact q.first _ _ _ _ (m x u i j)
  · intro x u v i j
    simp only [shift_line]
    exact q.second _ _ _ (m x u i j)
  · apply q.d_cont.transform em a.inside (fun t => (T t.1,T t.2.1,T t.2.2))
      (CutScalars.product_positive em _ _ k₂ p)
    rintro ⟨u,v,b⟩
    have e := mul_le_mul_of_nonnegative (norm_nonnegative _) (norm_nonnegative _) (k u) (k v)
    exact (mul_le_mul_of_nonnegative (mul_nonneg (norm_nonnegative _) (norm_nonnegative _))
      (norm_nonnegative _) e (k b)).trans_eq (by dsimp;ring)
  apply q.h_cont.transform em a.inside (fun t => (T t.1,T t.2))
    (CutScalars.product_positive em _ _ k₂ k₂)
  rintro ⟨u,v⟩
  exact (mul_le_mul_of_nonnegative (normSq_nonnegative _) (normSq_nonnegative _)
    (norm_sq_le (k u)) (norm_sq_le (k v))).trans_eq (by dsimp;rw [←ns u,←ns v];ring)

end AtlasConstruction
end PhiMeans.ChoiceFree.PHI1.Hausdorff
