module
public import PHI1Paper.AtlasLegs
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




namespace CoordinateAtlas
open Energy CutEuclidean Track LocalFlow LengthConverse
set_option maxHeartbeats 4900000
set_option maxRecDepth 8200
variable {n : ℕ} {p q : X} {r s t u h l k δ σ τ ε : C}
local notation "E" => Tangent n

open PHI1Paper.FiniteCoordinateCompactness

/-- Continuous strict differentiation on a closed unit interval.
There is no uniform radius supplied over the interval. -/
def StrictJet (f g : C → C) :=
  ∀ t, UnitTime t → ∀ ε : C, 0<ε → ∃ δ : C, 0<δ ∧
    ∀ x y, UnitTime x → UnitTime y → cutDistanceData.dist t x≤δ → cutDistanceData.dist t y≤δ →
      cutAbs (g t-g x)≤ε ∧ cutAbs (f y-f x-g t*(y-x))≤ε*cutAbs (y-x)

include em in
theorem StrictJet.uniform {f g : C → C} (j : StrictJet f g) :
    HasUniformCutDerivativeOnInterval f g 0 1 := by
  intro ε pe
  let k := cutHalf*(ofBase ε:C)
  have pk : 0<k := (half_inside em (positive_gap pe)).1
  let P := fun x y (_ : C) => UnitTime x → UnitTime y →
    cutAbs (f y-f x-g x*(y-x))≤(ofBase ε:C)*cutAbs (y-x)
  have loc : ∀ t∈Icc (0:C) 1, Locally cutDistanceData P t := by
    intro t ht
    obtain ⟨δ,d,h⟩ := j t ht k pk
    obtain ⟨q,pq,b⟩ := CutScalars.positive_lower_of_pos em d
    refine ⟨q,1,pq,CutAtomCompletion.one_positive,?_⟩
    intro x y a b₀ ux uy
    obtain ⟨i,u⟩ := h x y ux uy (a.trans (ofBase_le_of_lower b)) (b₀.trans (ofBase_le_of_lower b))
    have v := (cutAbs_mul_le (g t-g x) (y-x)).trans (mul_le_mul_of_nonneg_right i (cutAbs_nonneg _))
    rw [show f y-f x-g x*(y-x)=f y-f x-g t*(y-x)+(g t-g x)*(y-x) by ring]
    exact (cutAbs_add_le _ _).trans ((join u v).trans_eq (by rw [←add_mul];unfold k;rw [cutHalf_mul_add_self]))
  obtain ⟨r,_,pr,_,h⟩ := uniform_local (hasFiniteCutOpenSubcovers_cutIcc25.{0} em one)
    (P:=P) (fun _ _ _ _ _ e => e) loc
  refine ⟨r,pr,?_⟩
  intro x y px xy y1 d
  have a : UnitTime x := ⟨px,xy.trans y1⟩
  exact h x a y (((cutDistanceData.symmetric x y)).trans_le d) a ⟨px.trans xy,y1⟩

/-- Boundedness at a point and continuity in the operator norm. The
weight is the product of the norms of the arguments to a tensor. -/
def ContinuousFamily {T : Type} (B : C) (w : T → C) (F : E → T → C) :=
  ∀ x, norm x≤B →
    (∃ K : C, 0<K ∧ ∀ v, cutAbs (F x v)≤K*w v) ∧
    ∀ ε : C, 0<ε → ∃ δ : C, 0<δ ∧
      ∀ y, norm y≤B → norm (y-x)≤δ → ∀ v, cutAbs (F y v-F x v)≤ε*w v

include em in
theorem ContinuousFamily.cap {T : Type} {w : T → C} {F : E → T → C} {B : C}
    (f : ContinuousFamily B w F) (p : 0<B) (i : ∀ v, 0≤w v) :
    ∃ K : C, 0<K ∧ ∀ x, norm x≤B → ∀ v, cutAbs (F x v)≤K*w v := by
  let P := fun x (_ : E) (K : C) => norm x≤B → ∀ v, cutAbs (F x v)≤K*w v
  have mono : ∀ x y l m, l≤m → P x y l → P x y m := by
    intro x y l m e a h v
    exact (a h v).trans (mul_le_mul_of_nonneg_right e (i v))
  have eq (x : E) : (euclid n).dist 0 x=norm x := by rw [(euclid n).symmetric,rad_eq]
  have loc : ∀ x∈{x | (euclid n).dist 0 x≤B}, Locally (euclid n) P x := by
    intro x hx
    have u := f x ((eq x).symm.trans_le hx)
    obtain ⟨K,k,h⟩ := u.1
    obtain ⟨δ,q,g⟩ := u.2 1 CutAtomCompletion.one_positive
    obtain ⟨r,pr,b⟩ := CutScalars.positive_lower_of_pos em q
    refine ⟨r,1+K,pr,add_pos_of_pos_of_nonneg CutAtomCompletion.one_positive k.le,?_⟩
    intro y _ e _ py v
    have d := g y py (((euclid n).symmetric y x).trans_le (e.trans (ofBase_le_of_lower b))) v
    rw [show F y v=F y v-F x v+F x v by abel]
    exact (cutAbs_add_le _ _).trans ((join d (h v)).trans_eq (add_mul _ _ _).symm)
  obtain ⟨r,K,pr,k,b⟩ := uniform_local (tangent_compact em n 0 B p.le) mono loc
  exact ⟨K,k,fun x h => b x ((eq x).trans_le h) x
    ((((euclid n).eq_zero_iff x x).mpr rfl).trans_le (positive_gap pr).le) h⟩

/-- A metric written in coordinates orthonormal at the centre. The
fields D and H are first and repeated second directional derivatives.
The pairing G is symmetric and bilinear. -/
structure Field (f : Frame X n) (G : E → E → E → C)
    (D : E → E → E → E → C) (H : E → E → E → C) : Prop where
  centre : ∀ v, G 0 v v=normSq v
  add : ∀ x v w b, G x (v+w) b=G x v b+G x w b
  hom : ∀ x (c : C) v b, G x (c • v) b=c*G x v b
  symm : ∀ x v w, G x v w=G x w v
  square : ∀ x v, norm x≤f.radius → f.speed x v*f.speed x v=G x v v
  positive : ∀ x v, norm x≤f.radius → v≠0 → 0<G x v v
  nonnegative : ∀ x v, norm x≤f.radius → 0≤f.speed x v
  opposite : ∀ x a v, norm x≤f.radius → D x (-a) v v= -D x a v v
  first : ∀ x a v b, norm x≤f.radius → norm (x+a)≤f.radius →
    StrictJet (fun t => G (x+t • a) v b) (fun t => D (x+t • a) a v b)
  second : ∀ x a v, norm x≤f.radius → norm (x+a)≤f.radius →
    StrictJet (fun t => D (x+t • a) a v v) (fun t => H (x+t • a) a v)
  d_cont : ContinuousFamily f.radius (fun t : E × E × E => norm t.1*norm t.2.1*norm t.2.2)
    (fun x t => D x t.1 t.2.1 t.2.2)
  h_cont : ContinuousFamily f.radius (fun t : E × E => normSq t.1*normSq t.2)
    (fun x t => H x t.1 t.2)

end CoordinateAtlas
end PhiMeans.ChoiceFree.PHI1.Hausdorff
