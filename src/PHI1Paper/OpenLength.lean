module
public import PHI1Paper.OpenSpeed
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

variable {F B : LocalChart X n} {O : Set X → Prop}
  {S : X → X} {x₀ y₀ : Tangent n} {T U : Tangent n ≃ₗ[C] Tangent n} {R r₁ : C}

variable {J : Set (LocalChart X n)} {v z : Tangent n}

variable {u₀ v₀ : C → Tangent n} {G : Tangent n → Tangent n → Tangent n → C}
  {N : Tangent n → Tangent n → C} {γ : C → X}

variable {w : C → C} {F₁ : Frame X n}
  {D : DistanceData C X}

/-- A bound on the length of a straight segment in the adapted charts. -/
def LocalBound (d : DistanceData C X) (J : Set (LocalChart X n)) :=
  ∀ f∈orthogonalCharts J, ∀ x y l, norm x≤f.radius → norm y≤f.radius →
    Leg f.speed x y l → d.dist (f.put x) (f.put y)≤l

include em in
theorem LocalExpression.lip (u : LocalExpression J γ w t) (k : UnitTime t)
    (b : LocalBound d J) (j : w t≤l) (pe : 0<ε) :
    ∃ δ : C, 0<δ ∧ ∀ s, UnitTime s → cutDistanceData.dist s t≤δ →
      d.dist (γ t) (γ s)≤cutDistanceData.dist s t*(l+ε) := by
  obtain ⟨f,i,R,G,x,v,r,o,a,h,z,y,g⟩ := u
  have t₀ : norm (x t)≤12*R := by
    rw [z,(norm_eq_zero_iff _).mpr rfl]
    exact mul_nonneg (natural 12) r.le
  have hl := (a.nonneg (x t) (v t) t₀).trans ((g t).trans_le j)
  obtain ⟨e,q,c⟩ := divide_pos em (add_pos_of_pos_of_nonneg (pos (by decide : 0<2))
    (mul_nonneg (natural 2) hl)) pe
  obtain ⟨δ,pd,m⟩ := a.continuous e q
  obtain ⟨α,pα,u⟩ := h.locations em k z r q pd
  refine ⟨α,pα,?_⟩
  intro s hs st
  obtain ⟨s₀,d₀,_,e₀⟩ := u s hs st
  have eq : norm (x t-x t)≤δ := by rw [sub_self,(norm_eq_zero_iff _).mpr rfl];exact pd.le
  rw [←y,←y]
  rcases cut_le_total_of_em em t s with w|w
  · have E₀ : cutDistanceData.dist s t=s-t := abs_nonneg_eq (sub_nonneg.mpr w)
    rw [E₀] at e₀ ⊢
    exact b _ i _ _ _ (t₀.trans o) (s₀.trans o) (leg_of_speed a m q.le c t₀ s₀ t₀
      eq d₀ (sub_nonneg.mpr w) ((g t).trans_le j) e₀)
  have E₀ : cutDistanceData.dist s t=t-s := (cutDistanceData.symmetric _ _).trans
    (abs_nonneg_eq (sub_nonneg.mpr w))
  rw [E₀] at e₀ ⊢
  have e₁ : norm (x t-x s-(t-s) • v t)≤(t-s)*e := by
    rw [show x t-x s-(t-s) • v t= -(x s-x t-(s-t) • v t) by module,norm_neg]
    exact e₀
  rw [d.symmetric]
  exact b _ i _ _ _ (s₀.trans o) (t₀.trans o) (leg_of_speed a m q.le c s₀ t₀ t₀
    d₀ eq (sub_nonneg.mpr w) ((g t).trans_le j) e₁)

include em in
theorem upper_cost (b : LocalBound d J) (a : ∀ t, UnitTime t → LocalExpression J γ w t)
    (h : UpperSum w s t l) : d.dist (γ s) (γ t)≤l := by
  induction h with
  | add _ _ i j => exact (d.triangle _ _ _).trans (join i j)
  | @single x y k p q r m =>
    apply BracketedReal.le_of_forall_le_add_ofBase
    intro ε i
    have u := positive_gap i
    have z (t) (j : x≤t) (h : t≤y) :=
      (a t ⟨p.trans j,h.trans r⟩).lip em ⟨p.trans j,h.trans r⟩ b (m t j h) u
    have v := local_to_global em p q r z
    exact calc_le (join v (mul_le_mul_of_nonneg_right
      (calc_le (join r p) (by ring) : y-x≤1) u.le)) (by ring)

include em in
theorem Length.lower (h : Length J x y l) (a : Atlas J O) (b : LocalBound d J) :
    d.dist x y≤l := by
  induction h with
  | constant x => exact ((d.eq_zero_iff _ _).mpr rfl).le
  | chain _ _ i j => exact (d.triangle _ _ _).trans (join i j)
  | arc j k u f =>
    apply BracketedReal.le_of_forall_le_add_ofBase
    intro q p
    obtain ⟨l,w,v⟩ := f.2.2.1 _ (positive_gap p)
    exact (upper_cost em b (fun _ m => expression em a j u (k _ m)) w).trans v

/-- The usual infimum of integrated piecewise C¹ lengths in the
original atlas. No change of coordinates occurs in the definition. -/
def ByArcs (d : DistanceData C X) (J : Set (LocalChart X n)) :=
  ∀ x y, (∀ l, Length J x y l → d.dist x y≤l) ∧
    ∀ m, (∀ l, Length J x y l → m≤l) → m≤d.dist x y

theorem same_data (d D : DistanceData C X) (e : ∀ x y, d.dist x y=D.dist x y) : d=D := by
  cases d
  cases D
  have z := funext fun x => funext (e x)
  cases z
  rfl

theorem ByArcs.unique (h : ByArcs d J) (k : ByArcs D J) : d=D :=
  same_data d D fun x y => BracketedReal.le_antisymm ((k _ _).2 _ (h x y).1)
    ((h _ _).2 _ (k x y).1)

def Atlas.distance (a : Atlas J O) (spec : HasDescriptions X) (con : Energy.Connected O) :=
  CoordinateAtlas.distance em (a.normal em) spec con

theorem Atlas.local_bound (a : Atlas J O) (spec : HasDescriptions X) (con : Energy.Connected O) :
    LocalBound (a.distance em spec con) J := by
  have h := a.normal em
  have r := (h.surface em).routes em (h.operations em spec) con
  intro f j x y l i k v
  exact (r.glb em _ _).2 _ (straight (h.system em).norms j i k v)

theorem Atlas.by_arcs (a : Atlas J O) (spec : HasDescriptions X) (con : Energy.Connected O) :
    ByArcs (a.distance em spec con) J := by
  intro x y
  refine ⟨fun _ k => k.lower em a (a.local_bound em spec con),?_⟩
  intro m b
  have u := by_integrals em (a.normal em) spec con
  exact (u x y).2.2 m (fun l p => b _ (forget em p))

theorem Atlas.approximate (a : Atlas J O) (spec : HasDescriptions X) (con : Energy.Connected O)
    (x y : X) (p : 0<ε) :
    ∃ l, Length J x y l ∧ l≤(a.distance em spec con).dist x y+ε := by
  obtain ⟨_,w,h⟩ := ((by_integrals em (a.normal em) spec con) x y).2.1 ε p
  exact ⟨_,forget em w,h⟩

include em in
theorem compatible_distance {K : Set (LocalChart X n)} (a : Atlas J O) (b : Atlas K O)
    (u : Atlas (J ∪ K) O) (spec : HasDescriptions X) (con : Energy.Connected O)
    (h : ByArcs d J) (k : ByArcs D K) : d=D := by
  have sub {I : Set (LocalChart X n)} (w : I ⊆ J ∪ K) :
      orthogonalCharts I ⊆ orthogonalCharts (J ∪ K) := by
    rintro f ⟨F,j,p⟩
    exact ⟨F,w j,p⟩
  have e := enlargement em (a.normal em) (u.normal em) (sub Set.subset_union_left) spec con
  have g := enlargement em (b.normal em) (u.normal em) (sub Set.subset_union_right) spec con
  rw [h.unique (a.by_arcs em spec con),k.unique (b.by_arcs em spec con)]
  exact same_data _ _ (fun x y => congrFun (congrFun (e.trans g.symm) x) y)

end AtlasConstruction
end PhiMeans.ChoiceFree.PHI1.Hausdorff
