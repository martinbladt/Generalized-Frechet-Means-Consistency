module
public import PHI1Paper.RawPath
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

variable {f g : C → C}

/-- One derivative at each parameter of an interval. -/
def Differentiates (f g : C → C) :=
  ∀ t, UnitTime t → ∀ ε : C, 0<ε → ∃ δ : C, 0<δ ∧
    ∀ s, UnitTime s → cutDistanceData.dist s t≤δ →
      cutAbs (f s-f t-g t*(s-t))≤ε*cutDistanceData.dist s t

def ContinuousScalar (g : C → C) :=
  ∀ t, UnitTime t → ∀ ε : C, 0<ε → ∃ δ : C, 0<δ ∧
    ∀ s, UnitTime s → cutDistanceData.dist s t≤δ → cutAbs (g t-g s)≤ε

theorem within_interval {x y z : C} (h : x≤z) (k : z≤y)
    (p : 0<δ) (a : cutDistanceData.dist t x≤δ) (b : cutDistanceData.dist t y≤δ) :
    cutDistanceData.dist t z≤δ := by
  have u := (cutDistanceData_dist_le_iff p.le).mp a
  have v := (cutDistanceData_dist_le_iff p.le).mp b
  exact (cutDistanceData_dist_le_iff p.le).mpr
    ⟨calc_le (join u.1 h) (by ring),calc_le (join v.2 k) (by ring)⟩

include em in
theorem strict_interval (h : Differentiates f g) (u : ContinuousScalar g) : StrictJet f g := by
  intro t ht ε p
  have b := half_inside em p
  obtain ⟨δ,q,k⟩ := u _ ht _ b.1
  let r (x) := f x-g t*x
  have m (x y : C) (hx : UnitTime x) (hy : UnitTime y) (i : x≤y)
      (dx : cutDistanceData.dist t x≤δ) (dy : cutDistanceData.dist t y≤δ) :
      cutDistanceData.dist (r x) (r y)≤(y-x)*ε := by
    apply local_to_global em hx.1 i hy.2
    intro z a c
    have hz : UnitTime z := ⟨hx.1.trans a,c.trans hy.2⟩
    have l := k z hz ((cutDistanceData.symmetric _ _).trans_le (within_interval a c q dx dy))
    obtain ⟨α,d,e⟩ := h z hz _ b.1
    refine ⟨α,d,?_⟩
    intro s hs j
    have v := (cutAbs_mul_le (g t-g z) (s-z)).trans
      (mul_le_mul_of_nonneg_right l (cutAbs_nonneg _))
    have A := e s hs j
    rw [cutDistanceData.symmetric,distance_abs,
      show r s-r z=(f s-f z-g z*(s-z))+ -((g t-g z)*(s-z)) by unfold r;ring]
    have B := (cutAbs_neg _).trans_le v
    apply (cutAbs_add_le _ _).trans
    exact (join A B).trans_eq (by rw [distance_abs,←add_mul,cutHalf_mul_add_self,mul_comm])
  refine ⟨δ,q,?_⟩
  intro x y hx hy a c
  refine ⟨(k _ hx ((cutDistanceData.symmetric _ _).trans_le a)).trans b.2.le,?_⟩
  rw [show f y-f x-g t*(y-x)=r y-r x by unfold r;ring,←distance_abs]
  rcases cut_le_total_of_em em x y with j|j
  · rw [cutDistanceData.symmetric,abs_nonneg_eq (sub_nonneg.mpr j),mul_comm]
    exact m x y hx hy j a c
  rw [←neg_sub,cutAbs_neg,abs_nonneg_eq (sub_nonneg.mpr j),mul_comm]
  exact m y x hy hx j c a

include em in
theorem along {V : Type} {U : Set E} {w : V → C} {G : E → V → C} (a : RegularFamily U w G)
    (x u : E) (t₀ : V) (i : 0≤w t₀) (l : ∀ t, UnitTime t → x+t • u∈U) :
    ContinuousScalar (fun t => G (x+t • u) t₀) := by
  intro t ht ε p
  obtain ⟨e,k,h⟩ := divide_pos em (add_pos_of_pos_of_nonneg CutAtomCompletion.one_positive i) p
  obtain ⟨δ,q,b⟩ := (a _ (l t ht)).2 e k
  obtain ⟨α,m,k₀⟩ := shrink_time em u q
  refine ⟨α,m,?_⟩
  intro s hs j
  have c : norm (x+s • u-(x+t • u))≤δ := by
    rw [add_sub_add_left_eq_sub,show s • u - t • u=(s-t) • u by module,norm_smul]
    exact k₀ _ j
  rw [←neg_sub,cutAbs_neg]
  exact (b _ (l s hs) c _).trans ((calc_le k.le (by ring) :
    e*w t₀≤(1+w t₀)*e).trans_eq h)

structure TwiceDifferentiable (F : LocalChart X n)
    (D : E → E → E → E → C) (H : E → E → E → C) : Prop where
  opposite : ∀ x∈F.region, ∀ a v, D x (-a) v v= -D x a v v
  first : ∀ x a v b, (∀ t, UnitTime t → x+t • a∈F.region) →
    Differentiates (fun t => F.metric (x+t • a) v b) (fun t => D (x+t • a) a v b)
  second : ∀ x a v, (∀ t, UnitTime t → x+t • a∈F.region) →
    Differentiates (fun t => D (x+t • a) a v v) (fun t => H (x+t • a) a v)
  d_cont : RegularFamily F.region (fun t : E × E × E => norm t.1*norm t.2.1*norm t.2.2)
    (fun x t => D x t.1 t.2.1 t.2.2)
  h_cont : RegularFamily F.region (fun t : E × E => normSq t.1*normSq t.2)
    (fun x t => H x t.1 t.2)

include em in
theorem TwiceDifferentiable.regular {D : E → E → E → E → C} {H : E → E → E → C}
    (a : TwiceDifferentiable F D H) : SmoothTensor F D H := by
  refine ⟨a.opposite,?_,?_,a.d_cont,a.h_cont⟩
  · intro x u v b h
    exact strict_interval em (a.first _ _ _ _ h) (along em a.d_cont _ _ (u,v,b)
      (mul_nonneg (mul_nonneg (norm_nonnegative _) (norm_nonnegative _)) (norm_nonnegative _)) h)
  intro x u v h
  exact strict_interval em (a.second _ _ _ h) (along em a.h_cont _ _ (u,v)
    (mul_nonneg (normSq_nonnegative _) (normSq_nonnegative _)) h)

end AtlasConstruction
end PhiMeans.ChoiceFree.PHI1.Hausdorff
