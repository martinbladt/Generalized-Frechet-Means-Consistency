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

open PHI1Paper.FiniteCoordinateCompactness
variable {f : Frame X n} {w : C → C}

/-- After changing coordinates at a single time, the speed and the
parametrized point are unchanged throughout the time domain. The norm
bounds are used only near the new centre. -/
def LocalExpression (J : Set (LocalChart X n)) (γ : C → X) (w : C → C) (t : C) :=
  ∃ f∈orthogonalCharts J, ∃ R G u v, 0<R ∧ 12*R≤f.radius ∧ Fibres G f.speed R ∧
    COne u v ∧ u t=0 ∧ (∀ s, f.put (u s)=γ s) ∧ ∀ s, f.speed (u s) (v s)=w s

include em in
theorem expression (a : Atlas J O) (j : F∈J) (h : COne u₀ v₀) (m : u₀ t∈F.region) :
    LocalExpression J (fun s => F.put (u₀ s)) (fun s => F.speed (u₀ s) (v₀ s)) t := by
  obtain ⟨T,B,k⟩ := adapt em (a.patch _ j) m
  let f := adapted F (u₀ t) T B
  have i : f∈orthogonalCharts J := ⟨F,j,_,_,_,k,rfl⟩
  obtain ⟨G,D,H,z⟩ := (a.normal em).tensor f i
  obtain ⟨K,e⟩ := z.regular em k.positive
  obtain ⟨R,V,r⟩ := radii em e.radius e.bound
  refine ⟨f,i,R,G,_,_,r.size,r.within,fibres em e (z.metric em) r,
    h.inverse em T (u₀ t),?_,?_,?_⟩
  · rw [unshift,sub_self,map_zero]
  · intro s
    change F.put (shift (u₀ t) T (unshift (u₀ t) T (u₀ s)))=_
    rw [shift_unshift]
  intro s
  change F.speed (shift (u₀ t) T (unshift (u₀ t) T (u₀ s))) (T (T.symm (v₀ s)))=_
  rw [shift_unshift,T.apply_symm_apply]

include em in
theorem COne.locations (h : COne u₀ v₀) (k : UnitTime t) (z : u₀ t=0)
    (p : 0<R) (q : 0<ε) (r : 0<δ) :
    ∃ l : C, 0<l ∧ ∀ s, UnitTime s → cutDistanceData.dist s t≤l →
      norm (u₀ s)≤12*R ∧ norm (u₀ s-u₀ t)≤δ ∧ norm (v₀ s-v₀ t)≤ε ∧
      norm (u₀ s-u₀ t-(s-t) • v₀ t)≤cutDistanceData.dist s t*ε := by
  obtain ⟨b,g,i,j,m⟩ := smaller em
    (CutScalars.product_positive em _ _ (pos (by decide : 0<12)) p) r q
  obtain ⟨l,f,c⟩ := h _ k b g
  refine ⟨l,f,?_⟩
  intro s hs d
  obtain ⟨a,u,e⟩ := c s hs d
  refine ⟨?_,a.trans j,u.trans m,e.trans (mul_le_mul_of_nonneg_left m
    (cutDistanceData.nonnegative _ _))⟩
  rw [z,sub_zero] at a
  exact a.trans i

include em in
theorem LocalExpression.cont (u : LocalExpression J γ w t) (k : UnitTime t) (p : 0<ε) :
    ∃ l : C, 0<l ∧ ∀ s, UnitTime s → cutDistanceData.dist s t≤l →
      w s≤w t+ε ∧ w t≤w s+ε := by
  obtain ⟨f,_,R,G,x,v,r,_,a,h,z,_,g⟩ := u
  let M := norm (v t)+1
  have m : 0<M := add_pos_of_nonneg_of_pos (norm_nonnegative _) CutAtomCompletion.one_positive
  obtain ⟨e,q,b⟩ := divide_pos em (add_pos_of_pos_of_nonneg m (natural 2)) p
  obtain ⟨δ,i,j⟩ := a.continuous e q
  obtain ⟨y,o,d,c,_⟩ := smaller em q CutAtomCompletion.one_positive q
  obtain ⟨l,b₀,L⟩ := h.locations em k z r o i
  refine ⟨l,b₀,?_⟩
  intro s hs st
  obtain ⟨e₁,e₂,e₃,_⟩ := L s hs st
  have t₀ : norm (x t)≤12*R := by
    rw [z,(norm_eq_zero_iff _).mpr rfl];exact mul_nonneg (natural 12) r.le
  have b₁ : norm (v s)≤M := by
    have eq := norm_add_le (v s-v t) (v t)
    rw [sub_add_cancel] at eq
    exact eq.trans ((join (e₃.trans c) le_rfl).trans_eq (_root_.add_comm _ _))
  rw [←g,←g]
  exact ⟨vary_speed a e₁ t₀ q.le b (le_add_of_nonneg_right one) j e₂ (e₃.trans d),
    vary_speed a t₀ e₁ q.le b b₁ j ((dsym _ _).trans_le e₂) ((dsym _ _).trans_le (e₃.trans d))⟩

include em in
theorem uniform_speed (a : ∀ t, UnitTime t → LocalExpression J γ w t) : UniformSpeed w := by
  intro ε p
  let b := cutHalf*ε
  have h := (half_inside em p).1
  let P := fun x y (_ : C) => UnitTime x → UnitTime y → w x≤w y+ε ∧ w y≤w x+ε
  have loc : ∀ t∈Icc (0:C) 1, Locally cutDistanceData P t := by
    intro t ht
    obtain ⟨l,r,c⟩ := (a _ ht).cont em ht h
    obtain ⟨d,i,k⟩ := CutScalars.positive_lower_of_pos em r
    refine ⟨d,1,i,CutAtomCompletion.one_positive,?_⟩
    intro x y u v hx hy
    obtain ⟨A,B⟩ := c x hx ((cutDistanceData.symmetric _ _).trans_le (u.trans (ofBase_le_of_lower k)))
    obtain ⟨D,E₁⟩ := c y hy ((cutDistanceData.symmetric _ _).trans_le (v.trans (ofBase_le_of_lower k)))
    have g (x y z : C) (p : x≤z+b) (q : z≤y+b) : x≤y+ε :=
      p.trans ((join q le_rfl).trans_eq (by rw [_root_.add_assoc];unfold b;rw [cutHalf_mul_add_self]))
    exact ⟨g _ _ _ A E₁,g _ _ _ D B⟩
  obtain ⟨d,_,q,_,l⟩ := uniform_local (hasFiniteCutOpenSubcovers_cutIcc25.{0} em one)
    (P:=P) (fun _ _ _ _ _ e => e) loc
  refine ⟨d,q,?_⟩
  intro x y i j k b
  have e : cutDistanceData.dist y x=y-x := abs_nonneg_eq (sub_nonneg.mpr j)
  have hx : UnitTime x := ⟨i,j.trans k⟩
  exact l _ hx y ((cutDistanceData.symmetric x y).trans_le (e.le.trans b)) hx ⟨i.trans j,k⟩

include em in
theorem arc_integral (a : Atlas J O) (j : F∈J) (b : ∀ t, UnitTime t → u₀ t∈F.region)
    (h : COne u₀ v₀) : ∃! l, Darboux (fun t => F.speed (u₀ t) (v₀ t)) l :=
  integrable_speed em (uniform_speed em (fun _ ht => expression em a j h (b _ ht)))

end AtlasConstruction
end PhiMeans.ChoiceFree.PHI1.Hausdorff
