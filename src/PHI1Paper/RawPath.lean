module
public import PHI1Paper.RawChange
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

/-- Pointwise C¹ on the closed parameter interval. The derivative
is relative at each endpoint. No common modulus is assumed. -/
def COne (u v : C → E) :=
  ∀ t, UnitTime t → ∀ ε : C, 0<ε → ∃ δ : C, 0<δ ∧
    ∀ s, UnitTime s → cutDistanceData.dist s t≤δ →
      norm (u s-u t)≤ε ∧ norm (v s-v t)≤ε ∧
      norm (u s-u t-(s-t) • v t)≤cutDistanceData.dist s t*ε

theorem distance_abs (s t : C) : cutDistanceData.dist s t=cutAbs (s-t) := rfl

include em in
theorem COne.affine (a : COne u₀ v₀) (T : Tangent n ≃ₗ[C] Tangent n) (b : E) :
    COne (fun t => shift b T (u₀ t)) (fun t => T (v₀ t)) := by
  intro t ht ε pe
  obtain ⟨K,p,k⟩ := bound T
  obtain ⟨e,i,h⟩ := divide_pos em p pe
  obtain ⟨δ,q,d⟩ := a _ ht e i
  refine ⟨δ,q,?_⟩
  intro s hs st
  obtain ⟨x,y,z⟩ := d _ hs st
  rw [shift_sub,←equ_sub,←map_smul,←equ_sub]
  exact ⟨(k _).trans ((mul_le_mul_of_nonneg_left x p.le).trans_eq h),
    (k _).trans ((mul_le_mul_of_nonneg_left y p.le).trans_eq h),
    (k _).trans ((mul_le_mul_of_nonneg_left z p.le).trans_eq (by rw [←h];ring))⟩

include em in
theorem COne.inverse (a : COne u₀ v₀) (T : Tangent n ≃ₗ[C] Tangent n) (b : E) :
    COne (fun t => unshift b T (u₀ t)) (fun t => T.symm (v₀ t)) := by
  have h := a.affine em T.symm (-(T.symm b))
  have e : (fun t => shift (-(T.symm b)) T.symm (u₀ t))=(fun t => unshift b T (u₀ t)) := by
    funext t
    rw [shift,unshift,equ_sub,sub_eq_add_neg,_root_.add_comm]
  rw [e] at h
  exact h

include em in
theorem COne.of_arc (a : Arc u₀ v₀ R) : COne u₀ v₀ := by
  intro t ht ε p
  have o := (half_inside em p).1
  obtain ⟨r,k,b⟩ := a.2 _ _ o o
  refine ⟨_,positive_gap k,?_⟩
  intro s hs st
  rcases cut_le_total_of_em em t s with i|i
  · have e : cutDistanceData.dist s t=s-t := abs_nonneg_eq (sub_nonneg.mpr i)
    rw [e] at st ⊢
    obtain ⟨x,y,z⟩ := b _ _ ht.1 i hs.2 st
    have l := (half_inside em p).2.le
    exact ⟨x.trans l,y.trans l,z.trans (mul_le_mul_of_nonneg_left l (sub_nonneg.mpr i))⟩
  have e : cutDistanceData.dist s t=t-s := (cutDistanceData.symmetric s t).trans
    (abs_nonneg_eq (sub_nonneg.mpr i))
  rw [e] at st ⊢
  obtain ⟨x,y,z⟩ := b _ _ hs.1 i ht.2 st
  have l := (half_inside em p).2.le
  refine ⟨(dsym _ _).trans_le (x.trans l),(dsym _ _).trans_le (y.trans l),?_⟩
  rw [show u₀ s-u₀ t-(s-t) • v₀ t=
        -(u₀ t-u₀ s-(t-s) • v₀ s)+(t-s) • (v₀ t-v₀ s) by module]
  apply (norm_add_le _ _).trans
  rw [norm_neg,scaled_norm (sub_nonneg.mpr i)]
  exact (join z (mul_le_mul_of_nonneg_left y (sub_nonneg.mpr i))).trans_eq
    (by rw [←mul_add,cutHalf_mul_add_self])

/-- Original patch arcs and their finite concatenations. No radius,
ellipticity constant or normalized auxiliary chart enters this definition. -/
inductive Length (J : Set (LocalChart X n)) : X → X → C → Prop
  | constant (x : X) : Length J x x 0
  | arc {F : LocalChart X n} {u v : C → Tangent n} {l : C} :
      F∈J → (∀ t, UnitTime t → u t∈F.region) → COne u v →
      Darboux (fun t => F.speed (u t) (v t)) l → Length J (F.put (u 0)) (F.put (u 1)) l
  | chain {x y z : X} {l b : C} : Length J x y l → Length J y z b → Length J x z (l+b)

include em in
theorem forget (h : Piecewise (orthogonalCharts J) x y l) : Length J x y l := by
  induction h with
  | stop x => exact .constant x
  | append _ _ i j => exact .chain i j
  | @arc f R G u v b j w _ _ c d =>
    obtain ⟨F,i,x,T,r,k,rfl⟩ := j
    exact .arc i (fun t a => k.inside _ ((c.1 _ a.1 a.2).trans w))
      ((COne.of_arc em c).affine em T x) d

include em in
/-- Gluing a local two-sided speed estimate over a whole interval by
its supremum. Each radius is needed only at the supremum itself. -/
theorem local_to_global {i j : C} (p : 0≤ i) (a : i≤j) (u : j≤1)
    (h : ∀ t, i≤t → t≤j → ∃ δ : C, 0<δ ∧
      ∀ s, UnitTime s → cutDistanceData.dist s t≤δ →
        d.dist (γ t) (γ s)≤cutDistanceData.dist s t*l) :
    d.dist (γ i) (γ j)≤(j-i)*l := by
  let P (t : C) := i≤t ∧ t≤j ∧ d.dist (γ i) (γ t)≤(t-i)*l
  have init : P i := ⟨le_rfl,a,by rw [sub_self,zero_mul];exact ((d.eq_zero_iff _ _).mpr rfl).le⟩
  have e : ∃ s, (∀ t, P t → t≤s) ∧ ∀ k, (∀ t, P t → t≤k) → s≤k :=
    ⟨_,cutSupOfBoundedEM_spec em P ⟨_,init⟩ ⟨j,fun _ m => m.2.1⟩⟩
  obtain ⟨s,b,w⟩ := e
  have is₀ := b _ init
  have sj := w j (fun _ m => m.2.1)
  obtain ⟨δ,k,m⟩ := h s is₀ sj
  obtain ⟨t,r,ts⟩ := near_sup w em k
  have st := b _ r
  have e₀ : cutDistanceData.dist t s=s-t :=
    (cutDistanceData.symmetric t s).trans (abs_nonneg_eq (sub_nonneg.mpr st))
  have d₀ := m t ⟨p.trans r.1,r.2.1.trans u⟩ (e₀.le.trans ts)
  rw [e₀,d.symmetric] at d₀
  have last := (d.triangle (γ i) (γ t) (γ s)).trans ((join r.2.2 d₀).trans_eq
    (by ring : _=(s-i)*l))
  have step (v : C) (sv : s≤v) (vj : v≤j) (z : v-s≤δ) : P v := by
    have e₁ : cutDistanceData.dist v s=v-s := abs_nonneg_eq (sub_nonneg.mpr sv)
    have g := m v ⟨p.trans (is₀.trans sv),vj.trans u⟩ (e₁.le.trans z)
    rw [e₁] at g
    exact ⟨is₀.trans sv,vj,(d.triangle _ (γ s) _).trans ((join last g).trans_eq (by ring))⟩
  rcases cut_le_total_of_em em (j-s) δ with v|v
  · exact (step j sj le_rfl v).2.2
  have a₀ := step (s+δ) (le_add_of_nonneg_right k.le) (calc_le v (by ring))
    (by rw [add_sub_cancel_left])
  exact ((not_le_of_gt (lt_add_of_pos_right s k)) (b _ a₀)).elim

end AtlasConstruction
end PhiMeans.ChoiceFree.PHI1.Hausdorff
