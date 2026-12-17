module
public import PHI1Paper.EnergySymmetry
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



namespace Energy
open CutEuclidean Track LocalFlow LengthConverse
set_option maxHeartbeats 4300000
set_option maxRecDepth 7200
variable {n : ℕ} {p q : X} {r s t u h L R V : C}
local notation "E" => Tangent n

open PHI1Paper.FiniteCoordinateCompactness
variable {A : (C → X) → C → Prop} {O : Set X → Prop}
  {F : Tangent n → X} {g : X → Tangent n} {B : C}
  {G : Tangent n → Tangent n → Tangent n → C} {N : Tangent n → Tangent n → C}

/-- A family of open sets can be the full topology or a base. -/
structure Surface (A : (C → X) → C → Prop) (n : ℕ) (O : Set X → Prop) : Prop where
  disjoint : ∀ x y, x≠y → ∃ U V, O U ∧ O V ∧ x∈U ∧ y∈V ∧ ∀ z, z∈U → z∈V → False
  paths : ∀ γ l, A γ l → ∀ U, O U → IsCutOpenIn cutDistanceData (Icc 0 1) (γ ⁻¹' U)
  charts : ∀ p, ∃ (F : Tangent n → X), ∃ g G D N B K,
    F 0=p ∧ Regular G D B K ∧ MetricNorm G N B ∧ Coordinates A F g N B ∧
    (∀ U, O U → IsCutOpenIn (euclid n) {x | norm x≤B} (F ⁻¹' U)) ∧
    ∀ δ : C, 0<δ → ∃ U, O U ∧ p∈U ∧ ∀ y∈U, ∃ v, norm v≤δ ∧ F v=y

theorem Surface.metric (s : Surface A n O) : Riemannian A n := by
  intro p
  obtain ⟨F,g,G,D,N,B,K,i,j,k,l,_⟩ := s.charts p
  exact ⟨F,g,G,D,N,B,K,i,j,k,l⟩

include em in
theorem retained (s : Surface A n O) (pr : 0<R) (rb : 12*R≤B)
    (con : ∀ U, O U → IsCutOpenIn (euclid n) {x | norm x≤B} (F ⁻¹' U))
    {γ : C → X} {l : C} (ag : A γ l) : Retained F γ R := by
  intro P t init t1 ub low active
  rcases em (∃ w, norm w≤11*R ∧ F w=γ t) with h|h
  · exact h
  let K := {v : E | (euclid n).dist 0 v≤11*R}
  have eq (v : E) : v∈K ↔ norm v≤11*R := by
    change (euclid n).dist 0 v≤11*R ↔ norm v≤11*R
    rw [(euclid n).symmetric,rad_eq]
  have comp : HasFiniteCutOpenSubcovers.{0,0} (euclid n) K :=
    tangent_compact em n 0 _ (mul_nonneg (natural 11) pr.le)
  let I := {i : Set X × Q // O i.1 ∧ 0<i.2 ∧
    ∀ u, 0≤u → u≤t → t-u≤ofBase i.2 → γ u∉i.1}
  let U := fun i : I => F ⁻¹' i.val.1
  have o (i : I) : IsCutOpenIn (euclid n) K (U i) := by
    have sub (x : E) (hx : x∈K) := ((eq _).mp hx).trans ((widen pr.le).trans rb)
    intro x hx a
    obtain ⟨r,p,k⟩ := con _ i.property.1 x (sub x hx) a
    exact ⟨r,p,fun y hy => k y (sub y hy)⟩
  have cover (x : E) (hx : x∈K) : ∃ i, x∈U i := by
    have ne : F x≠γ t := fun e => h ⟨x,(eq _).mp hx,e⟩
    obtain ⟨W,V,ow,ov,xw,tv,m⟩ := s.disjoint _ _ ne
    obtain ⟨r,p,k⟩ := s.paths _ _ ag _ ov t ⟨ub 0 init,t1⟩ tv
    have u : ∀ z, 0≤z → z≤t → t-z≤ofBase r → γ z∉W := by
      intro z pz zt e w
      apply m _ w
      apply k z ⟨pz,zt.trans t1⟩
      have v : cutDistanceData.dist t z=t-z := abs_nonneg_eq (sub_nonneg.mpr zt)
      rw [v]
      exact e
    exact ⟨⟨(W,r),ow,p,u⟩,xw⟩
  obtain ⟨J,k⟩ := comp I U o cover
  obtain ⟨r,p,b⟩ := exists_positive_rational_lowerBound_of_list
    (fun i : I => i.val.2) (fun i => i.property.2.1) J
  obtain ⟨u,pu,d⟩ := near_sup low em (positive_gap p)
  obtain ⟨hu,x,hx,ex⟩ := active _ pu
  obtain ⟨i,j,g⟩ := k x ((eq _).mpr hx)
  have v : F x∈i.val.1 := g
  rw [ex] at v
  exact (i.property.2.2 u hu (ub _ pu) (d.trans (ofBase_le_iff.mpr (b i j))) v).elim

include em in
theorem from_origin (a : Routes A) (f : Fibres G N R) (r : Rules A F g N R)
    {γ : C → X} {l : C} (ag : A γ l) (h : γ 0=F 0) (k : l≤4*R)
    (s : Retained F γ R) : F (g (γ 1))=γ 1 ∧ norm (g (γ 1))≤2*l := by
  have i : norm (0 : E)≤R+R := ((norm_eq_zero_iff _).mpr rfl).trans_le
    (BracketedReal.add_nonneg r.size.le r.size.le)
  have p := (half_inside em r.size).1
  refine ⟨(curve_cost em a s f r i ag h k p (cutHalf_mul_add_self _).le).1,?_⟩
  apply close_le em (pos (by decide : 0<2))
  intro q pq
  obtain ⟨e,pe,eh,eq,_⟩ := smaller em p (positive_gap pq) p
  have u := curve_cost em a s f r i ag h k pe ((join eh eh).trans_eq (cutHalf_mul_add_self _))
  have t := (budget_path f u.2).2
  rw [sub_zero] at t
  exact calc_le (join t (scale 2 eq)) (by ring)

include em in
theorem Surface.separated (a : Routes A) (s : Surface A n O) : SeparatedRoutes A := by
  intro x y ne
  obtain ⟨F,g,G,D,N,B,K,h,z,m,c,j,_⟩ := s.charts x
  obtain ⟨R,V,r⟩ := radii em z.radius z.bound
  have f := fibres em z m r
  have u := to_rules em c r
  have l : ∀ t, Trip A x y t → t≤4*R → F (g y)=y ∧ norm (g y)≤2*t := by
    rintro t ⟨γ,k,e,w⟩ ht
    have hd := from_origin em a f u k (e.trans h.symm) ht (retained em s r.size r.within j k)
    rw [w] at hd
    exact hd
  have p : 0<4*R := CutScalars.product_positive em _ _ (pos (by decide : 0<4)) r.size
  rcases em (Nearby A x y (4*R)) with ⟨t,v,b⟩|no
  · have i : 0<norm (g y) := lt_of_le_of_ne (norm_nonnegative _) (by
      intro e
      have d := (l _ v b).1
      rw [(norm_eq_zero_iff _).mp e.symm,h] at d
      exact ne d)
    obtain ⟨δ,pd,dr,dt,_⟩ := smaller em p (half_inside em i).1 p
    refine ⟨δ,pd,?_⟩
    intro k q
    rcases cut_le_total_of_em em k (4*R) with a₀|a₀
    · apply dt.trans
      have o := mul_le_mul_of_nonneg_left (l _ q a₀).2 cutHalf_nonnegative
      rw [two_mul,mul_add,cutHalf_mul_add_self] at o
      exact o
    exact dr.trans a₀
  refine ⟨_,p,?_⟩
  intro k q
  rcases cut_le_total_of_em em (4*R) k with v|v
  · exact v
  exact (no ⟨k,q,v⟩).elim

end Energy
end PhiMeans.ChoiceFree.PHI1.Hausdorff
