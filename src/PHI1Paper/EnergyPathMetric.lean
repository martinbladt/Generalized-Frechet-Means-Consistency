module
public import PHI1Paper.EnergyIntegral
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

variable {A : (C → X) → C → Prop} {O : Set X → Prop} {l ε : C}

theorem local_travel (a : Routes A) (b : SeparatedRoutes A) (m : Riemannian A n) (p : X) :
    ∃ ρ : C, 0<ρ ∧ ∀ x y, routeDist em a p x≤ρ → routeDist em a p y≤ρ →
      ∀ ε, 0<ε → ∃ c, Travel A n x y c ∧ c≤routeDist em a x y+ε := by
  obtain ⟨F,g,G,D,N,B,K,h,z,l,c⟩ := m p
  obtain ⟨R,V,r⟩ := radii em z.radius z.bound
  have f := fibres em z l r
  have u := to_rules em c r
  have k := inner_coordinates em a b f u
  rw [h] at k
  refine ⟨_,(half_inside em (half_inside em r.size).1).1,?_⟩
  intro x y hx hy ε pe
  obtain ⟨i,ex⟩ := k x hx
  obtain ⟨j,ey⟩ := k y hy
  have ub := (polygonal_metric em a b f u (g x) (g y) (i.trans (le_add_of_nonneg_right r.size.le))
    ((subnorm _ _).trans (join j i))).2
  rw [ex,ey] at ub
  rcases em (∃ c, Travel A n x y c ∧ c≤routeDist em a x y+ε) with v|v
  · exact v
  apply False.elim
  apply not_le_of_gt (lt_add_of_pos_right (routeDist em a x y) pe)
  apply ub
  intro t h
  have w := from_journey em f u h
  rw [ex,ey] at w
  rcases cut_le_total_of_em em (routeDist em a x y+ε) t with d|d
  · exact d
  exact (v ⟨t,w,d⟩).elim

include em in
theorem approximate_trip (a : Routes A) (b : SeparatedRoutes A) (m : Riemannian A n)
    (h : Trip A x y l) (pe : 0<ε) : ∃ t, Travel A n x y t ∧ t≤l+ε := by
  obtain ⟨γ,q,rfl,rfl⟩ := h
  let P (t : C) := 0≤t ∧ t≤1 ∧ ∃ k, Travel A n (γ 0) (γ t) k ∧ k≤t*(l+ε)
  have init : P 0 := ⟨le_rfl,one,0,.stop _,(zero_mul _).ge⟩
  have e : ∃ s, (∀ u, P u → u≤s) ∧ ∀ k, (∀ u, P u → u≤k) → s≤k :=
    ⟨_,cutSupOfBoundedEM_spec em P ⟨0,init⟩ ⟨1,fun _ m => m.2.1⟩⟩
  obtain ⟨s,ub,low⟩ := e
  have ps := ub _ init
  have s1 := low 1 (fun _ m => m.2.1)
  have hl := a.positive _ _ q
  obtain ⟨ρ,pr,h⟩ := local_travel em a b m (γ s)
  obtain ⟨δ,pd,z⟩ := divide_pos em (add_pos_of_pos_of_nonneg CutAtomCompletion.one_positive hl) pr
  have local_bound (u v : C) (pu : 0≤u) (uv : u≤v) (v1 : v≤1) (o : v-u≤δ) :
      routeDist em a (γ u) (γ v)≤ρ := by
    apply ((a.glb em _ _).2 _ (a.restrict _ _ q u v pu uv v1)).trans
    rw [←z]
    exact calc_le (join (mul_le_mul_of_nonneg_right o hl) pd.le) (by ring)
  have step (u v : C) (pu : P u) (uv : u≤v) (v1 : v≤1)
      (i : routeDist em a (γ s) (γ u)≤ρ) (j : routeDist em a (γ s) (γ v)≤ρ) : P v := by
    rcases em (u=v) with rfl|ne
    · exact pu
    have pos := sub_pos.mpr (lt_of_le_of_ne uv ne)
    obtain ⟨t,f,p⟩ := h _ _ i j _ (CutScalars.product_positive em _ _ pos pe)
    obtain ⟨c,g,k⟩ := pu.2.2
    have v₀ := (a.glb em _ _).2 _ (a.restrict _ _ q u v pu.1 uv v1)
    exact ⟨pu.1.trans uv,v1,_,.join g f,(join k (p.trans (join v₀ le_rfl))).trans_eq (by ring)⟩
  have small : routeDist em a (γ s) (γ s)≤ρ :=
    (((pathMetric em a b).eq_zero_iff _ _).mpr rfl).trans_le pr.le
  obtain ⟨u,pu,ku⟩ := near_sup low em pd
  have last := step u s pu (ub u pu) s1 (((pathMetric em a b).symmetric _ _).trans_le
    (local_bound u s pu.1 (ub u pu) s1 ku)) small
  have eq : s=1 := by
    rcases cut_le_total_of_em em (1-s) δ with j|j
    · exact BracketedReal.le_antisymm s1 (ub 1 (step s 1 last s1 le_rfl small
        (local_bound _ _ ps s1 le_rfl j)))
    have w : s+δ≤1 := calc_le j (by ring)
    have l₀ : s≤s+δ := le_add_of_nonneg_right pd.le
    have g₀ := step s (s+δ) last l₀ w small (local_bound _ _ ps l₀ w (by rw [add_sub_cancel_left]))
    exact ((not_le_of_gt (lt_add_of_pos_right s pd)) (ub _ g₀)).elim
  rw [eq] at last
  obtain ⟨r,t,k⟩ := last.2.2
  exact ⟨r,t,k.trans_eq (one_mul _)⟩

/-- A two-sided characterization of the infimum over piecewise
coordinate arcs, using upper integrals of the tensor speed. -/
def ByLength (d : DistanceData C X) (A : (C → X) → C → Prop) (n : ℕ) :=
  ∀ p q, (∀ t, Travel A n p q t → d.dist p q≤t) ∧
    (∀ ε : C, 0<ε → ∃ t, Travel A n p q t ∧ t≤d.dist p q+ε) ∧
    ∀ k, (∀ t, Travel A n p q t → k≤t) → k≤d.dist p q

theorem integral_metric (a : Routes A) (b : SeparatedRoutes A) (m : Riemannian A n) :
    ByLength (pathMetric em a b) A n := by
  intro p q
  have near (ε : C) (pe : 0<ε) :
      ∃ t, Travel A n p q t ∧ t≤routeDist em a p q+ε := by
    have k := (half_inside em pe).1
    obtain ⟨l,v,h⟩ := a.near em p q k
    obtain ⟨t,g,j⟩ := approximate_trip em a b m v k
    exact ⟨t,g,j.trans ((join h le_rfl).trans_eq (by rw [_root_.add_assoc,cutHalf_mul_add_self]))⟩
  refine ⟨fun _ t => Travel.lower em a b t,near,?_⟩
  intro k h
  apply BracketedReal.le_of_forall_le_add_ofBase
  intro q₀ pq
  obtain ⟨t,v,j⟩ := near _ (positive_gap pq)
  exact (h _ v).trans j

theorem riemannian_distance (s : Surface A n O) (a : Pieces A) (con : Connected O) :
    let d := intrinsicMetric em s a con
    ByLength d A n ∧ (∀ W, IsCutOpenIn d univ W ↔ Generated O W) :=
  ⟨integral_metric em (s.routes em a con) (s.separated em (s.routes em a con)) s.metric,
    topology em (s.routes em a con) s⟩

end Energy
end PhiMeans.ChoiceFree.PHI1.Hausdorff
