module
public import PHI1Paper.EnergyRiemannian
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

variable {A A' : (C → X) → C → Prop} {T : X → X}

/-- It suffices to control images of coordinate segments. The source
and target route predicates can differ. -/
def Carries (A A' : (C → X) → C → Prop) (n : ℕ) (T : X → X) :=
  ∀ p, ∃ (F : Tangent n → X), ∃ g G D N B K,
    F 0=p ∧ Regular G D B K ∧ MetricNorm G N B ∧ Coordinates A F g N B ∧
    ∀ x y l, norm x≤B → norm y≤B → Leg N x y l → Trip A' (T (F x)) (T (F y)) l

theorem Carries.source (h : Carries A A' n T) : Riemannian A n := by
  intro p
  obtain ⟨F,g,G,D,N,B,K,i,j,k,c,_⟩ := h p
  exact ⟨F,g,G,D,N,B,K,i,j,k,c⟩

theorem Carries.locally (a : Routes A) (b : SeparatedRoutes A)
    (a' : Routes A') (b' : SeparatedRoutes A') (m : Carries A A' n T) (p : X) :
    ∃ ρ : C, 0<ρ ∧ ∀ x y, routeDist em a p x≤ρ → routeDist em a p y≤ρ →
      routeDist em a' (T x) (T y)≤routeDist em a x y := by
  obtain ⟨F,g,G,D,N,B,K,h,z,l,c,j⟩ := m p
  obtain ⟨R,V,r⟩ := radii em z.radius z.bound
  have f := fibres em z l r
  have u := to_rules em c r
  have k := inner_coordinates em a b f u
  rw [h] at k
  have bd (x y : E) (t : C) (q : Journey N R x y t) :
      routeDist em a' (T (F x)) (T (F y))≤t := by
    induction q with
    | stop x => exact ((pathMetric em a' b').eq_zero_iff _ _).mpr rfl |>.le
    | @via x y w i k h t q ih =>
      have py : norm y≤12*R := by
        cases q with
        | via v _ _ => exact v
        | stop _ v => exact v
      have p₀ := j x y i (h.trans r.within) (py.trans r.within) t
      exact ((pathMetric em a' b').triangle _ (T (F y)) _).trans (join ((a'.glb em _ _).2 _ p₀) ih)
  refine ⟨_,(half_inside em (half_inside em r.size).1).1,?_⟩
  intro x y hx hy
  obtain ⟨i,ex⟩ := k x hx
  obtain ⟨j,ey⟩ := k y hy
  have e := (polygonal_metric em a b f u (g x) (g y) (i.trans (le_add_of_nonneg_right r.size.le))
    ((subnorm _ _).trans (join j i))).2 _ (bd _ _)
  rw [ex,ey] at e
  exact e

theorem Carries.distance (a : Routes A) (b : SeparatedRoutes A)
    (a' : Routes A') (b' : SeparatedRoutes A') (m : Carries A A' n T) (x y : X) :
    routeDist em a' (T x) (T y)≤routeDist em a x y := by
  apply (a.glb em _ _).1
  rintro l ⟨γ,q,rfl,rfl⟩
  let P (t : C) := 0≤t ∧ t≤1 ∧ routeDist em a' (T (γ 0)) (T (γ t))≤t*l
  have init : P 0 := ⟨le_rfl,one,((pathMetric em a' b').eq_zero_iff _ _).mpr rfl
    |>.trans_le (zero_mul l).ge⟩
  have e : ∃ s, (∀ u, P u → u≤s) ∧ ∀ k, (∀ u, P u → u≤k) → s≤k :=
    ⟨_,cutSupOfBoundedEM_spec em P ⟨0,init⟩ ⟨1,fun _ m => m.2.1⟩⟩
  obtain ⟨s,ub,low⟩ := e
  have ps := ub _ init
  have s1 := low 1 (fun _ m => m.2.1)
  have hl := a.positive _ _ q
  obtain ⟨ρ,pr,h⟩ := Carries.locally em a b a' b' m (γ s)
  obtain ⟨δ,pd,z⟩ := divide_pos em (add_pos_of_pos_of_nonneg CutAtomCompletion.one_positive hl) pr
  have local_bound (u v : C) (pu : 0≤u) (uv : u≤v) (v1 : v≤1) (o : v-u≤δ) :
      routeDist em a (γ u) (γ v)≤ρ := by
    apply ((a.glb em _ _).2 _ (a.restrict _ _ q u v pu uv v1)).trans
    rw [←z]
    exact calc_le (join (mul_le_mul_of_nonneg_right o hl) pd.le) (by ring)
  have step (u v : C) (pu : P u) (uv : u≤v) (v1 : v≤1)
      (i : routeDist em a (γ s) (γ u)≤ρ) (j : routeDist em a (γ s) (γ v)≤ρ) : P v := by
    have k := (h _ _ i j).trans ((a.glb em _ _).2 _ (a.restrict _ _ q u v pu.1 uv v1))
    exact ⟨pu.1.trans uv,v1,((pathMetric em a' b').triangle _ (T (γ u)) _).trans
      ((join pu.2.2 k).trans_eq (by ring))⟩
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
  exact last.2.2.trans_eq (one_mul _)

def SameTensor (A A' : (C → X) → C → Prop) (n : ℕ) :=
  ∀ p, ∃ (F : Tangent n → X), ∃ g G D N B K,
    F 0=p ∧ Regular G D B K ∧ MetricNorm G N B ∧
    Coordinates A F g N B ∧ Coordinates A' F g N B

theorem canonical_distance (a : Routes A) (b : SeparatedRoutes A)
    (a' : Routes A') (b' : SeparatedRoutes A') (m : SameTensor A A' n) :
    routeDist em a = routeDist em a' := by
  have u : Carries A A' n id := by
    intro p
    obtain ⟨F,g,G,D,N,B,K,h,z,l,c,j⟩ := m p
    exact ⟨F,g,G,D,N,B,K,h,z,l,c,j.straight⟩
  have v : Carries A' A n id := by
    intro p
    obtain ⟨F,g,G,D,N,B,K,h,z,l,c,j⟩ := m p
    exact ⟨F,g,G,D,N,B,K,h,z,l,j,c.straight⟩
  funext x y
  exact BracketedReal.le_antisymm (Carries.distance em a' b' a b v x y)
    (Carries.distance em a b a' b' u x y)

end Energy
end PhiMeans.ChoiceFree.PHI1.Hausdorff
