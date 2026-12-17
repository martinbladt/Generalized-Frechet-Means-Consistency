module
public import PHI1Paper.EnergyTopology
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

variable {A : (C → X) → C → Prop} {F : Tangent n → X} {g : X → Tangent n}
  {G : Tangent n → Tangent n → Tangent n → C} {N : Tangent n → Tangent n → C}
  {u₀ v₀ : C → Tangent n} {l : C}

/-- Finite upper Darboux sums. Each interval can use any pointwise
upper bound on speed. -/
inductive UpperSum (v : C → C) : C → C → C → Prop
  | single {s t b : C} : 0≤s → s≤t → t≤1 → (∀ u, s≤u → u≤t → v u≤b) →
      UpperSum v s t ((t-s)*b)
  | add {s t u b c : C} : UpperSum v s t b → UpperSum v t u c → UpperSum v s u (b+c)

def IntegralBound (v : C → C) (l : C) :=
  ∀ ε : C, 0<ε → ∃ z, UpperSum v 0 1 z ∧ z≤l+ε

/-- Uniform C¹ data on a compact parameter interval. -/
def Arc (u v : C → E) (R : C) :=
  (∀ t, 0≤t → t≤1 → norm (u t)≤12*R) ∧
  ∀ a b : C, 0<a → 0<b → ∃ δ : Q, 0<δ ∧
    ∀ s t : C, 0≤s → s≤t → t≤1 → t-s≤ofBase δ →
      norm (u t-u s)≤b ∧ norm (v t-v s)≤b ∧ norm ((u t-u s)-(t-s) • v s)≤(t-s)*a

/-- Piecewise C¹ travel measured by the upper integral of the
coordinate speed. Any finite number of changes of chart is allowed. -/
inductive Travel (A : (C → X) → C → Prop) (n : ℕ) : X → X → C → Prop
  | stop (p : X) : Travel A n p p 0
  | arc {F : Tangent n → X} {g : X → Tangent n} {G N R} {u v : C → Tangent n} {l} :
      Fibres G N R → Rules A F g N R → Arc u v R →
      IntegralBound (fun t => N (u t) (v t)) l → Travel A n (F (u 0)) (F (u 1)) l
  | join {x y z : X} {l k} : Travel A n x y l → Travel A n y z k → Travel A n x z (l+k)

theorem arc_cost (a : Routes A) (b : SeparatedRoutes A) (f : Fibres G N R)
    (r : Rules A F g N R) (q : Arc u₀ v₀ R) (ps : 0≤s) (st : s≤t) (t1 : t≤1)
    (h : ∀ z, s≤z → z≤t → N (u₀ z) (v₀ z)≤l) :
    routeDist em a (F (u₀ s)) (F (u₀ t))≤(t-s)*l := by
  have hl := (f.nonneg _ _ (q.1 s ps (st.trans t1))).trans (h _ le_rfl st)
  apply BracketedReal.le_of_forall_le_add_ofBase
  intro ε pe
  obtain ⟨e,he,z⟩ := divide_pos em (add_pos_of_pos_of_nonneg (pos (by decide : 0<2))
    (mul_nonneg (natural 2) hl)) (positive_gap pe)
  obtain ⟨w,pw,k⟩ := f.continuous e he
  obtain ⟨δ,pd,m⟩ := q.2 e w he pw
  let P := fun x : Icc s t => routeDist em a (F (u₀ s)) (F (u₀ x.val))≤(x.val-s)*(l+ofBase ε)
  have init : P ⟨s,le_rfl,st⟩ := by
    change routeDist em a (F (u₀ s)) (F (u₀ s))≤(s-s)*(l+ofBase ε)
    rw [sub_self,zero_mul]
    exact (((pathMetric em a b).eq_zero_iff _ _).mpr rfl).le
  have step (x y : Icc s t) (xy : x.val≤y.val) (yd : y.val-x.val≤ofBase δ) (p : P x) : P y := by
    have i := ps.trans x.property.1
    have j := y.property.2.trans t1
    have c := q.1 _ i (xy.trans j)
    have d := q.1 _ (i.trans xy) j
    obtain ⟨g,_,u⟩ := m _ _ i xy j yd
    have base : norm (u₀ x.val-u₀ x.val)≤w := by rw [sub_self,(norm_eq_zero_iff _).mpr rfl];exact pw.le
    have leg := leg_of_speed f k he.le z c d c base g (sub_nonneg.mpr xy)
      (h _ x.property.1 x.property.2) u
    have v := (a.glb em _ _).2 _ (r.straight _ _ _ c d leg)
    change routeDist em a (F (u₀ s)) (F (u₀ y.val))≤(y.val-s)*(l+ofBase ε)
    exact ((pathMetric em a b).triangle _ (F (u₀ x.val)) _).trans ((join p v).trans_eq (by ring))
  have out := cut_interval_induction_of_uniform_step (P:=P) st pd init step
  have l₁ : t-s≤1 := (sub_le_self _ ps).trans t1
  exact calc_le (join out (mul_le_mul_of_nonneg_right l₁ (positive_gap pe).le)) (by ring)

theorem sum_cost (a : Routes A) (b : SeparatedRoutes A) (f : Fibres G N R)
    (r : Rules A F g N R) (q : Arc u₀ v₀ R)
    (h : UpperSum (fun t => N (u₀ t) (v₀ t)) s t l) :
    routeDist em a (F (u₀ s)) (F (u₀ t))≤l := by
  induction h with
  | single i j k m => exact arc_cost em a b f r q i j k m
  | @add s t u _ _ _ _ p q => exact ((pathMetric em a b).triangle _ (F (u₀ t)) _).trans (join p q)

theorem Travel.lower (a : Routes A) (b : SeparatedRoutes A) (h : Travel A n x y l) :
    routeDist em a x y≤l := by
  induction h with
  | stop => exact (((pathMetric em a b).eq_zero_iff _ _).mpr rfl).le
  | arc f r q k =>
    apply BracketedReal.le_of_forall_le_add_ofBase
    intro ε pe
    obtain ⟨l,s,d⟩ := k _ (positive_gap pe)
    exact (sum_cost em a b f r q s).trans d
  | @join x y z _ _ _ _ p q => exact ((pathMetric em a b).triangle _ y _).trans (Energy.join p q)

include em in
theorem straight_arc {x y : E} (a : norm x≤12*R) (b : norm y≤12*R) :
    Arc (blend x y) (fun _ => y-x) R := by
  refine ⟨fun _ i j => norm_blend a b i j,?_⟩
  intro e w pe pw
  obtain ⟨d,pd,g⟩ := divide_pos em
    (add_pos_of_pos_of_nonneg CutAtomCompletion.one_positive (norm_nonnegative (y-x))) pw
  obtain ⟨δ,p,k⟩ := CutScalars.positive_lower_of_pos em pd
  refine ⟨δ,p,?_⟩
  intro s t _ st _ h
  have eq : blend x y t-blend x y s=(t-s) • (y-x) := by unfold blend;module
  have l := mul_le_mul_of_nonneg_right (h.trans (ofBase_le_of_lower k)) (norm_nonnegative (y-x))
  rw [eq,sub_self,sub_self,(norm_eq_zero_iff _).mpr rfl,scaled_norm (sub_nonneg.mpr st)]
  exact ⟨(show (t-s)*norm (y-x)≤(1+norm (y-x))*d from calc_le (join l pd.le) (by ring)).trans_eq g,
    pw.le,mul_nonneg (sub_nonneg.mpr st) pe.le⟩

include em in
theorem from_journey (f : Fibres G N R) (r : Rules A F g N R) {x y : E}
    (q : Journey N R x y l) : Travel A n (F x) (F y) l := by
  induction q with
  | stop => exact .stop _
  | @via x y z l b a h j ih =>
    have y₀ : norm y≤12*R := by
      cases j with
      | via k _ _ => exact k
      | stop _ k => exact k
    have k : IntegralBound (fun t => N (blend x y t) (y-x)) l := by
      intro ε p
      exact ⟨_,.single le_rfl one le_rfl h,(show (1-0)*l=l by ring).trans_le
        (le_add_of_nonneg_right p.le)⟩
    have t := Travel.arc f r (straight_arc em a y₀) k
    rw [blend0,blend1] at t
    exact .join t ih

end Energy
end PhiMeans.ChoiceFree.PHI1.Hausdorff
