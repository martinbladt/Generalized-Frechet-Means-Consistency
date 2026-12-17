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

/-- A concrete test of the tensor and path assumptions, including
dimension zero. All affine motions with a speed budget are allowed. -/
def Lines (n : ℕ) (γ : C → Tangent n) (l : C) :=
  ∃ x v : Tangent n, norm v≤l ∧ ∀ t, γ t=x+t • v

theorem linear_trip {x y : E} {l : C} : Trip (Lines n) x y l ↔ norm (y-x)≤l := by
  constructor
  · rintro ⟨γ,⟨u,v,h,k⟩,rfl,rfl⟩
    rw [k,k,zeroScale,unitScale,_root_.add_zero,add_sub_cancel_left]
    exact h
  intro h
  exact ⟨fun t => x+t • (y-x),⟨x,y-x,h,fun _ => rfl⟩,by dsimp only;rw [zeroScale,_root_.add_zero],
    by dsimp only;rw [unitScale,add_sub_cancel]⟩

theorem linear_routes (n : ℕ) : Routes (Lines n) where
  positive := by rintro _ _ ⟨_,v,h,_⟩;exact (norm_nonnegative v).trans h
  connected x y := ⟨_,linear_trip.mpr le_rfl⟩
  constant x := linear_trip.mpr (by rw [sub_self,(norm_eq_zero_iff _).mpr rfl])
  back x y _ h := linear_trip.mpr ((dsym _ _).trans_le (linear_trip.mp h))
  append x y z _ _ a b := linear_trip.mpr ((shift x y z).trans
    ((join (linear_trip.mp b) (linear_trip.mp a)).trans_eq (_root_.add_comm _ _)))
  restrict := by
    rintro γ l ⟨x,v,h,k⟩ u w _ uw _
    apply linear_trip.mpr
    rw [k,k,show x+w • v-(x+u • v)=(w-u) • v by module,scaled_norm (sub_nonneg.mpr uw)]
    exact mul_le_mul_of_nonneg_left h (sub_nonneg.mpr uw)

theorem constant_derivative (k : C) :
    HasUniformCutDerivativeOnInterval (fun _ => k) (fun _ => 0) 0 1 := by
  intro ε pe
  refine ⟨ε,pe,?_⟩
  intro x y _ _ _ _
  rw [sub_self,zero_mul,sub_zero,(cutAbs_eq_zero_iff _).mpr rfl]
  exact mul_nonneg (positive_gap pe).le (cutDistanceData.nonnegative y x)

theorem flat_regular (n : ℕ) : Regular (fun _ : Tangent n => dot)
    (fun _ _ _ _ => 0) 1 1 := by
  have o := CutAtomCompletion.one_positive
  refine ⟨o,o,fun _ => rfl,fun _ v b => ⟨sqsum v b,sqdiff v b⟩,
    fun _ _ _ _ => (neg_zero).symm,?_,fun _ _ v b _ _ => constant_derivative (dot v b),?_⟩
  · intro x a v b _
    exact mul_nonneg (mul_nonneg (mul_nonneg one (norm_nonnegative a)) (norm_nonnegative v))
      (norm_nonnegative b)
  intro x a v _ _
  have h := mul_nonneg (mul_nonneg one (normSq_nonnegative a)) (normSq_nonnegative v)
  exact ⟨fun _ => 0,constant_derivative 0,fun _ _ _ => ⟨h,(neg_zero).trans_le h⟩⟩

theorem flat_norm (n : ℕ) : MetricNorm (fun _ : Tangent n => dot) (fun _ => norm) 1 :=
  ⟨fun _ v _ => norm_nonnegative v,fun _ v _ => norm_mul_self v,
    fun _ v _ _ p => scaled_norm p v,fun _ u v _ => norm_add_le u v⟩

include em in
theorem affine_chart {F g : E → E} (i : ∀ x,g (F x)=x) (j : ∀ x,F (g x)=x)
    (iso : ∀ x y,norm (F y-F x)=norm (y-x))
    (aff : ∀ x v, ∃ u, norm u=norm v ∧ ∀ t : C, g (x+t • v)=g x+t • u) :
    Coordinates (Lines n) F g (fun _ => norm) 1 := by
  refine ⟨fun _ _ => i _,fun x y b _ _ h => linear_trip.mpr ((iso _ _).trans_le (origin h)),?_⟩
  rintro γ l ⟨x,v,h,k⟩ t _ _ w _ e
  obtain ⟨u,hu,q⟩ := aff x v
  have hw : w=g x+t • u := by rw [←q,←k,←e,i]
  refine ⟨u,u,hu.trans_le h,hu.trans_le h,?_⟩
  intro ε pe
  obtain ⟨δ,pd,a⟩ := divide_pos em
    (add_pos_of_pos_of_nonneg CutAtomCompletion.one_positive (norm_nonnegative u)) pe
  refine ⟨δ,pd,?_⟩
  intro s _ _ b c
  have r : g (γ s)-w=(s-t) • u := by rw [k,q,hw];module
  have r' : w-g (γ s)=(t-s) • u := by rw [k,q,hw];module
  refine ⟨j _,?_,?_,?_⟩
  · rw [←a]
    rcases cut_le_total_of_em em s t with l|l
    · rw [dsym,r',scaled_norm (sub_nonneg.mpr l)]
      exact calc_le (join pd.le (mul_le_mul_of_nonneg_right c (norm_nonnegative u))) (by ring)
    rw [r,scaled_norm (sub_nonneg.mpr l)]
    exact calc_le (join pd.le (mul_le_mul_of_nonneg_right b (norm_nonnegative u))) (by ring)
  · intro d
    rw [r',sub_self,(norm_eq_zero_iff _).mpr rfl]
    exact mul_nonneg (sub_nonneg.mpr d) pe.le
  intro d
  rw [r,sub_self,(norm_eq_zero_iff _).mpr rfl]
  exact mul_nonneg (sub_nonneg.mpr d) pe.le

include em in
theorem translated_chart (p : E) :
    Coordinates (Lines n) (fun v => p+v) (fun x => x-p) (fun _ => norm) 1 :=
  affine_chart em (F:=fun v => p+v) (g:=fun x => x-p) (fun x => by abel) (fun x => by abel)
    (fun x y => by rw [add_sub_add_left_eq_sub])
    (fun _ v => ⟨v,rfl,fun _ => by abel⟩)

include em in
theorem flat_riemannian (n : ℕ) : Riemannian (Lines n) n :=
  fun p => ⟨fun v => p+v,fun x => x-p,_,_,_,_,_,_root_.add_zero p,flat_regular n,flat_norm n,translated_chart em p⟩

include em in
theorem flat_symmetries (n : ℕ) : TensorSymmetries (Lines n) n := by
  intro z
  let S : Tangent n → Tangent n := fun y => z+(z-y)
  have inv : ∀ x, S (S x)=x := by intro x;unfold S;abel
  have iso : ∀ x y, norm (S y-S x)=norm (y-x) := by
    intro x y
    rw [show S y-S x=x-y by unfold S;abel,dsym]
  refine ⟨S,inv,by unfold S;abel,?_,?_⟩
  · refine ⟨fun v => z+v,fun x => x-z,_,_,_,_,_,_root_.add_zero z,
      flat_regular n,flat_norm n,translated_chart em z,?_⟩
    intro ε pe
    refine ⟨1,CutAtomCompletion.one_positive,?_⟩
    intro x _
    change norm (S (z+x)-z+x)≤ε*norm x
    rw [show S (z+x)-z+x=0 by unfold S;abel,(norm_eq_zero_iff _).mpr rfl]
    exact mul_nonneg pe.le (norm_nonnegative x)
  intro p
  refine ⟨fun v => p+v,fun x => x-p,fun y => S y-p,_,_,_,_,_,_root_.add_zero p,
    flat_regular n,flat_norm n,translated_chart em p,?_⟩
  apply affine_chart em
  · intro x
    change S (S (p+x))-p=x
    rw [inv];abel
  · intro y
    change S (p+(S y-p))=y
    rw [add_sub_cancel,inv]
  · intro x y
    change norm (S (p+y)-S (p+x))=norm (y-x)
    rw [iso,add_sub_add_left_eq_sub]
  intro x v
  refine ⟨-v,norm_neg _,?_⟩
  intro t
  change S (x+t • v)-p=S x-p+t • (-v)
  rw [smul_neg]
  unfold S
  abel

theorem lines_separated (n : ℕ) : SeparatedRoutes (Lines n) := by
  intro x y ne
  exact ⟨_,positive_distance (euclid n) ne.symm,fun _ h => linear_trip.mp h⟩

theorem lines_distance (n : ℕ) :
    pathMetric em (linear_routes n) (lines_separated n)=euclid n := by
  have k (x y : Tangent n) : (pathMetric em (linear_routes n) (lines_separated n)).dist x y=(euclid n).dist x y := by
    change routeDist em (linear_routes n) x y=norm (x-y)
    rw [dsym x y]
    exact BracketedReal.le_antisymm (((linear_routes n).glb em x y).2 _ (linear_trip.mpr le_rfl))
      (((linear_routes n).glb em x y).1 _ (fun _ h => linear_trip.mp h))
  have eq := funext (fun x => funext (k x))
  generalize he : pathMetric em (linear_routes n) (lines_separated n)=d at *
  generalize hz : euclid n=e at *
  cases d
  cases e
  dsimp only at eq
  cases eq
  rfl

include em in
theorem flat_application (p : E) (c : C) :
    CenterConclusion (euclid n) p n c := by
  have h := Mass.center em p (all_swaps em (linear_routes n) (lines_separated n)
    (flat_symmetries em n).symmetric p) n c
  rw [lines_distance em] at h
  exact h

end Energy
end PhiMeans.ChoiceFree.PHI1.Hausdorff
