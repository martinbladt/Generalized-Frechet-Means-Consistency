module
public import PHI1Paper.LocalContinuation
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

open CutEuclidean PHI1Paper.FiniteCoordinateCompactness
variable {n : ℕ} {p : X} {f : Tangent n → X}



def Moves (d : DistanceData C X) (p x : X) :=
  ∃ T : X ≃ X, (∀ a b, d.dist (T a) (T b)=d.dist a b) ∧ T p=x

def Homogeneous (d : DistanceData C X) := ∀ p x, Moves d p x

theorem inverse_iso (T : X ≃ X) (i : ∀ a b, d.dist (T a) (T b)=d.dist a b) :
    ∀ a b, d.dist (T.symm a) (T.symm b)=d.dist a b := by
  intro a b
  rw [←i,T.apply_symm_apply,T.apply_symm_apply]

include em in
theorem short_move (div : LocalSplitting d) (length : LengthConverse.Intrinsic d)
    (opp : LocalOpposites d) (sy : LocalReflections d)
    {R : C} (k : HasFiniteCutOpenSubcovers.{0,0} d {x | d.dist p x≤R})
    (small : d.dist p y≤R) : Moves d p y := by
  rcases em (p=y) with h|h
  · exact ⟨Equiv.refl _,fun _ _ => rfl,h⟩
  let s := cutHalf*d.dist p y
  have pos : 0<s := CutScalars.product_positive em _ _
    (positive_gap (natReciprocal_pos 1)) (positive_distance d h)
  have he : s+s=d.dist p y := cutHalf_mul_add_self _
  have bound : s≤d.dist p y := (le_add_of_nonneg_right pos.le).trans he.le
  obtain ⟨z,t,a⟩ := short_split em length k y s pos.le (bound.trans small) bound
  have w : s=d.dist z y := by
    suffices s+s=s+d.dist z y from add_left_cancel this
    exact he.trans ((show d.dist p y=_ from a).trans (by rw [t]))
  obtain ⟨S,r,i,l,pr,g⟩ := sy z
  have eq : d.dist z y=d.dist z p := w.symm.trans (t.symm.trans (d.symmetric p z))
  have b := short_reverse em div opp S i l pr g a.flip eq (pos.trans_eq w) k
    (t.trans_le (bound.trans small))
  exact ⟨S.symm,inverse_iso S i,by rw [←b,S.symm_apply_apply]⟩

include em in
theorem small_closed_ball (loc : LengthConverse.CompactAt d p) :
    ∃ r : Q, 0<r ∧ HasFiniteCutOpenSubcovers.{0,0} d {x | d.dist p x≤ofBase r} := by
  obtain ⟨K,k,r,pr,g⟩ := loc
  refine ⟨r,pr,k.closed_subset_of_em em g ?_⟩
  intro x _ no
  obtain ⟨s,ps,l⟩ := isCutOpenIn_compl_closedBall_of_em d em p r x trivial no
  exact ⟨s,ps,fun y _ => l y trivial⟩

include em in
theorem homogeneous_of_reflections (loc : ∀ z, LengthConverse.CompactAt d z)
    (length : LengthConverse.Intrinsic d) (opp : LocalOpposites d) (sy : LocalReflections d) :
    Homogeneous d := by
  intro p y
  obtain ⟨r,pr,k⟩ := small_closed_ball em (loc p)
  have q := positive_gap pr
  have near (x : X) (hx : d.dist p x≤ofBase r) : Moves d p x :=
    short_move em (compact_local_splits em loc length) length opp sy k hx
  obtain ⟨m,hm⟩ := steps (d.dist p y) pr
  induction m generalizing y with
  | zero =>
    rw [zero_nsmul] at hm
    exact near y (hm.trans q.le)
  | succ m ih =>
    rcases cut_le_total_of_em em (d.dist p y) (ofBase r) with g|g
    · exact near _ g
    obtain ⟨x,hx,t⟩ := short_split em length k y _ q.le le_rfl g
    obtain ⟨T,a,b⟩ := near x hx.le
    have le : d.dist p (T.symm y)≤m • ofBase r := by
      rw [←a p,T.apply_symm_apply,b]
      rw [show d.dist p y=_ from t,hx,succ_nsmul,_root_.add_comm (m • ofBase r)] at hm
      exact le_of_add_le_add_left hm
    obtain ⟨S,i,l⟩ := ih (T.symm y) le
    refine ⟨S.trans T,fun v w => (a (S v) (S w)).trans (i v w),?_⟩
    change T (S p)=y
    rw [l,T.apply_symm_apply]

theorem uniform_compact_balls (hom : Homogeneous d) {r : C}
    (k : HasFiniteCutOpenSubcovers.{0,0} d {u | d.dist p u≤r}) (x : X) :
    HasFiniteCutOpenSubcovers.{0,0} d {u | d.dist x u≤r} := by
  obtain ⟨T,i,e⟩ := hom p x
  have h : {u | d.dist x u≤r} = T '' {u | d.dist p u≤r} := by
    apply Set.ext
    intro y
    constructor
    · intro a
      refine ⟨T.symm y,?_,T.apply_symm_apply y⟩
      change d.dist p (T.symm y)≤r
      rw [←i,T.apply_symm_apply,e]
      exact a
    · rintro ⟨v,hv,rfl⟩
      change d.dist x (T v)≤r
      rw [←e,i]
      exact hv
  rw [h]
  apply PHI1Paper.FiniteCoordinateCompactness.HasFiniteCutOpenSubcovers.image k
  exact fun ε t => ⟨ε,t,fun v _ w _ a => (i v w).trans_le a⟩


end PhiMeans.ChoiceFree.PHI1.Hausdorff
