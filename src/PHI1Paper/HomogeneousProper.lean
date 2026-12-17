module
public import PHI1Paper.LocalHomogeneity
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



include em in
theorem compact_ball_subset {K : Set X} {R : C}
    (k : HasFiniteCutOpenSubcovers.{0,0} d K) (sub : ∀ x, d.dist p x≤R → x∈K) :
    HasFiniteCutOpenSubcovers.{0,0} d {x | d.dist p x≤R} := by
  refine k.closed_subset_of_em em sub ?_
  intro x _ no
  obtain ⟨s,hs,gap⟩ := exists_positive_cut_gap_of_not_le_of_em em no
  obtain ⟨t,ht,eq⟩ := UniformSimpleApproximation.exists_rational_half hs
  refine ⟨t,ht,fun y _ hxy hy => ?_⟩
  have v : d.dist p x≤d.dist p y+ofBase t := (d.triangle p y x).trans
    (BracketedReal.add_le_add le_rfl ((d.symmetric _ _).trans_le hxy))
  have g : R+ofBase (t+t) ≤ d.dist p x := by rw [eq]; exact gap
  exact cut_positive_gap_irrefl ht ((cut_halfGap_transfer g v).trans hy)

include em in
theorem enlarge_ball (length : LengthConverse.Intrinsic d)
    {t : Q} (pt : 0<t)
    (small : ∀ z, HasFiniteCutOpenSubcovers.{0,0} d {x | d.dist z x≤ofBase (t+t)})
    {R : C} (pr : 0≤R) (k : HasFiniteCutOpenSubcovers.{0,0} d {x | d.dist p x≤R}) :
    HasFiniteCutOpenSubcovers.{0,0} d {x | d.dist p x≤R+ofBase t} := by
  obtain ⟨J,g⟩ := k X (fun z => cutRationalOpenBall d z t)
    (fun z => isCutOpenIn_cutRationalOpenBall _ _ _ _)
    (fun x _ => ⟨x,0,pt,((d.eq_zero_iff x x).mpr rfl).le⟩)
  let A (z : X) := {x | d.dist z x≤ofBase (t+t)}
  have cmp : HasFiniteCutOpenSubcovers.{0,0} d {x | ∃ E∈J.map A, x∈E} := by
    apply hasFiniteCutOpenSubcovers_list_union
    intro E hE
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hE
    exact small z
  apply compact_ball_subset em cmp
  intro x hx
  have near : ∃ y, d.dist p y≤R ∧ d.dist y x≤ofBase t := by
    rcases cut_le_total_of_em em (d.dist p x) R with h|h
    · exact ⟨x,h,((d.eq_zero_iff _ _).mpr rfl).trans_le (positive_gap pt).le⟩
    obtain ⟨y,e,b⟩ := short_split em length k x R pr le_rfl h
    rw [show d.dist p x=_ from b,e] at hx
    exact ⟨y,e.le,le_of_add_le_add_left hx⟩
  obtain ⟨y,hy,vy⟩ := near
  obtain ⟨z,hz,r,hr,w⟩ := g y hy
  refine ⟨A z,List.mem_map.mpr ⟨z,hz,rfl⟩,?_⟩
  change d.dist z x≤ofBase (t+t)
  rw [ofBase_add]
  exact (d.triangle _ y _).trans (BracketedReal.add_le_add (w.trans (ofBase_le_iff.mpr hr.le)) vy)

include em in
theorem homogeneous_proper (length : LengthConverse.Intrinsic d)
    (loc : LengthConverse.CompactAt d p) (h : Homogeneous d) : BallCompact d := by
  obtain ⟨r,pr,k⟩ := small_closed_ball em loc
  obtain ⟨t,pt,eq⟩ := UniformSimpleApproximation.exists_rational_half pr
  rw [←eq] at k
  have small := uniform_compact_balls h k
  intro x R _
  obtain ⟨n,hn⟩ := steps R pt
  have all (j : ℕ) : 0≤j • ofBase t ∧
      HasFiniteCutOpenSubcovers.{0,0} d {y | d.dist x y≤j • ofBase t} := by
    induction j with
    | zero =>
      rw [zero_nsmul]
      exact ⟨le_rfl,compact_ball_subset em (small x)
        (fun _ e => e.trans (positive_gap (add_pos pt pt)).le)⟩
    | succ j ih =>
      rw [succ_nsmul]
      exact ⟨BracketedReal.add_nonneg ih.1 (positive_gap pt).le,
        enlarge_ball em length pt small ih.1 ih.2⟩
  exact compact_ball_subset em (all n).2 (fun _ hx => hx.trans hn)

include em in
theorem reflections_proper (loc : ∀ z, LengthConverse.CompactAt d z)
    (length : LengthConverse.Intrinsic d) (opp : LocalOpposites d) (sy : LocalReflections d) :
    BallCompact d :=
  fun x => homogeneous_proper em length (loc x) (homogeneous_of_reflections em loc length opp sy) x

include em in
theorem reflection_swaps (loc : ∀ z, LengthConverse.CompactAt d z)
    (length : LengthConverse.Intrinsic d) (opp : LocalOpposites d) (sy : LocalReflections d)
    (ne : y≠p) : Nonempty (CutMetricSwap d p y) :=
  swap_of_local em (reflections_proper em loc length opp sy) length opp sy p y ne


end PhiMeans.ChoiceFree.PHI1.Hausdorff
