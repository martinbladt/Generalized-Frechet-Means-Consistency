module
public import PHI1Paper.CanonicalRay
public import PHI1Paper.HomogeneousProper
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


namespace Rinow
open CountableCharts SquareIndexing LengthConverse PHI1Paper.FiniteCoordinateCompactness
variable {U : ℕ → Set X} {p q : X} {R S : C}

def Compact (d : DistanceData C X) (p : X) (R : C) :=
  HasFiniteCutOpenSubcovers.{0,0} d {x | d.dist p x≤R}

def Bad (d : DistanceData C X) (p : X) (R : C) := 0≤R ∧ ¬Compact d p R

def rad (i : ℕ) := (positiveRationalAt i).val

theorem pos (i : ℕ) : 0<rad i := (positiveRationalAt i).property

def Fits (d : DistanceData C X) (p : X) (i : ℕ) :=
  Compact d p (ofBase (rad i + rad i))

include em in
theorem fit_near (loc : CompactAt d p) :
    ∃ r : Q, 0<r ∧ ∃ i, ∀ x, d.dist p x≤ofBase r → Fits d x i := by
  obtain ⟨r,hr,k⟩ := small_closed_ball em loc
  obtain ⟨s,a,b⟩ := UniformSimpleApproximation.exists_rational_half hr
  obtain ⟨t,c,e⟩ := UniformSimpleApproximation.exists_rational_half a
  obtain ⟨i,hi⟩ := positiveRationalAt_surjective ⟨t,c⟩
  refine ⟨s,a,i,fun x hx => compact_ball_subset em k ?_⟩
  intro y hy
  rw [rad,hi] at hy
  change d.dist x y≤ofBase (t+t) at hy
  rw [e] at hy
  rw [←b,ofBase_add]
  exact (d.triangle p x y).trans (BracketedReal.add_le_add hx hy)

theorem low (n : ℕ) : ∃ t : Q, 0<t ∧ ∀ j≤n, t≤rad j := by
  induction n with
  | zero =>
    exact ⟨rad 0,pos _,fun j h => le_of_eq (congrArg rad (Nat.eq_zero_of_le_zero h).symm)⟩
  | succ n ih =>
    obtain ⟨s,a,b⟩ := ih
    refine ⟨min s (rad (n+1)),lt_min a (pos _),fun j h => ?_⟩
    rcases Nat.eq_or_lt_of_le h with e|e
    · exact e.symm ▸ min_le_right _ _
    exact (min_le_left _ _).trans (b _ (Nat.le_of_lt_succ e))

/- If a large closed ball fails compactness, a shorter one fails
within three step lengths of its centre, at a uniquely nameable site. -/
include em in
theorem descend (l : Intrinsic d) (basis : Basis d U) (loc : ∀ x, CompactAt d x)
    (bad : Bad d p R) {r : Q} (pr : 0<r) (k : Compact d p (ofBase (r+r))) :
    ∃ x ∈ sites d U, d.dist p x ≤ ofBase (r+r)+ofBase r ∧ Bad d x (R-ofBase r) := by
  have bound : ofBase (r+r)≤R :=
    (cut_le_total_of_em em _ _).elim id (fun e => (bad.2
      (compact_ball_subset em k (fun _ h => h.trans e))).elim)
  have size : 0≤R-ofBase r := sub_nonneg.mpr
    ((ofBase_le_iff.mpr (le_add_of_nonneg_right pr.le)).trans bound)
  let I := {x : X // x∈sites d U ∧ d.dist p x≤ofBase (r+r)+ofBase r}
  obtain ⟨J,g⟩ := k I (fun z => cutRationalOpenBall d z.val r)
    (fun z => isCutOpenIn_cutRationalOpenBall _ _ _ _) (by
      intro y hy
      obtain ⟨s,a,e⟩ := UniformSimpleApproximation.exists_rational_half pr
      obtain ⟨x,b,c⟩ := dense_sites em basis loc y s a
      have u : s<r := (lt_add_of_pos_right _ a).trans_eq e
      exact ⟨⟨x,b,(d.triangle p y x).trans (BracketedReal.add_le_add hy
        (c.trans (ofBase_le_iff.mpr u.le)))⟩,s,u,(d.symmetric _ _).trans_le c⟩)
  rcases em (∃ x ∈ sites d U, d.dist p x ≤ ofBase (r+r)+ofBase r ∧ Bad d x (R-ofBase r)) with e|e
  · exact e
  apply False.elim
  apply bad.2
  let A (z : I) := {x | d.dist z.val x≤R-ofBase r}
  let B := {x | d.dist p x≤ofBase (r+r)}
  have cmp : HasFiniteCutOpenSubcovers.{0,0} d {x | ∃ E∈B::J.map A, x∈E} := by
    apply hasFiniteCutOpenSubcovers_list_union
    intro E hE
    rcases List.mem_cons.mp hE with rfl|u
    · exact k
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp u
    exact (em _).elim id (fun m => (e ⟨z.val,z.property.1,z.property.2,size,m⟩).elim)
  apply compact_ball_subset em cmp
  intro x hx
  rcases cut_le_total_of_em em (d.dist p x) (ofBase (r+r)) with a|a
  · exact ⟨B,List.mem_cons_self,a⟩
  obtain ⟨y,h,b⟩ := short_split em l k x _ (positive_gap (add_pos pr pr)).le le_rfl a
  obtain ⟨z,hz,s,t,w⟩ := g y h.le
  refine ⟨A z,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z,hz,rfl⟩),?_⟩
  change d.dist z.val x≤R-ofBase r
  apply le_sub_iff_add_le.mpr
  rw [show d.dist p x = _ from b,h,ofBase_add] at hx
  exact ((BracketedReal.add_le_add ((d.triangle _ y _).trans
    (BracketedReal.add_le_add (w.trans (ofBase_le_iff.mpr t.le)) le_rfl)) le_rfl).trans_eq
      (show ofBase r + d.dist y x + ofBase r=ofBase r+ofBase r+d.dist y x by ring)).trans hx

end Rinow

end PhiMeans.ChoiceFree.PHI1.Hausdorff
