module

public import PHI1Paper.TreeSourceCompactness
public import PHI1Paper.SourceEntryContinuity

@[expose] public section

/-! # Properness of the actual projective and conical tree metrics

A chord-metric ball controls every matrix entry, hence its total mass.
The already proved compact mass sublevels then give actual compact closed
balls on the unprojectivized source. Projective compactness gives the
corresponding result immediately on the normalized source.
-/
namespace PHI1Paper.TreeSourceProperness
open Set PhiMeans.ChoiceFree BracketedReal PHI1ACFree
open MaskAlgebra SourceCentering SourceConeMetric SourceEuclidean NormalizedCompletion
open PHI1ACFree.CompactAnalysis
open FiniteCutContinuity CutClosedConstraints TreeSourceCompactness SourceEntryContinuity
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance : IsOrderedRing C := CutScalars.orderedRing
private local instance (priority := 2500) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2500) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H

/-- The distance-to-anchor map has its actual one-Lipschitz scalar modulus. -/
theorem distance_scalarModulus {X : Type u} (d : DistanceData C X) (a : X) :
    ScalarModulus d (fun x => d.dist a x) := by
  intro ε hε
  refine ⟨ε,hε,fun x _ y _ hxy => ?_⟩
  apply (cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mpr
  refine ⟨?_,?_⟩
  · exact (d.triangle a y x).trans
      (BracketedReal.add_le_add le_rfl ((d.symmetric y x).trans_le hxy))
  · exact (d.triangle a x y).trans (BracketedReal.add_le_add le_rfl hxy)

/-- Closed balls are closed for the literal cut-distance topology. -/
theorem closed_ball_complement_open {X : Type u} (em : ∀ P : Prop, P ∨ ¬P)
    (d : DistanceData C X) (a : X) (R : C) :
    IsCutOpenIn d univ {x | d.dist a x≤R}ᶜ :=
  congr_closed d (fun _ => sub_nonpos) (nonpositive d em
    (scalar_modulus_of_metric d (scalar_sub (distance_scalarModulus d a) (scalar_const d R))))

theorem finSum_mono_explicit {m : ℕ} (f g : Fin m → C) (h : ∀ i,f i≤g i) :
    finSum f≤finSum g := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    exact BracketedReal.add_le_add (h 0)
      (ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ))

/-- A completely explicit mass bound for a source ball. -/
def ballMassBound {n : ℕ} (a : ConeTree n) (R : C) : C :=
  natInverse 2*matSum (fun i j => a.val i j+cutAbs R)

theorem mass_le_ballMassBound {n : ℕ} (a x : ConeTree n) (R : C)
    (hx : (treeDistanceData n).dist a x≤R) : mass x.val≤ballMassBound a R := by
  apply mul_le_mul_of_nonneg_left _ (natInverse_positive (by decide : 0<2)).le
  apply finSum_mono_explicit
  intro i
  apply finSum_mono_explicit
  intro j
  have h : x.val i j-a.val i j≤cutAbs R :=
    (le_cutAbs _).trans ((entry_difference_le_distance x a i j).trans
      (((treeDistanceData n).symmetric x a).trans_le (hx.trans (le_cutAbs R))))
  exact (sub_le_iff_le_add.mp h).trans_eq (_root_.add_comm _ _)

/-- Every closed ball of the actual unprojectivized tree space is compact. -/
theorem coneTree_closedBall_compact (em : ∀ P : Prop, P ∨ ¬P)
    (n : ℕ) (a : ConeTree n) (R : C) :
    HasFiniteCutOpenSubcovers.{0,0} (treeDistanceData n) {x | (treeDistanceData n).dist a x≤R} := by
  apply PHI1ACFree.CompactAnalysis.HasFiniteCutOpenSubcovers.closed_subset_of_em
    (coneTree_mass_sublevel_compact em n (ballMassBound a R)) em
  · intro x hx
    exact mass_le_ballMassBound a x R hx
  · intro x _ hx
    rcases closed_ball_complement_open em (treeDistanceData n) a R x trivial hx with
      ⟨r, hr, hball⟩
    exact ⟨r, hr, fun y _ hy => hball y trivial hy⟩

/-- Every closed ball of the normalized source is compact as well. -/
theorem projectiveTree_closedBall_compact (em : ∀ P : Prop, P ∨ ¬P)
    (n : ℕ) (a : ProjectiveTree n) (R : C) :
    HasFiniteCutOpenSubcovers.{0,0} (projectiveDistanceData n)
      {x | (projectiveDistanceData n).dist a x≤R} := by
  apply PHI1ACFree.CompactAnalysis.HasFiniteCutOpenSubcovers.closed_subset_of_em
    (projectiveTree_compact em n) em (fun _ _ => trivial)
  exact closed_ball_complement_open em (projectiveDistanceData n) a R

end PHI1Paper.TreeSourceProperness
