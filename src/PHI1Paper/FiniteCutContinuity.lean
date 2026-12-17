module

public import PHI1Paper.FiniteCoordinateCompactness
public import PHI1ACFree.MaskAlgebra

@[expose] public section

/-! # Finite scalar and coordinate continuity operations

Every modulus is the literal rational epsilon/delta statement for the
native cut metrics. Finite sums and lattice maxima preserve such moduli;
coordinatewise assembly gives an actual continuous finite-coordinate map.
-/
namespace PHI1Paper.FiniteCutContinuity

open PhiMeans.ChoiceFree PhiMeans.ChoiceFree.CutEuclidean
open PHI1ACFree.CompactAnalysis PHI1ACFree.MaskAlgebra
open FiniteCoordinateCompactness Set BracketedReal

universe u v w
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := PHI1ACFree.CutScalars.orderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

variable {X : Type u} {Y : Type v} {Z : Type w}
variable {d : DistanceData C X}

abbrev ScalarModulus (d : DistanceData C X) (f : X → C) : Prop :=
  MetricModulus d cutDistanceData univ f

theorem scalar_const (d : DistanceData C X) (c : C) : ScalarModulus d (fun _ => c) := by
  intro ε hε
  refine ⟨ε,hε,fun _ _ _ _ _ => ?_⟩
  rw [(cutDistanceData.eq_zero_iff c c).mpr rfl]
  exact ofBase_le_iff.mpr hε.le

theorem scalar_add {f g : X → C} (hf : ScalarModulus d f) (hg : ScalarModulus d g) :
    ScalarModulus d (fun x => f x+g x) := by
  intro ε hε
  obtain ⟨η,hη,hηη⟩ := exists_rational_half hε
  obtain ⟨δf,hδf,hf'⟩ := hf η hη
  obtain ⟨δg,hδg,hg'⟩ := hg η hη
  refine ⟨min δf δg,lt_min hδf hδg,fun x _ y _ hxy => ?_⟩
  have hfxy := hf' x trivial y trivial (hxy.trans (ofBase_le_iff.mpr (min_le_left _ _)))
  have hgxy := hg' x trivial y trivial (hxy.trans (ofBase_le_iff.mpr (min_le_right _ _)))
  change cutAbs ((f x+g x)-(f y+g y)) ≤ q ε
  calc
    _ = cutAbs ((f x-f y)+(g x-g y)) := congrArg cutAbs (by ring)
    _ ≤ cutAbs (f x-f y)+cutAbs (g x-g y) := cutAbs_add_le _ _
    _ ≤ q η+q η := BracketedReal.add_le_add hfxy hgxy
    _ = q ε := by rw [← ofBase_add,hηη]

theorem scalar_neg {f : X → C} (hf : ScalarModulus d f) :
    ScalarModulus d (fun x => -f x) := by
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := hf ε hε
  refine ⟨δ,hδ,fun x hx y hy hxy => ?_⟩
  change cutAbs ((-f x)-(-f y)) ≤ q ε
  rw [show (-f x)-(-f y)= -(f x-f y) by ring,cutAbs_neg]
  exact hh x hx y hy hxy

theorem scalar_sub {f g : X → C} (hf : ScalarModulus d f) (hg : ScalarModulus d g) :
    ScalarModulus d (fun x => f x-g x) := scalar_add hf (scalar_neg hg)

theorem scalar_mul_const (c : C) {f : X → C} (hf : ScalarModulus d f) :
    ScalarModulus d (fun x => c*f x) := by
  intro ε hε
  obtain ⟨η,hη,hc⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance c hε
  obtain ⟨δ,hδ,hh⟩ := hf η hη
  refine ⟨δ,hδ,fun x hx y hy hxy => ?_⟩
  change cutAbs (c*f x-c*f y) ≤ q ε
  rw [← mul_sub]
  exact (cutAbs_mul_le c (f x-f y)).trans
    ((mul_le_mul_of_nonneg_left (hh x hx y hy hxy) (cutAbs_nonneg c)).trans hc)

theorem scalar_sup {f g : X → C} (hf : ScalarModulus d f) (hg : ScalarModulus d g) :
    ScalarModulus d (fun x => f x ⊔ g x) := by
  intro ε hε
  obtain ⟨δf,hδf,hf'⟩ := hf ε hε
  obtain ⟨δg,hδg,hg'⟩ := hg ε hε
  refine ⟨min δf δg,lt_min hδf hδg,fun x _ y _ hxy => ?_⟩
  have he : 0 ≤ q ε := ofBase_le_iff.mpr hε.le
  have hfxy := (cutDistanceData_dist_le_iff he).mp
    (hf' x trivial y trivial (hxy.trans (ofBase_le_iff.mpr (min_le_left _ _))))
  have hgxy := (cutDistanceData_dist_le_iff he).mp
    (hg' x trivial y trivial (hxy.trans (ofBase_le_iff.mpr (min_le_right _ _))))
  apply (cutDistanceData_dist_le_iff he).mpr
  exact ⟨sup_le (hfxy.1.trans (BracketedReal.add_le_add le_sup_left le_rfl))
      (hgxy.1.trans (BracketedReal.add_le_add le_sup_right le_rfl)),
    sup_le (hfxy.2.trans (BracketedReal.add_le_add le_sup_left le_rfl))
      (hgxy.2.trans (BracketedReal.add_le_add le_sup_right le_rfl))⟩

theorem scalar_finSum {m : ℕ} (f : Fin m → X → C)
    (hf : ∀ i, ScalarModulus d (f i)) :
    ScalarModulus d (fun x => finSum (fun i => f i x)) := by
  induction m with
  | zero => exact scalar_const d 0
  | succ m ih => exact scalar_add (hf 0) (ih (fun i => f i.succ) (fun i => hf i.succ))

theorem coordinate_projection (n : ℕ) (i : Fin n) :
    ScalarModulus distanceData (fun x : Point Q n => x i) := by
  intro ε hε
  refine ⟨ε,hε,fun x _ y _ hxy => ?_⟩
  exact (cutAbs_coordinate_le_norm (x-y) i).trans hxy

theorem common_coordinate_modulus {n : ℕ} (f : X → Point Q n)
    (hf : ∀ i, ScalarModulus d (fun x => f x i)) {ε : Q} (hε : 0 < ε) :
    ∃ δ : Q, 0 < δ ∧ ∀ x y, d.dist x y ≤ q δ →
      ∀ i, cutAbs (f x i-f y i) ≤ q ε := by
  induction n with
  | zero => exact ⟨ε,hε,fun _ _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨δf,hδf,hhead⟩ := hf 0 ε hε
    obtain ⟨δt,hδt,htail⟩ := ih (fun x i => f x i.succ) (fun i => hf i.succ)
    refine ⟨min δf δt,lt_min hδf hδt,fun x y hxy i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hhead x trivial y trivial (hxy.trans (ofBase_le_iff.mpr (min_le_left _ _)))
    · exact htail x y (hxy.trans (ofBase_le_iff.mpr (min_le_right _ _))) j

theorem metricModulus_of_coordinates {n : ℕ} (f : X → Point Q n)
    (hf : ∀ i, ScalarModulus d (fun x => f x i)) :
    MetricModulus d distanceData univ f := by
  intro ε hε
  obtain ⟨η,hη,hSmall⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance (n : C) hε
  obtain ⟨δ,hδ,hh⟩ := common_coordinate_modulus f hf hη
  refine ⟨δ,hδ,fun x _ y _ hxy => ?_⟩
  change norm (f x-f y) ≤ q ε
  calc
    _ ≤ n • q η := norm_le_nsmul_of_cutAbs_coordinate_le (f x-f y) (hh x y hxy)
    _ = (n : C)*q η := nsmul_eq_mul _ _
    _ ≤ cutAbs (n : C)*q η :=
      mul_le_mul_of_nonneg_right (le_cutAbs _) (ofBase_le_iff.mpr hη.le)
    _ ≤ q ε := hSmall

theorem metricModulus_comp {dx : DistanceData C X} {dy : DistanceData C Y}
    {dz : DistanceData C Z} {f : X → Y} {g : Y → Z}
    (hf : MetricModulus dx dy univ f) (hg : MetricModulus dy dz univ g) :
    MetricModulus dx dz univ (fun x => g (f x)) := by
  intro ε hε
  obtain ⟨η,hη,hhg⟩ := hg ε hε
  obtain ⟨δ,hδ,hhf⟩ := hf η hη
  exact ⟨δ,hδ,fun x hx y hy hxy => hhg (f x) trivial (f y) trivial (hhf x hx y hy hxy)⟩

/-- The actual topological continuity structure, derived by open preimages. -/
theorem metricModulus_continuous {dx : DistanceData C X} {dy : DistanceData C Y}
    {f : X → Y} (hf : MetricModulus dx dy univ f) :
    @Continuous X Y (cutDistanceTopology dx) (cutDistanceTopology dy) f := by
  letI : TopologicalSpace X := cutDistanceTopology dx
  letI : TopologicalSpace Y := cutDistanceTopology dy
  refine ⟨?_⟩
  intro U hU x hx
  obtain ⟨ε,hε,hUloc⟩ := hU (f x) hx
  obtain ⟨δ,hδ,hh⟩ := hf ε hε
  exact ⟨δ,hδ,fun y hxy => hUloc (f y) (hh x trivial y trivial hxy)⟩

end PHI1Paper.FiniteCutContinuity
