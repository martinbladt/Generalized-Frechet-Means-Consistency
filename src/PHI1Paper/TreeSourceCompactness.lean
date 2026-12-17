module

public import PHI1Paper.CutClosedConstraints
public import PHI1Paper.FiniteCutContinuity
public import PHI1ACFree.SourceEuclidean

@[expose] public section

/-! # Actual compactness of normalized ultrametric tree sources

Full matrix coordinates are flattened by the explicit finite product
equivalence. Diagonal, symmetry, nonnegativity, ultrametric and mass
constraints are proved closed. Their boundedness comes from the actual
nonnegative matrix sum. The exact source chord metric is recovered through
the frozen explicit upper-triangle coordinates.
-/
namespace PHI1Paper.TreeSourceCompactness
open Set PhiMeans.ChoiceFree BracketedReal CutEuclidean PHI1ACFree
open MaskAlgebra SourceCentering SourceMetric SourceConeMetric SourceEuclidean NormalizedCompletion
open PHI1ACFree.CompactAnalysis
open FiniteCoordinateCompactness FiniteCutContinuity CutClosedConstraints
set_option autoImplicit false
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

abbrev FullCoordinates (n : ℕ) := Point Q (n*n)

def coordinateIndexEquiv (n : ℕ) : Fin n × Fin n ≃ Fin (n*n) :=
  finProductEquiv n n

def fullCoordinates {n : ℕ} (a : Matrix C n) : FullCoordinates n := fun k =>
  a ((coordinateIndexEquiv n).symm k).1 ((coordinateIndexEquiv n).symm k).2

def decode {n : ℕ} (x : FullCoordinates n) : Matrix C n := fun i j =>
  x ((coordinateIndexEquiv n) (i,j))

theorem decode_fullCoordinates {n : ℕ} (a : Matrix C n) : decode (fullCoordinates a)=a := by
  funext i j
  change a ((coordinateIndexEquiv n).symm ((coordinateIndexEquiv n) (i,j))).1
    ((coordinateIndexEquiv n).symm ((coordinateIndexEquiv n) (i,j))).2=a i j
  rw [Equiv.symm_apply_apply]

theorem fullCoordinates_decode {n : ℕ} (x : FullCoordinates n) : fullCoordinates (decode x)=x := by
  funext k
  change x ((coordinateIndexEquiv n) ((coordinateIndexEquiv n).symm k))=x k
  rw [Equiv.apply_symm_apply]

theorem decode_scalarModulus {n : ℕ} (i j : Fin n) :
    ScalarModulus distanceData (fun x : FullCoordinates n => decode x i j) :=
  coordinate_projection (n*n) ((coordinateIndexEquiv n) (i,j))

theorem matSum_modulus {n : ℕ} :
    ScalarModulus distanceData (fun x : FullCoordinates n => matSum (decode x)) :=
  scalar_finSum (fun i x => finSum (fun j => decode x i j))
    (fun i => scalar_finSum (fun j x => decode x i j) (decode_scalarModulus i))

theorem mass_modulus {n : ℕ} :
    ScalarModulus distanceData (fun x : FullCoordinates n => mass (decode x)) :=
  scalar_mul_const (natInverse 2) matSum_modulus

theorem closed_scalar_le {n : ℕ} (em : ∀ P : Prop, P ∨ ¬P)
    {f g : FullCoordinates n → C} (hf : ScalarModulus distanceData f)
    (hg : ScalarModulus distanceData g) : ClosedPredicate distanceData (fun x => f x≤g x) :=
  congr_closed distanceData (fun _ => sub_nonpos) (nonpositive distanceData em
    (scalar_modulus_of_metric distanceData (scalar_sub hf hg)))

theorem closed_scalar_eq {n : ℕ} (em : ∀ P : Prop, P ∨ ¬P)
    {f g : FullCoordinates n → C} (hf : ScalarModulus distanceData f)
    (hg : ScalarModulus distanceData g) : ClosedPredicate distanceData (fun x => f x=g x) :=
  congr_closed distanceData (fun _ => sub_eq_zero) (CutClosedConstraints.zero distanceData em
    (scalar_modulus_of_metric distanceData (scalar_sub hf hg))
    (scalar_modulus_of_metric distanceData (scalar_neg (scalar_sub hf hg))))

/-- The actual ultrametric constraints form a closed subset of the full
matrix-coordinate space. The strong triangle inequalities are closed unions. -/
theorem ultrametric_closed (em : ∀ P : Prop, P ∨ ¬P) (n : ℕ) :
    ClosedPredicate distanceData (fun x : FullCoordinates n => TreeClusterGeometry.IsUltrametric (decode x)) := by
  apply and_closed distanceData em
  · exact forall_closed distanceData em (fun i => closed_scalar_eq em
      (decode_scalarModulus i i) (scalar_const distanceData 0))
  · apply and_closed distanceData em
    · exact forall_closed distanceData em (fun i => forall_closed distanceData em
        (fun j => closed_scalar_eq em (decode_scalarModulus i j) (decode_scalarModulus j i)))
    · apply and_closed distanceData em
      · exact forall_closed distanceData em (fun i => forall_closed distanceData em
          (fun j => closed_scalar_le em (scalar_const distanceData 0) (decode_scalarModulus i j)))
      · exact forall_closed distanceData em (fun i => forall_closed distanceData em
          (fun j => forall_closed distanceData em (fun k => or_closed distanceData
            (closed_scalar_le em (decode_scalarModulus i j) (decode_scalarModulus i k))
            (closed_scalar_le em (decode_scalarModulus i j) (decode_scalarModulus j k)))))

def projectiveCoordinateSet (n : ℕ) : Set (FullCoordinates n) :=
  {x | TreeClusterGeometry.IsUltrametric (decode x) ∧ mass (decode x)=1}

def coneMassCoordinateSet (n : ℕ) (R : C) : Set (FullCoordinates n) :=
  {x | TreeClusterGeometry.IsUltrametric (decode x) ∧ mass (decode x)≤R}

theorem projectiveCoordinateSet_closed (em : ∀ P : Prop, P ∨ ¬P) (n : ℕ) :
    IsCutOpenIn distanceData univ (projectiveCoordinateSet n)ᶜ :=
  and_closed distanceData em (ultrametric_closed em n)
    (closed_scalar_eq em mass_modulus (scalar_const distanceData 1))

theorem coneMassCoordinateSet_closed (em : ∀ P : Prop, P ∨ ¬P) (n : ℕ) (R : C) :
    IsCutOpenIn distanceData univ (coneMassCoordinateSet n R)ᶜ :=
  and_closed distanceData em (ultrametric_closed em n)
    (closed_scalar_le em mass_modulus (scalar_const distanceData R))

/-- Each nonnegative summand is bounded by the finite recursive sum. -/
theorem term_le_finSum {m : ℕ} (f : Fin m → C) (hf : ∀ i,0≤f i) (i : Fin m) :
    f i≤finSum f := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact le_add_of_nonneg_right (ClusterHeights.finSum_nonnegative _ (fun j => hf j.succ))
    · exact (ih (fun j => f j.succ) (fun j => hf j.succ) j).trans
        (le_add_of_nonneg_left (hf 0))

theorem matrix_entry_le_sum {n : ℕ} (a : Matrix C n) (ha : ∀ i j,0≤a i j) (i j : Fin n) :
    a i j≤matSum a :=
  (term_le_finSum (a i) (ha i) j).trans (term_le_finSum (fun k => finSum (a k))
    (fun k => ClusterHeights.finSum_nonnegative _ (ha k)) i)

theorem two_mul_mass {n : ℕ} (a : Matrix C n) : (2 : C)*mass a=matSum a := by
  have h : (2 : C)*natInverse 2=1 := by
    simpa only [Nat.cast_ofNat] using natInverse_cancel (by decide : 0<2)
  rw [mass,← mul_assoc,h,one_mul]

/-- A mass upper bound bounds every actual matrix entry and hence its full
Euclidean coordinate norm. Absolute values make this valid for arbitrary R. -/
theorem mass_coordinate_norm_bound {n : ℕ} {R : C} (x : FullCoordinates n)
    (hx : x ∈ coneMassCoordinateSet n R) : norm x ≤ (n*n) • ((2 : C)*cutAbs R) := by
  have hTwo : (0 : C)≤2 := by
    rw [show (2 : C)=1+1 by ring]
    exact BracketedReal.add_nonneg zero_le_one zero_le_one
  have hB : 0≤(2 : C)*cutAbs R := mul_nonneg hTwo (cutAbs_nonneg R)
  have hsum : matSum (decode x)≤(2 : C)*cutAbs R := by
    rw [← two_mul_mass]
    exact (mul_le_mul_of_nonneg_left hx.2 hTwo).trans (mul_le_mul_of_nonneg_left (le_cutAbs R) hTwo)
  apply norm_le_nsmul_of_cutAbs_coordinate_le
  intro k
  let p : Fin n × Fin n := (coordinateIndexEquiv n).symm k
  have hk : decode x p.1 p.2=x k := by
    change x ((coordinateIndexEquiv n) ((coordinateIndexEquiv n).symm k))=x k
    rw [Equiv.apply_symm_apply]
  have hnonneg : 0≤x k := hk ▸ hx.1.2.2.1 p.1 p.2
  apply (cutAbs_le_iff hB).mpr
  refine ⟨?_,(neg_nonpos.mpr hnonneg).trans hB⟩
  exact hk ▸ (matrix_entry_le_sum (decode x) hx.1.2.2.1 p.1 p.2).trans hsum

theorem coneMassCoordinateSet_compact (em : ∀ P : Prop, P ∨ ¬P) (n : ℕ) (R : C) :
    HasFiniteCutOpenSubcovers.{0,0} distanceData (coneMassCoordinateSet n R) :=
  hasFiniteCutOpenSubcovers_boundedClosed25 em
    ⟨(n*n) • ((2 : C)*cutAbs R),fun x hx => mass_coordinate_norm_bound x hx⟩
    (coneMassCoordinateSet_closed em n R)

theorem projectiveCoordinateSet_compact (em : ∀ P : Prop, P ∨ ¬P) (n : ℕ) :
    HasFiniteCutOpenSubcovers.{0,0} distanceData (projectiveCoordinateSet n) :=
  hasFiniteCutOpenSubcovers_boundedClosed25 em
    ⟨(n*n) • ((2 : C)*cutAbs 1),fun x hx => mass_coordinate_norm_bound x ⟨hx.1,hx.2.le⟩⟩
    (projectiveCoordinateSet_closed em n)

/-- The projective source has the literal original chord distance. -/
def projectiveDistanceData (n : ℕ) : DistanceData C (ProjectiveTree n) where
  dist x y := SourceMetric.distance x.val y.val
  nonnegative x y := distance_nonnegative x.val y.val
  eq_zero_iff x y := by
    have H := (treeDistanceData n).eq_zero_iff (⟨x.val,x.property.1⟩ : ConeTree n)
      (⟨y.val,y.property.1⟩ : ConeTree n)
    constructor
    · intro h
      exact Subtype.ext (congrArg (fun t : ConeTree n => t.val) (H.mp h))
    · intro h
      exact H.mpr (Subtype.ext (congrArg (fun t : ProjectiveTree n => t.val) h))
  symmetric x y := (treeDistanceData n).symmetric
    (⟨x.val,x.property.1⟩ : ConeTree n) (⟨y.val,y.property.1⟩ : ConeTree n)
  triangle x y z := (treeDistanceData n).triangle
    (⟨x.val,x.property.1⟩ : ConeTree n) (⟨y.val,y.property.1⟩ : ConeTree n)
    (⟨z.val,z.property.1⟩ : ConeTree n)

def projectiveDecode {n : ℕ} (x : projectiveCoordinateSet n) : ProjectiveTree n :=
  ⟨decode x.val,x.property.1,(mass_eq_one_iff_projectiveSlice _).mp x.property.2⟩

def coneMassDecode {n : ℕ} {R : C} (x : coneMassCoordinateSet n R) : ConeTree n :=
  ⟨decode x.val,x.property.1⟩

/-- Uniform coordinate control implies uniform control in the exact
upper-triangle source metric, with its explicit finite dimension. -/
theorem source_distance_le_of_coordinate_bound {n : ℕ} (a b : Matrix C n)
    (ha : TreeClusterGeometry.IsUltrametric a) (hb : TreeClusterGeometry.IsUltrametric b)
    {D : C} (h : ∀ i j,cutAbs (a i j-b i j)≤D) :
    SourceMetric.distance a b≤(upperPairs n).length • D := by
  rw [distance_eq_upperCoordinates a b ha.1 hb.1 ha.2.1 hb.2.1]
  apply norm_le_nsmul_of_cutAbs_coordinate_le
  intro k
  exact h ((upperPairs n).get k).1 ((upperPairs n).get k).2

theorem projectiveDecode_modulus (n : ℕ) :
    MetricModulus (cutSubtypeDistanceData distanceData (projectiveCoordinateSet n))
      (projectiveDistanceData n) univ projectiveDecode := by
  intro ε hε
  obtain ⟨δ,hδ,hSmall⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance
    ((upperPairs n).length : C) hε
  refine ⟨δ,hδ,fun x _ y _ hxy => ?_⟩
  have H := source_distance_le_of_coordinate_bound (decode x.val) (decode y.val)
    x.property.1 y.property.1 (fun i j =>
      (cutAbs_coordinate_le_norm (x.val-y.val) ((coordinateIndexEquiv n) (i,j))).trans hxy)
  apply H.trans
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (le_cutAbs _) (ofBase_le_iff.mpr hδ.le)).trans hSmall

theorem coneMassDecode_modulus (n : ℕ) (R : C) :
    MetricModulus (cutSubtypeDistanceData distanceData (coneMassCoordinateSet n R))
      (treeDistanceData n) univ coneMassDecode := by
  intro ε hε
  obtain ⟨δ,hδ,hSmall⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance
    ((upperPairs n).length : C) hε
  refine ⟨δ,hδ,fun x _ y _ hxy => ?_⟩
  have H := source_distance_le_of_coordinate_bound (decode x.val) (decode y.val)
    x.property.1 y.property.1 (fun i j =>
      (cutAbs_coordinate_le_norm (x.val-y.val) ((coordinateIndexEquiv n) (i,j))).trans hxy)
  apply H.trans
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (le_cutAbs _) (ofBase_le_iff.mpr hδ.le)).trans hSmall

/-- Compactness of the entire actual projectivized ultrametric source. -/
theorem projectiveTree_compact (em : ∀ P : Prop, P ∨ ¬P) (n : ℕ) :
    HasFiniteCutOpenSubcovers.{0,0} (projectiveDistanceData n) univ := by
  have H := FiniteCoordinateCompactness.HasFiniteCutOpenSubcovers.image
    (FiniteCoordinateCompactness.HasFiniteCutOpenSubcovers.subtype (projectiveCoordinateSet_compact em n))
    projectiveDecode (projectiveDecode_modulus n)
  have he : projectiveDecode '' (univ : Set (projectiveCoordinateSet n))=univ := by
    apply Set.ext
    intro x
    constructor
    · exact fun _ => trivial
    · intro _
      have hx : fullCoordinates x.val ∈ projectiveCoordinateSet n := by
        change TreeClusterGeometry.IsUltrametric (decode (fullCoordinates x.val)) ∧
          mass (decode (fullCoordinates x.val))=1
        rw [decode_fullCoordinates]
        exact ⟨x.property.1,(mass_eq_one_iff_projectiveSlice _).mpr x.property.2⟩
      exact ⟨⟨fullCoordinates x.val,hx⟩,trivial,Subtype.ext (decode_fullCoordinates x.val)⟩
  rwa [he] at H

/-- Every bounded-mass sublevel of the actual unprojectivized source is
compact for its original chord metric. -/
theorem coneTree_mass_sublevel_compact (em : ∀ P : Prop, P ∨ ¬P) (n : ℕ) (R : C) :
    HasFiniteCutOpenSubcovers.{0,0} (treeDistanceData n) {x : ConeTree n | mass x.val≤R} := by
  have H := FiniteCoordinateCompactness.HasFiniteCutOpenSubcovers.image
    (FiniteCoordinateCompactness.HasFiniteCutOpenSubcovers.subtype (coneMassCoordinateSet_compact em n R))
    coneMassDecode (coneMassDecode_modulus n R)
  have he : coneMassDecode '' (univ : Set (coneMassCoordinateSet n R))=
      {x : ConeTree n | mass x.val≤R} := by
    apply Set.ext
    intro x
    constructor
    · rintro ⟨y,_,rfl⟩
      exact y.property.2
    · intro hx
      have hy : fullCoordinates x.val ∈ coneMassCoordinateSet n R := by
        change TreeClusterGeometry.IsUltrametric (decode (fullCoordinates x.val)) ∧
          mass (decode (fullCoordinates x.val))≤R
        rw [decode_fullCoordinates]
        exact ⟨x.property,hx⟩
      exact ⟨⟨fullCoordinates x.val,hy⟩,trivial,Subtype.ext (decode_fullCoordinates x.val)⟩
  rwa [he] at H

end PHI1Paper.TreeSourceCompactness
