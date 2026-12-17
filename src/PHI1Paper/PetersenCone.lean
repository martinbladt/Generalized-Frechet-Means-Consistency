module
public import PHI1Paper.FourFlatten
@[expose] public section

namespace PHI1Paper.FourLink
open PhiMeans.ChoiceFree PHI1ACFree MaskAlgebra MaskPermutations ClusterHeights
open ProperTreeCoordinates TreeRayPoints TreeRayCoordinateBridge NormalizedCompletion SourceCentering
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 3200000
local notation "C" => CutReal
local notation "L" => Fin 4
local notation "V" => Fin 10
local notation "Z" => Fin 5
local notation "W" => Fin 11

attribute [local instance 4000] smallAll smallSome
open PHI1Equivariance.PermutationRepresentation TreeHierarchyFaces TreeGramCollisionCriterion
open ProjectiveCoefficientRealization SourceMetric ProperTreeSymmetry
private local instance : IsOrderedRing C := CutScalars.orderedRing
local notation "four" => (by decide : 2≤4)

variable (em : ∀ P : Prop, P ∨ ¬P) {i j : V} {a b : C}
open BracketedReal CutEuclidean PHI1ACFree.CompactAnalysis SourceConeMetric SourceEuclidean
open PHI1Choice.FiniteGram PSDGram FiniteCoordinateCompactness FiniteCutContinuity
open TreeSourceCompactness CutCompactEmbedding TreeCoefficientContinuity
local notation "Q" => ConstructiveRational
private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

/-- Standard simplicial cone in the ten vertex coordinates, truncated at radius 5. -/
def graphCone (x : V → C) := (∀ k, 0≤x k) ∧
  ∃ i j, apart i j ∧ Supported x i j ∧ x i+x j≤5
def graphLink (x : V → C) := (∀ k, 0≤x k) ∧
  ∃ i j, apart i j ∧ Supported x i j ∧ x i+x j=5
def chart (d : ProjectiveTree 4) := flatten (weight d)

theorem chart_star : chart (star em four)=0 := by
  funext k
  have z (i : V) : weight (star em four) i=0 := by rw [weight,coordinates_star]; rfl
  change 5*weight (star em four) k+ -3*correction (weight (star em four)) k=0
  rw [correction,z,z,lesser_left le_rfl,ite_self]; ring

include em in
theorem chart_in (d : ProjectiveTree 4) : graphCone (chart d) := by
  obtain ⟨p,i,j,e,s⟩ := weight_cells em d
  refine ⟨flat_pos em p,i,j,e,warp_off em p s _ _,?_⟩
  rw [chart,flat_gauge p s e,←gauge_iff em e (p i) (p j),←cell_eq em d e s]
  exact d.property.1.2.2.1

include em in
theorem cone_onto (x : V → C) (hx : graphCone x) : ∃ d : ProjectiveTree 4, chart d=x := by
  obtain ⟨p,i,j,e,s,t⟩ := hx
  let y := liftCone x
  have py : ∀ k, 0≤y k := lift_pos em p
  have sy : Supported y i j := warp_off em p s _ _
  have g : gauge i j (y i) (y j)≤5 := by
    rw [←flat_gauge py sy e,show flatten y=x from flat_lift em x]
    exact t
  obtain ⟨d,_,a,b,u⟩ := realize em e (py i) (py j) ((gauge_iff em e (py i) (py j)).mpr g)
  have h : weight d=y := by
    funext k
    by_cases v : k=i
    · subst k; exact a
    by_cases w : k=j
    · subst k; exact b
    rw [u _ v w,sy _ v w]
  exact ⟨d,by rw [chart,h]; exact flat_lift em x⟩

include em in
theorem weight_inj : Function.Injective weight := by
  intro d f q
  apply coordinates_injective em four
  funext k
  obtain ⟨i,rfl⟩ := slot_onto k
  exact congrFun q i

include em in
theorem chart_inj : Function.Injective chart := by
  intro d f h
  apply weight_inj em
  rw [←lift_flat em (weight d),←lift_flat em (weight f)]
  exact congrArg liftCone h

theorem chart_modulus (k : V) :
    ScalarModulus (projectiveDistanceData 4) (fun d => chart d k) := by
  have q (i : V) : ScalarModulus (projectiveDistanceData 4) (fun d => weight d i) :=
    projective_coefficients_scalarModulus (slot i)
  apply scalar_add (scalar_mul_const 5 (q k))
  apply scalar_mul_const (-3)
  change ScalarModulus _ (fun d => correction (weight d) k)
  by_cases h : cherry k
  · simp only [correction,if_pos h]
    exact scalar_neg (scalar_sup (scalar_neg (q k)) (scalar_neg (q (mate k))))
  simp only [correction,if_neg h]
  exact scalar_const _ _

/- A uniform embedding with a uniform inverse on its exact image. -/
include em in
theorem cone_theorem :
    IsCutEmbedding (projectiveDistanceData 4) distanceData chart ∧
    Set.range chart={x | graphCone x} := by
  refine ⟨compact_injective_isCutEmbedding em (projectiveTree_compact em 4)
    (metricModulus_of_coordinates chart chart_modulus) (chart_inj em),?_⟩
  apply Set.ext
  intro x
  exact ⟨fun ⟨d,h⟩ => h ▸ chart_in em d,cone_onto em x⟩

end PHI1Paper.FourLink
