module

public import PHI1Paper.GeneralConeGram

@[expose] public section

/-! # The common orthogonal height axis for native cone realizations -/

namespace PHI1Paper.ConeAxis

open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra ClusterHeights SourceCentering SourceMetric NormalizedCompletion SourceConeMetric
open PHI1Choice.FiniteGram PHI1ACFree.PSDGram
open PHI1Equivariance.PermutationRepresentation
open ProperTreeCoordinates GeneralTreeGram TreeRayPoints ProjectiveGramClassification
open GeneralConeGram

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

def origin (n : ℕ) : ConeTree n :=
  ⟨fun _ _ => 0,fun _ => rfl,fun _ _ => rfl,fun _ _ => le_rfl,
    fun _ _ _ => Or.inl le_rfl⟩

theorem origin_coefficients (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2 ≤ n) :
    NativeClusterCoefficients.coefficients (origin n).val=0 := by
  have hz : ValidCoefficients (0 : Mask n → CutReal) :=
    ⟨fun _ => le_rfl,fun _ h => False.elim (h rfl),fun _ _ h _ => False.elim (h rfl)⟩
  apply (NativeClusterCoefficients.unique_representation em hn
    (origin n).val (origin n).property hz 0 ?_).2
  funext i j
  simp only [origin,coefficientPoint,pairSum,Pi.zero_apply,ite_self,sum_zero,sub_zero]

theorem origin_coordinates (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2 ≤ n) :
    coordinates (origin n).val=0 := by
  funext i
  change (denominator (cluster i) : CutReal)*
    NativeClusterCoefficients.coefficients (origin n).val (cluster i)=0
  rw [origin_coefficients em hn]
  exact mul_zero _

theorem origin_mass (n : ℕ) : mass (origin n).val=0 := by
  simp only [mass,matSum,origin,finSum_zero,mul_zero]

theorem origin_supported (em : ∀ P : Prop, P ∨ ¬P) {n k : ℕ} (hn : 2 ≤ n)
    (F : Fin k → Mask n) (hF : IsHierarchy F) :
    LatticeSource.ThresholdSupported F (origin n).val := by
  apply SourceCellBridge.thresholdSupported_of_canonical_support em hn F hF
    (origin n).val (origin n).property
  intro A hA
  rw [origin_coefficients em hn] at hA
  exact False.elim (hA rfl)

theorem coneMap_origin (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal) :
    GeneralConeGram.coneMap hn v (origin n)=0 := by
  change (Fin.cases (radialScale hn*mass (origin n).val)
    (combine v (coordinates (origin n).val)) : Fin (q+1) → CutReal)=0
  rw [origin_mass,mul_zero,origin_coordinates em hn,combine_zero]
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem exists_hierarchy_for_cone (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2 ≤ n) (x : ConeTree n) :
    ∃ k : ℕ, ∃ F : Fin k → Mask n, IsHierarchy F ∧
      LatticeSource.ThresholdSupported F x.val ∧
        ∀ i, coordinates x.val i≠0 → ∃ j, F j=cluster i := by
  obtain ⟨k,p,hp,hcover⟩ := exists_nonzero_enumeration em (coordinates x.val)
  let F : Fin k → Mask n := fun j => cluster (p j)
  have ha := coordinates_admissible em hn x.val x.property
  have hF : IsHierarchy F :=
    ⟨fun j => cluster_proper (p j),fun i j => ha.2 _ _ (hp i) (hp j)⟩
  have hs : ∀ i, coordinates x.val i≠0 → ∃ j, F j=cluster i := by
    intro i hi
    obtain ⟨j,hj⟩ := hcover i hi
    exact ⟨j,congrArg cluster hj⟩
  refine ⟨k,F,hF,?_,hs⟩
  apply SourceCellBridge.thresholdSupported_of_canonical_support em hn F hF x.val x.property
  intro A hA
  have hAp := NativeClusterCoefficients.proper_support em hn x.val x.property hA
  let i := clusterIndex A hAp
  have hi : cluster i=A := cluster_clusterIndex A hAp
  have hcoord : coordinates x.val i≠0 := by
    intro hz
    have hh := coefficients_nonzero_of_coordinates_zero x.val i hz
    rw [hi] at hh
    exact hA hh
  obtain ⟨j,hj⟩ := hs i hcoord
  exact ⟨j,hj.trans hi⟩

theorem distance_sub_same {q : ℕ} (u v c : Fin q → CutReal) :
    CutEuclidean.distanceData.dist (u-c) (v-c)=CutEuclidean.distanceData.dist u v := by
  have he : (u-c)-(v-c)=u-v := by
    funext j
    change (u j-c j)-(v j-c j)=u j-v j
    ring
  have hs : CutEuclidean.distanceData.dist (u-c) (v-c)*CutEuclidean.distanceData.dist (u-c) (v-c)=
      CutEuclidean.distanceData.dist u v*CutEuclidean.distanceData.dist u v := by
    rw [distance_squared_recursive,he,distance_squared_recursive]
  exact le_antisymm
    (BracketedReal.le_of_cutMul_self_le_cutMul_self (CutEuclidean.distanceData.nonnegative _ _) hs.le)
    (BracketedReal.le_of_cutMul_self_le_cutMul_self (CutEuclidean.distanceData.nonnegative _ _) hs.ge)

def AxisConditions {n q : ℕ} (hn : 2 ≤ n) (c : Fin q → CutReal)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal) : Prop :=
  dot c c=natInverse (n.choose 2) ∧ ∀ i, dot c (v i)=0

def axisCoordinates {n q : ℕ} (c : Fin q → CutReal)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (d : SourceCentering.Matrix CutReal n) : Fin q → CutReal :=
  fun j => mass d*c j+combine v (coordinates d) j

def axisMap {n q : ℕ} (c : Fin q → CutReal)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal) : ConeTree n → Fin q → CutReal :=
  fun x => axisCoordinates c v x.val

theorem dot_add_right {q : ℕ} (u v w : Fin q → CutReal) :
    dot u (v+w)=dot u v+dot u w := by
  rw [dot_comm u,dot_add_left,dot_comm v u,dot_comm w u]

theorem dot_axis_combination {n q : ℕ} (hn : 2 ≤ n) (c : Fin q → CutReal)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal) (hc : AxisConditions hn c v)
    (t : CutReal) (a : Fin (ProperClusterIndex.size n) → CutReal) :
    dot (fun j => t*c j+combine v a j) (fun j => t*c j+combine v a j)=
      t*t*natInverse (n.choose 2)+dot (combine v a) (combine v a) := by
  have hcross : dot c (combine v a)=0 := by
    rw [dot_combine_right]
    rw [show (fun i => dot c (v i))=0 from funext hc.2,dot_comm,dot_zero_left]
  have hnorm : dot (fun j => t*c j) (fun j => t*c j)=t*t*natInverse (n.choose 2) := by
    rw [dot_scale_left,dot_comm c,dot_scale_left,hc.1]
    ring
  change dot ((fun j => t*c j)+combine v a) ((fun j => t*c j)+combine v a)=_
  rw [dot_add_left,dot_add_right,dot_add_right,hnorm,dot_scale_left,hcross,mul_zero,
    dot_comm (combine v a) (fun j => t*c j),dot_scale_left,hcross,mul_zero]
  ring

/-- Any axis with the prescribed norm and orthogonality has exactly the
same distances as the explicit one-coordinate height lift. -/
theorem axis_distance_eq_lift {n q : ℕ} (hn : 2 ≤ n) (c : Fin q → CutReal)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal) (hc : AxisConditions hn c v)
    (d e : SourceCentering.Matrix CutReal n) :
    CutEuclidean.distanceData.dist (axisCoordinates c v d) (axisCoordinates c v e)=
      CutEuclidean.distanceData.dist (GeneralConeGram.coneCoordinates hn v d)
        (GeneralConeGram.coneCoordinates hn v e) := by
  have he : axisCoordinates c v d-axisCoordinates c v e=
      fun j => (mass d-mass e)*c j+combine v (coordinates d-coordinates e) j := by
    rw [combine_sub]
    funext j
    change (mass d*c j+combine v (coordinates d) j)-
      (mass e*c j+combine v (coordinates e) j)=
      (mass d-mass e)*c j+(combine v (coordinates d) j-combine v (coordinates e) j)
    ring
  have hs : CutEuclidean.distanceData.dist (axisCoordinates c v d) (axisCoordinates c v e)*
      CutEuclidean.distanceData.dist (axisCoordinates c v d) (axisCoordinates c v e)=
      CutEuclidean.distanceData.dist (GeneralConeGram.coneCoordinates hn v d)
        (GeneralConeGram.coneCoordinates hn v e)*
      CutEuclidean.distanceData.dist (GeneralConeGram.coneCoordinates hn v d)
        (GeneralConeGram.coneCoordinates hn v e) := by
    rw [distance_squared_recursive,he,dot_axis_combination hn c v hc,distance_squared_recursive]
    change (mass d-mass e)*(mass d-mass e)*natInverse (n.choose 2)+
      dot (combine v (coordinates d-coordinates e)) (combine v (coordinates d-coordinates e))=
      (radialScale hn*mass d-radialScale hn*mass e)*
        (radialScale hn*mass d-radialScale hn*mass e)+
      dot (combine v (coordinates d)-combine v (coordinates e))
        (combine v (coordinates d)-combine v (coordinates e))
    rw [← combine_sub]
    have hh : (radialScale hn*mass d-radialScale hn*mass e)*
        (radialScale hn*mass d-radialScale hn*mass e)=
        (mass d-mass e)*(mass d-mass e)*natInverse (n.choose 2) := by
      calc
        _ = (mass d-mass e)*(mass d-mass e)*(radialScale hn*radialScale hn) := by ring
        _ = _ := by rw [radialScale_squared]
    rw [hh]
  exact le_antisymm
    (BracketedReal.le_of_cutMul_self_le_cutMul_self (CutEuclidean.distanceData.nonnegative _ _) hs.le)
    (BracketedReal.le_of_cutMul_self_le_cutMul_self (CutEuclidean.distanceData.nonnegative _ _) hs.ge)

theorem axisMap_preserves_full_cells (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2 ≤ n) (c : Fin q → CutReal)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal) (hc : AxisConditions hn c v)
    (hv : CompatibleEntries (gram v)) : PreservesFullConeCells (axisMap c v) := by
  intro k F hF x y hx hy
  exact (axis_distance_eq_lift hn c v hc x.val y.val).trans
    (coneMap_preserves_full_cells em hn (gram v) hv v (fun _ _ => rfl) F hF x y hx hy)

theorem axisMap_origin (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (c : Fin q → CutReal) (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal) :
    axisMap c v (origin n)=0 := by
  unfold axisMap axisCoordinates
  rw [origin_mass,origin_coordinates em hn,combine_zero]
  funext j
  change (0 : CutReal)*c j+0=0
  rw [zero_mul,add_zero]

theorem axisMap_on_projective {n q : ℕ} (c : Fin q → CutReal)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal) (x : ProjectiveTree n) :
    axisMap c v (includeProjective x)=c+ProperTreeCoordinates.map v x := by
  unfold axisMap axisCoordinates
  change (fun j => mass x.val*c j+combine v (coordinates x.val) j)=_
  rw [(mass_eq_one_iff_projectiveSlice x.val).mpr x.property.2]
  funext j
  exact congrArg (fun z => z+combine v (coordinates x.val) j) (one_mul (c j))

theorem axisMap_star (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (c : Fin q → CutReal) (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal) :
    axisMap c v (includeProjective (star em hn))=c := by
  rw [axisMap_on_projective,map_star,add_zero]

theorem axisMap_clusterPoint (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (c : Fin q → CutReal) (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal)
    (i : Fin (ProperClusterIndex.size n)) :
    axisMap c v (includeProjective (clusterPoint em hn i))=c+v i := by
  rw [axisMap_on_projective,map_clusterPoint]

theorem axisMap_injective_iff_no_collisions (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2 ≤ n) (c : Fin q → CutReal)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal) (hc : AxisConditions hn c v) :
    Function.Injective (axisMap c v) ↔ NoCompatibleCollisions (gram v) := by
  have hci := coneMap_injective_iff_no_collisions em hn (gram v) v (fun _ _ => rfl)
  constructor
  · intro hi
    apply hci.mp
    intro x y he
    apply hi
    apply (CutEuclidean.distanceData.eq_zero_iff _ _).mp
    exact (axis_distance_eq_lift hn c v hc x.val y.val).trans
      ((CutEuclidean.distanceData.eq_zero_iff _ _).mpr he)
  · intro h x y he
    apply hci.mpr h
    apply (CutEuclidean.distanceData.eq_zero_iff _ _).mp
    exact (axis_distance_eq_lift hn c v hc x.val y.val).symm.trans
      ((CutEuclidean.distanceData.eq_zero_iff _ _).mpr he)

end PHI1Paper.ConeAxis
