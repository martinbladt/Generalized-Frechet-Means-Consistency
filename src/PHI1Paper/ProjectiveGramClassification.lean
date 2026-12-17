module

public import PHI1Paper.TreeGramCollisionCriterion
public import PHI1Paper.TreeRayPoints

@[expose] public section

/-! # The finite Gram classification of actual projective tree maps

Every arbitrary map that fixes the star and preserves distances on every
full hierarchy cell is forced to be the canonical coefficient combination
of its actual cluster-vertex images. Thus the compatible Gram condition is
both necessary and sufficient on the native projective ultrametric source.
-/

namespace PHI1Paper.ProjectiveGramClassification

open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra ClusterHeights SourceCentering SourceMetric NormalizedCompletion
open PHI1Choice.FiniteGram PHI1ACFree.PSDGram
open ProperTreeCoordinates GeneralTreeGram TreeRayPoints TreeGramCollisionCriterion

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

theorem distance_squared_recursive {q : ℕ} (u v : Fin q → CutReal) :
    CutEuclidean.distanceData.dist u v*CutEuclidean.distanceData.dist u v=
      dot (u-v) (u-v) := by
  rw [CutEuclidean.distance_mul_self]
  exact CutEuclideanGram.native_dot_eq_recursive _ _

theorem dot_eq_of_three_distances {q r : ℕ}
    (u v : Fin q → CutReal) (a b : Fin r → CutReal)
    (hu : CutEuclidean.distanceData.dist u 0=CutEuclidean.distanceData.dist a 0)
    (hv : CutEuclidean.distanceData.dist v 0=CutEuclidean.distanceData.dist b 0)
    (huv : CutEuclidean.distanceData.dist u v=CutEuclidean.distanceData.dist a b) :
    dot u v=dot a b := by
  have huu := congrArg (fun z : CutReal => z*z) hu
  have hvv := congrArg (fun z : CutReal => z*z) hv
  have hdiff := congrArg (fun z : CutReal => z*z) huv
  rw [distance_squared_recursive,distance_squared_recursive,sub_zero,sub_zero] at huu hvv
  rw [distance_squared_recursive,distance_squared_recursive] at hdiff
  apply nat_left_cancel (m := 2) (by decide)
  change (2 : CutReal)*dot u v=2*dot a b
  calc
    _ = dot u u+dot v v-dot (u-v) (u-v) := by
      rw [dot_sub_self,dot_comm v u]
      ring
    _ = dot a a+dot b b-dot (a-b) (a-b) := by rw [huu,hvv,hdiff]
    _ = _ := by
      rw [dot_sub_self,dot_comm b a]
      ring

theorem compat_reverse {n : ℕ} {A B : Mask n} (h : Compat A B) : Compat B A := by
  rcases h with hd | hAB | hBA
  · exact Or.inl (fun i hi hj => hd i hj hi)
  · exact Or.inr (Or.inr hAB)
  · exact Or.inr (Or.inl hBA)

def pairHierarchy {n : ℕ} (i j : Fin (ProperClusterIndex.size n)) : Fin 2 → Mask n :=
  fun t => if t=0 then cluster i else cluster j

theorem pairHierarchy_valid {n : ℕ} (i j : Fin (ProperClusterIndex.size n))
    (hij : Compat (cluster i) (cluster j)) : IsHierarchy (pairHierarchy i j) := by
  constructor
  · intro t
    by_cases h : t=0
    · rw [pairHierarchy,if_pos h]
      exact cluster_proper i
    · rw [pairHierarchy,if_neg h]
      exact cluster_proper j
  · intro s t
    by_cases hs : s=0 <;> by_cases ht : t=0
    · rw [pairHierarchy,if_pos hs,pairHierarchy,if_pos ht]
      exact Or.inr (Or.inl (below_refl _))
    · rw [pairHierarchy,if_pos hs,pairHierarchy,if_neg ht]
      exact hij
    · rw [pairHierarchy,if_neg hs,pairHierarchy,if_pos ht]
      exact compat_reverse hij
    · rw [pairHierarchy,if_neg hs,pairHierarchy,if_neg ht]
      exact Or.inr (Or.inl (below_refl _))

theorem pairHierarchy_first {n : ℕ} (i j : Fin (ProperClusterIndex.size n)) :
    ∃ t, pairHierarchy i j t=cluster i := ⟨0,if_pos rfl⟩

theorem pairHierarchy_second {n : ℕ} (i j : Fin (ProperClusterIndex.size n)) :
    ∃ t, pairHierarchy i j t=cluster j := ⟨1,if_neg (by decide)⟩

def rayImages (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (f : ProjectiveTree n → Fin q → CutReal) :
    Fin (ProperClusterIndex.size n) → Fin q → CutReal :=
  fun i => f (clusterPoint em hn i)

/-- Full-cell distance preservation forces all and only the prescribed
compatible entries of the finite ray-image Gram matrix. -/
theorem ray_gram_compatible (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2 ≤ n) (f : ProjectiveTree n → Fin q → CutReal)
    (hf : PreservesFullCells f) (hstar : f (star em hn)=0) :
    CompatibleEntries (gram (rayImages em hn f)) := by
  let M := IndexedCompletion.familyMatrix (@cluster n)
  obtain ⟨w,hw⟩ := CutCoordinates.exists_gram_factor em M
    (IndexedCompletion.familyMatrix_psd em hn (@cluster n))
  have hEntries : CompatibleEntries M := fun _ _ _ => rfl
  have hg : PreservesFullCells (ProperTreeCoordinates.map w) :=
    constructed_map_preserves_full_cells em hn M hEntries w hw
  intro i j hij
  let F := pairHierarchy i j
  have hF := pairHierarchy_valid i j hij
  have hs := star_supported em hn F hF
  have hi := clusterPoint_supported em hn F hF i (pairHierarchy_first i j)
  have hj := clusterPoint_supported em hn F hF j (pairHierarchy_second i j)
  have hi0 := (hf F hF _ _ hi hs).trans (hg F hF _ _ hi hs).symm
  have hj0 := (hf F hF _ _ hj hs).trans (hg F hF _ _ hj hs).symm
  have hij0 := (hf F hF _ _ hi hj).trans (hg F hF _ _ hi hj).symm
  rw [hstar,map_clusterPoint,map_star] at hi0 hj0
  rw [map_clusterPoint,map_clusterPoint] at hij0
  exact (dot_eq_of_three_distances _ _ _ _ hi0 hj0 hij0).trans (hw i j)

theorem dot_weighted_congr {m : ℕ} (a b c : Fin m → CutReal)
    (h : ∀ i, a i*b i=a i*c i) : dot a b=dot a c := by
  rw [IndexedCompletion.dot_eq_finSum,IndexedCompletion.dot_eq_finSum]
  exact congrArg finSum (funext h)

/-- Finite native-real landmark rigidity, allowing zero coefficients to
remove landmarks outside the particular hierarchy supporting the point. -/
theorem supported_landmark_rigidity (em : ∀ P : Prop, P ∨ ¬P)
    {m q : ℕ} (v : Fin m → Fin q → CutReal) (a : Fin m → CutReal) (u : Fin q → CutReal)
    (hnorm : dot u u=dot (combine v a) (combine v a))
    (hland : ∀ i, a i≠0 → dot u (v i)=dot (combine v a) (v i)) : u=combine v a := by
  have hcross : dot u (combine v a)=dot (combine v a) (combine v a) := by
    rw [dot_combine_right,dot_combine_right]
    apply dot_weighted_congr
    intro i
    rcases em (a i=0) with hz | hz
    · rw [hz,zero_mul,zero_mul]
    · rw [hland i hz]
  have hzero : dot (u-combine v a) (u-combine v a)=0 := by
    rw [dot_sub_self,dot_comm (combine v a) u,hnorm,hcross]
    ring
  exact sub_eq_zero.mp ((CutEuclideanGram.dot_self_zero_iff _).mp hzero)

/-- No affinity assumption is made. Full-cell metric preservation itself
forces the canonical coefficient formula at every actual projective tree. -/
theorem full_cell_map_reconstruction (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2 ≤ n) (f : ProjectiveTree n → Fin q → CutReal)
    (hf : PreservesFullCells f) (hstar : f (star em hn)=0) :
    f=ProperTreeCoordinates.map (rayImages em hn f) := by
  let v := rayImages em hn f
  have hEntries := ray_gram_compatible em hn f hf hstar
  have hg : PreservesFullCells (ProperTreeCoordinates.map v) :=
    constructed_map_preserves_full_cells em hn (gram v) hEntries v (fun _ _ => rfl)
  funext x
  obtain ⟨k,F,hF,hx,hcover⟩ := exists_hierarchy_for_tree em hn x
  have hs := star_supported em hn F hF
  have hx0 := (hf F hF _ _ hx hs).trans (hg F hF _ _ hx hs).symm
  rw [hstar,map_star] at hx0
  apply supported_landmark_rigidity em v (coordinates x.val) (f x)
  · have hh := congrArg (fun z : CutReal => z*z) hx0
    rw [distance_squared_recursive,distance_squared_recursive,sub_zero,sub_zero] at hh
    exact hh
  · intro i hi
    have hpi := clusterPoint_supported em hn F hF i (hcover i hi)
    have hxp := (hf F hF _ _ hx hpi).trans (hg F hF _ _ hx hpi).symm
    rw [map_clusterPoint] at hxp
    exact dot_eq_of_three_distances _ _ _ _ hx0 rfl hxp

/-- A precise necessary-and-sufficient classification at the level of actual
maps: arbitrary full-cell isometries fixing the star are exactly finite ray
families satisfying the compatible Gram equations. -/
theorem full_cell_map_iff_compatible_ray_formula (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2 ≤ n) (f : ProjectiveTree n → Fin q → CutReal) :
    (PreservesFullCells f ∧ f (star em hn)=0) ↔
      ∃ v : Fin (ProperClusterIndex.size n) → Fin q → CutReal,
        CompatibleEntries (gram v) ∧ f=ProperTreeCoordinates.map v := by
  constructor
  · rintro ⟨hf,hs⟩
    exact ⟨rayImages em hn f,ray_gram_compatible em hn f hf hs,
      full_cell_map_reconstruction em hn f hf hs⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨constructed_map_preserves_full_cells em hn (gram v) hv v (fun _ _ => rfl),
      map_star em hn v⟩

/-- Injective full-cell maps fixing the star are exactly the finite ray
formulas whose compatible Gram matrix has no hierarchy-cone collision. -/
theorem injective_full_cell_map_iff_gram_formula (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2 ≤ n) (f : ProjectiveTree n → Fin q → CutReal) :
    (Function.Injective f ∧ PreservesFullCells f ∧ f (star em hn)=0) ↔
      ∃ v : Fin (ProperClusterIndex.size n) → Fin q → CutReal,
        CompatibleEntries (gram v) ∧ NoCompatibleCollisions (gram v) ∧
          f=ProperTreeCoordinates.map v := by
  constructor
  · rintro ⟨hi,hf,hs⟩
    obtain ⟨v,hv,he⟩ := (full_cell_map_iff_compatible_ray_formula em hn f).mp ⟨hf,hs⟩
    refine ⟨v,hv,?_,he⟩
    apply (constructed_map_injective_iff_no_compatible_collisions em hn (gram v) v (fun _ _ => rfl)).mp
    rwa [← he]
  · rintro ⟨v,hv,hc,rfl⟩
    exact ⟨constructed_map_injective_of_no_collisions em hn (gram v) hc v (fun _ _ => rfl),
      constructed_map_preserves_full_cells em hn (gram v) hv v (fun _ _ => rfl),map_star em hn v⟩

theorem rayImages_map (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (v : Fin (ProperClusterIndex.size n) → Fin q → CutReal) :
    rayImages em hn (ProperTreeCoordinates.map v)=v := by
  funext i
  exact map_clusterPoint em hn v i

/-- Prescribed finite Gram data are realized by an arbitrary actual full-cell
map in dimension `q` exactly when they are PSD, have algebraic rank at most
`q`, and satisfy the compatible source entries. -/
theorem exists_actual_full_cell_map_iff (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2 ≤ n) (M : ProperMatrix n) :
    (∃ f : ProjectiveTree n → Fin q → CutReal,
      PreservesFullCells f ∧ f (star em hn)=0 ∧
        ∀ i j, gram (rayImages em hn f) i j=M i j) ↔
      PositiveSemidefinite M ∧ SharpGramFactor.RankAtMost M q ∧ CompatibleEntries M := by
  constructor
  · rintro ⟨f,hf,hs,hM⟩
    have hfactor := (SharpGramFactor.factor_iff_positiveSemidefinite_rank_bound em M).mp
      ⟨rayImages em hn f,hM⟩
    have hEntries := ray_gram_compatible em hn f hf hs
    refine ⟨hfactor.1,hfactor.2,?_⟩
    intro i j hij
    rw [← hM i j]
    exact hEntries i j hij
  · rintro ⟨hPSD,hRank,hEntries⟩
    obtain ⟨v,hv⟩ := SharpGramFactor.exists_factor_of_rank_bound em M hPSD hRank
    refine ⟨ProperTreeCoordinates.map v,
      constructed_map_preserves_full_cells em hn M hEntries v hv,map_star em hn v,?_⟩
    rw [rayImages_map]
    exact hv

/-- Complete finite prescribed-matrix criterion for actual globally injective
full-cell maps in every target dimension. -/
theorem exists_actual_injective_full_cell_map_iff (em : ∀ P : Prop, P ∨ ¬P)
    {n q : ℕ} (hn : 2 ≤ n) (M : ProperMatrix n) :
    (∃ f : ProjectiveTree n → Fin q → CutReal,
      Function.Injective f ∧ PreservesFullCells f ∧ f (star em hn)=0 ∧
        ∀ i j, gram (rayImages em hn f) i j=M i j) ↔
      PositiveSemidefinite M ∧ SharpGramFactor.RankAtMost M q ∧
        CompatibleEntries M ∧ NoCompatibleCollisions M := by
  constructor
  · rintro ⟨f,hi,hf,hs,hM⟩
    obtain ⟨hPSD,hRank,hEntries⟩ := (exists_actual_full_cell_map_iff em hn M).mp ⟨f,hf,hs,hM⟩
    refine ⟨hPSD,hRank,hEntries,?_⟩
    apply (constructed_map_injective_iff_no_compatible_collisions em hn M (rayImages em hn f) hM).mp
    rwa [← full_cell_map_reconstruction em hn f hf hs]
  · rintro ⟨hPSD,hRank,hEntries,hCollision⟩
    obtain ⟨v,hv,hi,hf⟩ := exists_injective_cellwise_map_in_dimension em hn M hPSD hRank hEntries hCollision
    refine ⟨ProperTreeCoordinates.map v,hi,hf,map_star em hn v,?_⟩
    rw [rayImages_map]
    exact hv

/-- Equal ray Gram data determine all target chord distances, including
between points in different source cells. This does not claim that those
distances equal the source intrinsic path metric. -/
theorem equal_ray_gram_preserves_all_target_distances (em : ∀ P : Prop, P ∨ ¬P)
    {n q r : ℕ} (hn : 2 ≤ n)
    (f : ProjectiveTree n → Fin q → CutReal) (g : ProjectiveTree n → Fin r → CutReal)
    (hf : PreservesFullCells f) (hg : PreservesFullCells g)
    (hsf : f (star em hn)=0) (hsg : g (star em hn)=0)
    (hGram : ∀ i j, gram (rayImages em hn f) i j=gram (rayImages em hn g) i j)
    (x y : ProjectiveTree n) :
    CutEuclidean.distanceData.dist (f x) (f y)=CutEuclidean.distanceData.dist (g x) (g y) := by
  have hfe := full_cell_map_reconstruction em hn f hf hsf
  have hge := full_cell_map_reconstruction em hn g hg hsg
  calc
    _ = CutEuclidean.distanceData.dist
        (ProperTreeCoordinates.map (rayImages em hn f) x)
        (ProperTreeCoordinates.map (rayImages em hn f) y) := by rw [← hfe]
    _ = CutEuclidean.distanceData.dist
        (ProperTreeCoordinates.map (rayImages em hn g) x)
        (ProperTreeCoordinates.map (rayImages em hn g) y) :=
      CutEuclideanGram.equal_gram_preserves_distances _ _ hGram _ _
    _ = _ := by rw [← hge]

end PHI1Paper.ProjectiveGramClassification
