module
public import PHI1Paper.RationalFactor
public import PHI1Paper.TreeRayCoordinateBridge

@[expose] public section

namespace PHI1Paper.RationalSystems
open BranchRestriction
open PhiMeans.ChoiceFree PHI1ACFree MaskAlgebra MaskPermutations ClusterHeights
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open ProperTreeCoordinates ProperTreeSymmetry GeneralTreeGram TreeEquivariantExistence
open CanonicalAmbientAction FiniteOrthogonalCongruence NormalizedCompletion SharpGramFactor
open ProjectiveGramClassification TreeFreePairClosure
set_option autoImplicit false
local instance : IsOrderedRing CutReal := CutScalars.orderedRing
attribute [local instance 3000] branchGroup
local notation "NativeC" => CutReal
variable {k n q : ℕ}


open ConeAmbientClassification TreeExactGroupRealization TreeGramStabilizers TreeRayPoints
open SourceCentering SourceConeMetric GeneralConeGram ConeAxis ConeGramClassification ConeFiniteGram
open CutCompactEmbedding TreeTopologicalEmbeddings AlgebraicSelection
variable (em : ∀ P : Prop, P ∨ ¬ P) (hn : 2 ≤ n) (G : Subgroup (P n))


open LinkParity UniformAlgebraicTrees TreeOrbitColorMatrix BracketedReal ConeRankShift
open CanonicalSourceEmbedding TreeRayCoordinateBridge SourceEuclidean TreeFullSymmetry
theorem rational_inverse (m : ℕ) : RatCut (natInverse m) := ⟨_,rfl⟩
theorem rational_augmented {M : ProperMatrix n} (a : RatGram M) : RatGram (augmented M) := by
  intro i j
  refine Fin.cases ?_ (fun x => ?_) i
  · refine Fin.cases ?_ (fun _ => rat_zero) j
    exact rational_inverse _
  · refine Fin.cases rat_zero (fun y => a x y) j

include em in
theorem rational_system (M : ProperMatrix n) (r : RankAtMost M q)
    (p : PositiveSemidefinite M) (a : RatGram M) (c : CompatibleEntries M)
    (v : NoCompatibleCollisions M) (e : TreeGramStabilizers.stabilizer M=G) :
    Available G q ∧ ConeAvailable hn G (q+1) := by
  constructor
  · obtain ⟨w,hw,ha⟩ := rational_algebraic_factor em M p r a
    exact ⟨w,ha,by rw [Valid,hw];exact ⟨c,v,e⟩⟩
  · obtain ⟨w,hw,ha⟩ := rational_algebraic_factor em (augmented M)
      ((augmented_positiveSemidefinite_iff em hn M).mpr p)
      ((augmented_rankAtMost_succ_iff em hn M).mpr r) (rational_augmented a)
    have h := axis_data_of_augmented_factor hn M w (fun i j => congrFun (congrFun hw i) j)
    have g : gram (fun i : Idx n => w i.succ)=M := funext fun i => funext (h.2 i)
    exact ⟨w,ha,h.1,by rw [Valid,g];exact ⟨c,v,e⟩⟩

theorem rational_dot {m : ℕ} {x y : Coordinates m} (a : ∀ i, RatCut (x i))
    (b : ∀ i, RatCut (y i)) : RatCut (dot x y) := by
  induction m with
  | zero => exact rat_zero
  | succ m ih =>
    rw [dot]
    exact ((a 0).mul (b 0)).add (ih (fun i => a i.succ) (fun i => b i.succ))

theorem rational_ray (i : Idx n) (x y : Fin n) : RatCut (rayMatrix em hn i x y) := by
  rw [rayMatrix,clusterPoint_matrix_entry,star_matrix,equi]
  apply RatCut.sub
  · split
    · exact rat_zero
    · split
      · exact rat_zero
      · exact rational_inverse _
  · split
    · exact rat_zero
    · exact rational_inverse _

theorem rational_canonical : RatGram (CanonicalSourceEmbedding.matrix em hn) := by
  intro i j
  rw [matrix_eq_ray_coordinates]
  exact rational_dot (fun _ => rational_ray em hn i _ _) (fun _ => rational_ray em hn j _ _)

include em in
theorem fully_symmetric (r : n.choose 2-1≤q) :
    Available (fullLeafGroup n) q ∧ ConeAvailable hn (fullLeafGroup n) (q+1) := by
  obtain ⟨p,b,c,v⟩ := matrix_valid_and_rank_bound em hn
  apply rational_system em hn _ _ (rankAtMost_mono _ r b) p (rational_canonical em hn) c v
  apply Subgroup.ext
  exact fun σ => ⟨fun _ => True.intro,fun _ => matrix_invariant em hn σ⟩

theorem rational_colours
    (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ}
    (H : Subgroup (Equiv.Perm (Fin n))) :
    ∃ B : ProperMatrix n, RatGram B ∧ Symmetric B ∧
      (∀ i j, ClusterHeights.Compat (ProperTreeCoordinates.cluster i)
        (ProperTreeCoordinates.cluster j) → B i j=0) ∧
      TreeGramStabilizers.stabilizer B=orbitClosure H := by
  obtain ⟨C,hCs,hC0,hCG⟩ := FiniteOrbitColors.exists_symmetric_colour_matrix
    em (@Free n) free_symmetric free_action_iff H
  let B : ProperMatrix n := fun i j => integerCut (C i j)
  refine ⟨B,fun i j => ⟨_,rfl⟩,fun i j => congrArg integerCut (hCs i j),?_,?_⟩
  · intro i j hij
    change integerCut (C i j)=0
    rw [hC0 i j (fun hf => hf hij)]
    rfl
  · have hstab : TreeGramStabilizers.stabilizer B=
        FiniteGramStabilizer.stabilizer (G := Equiv.Perm (Fin n)) C := by
      apply Subgroup.ext
      intro σ
      constructor
      · intro h i j
        exact integerCut_injective (h i j)
      · intro h i j
        exact congrArg integerCut (h i j)
    exact hstab.trans hCG

theorem rational_positive_exact
    (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2≤n)
    (H : Subgroup (Equiv.Perm (Fin n))) :
    ∃ M : ProperMatrix n, RatGram M ∧ PositiveSemidefinite M ∧ CompatibleEntries M ∧
      (∀ a, a≠0 → 0<form M a a) ∧
      HasRank M (ProperClusterIndex.size n) ∧ NoCompatibleCollisions M ∧
      TreeGramStabilizers.stabilizer M=orbitClosure H := by
  obtain ⟨B,bRat,hBs,hB0,hBG⟩ := rational_colours em H
  obtain ⟨δ,hδ,hp⟩ := PositiveDefinitePerturbation.exists_positive_rational_perturbation
    em (ProperCompletionRank.matrix n) (ProperCompletionRank.matrix_psd em hn).1
      (ProperCompletionRank.matrix_positive em hn) B
  let M : ProperMatrix n := fun i j => ProperCompletionRank.matrix n i j+
    ofBase δ*B i j
  have hs : Symmetric M := by
    intro i j
    change ProperCompletionRank.matrix n i j+ofBase δ*B i j=_
    rw [(ProperCompletionRank.matrix_psd em hn).1 i j,hBs i j]
  have hPSD : PositiveSemidefinite M := by
    refine ⟨hs,?_⟩
    intro a
    rcases em (a=0) with ha | ha
    · rw [ha,form_zero_left]
    · exact (hp a ha).le
  have hc : CompatibleEntries M := by
    intro i j hij
    change ProperCompletionRank.matrix n i j+ofBase δ*B i j=_
    rw [hB0 i j hij,mul_zero,_root_.add_zero]
    exact ProperCompletionRank.matrix_compatible i j hij
  have rat : RatGram M := by
    intro i j
    apply RatCut.add
    · exact ⟨_,(RationalTreeCompletion.ofBase_rationalCompletion (cluster i) (cluster j)).symm⟩
    · exact RatCut.mul ⟨δ,rfl⟩ (bRat i j)
  refine ⟨M,rat,hPSD,hc,hp,PositiveDefiniteFullRank.positiveDefinite_hasRank em M hp,
    positive_matrix_no_collisions em M hp,?_⟩
  exact (perturb_stabilizer em B (ofBase δ)
    (PositiveDefinitePerturbation.ofBase_positive hδ).ne').trans hBG


include em in
/-- All exact groups, uniformly, in the full positive-definite range. -/
theorem closed_group (closed : orbitClosure G=G) (b : ProperClusterIndex.size n ≤ q) :
    Available G q ∧ ConeAvailable hn G (q+1) := by
  obtain ⟨M,a,p,c,h,_,v,g⟩ := rational_positive_exact em hn G
  exact rational_system em hn G M
    ((PositiveDefiniteFullRank.positiveDefinite_rankAtMost_iff em M h).mpr b)
    p a c v (g.trans closed)

theorem projective_high (b : ProperClusterIndex.size n ≤ q) (f : ExactProjectiveRealization em hn G q) :
    Available G q := (closed_group em hn G (projective_exact_implies_closed em hn G f) b).1

theorem cone_high (b : ProperClusterIndex.size n ≤ q) (f : ExactConeRealization em hn G (q+1)) :
    ConeAvailable hn G (q+1) := (closed_group em hn G (cone_exact_implies_closed em hn G f) b).2

end PHI1Paper.RationalSystems
