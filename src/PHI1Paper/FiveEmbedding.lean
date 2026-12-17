module
public import PHI1Paper.FiveCoordinates
public import PHI1Paper.FiveStabilizer

@[expose] public section
namespace PHI1Paper.DyadicFive
open PhiMeans.ChoiceFree PHI1ACFree CompactAnalysis
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open ProperTreeCoordinates GeneralTreeGram SharpGramFactor FiniteOrthogonalCongruence
open MaskAlgebra ClusterHeights NormalizedCompletion ProperTreeSymmetry
open TreeEquivariantExistence TreeExactGroupRealization TreeGramStabilizers
open MaskPermutations SupportedClosure
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 5500000
private local instance : IsOrderedRing CutReal := CutScalars.orderedRing
local notation "C" => CutReal
variable (em : ∀ P : Prop, P ∨ ¬P)
attribute [local instance 3500] PHI1Paper.SupportedClosure.leafGroup
attribute [local instance 4000] Quartic.allDec Quartic.exDec

open TreeRayPoints ProjectiveGramClassification SourceMetric SourceCentering
local notation "hn" => (by decide : 2≤5)

theorem reindex {n m : ℕ} (e : n=m) (u : Fin n ≃ Fin m) (f : Fin m → C) :
    finSum (fun i => f (u i))=finSum f := by
  subst m
  exact finSum_reindex u f

theorem column (a : J → C) (k : I) (h : ∀ i : I, k < i → a (index i)=0) :
    combine rays a k=a (index k) * root k := by
  rw [combine_apply,IndexedCompletion.dot_eq_finSum,
    ←reindex size.symm rayOrder (fun i => a i*rays i k)]
  calc
    _ = finSum (fun i : I => if i=k then a (index k)*root k else 0) := by
      apply congrArg finSum
      funext i
      change a (index i)*rays (index i) k=_
      rw [rays,row_index]
      rcases lt_trichotomy i k with l|l|l
      · rw [if_neg l.ne,triangle _ _ l,zero_mul,mul_zero]
      · subst i
        rw [if_pos rfl,unit_diag,one_mul]
      rw [if_neg l.ne',h _ l,zero_mul]
    _ = _ := QuotientTreeEquivariance.finSum_single _ _

include em in
theorem independent (a : J → C) (h : combine rays a=0) : a=0 := by
  have vanish (n : ℕ) (k : I) (m : 25≤k.val+n) : a (index k)=0 := by
    induction n generalizing k with
    | zero => exact (Nat.not_le_of_gt k.isLt m).elim
    | succ n ih =>
      have c := column a k (by
        intro i e
        change k.val < i.val at e
        apply ih i
        apply m.trans
        rw [←Nat.add_assoc,Nat.add_right_comm]
        exact Nat.add_le_add_right e n)
      have z : a (index k)*root k=0 := c.symm.trans (congrFun h k)
      obtain ⟨r,e⟩ := cut_inverse_witness em _ (root_pos k).ne'
      calc
        _ = (r*root k)*a (index k) := by rw [e,one_mul]
        _ = r*(a (index k)*root k) := by ring
        _ = 0 := by rw [z,mul_zero]
  funext i
  have y := vanish 25 (row i) (Nat.le_add_left _ _)
  rw [index_row] at y
  exact y

include em in
theorem definite (a : J → C) (ha : a≠0) : 0<form matrix a a := by
  rw [←rowGram]
  have h := (CutEuclideanGram.positiveSemidefinite_of_factor (gram rays) rays (fun _ _ => rfl)).2 a
  refine lt_of_le_of_ne h ?_
  intro e
  apply ha
  apply independent em
  apply (CutEuclideanGram.dot_self_zero_iff _).mp
  exact (CutCoordinates.form_eq_coordinate_pairing (gram rays) rays (fun _ _ => rfl) a a).symm.trans e.symm

include em in
theorem rank : HasRank matrix 25 := by
  have h := PositiveDefiniteFullRank.positiveDefinite_hasRank em matrix (definite em)
  exact (congrArg (HasRank matrix) size).mp h

def embedding : ProjectiveTree 5 → Coordinates 25 := ProperTreeCoordinates.map rays

theorem rows (i : I) (k : I) :
    rayImages em hn embedding (index i) k=L i k * root k := by
  rw [embedding,rayImages_map,rays,row_index]

include em in
theorem full_cells : PreservesFullCells embedding :=
  constructed_map_preserves_full_cells em hn matrix compatible rays (by rw [rowGram];intros;rfl)

include em in
theorem injective : Function.Injective embedding :=
  constructed_map_injective_of_no_collisions em hn matrix
    (positive_matrix_no_collisions em matrix (definite em)) rays (by rw [rowGram];intros;rfl)

include em in
theorem available (σ : Perm 5) : σ∈A4fixingFifth ↔
    ∃ T : Coordinates 25 ≃ₗ[C] Coordinates 25, PreservesPairing T ∧
      ∀ x, T (embedding x)=embedding (NormalizedTreeSymmetry.projectiveRelabel σ x) := by
  have e := projective_mem_stabilizer_iff_available em hn embedding (full_cells em)
    (map_star em hn rays) σ
  have t : gram (rayImages em hn embedding)=matrix := by rw [embedding,rayImages_map,rowGram]
  rwa [t,exact_group] at e

include em in
theorem action : ∃ ρ : A4fixingFifth →* (Coordinates 25 ≃ₗ[C] Coordinates 25),
    (∀ σ, PreservesPairing (ρ σ)) ∧ ∀ σ x, ρ σ (embedding x)=
      embedding (NormalizedTreeSymmetry.projectiveRelabel σ.val x) := by
  have h : ∀ σ : A4fixingFifth, PSDPermutations.Invariant (gram (rayImages em hn embedding))
      (indexPermutation σ.val) := by
    intro σ
    rw [embedding,rayImages_map,rowGram,←mem_stabilizer_iff,exact_group]
    exact σ.property
  exact ⟨projectiveRepresentation em hn embedding _ h,projectiveRepresentation_pairing em hn embedding _ h,
    projectiveRepresentation_equivariant em hn embedding (full_cells em) (map_star em hn rays) _ h⟩

end PHI1Paper.DyadicFive
