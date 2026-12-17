module
public import PHI1Paper.FourSymmetryTest

@[expose] public section
namespace PHI1Paper.Quartic
open PhiMeans.ChoiceFree PHI1ACFree CompactAnalysis
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open ProperTreeCoordinates GeneralTreeGram SharpGramFactor FiniteOrthogonalCongruence
open MaskAlgebra ClusterHeights BranchRestriction LinkParity NormalizedCompletion
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000
local instance : IsOrderedRing CutReal := CutScalars.orderedRing
local notation "C" => CutReal
variable (em : ∀ P : Prop, P ∨ ¬P)
open TreeEquivariantExistence TreeExactGroupRealization TreeGramStabilizers ProperTreeSymmetry
open FinitePartialPermutation
attribute [local instance 3000] branchGroup
attribute [local instance 4000] allDec exDec
local notation "hn" => (by decide : 2≤4)

open CanonicalTreeSymmetry MaskPermutations

def shifted (v : Family 4 4) (ρ : P 4) : Family 4 4 :=
  fun i => v (indexPermutation ρ.symm i)

theorem shift_entries (ρ : P 4) {v : Family 4 4} (h : CompatibleEntries (gram v)) :
    CompatibleEntries (gram (shifted v ρ)) := by
  intro i j g
  have f := h (indexPermutation ρ.symm i) (indexPermutation ρ.symm j)
  rw [cluster_indexPermutation,cluster_indexPermutation,AtomSymmetry.completion_relabel] at f
  exact f (compat_relabel _ g)

theorem shift_admissible (ρ : P 4) {a : Idx → C} (h : Admissible (n:=4) a) :
    Admissible (n:=4) (fun i => a (indexPermutation ρ i)) := by
  refine ⟨fun i => h.1 _,?_⟩
  intro i j hi hj
  have f := h.2 _ _ hi hj
  rw [cluster_indexPermutation,cluster_indexPermutation] at f
  have g := compat_relabel ρ.symm f
  rw [relabel_inverse,relabel_inverse] at g
  exact g

theorem shift_combination (v : Family 4 4) (ρ : P 4) (a : Idx → C) :
    combine (shifted v ρ) a = combine v (fun i => a (indexPermutation ρ i)) := by
  funext k
  rw [combine_apply,combine_apply,IndexedCompletion.dot_eq_finSum,IndexedCompletion.dot_eq_finSum]
  let σ := indexPermutation ρ
  rw [←finSum_reindex σ (fun i => a i * shifted v ρ i k)]
  apply congrArg finSum
  funext i
  change a (σ i)*v (σ.symm (σ i)) k=a (σ i)*v i k
  rw [σ.symm_apply_apply]

theorem shift_nc (ρ : P 4) {v : Family 4 4} (h : NoCompatibleCollisions (gram v)) :
    NoCompatibleCollisions (gram (shifted v ρ)) := by
  intro a b ha hb e
  have t := (CutEuclideanGram.coordinate_collision_iff _ (shifted v ρ) (fun _ _ => rfl) a b).mpr e
  rw [shift_combination,shift_combination] at t
  have u := h _ _ (shift_admissible ρ ha) (shift_admissible ρ hb)
    ((CutEuclideanGram.coordinate_collision_iff _ v (fun _ _ => rfl) _ _).mp t)
  funext i
  have y := congrFun u ((indexPermutation ρ).symm i)
  rw [Equiv.apply_symm_apply] at y
  exact y

def Maps (ρ : P 4) (p q : Mask4) := Scanned fun s =>
    p (code4 ((ρ.trans s).trans ρ.symm))=q (code4 s)

theorem shift_found {ρ : P 4} {p q : Mask4} (h : Found p) (map : Maps ρ p q) : Found q := by
  obtain ⟨v,c,n,e⟩ := h
  refine ⟨shifted v ρ,shift_entries ρ c,shift_nc ρ n,?_⟩
  intro s
  change s ∈ stabilizer (relabelMatrix (gram v) ρ) ↔ _
  rw [mem_relabel_stabilizer_iff,e]
  change p (code4 ((ρ.trans s).trans ρ.symm))=true ↔ _
  rw [scanned map s]

theorem move_double : ∀ i : Fin 3, Maps (swap 2 i.succ) (half4 1) (half4 i) := by
  unfold Maps Scanned
  decide
theorem move_third : ∀ i, Maps (swap 3 i) (third4 3) (third4 i) := by
  unfold Maps Scanned
  decide
theorem move_quarter : ∀ i : Fin 3, Maps (swap 2 i.succ) (quarter4 1) (quarter4 i) := by
  unfold Maps Scanned
  decide

theorem by_code (a b : P 4) : code4 a=code4 b ↔ a=b :=
  ⟨equal_of_code,congrArg code4⟩
theorem unit_iff (s : P 4) : unit4 (code4 s)=true ↔ s=Equiv.refl _ := by
  rw [unit4,decide_eq_true_eq,by_code]
theorem half_iff (s : P 4) (i : Fin 3) :
    half4 i (code4 s)=true ↔ s=Equiv.refl _ ∨ s=double i := by
  rw [half4,Bool.or_eq_true,unit_iff,decide_eq_true_eq,by_code]
theorem third_iff (s : P 4) (i : Fin 4) :
    third4 i (code4 s)=true ↔ s=Equiv.refl _ ∨ s=third i ∨ s=(third i).symm := by
  rw [third4,Bool.or_eq_true,unit_iff,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq,by_code,by_code]
theorem quarter_iff (s : P 4) (i : Fin 3) :
    quarter4 i (code4 s)=true ↔ s=Equiv.refl _ ∨ s=double i ∨ s=quarter i ∨ s=(quarter i).symm := by
  rw [quarter4,Bool.or_eq_true,half_iff,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq,by_code,by_code,or_assoc]

#print axioms quarter_iff
end PHI1Paper.Quartic
