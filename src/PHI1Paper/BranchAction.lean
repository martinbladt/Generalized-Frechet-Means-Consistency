module
public import PHI1Paper.BranchRank

@[expose] public section

namespace PHI1Paper.BranchRestriction
open PhiMeans.ChoiceFree PHI1ACFree MaskAlgebra MaskPermutations ClusterHeights
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open ProperTreeCoordinates ProperTreeSymmetry GeneralTreeGram TreeEquivariantExistence
open CanonicalAmbientAction FiniteOrthogonalCongruence NormalizedCompletion SharpGramFactor
open ProjectiveGramClassification TreeFreePairClosure
set_option autoImplicit false
local instance : IsOrderedRing CutReal := CutScalars.orderedRing
attribute [local instance 3000] branchGroup
local notation "C" => CutReal
variable {k n q : ℕ}


open PHI1Equivariance.PermutationAction

/-- The permutation τ acts as σ on the given injection, fixing its complement. -/
def Tracks (e : Fin k → Fin n) (σ : P k) (τ : P n) : Prop :=
  (∀ i, τ (e i) = e (σ i)) ∧ (∀ x, (∀ i, e i ≠ x) → τ x=x)

def ContainsAction (e : Fin k → Fin n) (G : Subgroup (P k)) (H : Subgroup (P n)) : Prop :=
  ∀ σ : G, ∀ τ, Tracks e σ.val τ → τ ∈ H

def HasAction (e : Fin k → Fin n) (G : Subgroup (P k)) (v : Family n q) : Prop :=
  ∀ σ : G, ∀ τ, Tracks e σ.val τ → PSDPermutations.Invariant (gram v) (indexPermutation τ)

theorem tracking_exists (e : Fin k → Fin n) (he : Function.Injective e) (σ : P k) :
    ∃ τ, Tracks e σ τ := by
  obtain ⟨τ,hτ⟩ := FinitePartialPermutation.exists_permutation_matching_injections e
    (fun i => e (σ i)) he (fun _ _ h => σ.injective (he h))
  -- An arbitrary extension may move the complement. Keep the action on
  -- the image, replacing the complementary permutation by the identity.
  let f (π : P n) (x : Fin n) :=
    if ∃ i, e i = x then π x else x
  have on_image (π : P n) (i : Fin k) : f π (e i) = π (e i) :=
    if_pos ⟨i,rfl⟩
  have off (π : P n) (x : Fin n) (h : ¬∃ i, e i = x) : f π x=x := if_neg h
  have inv (i : Fin k) : τ.symm (e i) = e (σ.symm i) := by
    apply τ.injective; rw [τ.apply_symm_apply,hτ,σ.apply_symm_apply]
  have left : Function.LeftInverse (f τ.symm) (f τ) := by
    intro x
    by_cases h : ∃ i, e i=x
    · obtain ⟨i,rfl⟩ := h
      rw [on_image,hτ,on_image,inv,σ.symm_apply_apply]
    · rw [off _ _ h,off _ _ h]
  have right : Function.RightInverse (f τ.symm) (f τ) := by
    intro x
    by_cases h : ∃ i, e i=x
    · obtain ⟨i,rfl⟩ := h
      rw [on_image,inv,on_image,hτ,σ.apply_symm_apply]
    · rw [off _ _ h,off _ _ h]
  exact ⟨⟨f τ,f τ.symm,left,right⟩,fun i => (on_image τ i).trans (hτ i),
    fun x h => off τ x (fun ⟨i,hi⟩ => h i hi)⟩

def extend (σ : P n) : P (n+1) where
  toFun := Fin.cases 0 (fun i => (σ i).succ)
  invFun := Fin.cases 0 (fun i => (σ.symm i).succ)
  left_inv i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact congrArg Fin.succ (σ.symm_apply_apply j)
  right_inv i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact congrArg Fin.succ (σ.apply_symm_apply j)

def conjBy (ρ σ : P n) : P n := (ρ.symm.trans σ).trans ρ
theorem conjBy_apply (ρ σ : P n) (i : Fin n) : conjBy ρ σ (ρ i) = ρ (σ i) := by
  change ρ (σ (ρ.symm (ρ i))) = _
  rw [ρ.symm_apply_apply]

theorem descend_action (hn : 2 ≤ n) (ρ : P (n+1)) (v : Family (n+1) q)
    (hc : CompatibleEntries (gram v)) {e : Fin k → Fin (n+1)} {b : Fin k → Fin n}
    (hm : ∀ i, ρ (b i).succ=e i)
    (G : Subgroup (P k)) (ha : HasAction e G v) : HasAction b G (proj hn ρ v) := by
  intro σ τ ht
  let π := conjBy ρ (extend τ)
  have hz : π (ρ 0)=ρ 0 := conjBy_apply _ _ _
  have hs (j : Fin n) : π (ρ j.succ)=ρ (τ j).succ := conjBy_apply _ _ _
  apply proj_invariant hn ρ v hc hz hs
  apply ha σ π
  constructor
  · intro i; rw [← hm,hs,ht.1,hm]
  · intro x h
    obtain ⟨j,rfl⟩ := ρ.surjective x
    revert h
    refine Fin.cases (fun _ => hz) (fun y hy => ?_) j
    rw [hs,ht.2 y (fun i hi => hy i (by rw [← hm,hi]))]

theorem permute_admissible (ρ : P n) {a : Idx n → C} (h : Admissible a) :
    Admissible (permute (indexPermutation ρ) a) := by
  refine ⟨fun _ => h.1 _,?_⟩
  intro i j hi hj
  have hc := CanonicalTreeSymmetry.compat_relabel ρ
    (h.2 ((indexPermutation ρ).symm i) ((indexPermutation ρ).symm j) hi hj)
  rw [← cluster_indexPermutation,← cluster_indexPermutation,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hc
  exact hc

def reindex (ρ : P n) (v : Family n q) : Family n q := fun i => v (indexPermutation ρ i)

theorem reindex_nc (ρ : P n) (v : Family n q) (hv : NoCompatibleCollisions (gram v)) :
    NoCompatibleCollisions (gram (reindex ρ v)) := by
  intro a b ha hb h
  have hc := (CutEuclideanGram.coordinate_collision_iff _ (reindex ρ v) (fun _ _ => rfl) a b).mpr h
  have he := hv _ _ (permute_admissible ρ ha) (permute_admissible ρ hb)
    ((CutEuclideanGram.coordinate_collision_iff _ v (fun _ _ => rfl) _ _).mp (by
      rw [combine_permute,combine_permute]; exact hc))
  funext i
  have hi := congrFun he (indexPermutation ρ i)
  rw [permute,permute,Equiv.symm_apply_apply] at hi
  exact hi

theorem relabeled_action (em : ∀ P : Prop, P ∨ ¬ P) (hn : 2 ≤ n)
    (ρ : P n) (G : Subgroup (P n)) (v : Family n q)
    (hc : CompatibleEntries (gram v)) (hv : NoCompatibleCollisions (gram v))
    (ha : HasAction (fun i => ρ i) G v) :
    ProjectiveGroupFeasible em hn G q := by
  let w := reindex ρ v
  have h := (factor_iff_positiveSemidefinite_rank_bound em (gram w) (d:=q)).mp
    ⟨w,fun _ _ => rfl⟩
  refine ⟨gram w,(projective_equivariant_realization_iff em hn G _).mpr
    ⟨h.1,h.2,?_,reindex_nc ρ v hv,?_⟩⟩
  · intro i j hij
    change gram v (indexPermutation ρ i) (indexPermutation ρ j) = _
    rw [hc _ _ (by rw [cluster_indexPermutation,cluster_indexPermutation]
                   exact CanonicalTreeSymmetry.compat_relabel ρ hij),
      cluster_indexPermutation,cluster_indexPermutation,AtomSymmetry.completion_relabel]
  · intro σ i j
    have hi := ha σ (conjBy ρ σ.val) ⟨conjBy_apply _ _,fun x hx => by
      obtain ⟨y,hy⟩ := ρ.surjective x
      exact (hx y hy).elim⟩
    have eq (x : Idx n) : indexPermutation ρ (indexPermutation σ.val x) =
        indexPermutation (conjBy ρ σ.val) (indexPermutation ρ x) := by
      have e : σ.val.trans ρ = ρ.trans (conjBy ρ σ.val) :=
        Equiv.ext (fun l => (conjBy_apply ρ σ.val l).symm)
      have es := congrArg indexPermutation e
      rw [indexPermutation_composition,indexPermutation_composition] at es
      exact DFunLike.congr_fun es x
    change gram v (indexPermutation ρ (indexPermutation σ.val i))
      (indexPermutation ρ (indexPermutation σ.val j)) = _
    rw [eq,eq]
    exact hi _ _

end PHI1Paper.BranchRestriction
