module
public import PHI1Paper.LocalReduction
public import PHI1Paper.SmallLeafExact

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


open SupportedClosure FinitePartialPermutation
def singleSwap (a b : Fin n) := supported {i | i=a ∨ i=b}
theorem singleSwap_iff (a b : Fin n) (hab : a≠b) (σ : P n) :
    σ ∈ singleSwap a b ↔ σ=Equiv.refl _ ∨ σ=swap a b := by
  constructor
  · intro h
    exact identity_or_swap hab σ (Equiv.refl _) (fun i hi hj =>
      h i (fun g => Or.elim g hi hj))
  · rintro (rfl|rfl)
    · exact (singleSwap _ _).one_mem
    · exact fun i h => swap_fixed (fun g => h (.inl g)) (fun g => h (.inr g))

theorem pair_extension (h : k ≤ n) (x y : Fin k) (hxy : x≠y) (a b : Fin n) (hab : a≠b) :
    ∃ e : Fin k → Fin n, Function.Injective e ∧ e x=a ∧ e y=b := by
  let f : Fin k → Fin n := fun i => ⟨i.val,by omega⟩
  have hf : Function.Injective f := fun _ _ g => Fin.ext (congrArg (@Fin.val n) g)
  let z (u v : Fin n) (i : Fin 2) := if i=0 then u else v
  have inj (u v : Fin n) (hu : u≠v) : Function.Injective (z u v) := by
    intro i j he
    unfold z at he
    split at he <;> split at he <;> omega
  obtain ⟨ρ,hρ⟩ := exists_permutation_matching_injections (z (f x) (f y)) (z a b)
    (inj _ _ (fun he => hxy (hf he))) (inj _ _ hab)
  exact ⟨fun i => ρ (f i),fun _ _ he => hf (ρ.injective he),hρ 0,hρ 1⟩

theorem singleSwap_action (e : Fin k → Fin n) (x y : Fin k) :
    ContainsAction e (singleSwap x y) (singleSwap (e x) (e y)) := by
  intro σ τ ht i hi
  by_cases he : ∃ j, e j=i
  · obtain ⟨j,rfl⟩ := he
    rw [ht.1,σ.property j (fun h => Or.elim h (fun u => hi (.inl (congrArg e u)))
      (fun u => hi (.inr (congrArg e u))))]
  · exact ht.2 i (fun j hj => he ⟨j,hj⟩)

variable (em : ∀ P : Prop, P ∨ ¬ P)

theorem feasible_mono (hn : 2 ≤ n) (G : Subgroup (P n)) {r : ℕ} (h : q ≤ r)
    (hf : ProjectiveGroupFeasible em hn G q) : ProjectiveGroupFeasible em hn G r := by
  obtain ⟨M,hM⟩ := hf
  obtain ⟨p,rk,c,v,g⟩ := (projective_equivariant_realization_iff em hn G M).mp hM
  exact ⟨M,(projective_equivariant_realization_iff em hn G M).mpr
    ⟨p,rankAtMost_mono _ h rk,c,v,g⟩⟩

def SwapGram (a b : Fin n) (r : ℕ) := ∃ M : ProperMatrix n, PositiveSemidefinite M ∧
  RankAtMost M r ∧ CompatibleEntries M ∧ NoCompatibleCollisions M ∧
  PSDPermutations.Invariant M (indexPermutation (swap a b))

theorem swapGram_iff (hn : 2 ≤ n) (a b : Fin n) (hab : a≠b) :
    SwapGram a b q ↔ ProjectiveGroupFeasible em hn (singleSwap a b) q := by
  constructor
  · rintro ⟨M,p,r,c,v,g⟩
    refine ⟨M,(projective_equivariant_realization_iff em hn _ M).mpr ⟨p,r,c,v,?_⟩⟩
    intro σ
    rcases (singleSwap_iff a b hab _).mp σ.property with he|he
    · rw [he,indexPermutation_identity]; exact fun _ _ => rfl
    · rw [he]; exact g
  · rintro ⟨M,hM⟩
    obtain ⟨p,r,c,v,g⟩ := (projective_equivariant_realization_iff em hn _ M).mp hM
    exact ⟨M,p,r,c,v,g ⟨_,(singleSwap_iff a b hab _).mpr (.inr rfl)⟩⟩

theorem swap_reduction (hk : 2 ≤ k) (h : k ≤ n) (x y : Fin k) (hxy : x≠y)
    (a b : Fin n) (hab : a≠b) (r : ℕ) (no : ¬ SwapGram x y r)
    (hf : ProjectiveGroupFeasible em (by omega : 2 ≤ n) (singleSwap a b) q) :
    n-k+(r+1) ≤ q := by
  obtain ⟨e,he,rfl,rfl⟩ := pair_extension h x y hxy a b hab
  obtain ⟨d,hd,hf'⟩ := projective_restriction em hk _ h e he _ _ (singleSwap_action e x y) hf
  have hh : ¬ d ≤ r := fun le => no ((swapGram_iff em hk x y hxy).mpr (feasible_mono em hk _ le hf'))
  omega

def swapThreshold (n : ℕ) := if n = 4 then 5 else n+2

theorem transposition_dimension_iff :
    (∀ m r : ℕ, ∀ h : 4≤m, ∀ a b : Fin m, a≠b →
      (ProjectiveGroupFeasible em (by omega : 2≤m) (singleSwap a b) r → swapThreshold m ≤ r) ∧
      (ConeGroupFeasible em (by omega : 2≤m) (singleSwap a b) r → swapThreshold m+1 ≤ r)) ↔
    (¬ SwapGram (0 : Fin 4) 1 4) ∧ (¬ SwapGram (0 : Fin 5) 1 6) := by
  constructor
  · intro h
    constructor
    · intro g
      have he := (h 4 4 (by decide) 0 1 (by decide)).1
        ((swapGram_iff em (by decide) _ _ (by decide)).mp g)
      exact (by decide : ¬ swapThreshold 4 ≤ 4) he
    · intro g
      have he := (h 5 6 (by decide) 0 1 (by decide)).1
        ((swapGram_iff em (by decide) _ _ (by decide)).mp g)
      exact (by decide : ¬ swapThreshold 5 ≤ 6) he
  · rintro ⟨g4,g5⟩ m r hm a b hab
    have hp (d : ℕ) (hf : ProjectiveGroupFeasible em (by omega : 2≤m) (singleSwap a b) d) :
        swapThreshold m ≤ d := by
      by_cases he : m=4
      · have := swap_reduction em (by decide) hm 0 1 (by decide) a b hab 4 g4 hf
        rw [swapThreshold,if_pos he]; omega
      · have := swap_reduction em (by decide) (by omega : 5≤m) 0 1 (by decide) a b hab 6 g5 hf
        rw [swapThreshold,if_neg he]; omega
    refine ⟨hp r,?_⟩
    intro hf
    cases r with
    | zero => exact (no_zero_dimensional_group_cone em _ _ hf).elim
    | succ r => exact Nat.succ_le_succ (hp r ((group_feasibility_shift em _ _).mp hf))

end PHI1Paper.BranchRestriction
