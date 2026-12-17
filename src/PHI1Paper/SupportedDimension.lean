module
public import PHI1Paper.BranchAction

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


open TreeFullSymmetry TreeAlternatingClassification FiniteEvenPermutations
variable (em : ∀ P : Prop, P ∨ ¬ P) (hk : 2 ≤ k)

include em hk in
theorem descend_many (m : ℕ) (e : Fin k → Fin (k+m)) (he : Function.Injective e)
    (G : Subgroup (P k)) (v : Family (k+m) q) (hc : CompatibleEntries (gram v))
    (hv : NoCompatibleCollisions (gram v)) (ha : HasAction e G v) :
    ∃ d, q=d+m ∧ ProjectiveGroupFeasible em hk G d := by
  induction m generalizing q with
  | zero =>
    obtain ⟨ρ,hρ⟩ := FinitePartialPermutation.exists_permutation_matching_injections
      (fun i => i) e (fun _ _ h => h) he
    have eq : e = fun i => ρ i := funext (fun i => (hρ i).symm)
    rw [eq] at ha
    exact ⟨q,rfl,relabeled_action em hk ρ G v hc hv ha⟩
  | succ m ih =>
    let b : Fin k → Fin (k+m) := fun i => ⟨i.val,by omega⟩
    have hb : Function.Injective b := fun _ _ h => Fin.ext (congrArg (@Fin.val (k+m)) h)
    obtain ⟨ρ,hρ⟩ := FinitePartialPermutation.exists_permutation_matching_injections
      (fun i => (b i).succ) e (fun _ _ h => hb (Fin.succ_injective _ h)) he
    have hn : 2 ≤ k+m := by omega
    obtain ⟨q',hq,u,hu⟩ := proj_rank hn ρ v em hc hv
    have hc' : CompatibleEntries (gram u) := by rw [hu]; exact proj_compatible hn ρ v hc
    have hv' : NoCompatibleCollisions (gram u) := by rw [hu]; exact proj_nc hn ρ v em hv
    have ha' : HasAction b G u := by
      intro σ τ ht; rw [hu]; exact descend_action hn ρ v hc hρ G ha σ τ ht
    obtain ⟨d,hd,hf⟩ := ih b hb u hc' hv' ha'
    exact ⟨d,by omega,hf⟩

variable (hn : 2 ≤ n) (hkn : k ≤ n) (e : Fin k → Fin n) (he : Function.Injective e)
    (G : Subgroup (P k)) (H : Subgroup (P n)) (hGH : ContainsAction e G H)

include he hkn hGH in
theorem projective_restriction (hf : ProjectiveGroupFeasible em hn H q) :
    ∃ d, q=d+(n-k) ∧ ProjectiveGroupFeasible em hk G d := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hkn
  obtain ⟨M,hM⟩ := hf
  obtain ⟨hps,hr,hc,hv,ha⟩ := (projective_equivariant_realization_iff em hn H _).mp hM
  obtain ⟨v,hv'⟩ := exists_factor_of_rank_bound em M hps hr
  have eq : gram v=M := funext (fun i => funext (hv' i))
  rw [← eq] at hc hv ha
  rw [Nat.add_sub_cancel_left]
  exact descend_many em hk m e he G v hc hv (fun σ τ ht => ha ⟨τ,hGH σ τ ht⟩)

include he hkn hGH in
theorem cone_restriction (hf : ConeGroupFeasible em hn H q) :
    ∃ d, q=d+(n-k) ∧ ConeGroupFeasible em hk G d := by
  cases q with
  | zero => exact (no_zero_dimensional_group_cone em hn H hf).elim
  | succ q =>
    obtain ⟨d,hd,hf'⟩ := projective_restriction em hk hn hkn e he G H hGH
      ((group_feasibility_shift em hn H).mp hf)
    exact ⟨d+1,by omega,(group_feasibility_shift em hk G).mpr hf'⟩

def Minimum (F : ℕ → Prop) (d : ℕ) : Prop := F d ∧ ∀ j, j < d → ¬F j

include em in
theorem minimum_exists (F : ℕ → Prop) (b : ℕ) (hb : F b) : ∃ d, Minimum F d := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rcases em (∃ j, j < b ∧ F j) with ⟨j,hj,hf⟩|h
    · exact ih j hj hf
    · exact ⟨b,hb,fun j hj hf => h ⟨j,hj,hf⟩⟩

theorem projective_minimum_exists :
    ∃ d, Minimum (ProjectiveGroupFeasible em hn H) d := by
  apply minimum_exists em _ (n.choose 2-1)
  obtain ⟨M,hM⟩ := (projective_fully_symmetric_feasible_iff em hn).mpr (le_refl _)
  obtain ⟨hp,hr,hc,hv,ha⟩ := (projective_equivariant_realization_iff em hn _ _).mp hM
  exact ⟨M,(projective_equivariant_realization_iff em hn H _).mpr
    ⟨hp,hr,hc,hv,fun σ => ha ⟨σ.val,trivial⟩⟩⟩

theorem cone_minimum_exists :
    ∃ d, Minimum (ConeGroupFeasible em hn H) d := by
  obtain ⟨d,hd⟩ := projective_minimum_exists em hn H
  exact ⟨d+1,(least_group_dimension_shift em hn H).mp hd⟩

include he hkn hGH in
theorem supported_projective_bound {d : ℕ} (hd : Minimum (ProjectiveGroupFeasible em hk G) d)
    (hf : ProjectiveGroupFeasible em hn H q) : n-k+d ≤ q := by
  obtain ⟨r,hr,hg⟩ := projective_restriction em hk hn hkn e he G H hGH hf
  have : d ≤ r := Nat.le_of_not_gt (fun h => hd.2 r h hg)
  omega

include he hkn hGH in
theorem supported_cone_bound {d : ℕ} (hd : Minimum (ConeGroupFeasible em hk G) d)
    (hf : ConeGroupFeasible em hn H q) : n-k+d ≤ q := by
  obtain ⟨r,hr,hg⟩ := cone_restriction em hk hn hkn e he G H hGH hf
  have : d ≤ r := Nat.le_of_not_gt (fun h => hd.2 r h hg)
  omega

include he hkn hk in
theorem supported_symmetric_bound (h : ContainsAction e (fullLeafGroup k) H)
    (hf : ProjectiveGroupFeasible em hn H q) : n-k+(k.choose 2-1) ≤ q := by
  obtain ⟨r,hr,hg⟩ := projective_restriction em (by omega) hn hkn e he _ H h hf
  have := (projective_fully_symmetric_feasible_iff em (by omega : 2≤k)).mp hg
  omega

include he hkn in
theorem supported_alternating_bound (hk3 : 3 ≤ k) (h : ContainsAction e (alternating k) H)
    (hf : ProjectiveGroupFeasible em hn H q) : n-k+(k.choose 2-1) ≤ q := by
  obtain ⟨r,hr,hg⟩ := projective_restriction em (by omega) hn hkn e he _ H h hf
  have := (projective_alternating_feasible_iff em hk3).mp hg
  omega

theorem A4_bound (h4 : 4 ≤ n) (a : Fin 4 → Fin n) (ha : Function.Injective a)
    (h : ContainsAction a (alternating 4) H) (hf : ProjectiveGroupFeasible em hn H q) :
    n+1 ≤ q := by
  have hq := supported_alternating_bound em hn h4 a ha H (by decide) h hf
  have : Nat.choose 4 2=6 := by decide
  omega

end PHI1Paper.BranchRestriction
