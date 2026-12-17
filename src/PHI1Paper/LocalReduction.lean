module
public import PHI1Paper.SupportMinimum
public import PHI1Paper.TreeAmbientNormalization
public import PHI1Paper.TreeThreeLeafModels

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


open SupportedClosure SourceCentering SourceConeMetric TreeRayPoints GeneralConeGram ConeGramClassification
open ConeFiniteGram TreeAmbientNormalization TreeThreeLeafModels TreeThreeLeafClassification
variable (em : ∀ P : Prop, P ∨ ¬ P) (hn : 2 ≤ n)

def trivialLeaves (n : ℕ) := supported (∅ : Set (Fin n))
theorem trivial_eq (σ : trivialLeaves n) : σ.val = Equiv.refl _ :=
  Equiv.ext (fun x => σ.property x (fun h => h))

theorem trivial_action (e : Fin k → Fin n) (H : Subgroup (P n)) :
    ContainsAction e (trivialLeaves k) H := by
  intro σ τ ht
  rw [trivial_eq] at ht
  have heq := tracks_unique e ht
    (show Tracks e (Equiv.refl _) (Equiv.refl _) from ⟨fun _ => rfl,fun _ _ => rfl⟩)
  rw [heq]; exact H.one_mem

def Realizable (n q : ℕ) : Prop :=
  ∃ f : ProjectiveTree n → Coordinates q, Function.Injective f ∧ PreservesFullCells f
def ConeRealizable (n q : ℕ) : Prop :=
  ∃ f : ConeTree n → Coordinates q, Function.Injective f ∧ PreservesFullConeCells f

theorem free_projective :
    Realizable n q ↔ ProjectiveGroupFeasible em hn (trivialLeaves n) q := by
  constructor
  · rintro ⟨f,hi,hf⟩
    let M := gram (rayImages em hn (projectiveCentered em hn f))
    obtain ⟨hp,hr,hc,hv⟩ := (exists_actual_injective_full_cell_map_iff em hn M (q:=q)).mp
      ⟨_,(projectiveCentered_injective_iff em hn f).mpr hi,projectiveCentered_full_cells em hn f hf,
        projectiveCentered_star em hn f,fun _ _ => rfl⟩
    refine ⟨M,(projective_equivariant_realization_iff em hn _ M).mpr ⟨hp,hr,hc,hv,?_⟩⟩
    intro σ
    rw [trivial_eq,indexPermutation_identity]
    exact fun _ _ => rfl
  · rintro ⟨_,f,hi,hf,_⟩; exact ⟨f,hi,hf⟩

theorem free_cone :
    ConeRealizable n q ↔ ConeGroupFeasible em hn (trivialLeaves n) q := by
  constructor
  · rintro ⟨f,hi,hf⟩
    let M := gram (coneRayImages em hn (coneCentered f))
    obtain ⟨hp,hr,hc,hv⟩ := (exists_actual_injective_full_cone_map_iff em hn M (q:=q)).mp
      ⟨_,(coneCentered_injective_iff f).mpr hi,coneCentered_full_cells f hf,
        coneCentered_origin f,fun _ _ => rfl⟩
    refine ⟨M,(cone_equivariant_realization_iff em hn _ M).mpr ⟨hp,hr,hc,hv,?_⟩⟩
    intro σ
    rw [trivial_eq,indexPermutation_identity]
    exact fun _ _ => rfl
  · rintro ⟨_,f,hi,hf,_⟩; exact ⟨f,hi,hf⟩

include em in
theorem unlabelled_restriction (hk : 2 ≤ k) (hkn : k ≤ n) (hf : Realizable n q) :
    ∃ d, q=d+(n-k) ∧ Realizable k d := by
  let e : Fin k → Fin n := fun i => ⟨i.val,by omega⟩
  have he : Function.Injective e := fun _ _ h => Fin.ext (congrArg (@Fin.val n) h)
  have h := (free_projective em (by omega : 2 ≤ n)).mp hf
  obtain ⟨d,hd,hg⟩ := projective_restriction em hk _ hkn e he _ _ (trivial_action e _) h
  exact ⟨d,hd,(free_projective em hk).mpr hg⟩

include em in
theorem three_lower (hf : Realizable 3 q) : 2 ≤ q := by
  obtain ⟨_,f,hi,hc,hs,_⟩ := (free_projective em (by decide : 2 ≤ 3)).mp hf
  obtain ⟨x,y,z,h,hq,he⟩ := actual_embedding_has_parameters em f hi hc hs
  rcases (projective_dimension_strata em q x y z h).mp ⟨f,hi,hc,hs,he⟩ with ⟨_,h'⟩|⟨_,h'⟩ <;> omega

include em in
theorem baseline_dimension (h : 3 ≤ n) (hf : Realizable n q) : n-1 ≤ q := by
  obtain ⟨d,hd,hg⟩ := unlabelled_restriction em (by decide) h hf
  have := three_lower em hg
  omega

include em in
theorem cone_of_projective_bound (hn' : 2 ≤ n) (b : ℕ)
    (h : ∀ r, Realizable n r → b ≤ r) (hf : ConeRealizable n q) : b+1 ≤ q := by
  have hc := (free_cone em hn').mp hf
  cases q with
  | zero => exact (no_zero_dimensional_group_cone em _ _ hc).elim
  | succ r => exact Nat.succ_le_succ (h _ ((free_projective em hn').mpr
      ((group_feasibility_shift em hn' _).mp hc)))

include em in
theorem baseline_cone_dimension (h : 3 ≤ n) (hf : ConeRealizable n q) : n ≤ q := by
  have := cone_of_projective_bound em (by omega) _ (fun _ => baseline_dimension em h) hf
  omega

/-- The complete universal local dimension obstruction is equivalent to
excluding one finite native Gram problem, at four leaves in dimension 3. -/
def FourGram3 : Prop := ∃ M : ProperMatrix 4, PositiveSemidefinite M ∧ RankAtMost M 3 ∧
    CompatibleEntries M ∧ NoCompatibleCollisions M

include em in
theorem local_dimension_iff :
    (∀ m r : ℕ, 4 ≤ m → (Realizable m r → m ≤ r) ∧ (ConeRealizable m r → m+1 ≤ r)) ↔
      ¬ FourGram3 := by
  have eq : Realizable 4 3 ↔ FourGram3 := by
    rw [free_projective em (by decide : 2≤4)]
    constructor
    · rintro ⟨M,h⟩
      obtain ⟨p,r,c,v,_⟩ := (projective_equivariant_realization_iff em _ _ _).mp h
      exact ⟨M,p,r,c,v⟩
    · rintro ⟨M,p,r,c,v⟩
      refine ⟨M,(projective_equivariant_realization_iff em _ _ _).mpr ⟨p,r,c,v,?_⟩⟩
      intro σ; rw [trivial_eq,indexPermutation_identity]; exact fun _ _ => rfl
  constructor
  · intro hh hg
    have := (hh 4 3 (by decide)).1 (eq.mpr hg)
    omega
  · intro h m r hm
    have hp (d : ℕ) (hf : Realizable m d) : m ≤ d := by
      obtain ⟨b,hb,hf'⟩ := unlabelled_restriction em (by decide) hm hf
      have := baseline_dimension em (by decide) hf'
      have ht : b≠3 := fun e => h (eq.mp (e ▸ hf'))
      omega
    exact ⟨hp r,cone_of_projective_bound em (by omega) m hp⟩

end PHI1Paper.BranchRestriction
