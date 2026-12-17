module
public import PHI1Paper.TreeExactGroupRealization
public import PHI1Paper.TreeAlternatingClassification
public import PHI1Paper.WordParity

@[expose] public section

/-! Orbit closure for supported permutations, on the actual proper clusters. -/
namespace PHI1Paper.SupportedClosure
open PhiMeans.ChoiceFree PHI1ACFree MaskAlgebra MaskPermutations ClusterHeights
open ProperTreeCoordinates ProperTreeSymmetry TreePairOrbits TreeFreePairClosure
open TreeAlternatingOrbits FinitePartialPermutation FiniteEvenPermutations
open TreeExactGroupRealization TreeEquivariantExistence
set_option autoImplicit false

local instance (priority := 3000) leafGroup (n : ℕ) : Group (Equiv.Perm (Fin n)) :=
  leafPermutationGroup n

variable {n : ℕ}
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def supported (B : Set (Fin n)) : Subgroup (Perm n) where
  carrier := fun σ => ∀ t ∉ B, σ t = t
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro σ τ hσ hτ t ht
    change σ (τ t) = t
    rw [hτ t ht,hσ t ht]
  inv_mem' := by
    intro σ h t ht
    change σ.symm t = t
    exact σ.injective ((σ.apply_symm_apply t).trans (h t ht).symm)

def supportedAlt (B : Set (Fin n)) : Subgroup (Perm n) where
  carrier := fun σ => σ ∈ supported B ∧ σ ∈ alternating n
  one_mem' := ⟨(supported B).one_mem,(alternating n).one_mem⟩
  mul_mem' := fun h g => ⟨(supported B).mul_mem h.1 g.1,(alternating n).mul_mem h.2 g.2⟩
  inv_mem' := fun h => ⟨(supported B).inv_mem h.1,(alternating n).inv_mem h.2⟩

theorem pair_free (hn : 3 ≤ n) (t a b : Fin n) (ha : t ≠ a) (hb : t ≠ b) (hab : a ≠ b) :
    Free (pairIndex hn t a ha) (pairIndex hn t b hb) := by
  unfold Free
  rw [cluster_pairIndex,cluster_pairIndex]
  rintro (h|h|h)
  · exact h t ((member_pairMask_iff t a t).mpr (.inl rfl)) ((member_pairMask_iff t b t).mpr (.inl rfl))
  · exact ((member_pairMask_iff t b a).mp (member_of_below h
      ((member_pairMask_iff t a a).mpr (.inr rfl)))).elim ha.symm hab
  · exact ((member_pairMask_iff t a b).mp (member_of_below h
      ((member_pairMask_iff t b b).mpr (.inr rfl)))).elim hb.symm hab.symm

theorem cluster_image (σ : Perm n) (i : Fin (ProperClusterIndex.size n)) :
    cluster (σ • i) = relabel σ (cluster i) := cluster_indexPermutation σ i

theorem common_leaf (σ τ : Perm n) (t a b c d : Fin n) (hab : a ≠ b)
    (h : pairMask (τ t) (τ c) = pairMask (σ t) (σ a))
    (g : pairMask (τ t) (τ d) = pairMask (σ t) (σ b)) : σ t = τ t := by
  have ha : Member (τ t) (pairMask (σ t) (σ a)) := h ▸
    (member_pairMask_iff _ _ _).mpr (.inl rfl)
  have hb : Member (τ t) (pairMask (σ t) (σ b)) := g ▸
    (member_pairMask_iff _ _ _).mpr (.inl rfl)
  rcases (member_pairMask_iff _ _ _).mp ha with u|u
  · exact u.symm
  rcases (member_pairMask_iff _ _ _).mp hb with v|v
  · exact v.symm
  exact (hab (σ.injective (u.symm.trans v))).elim

/-- Every leaf fixed by an entire subgroup is still fixed in its closure. -/
theorem fixed_leaf (hn : 3 ≤ n) (H : Subgroup (Perm n)) (σ : Perm n) (hσ : σ ∈ orbitClosure H)
    (t : Fin n) (fix : ∀ τ ∈ H, τ t = t) : σ t = t := by
  have two : ∃ a b : Fin n, t ≠ a ∧ t ≠ b ∧ a ≠ b := by
    by_cases h0 : t.val = 0
    · exact ⟨⟨1,by omega⟩,⟨2,by omega⟩,by intro h; have he := congrArg Fin.val h; dsimp at he; omega,by intro h; have he := congrArg Fin.val h; dsimp at he; omega,by intro h; have he := congrArg Fin.val h; dsimp at he; omega⟩
    by_cases h1 : t.val = 1
    · exact ⟨⟨0,by omega⟩,⟨2,by omega⟩,by intro h; have he := congrArg Fin.val h; dsimp at he; omega,by intro h; have he := congrArg Fin.val h; dsimp at he; omega,by intro h; have he := congrArg Fin.val h; dsimp at he; omega⟩
    exact ⟨⟨0,by omega⟩,⟨1,by omega⟩,by intro h; have he := congrArg Fin.val h; dsimp at he; omega,by intro h; have he := congrArg Fin.val h; dsimp at he; omega,by intro h; have he := congrArg Fin.val h; dsimp at he; omega⟩
  obtain ⟨a,b,ha,hb,hab⟩ := two
  obtain ⟨τ,hτ,he⟩ := hσ _ _ (pair_free hn t a b ha hb hab)
  apply Eq.trans _ (fix τ hτ)
  rcases he with ⟨h,g⟩|⟨h,g⟩
  · have u := congrArg cluster h
    have v := congrArg cluster g
    simp only [cluster_image,cluster_pairIndex,relabel_pairMask] at u v
    exact common_leaf σ τ t a b a b hab u v
  · have u := congrArg cluster h
    have v := congrArg cluster g
    simp only [cluster_image,cluster_pairIndex,relabel_pairMask] at u v
    exact common_leaf σ τ t a b b a hab v u

theorem supported_closed (hn : 3 ≤ n) (B : Set (Fin n)) :
    orbitClosure (supported B) = supported B := by
  apply Subgroup.ext
  intro σ
  exact ⟨fun h t ht => fixed_leaf hn _ _ h t (fun _ g => g t ht),fun h => le_orbitClosure _ h⟩

theorem alt_closure_le (hn : 3 ≤ n) (B : Set (Fin n)) :
    orbitClosure (supportedAlt B) ≤ supported B := by
  intro σ h t ht
  exact fixed_leaf hn _ _ h t (fun _ g => g.1 t ht)

theorem supported_swap (B : Set (Fin n)) (a b : Fin n) (ha : a ∈ B) (hb : b ∈ B) :
    swap a b ∈ supported B := by
  intro x hx
  exact swap_fixed (fun h => hx (h.symm ▸ ha)) (fun h => hx (h.symm ▸ hb))

/-- The five marked leaves can lie anywhere in B. -/
theorem alt_closure (hn : 3 ≤ n) (B : Set (Fin n)) (e : Fin 5 → Fin n)
    (inj : Function.Injective e) (inside : ∀ i, e i ∈ B) :
    orbitClosure (supportedAlt B) = supported B := by
  apply Subgroup.ext
  intro σ
  refine ⟨fun h => alt_closure_le hn B h,?_⟩
  intro hσ i j _
  obtain ⟨a,b,hab,hcol⟩ := five_leaves_same_colour (Nat.le_refl 5)
    (fun k => (bit (cluster i) (e k),bit (cluster j) (e k)))
  have hne : e a ≠ e b := fun h => hab (inj h)
  rcases even_or_right_swap_even σ (e a) (e b) hne with he|he
  · exact ⟨σ,⟨hσ,he⟩,Or.inl ⟨rfl,rfl⟩⟩
  have fixed (k : Fin (ProperClusterIndex.size n))
      (hk : bit (cluster k) (e a) = bit (cluster k) (e b)) :
      ((swap (e a) (e b)).trans σ) • k = σ • k := by
    apply cluster_injective
    rw [cluster_image,cluster_image,relabel_composition,relabel_swap_fixed _ _ _ hk]
  exact ⟨(swap (e a) (e b)).trans σ,
    ⟨(supported B).mul_mem hσ (supported_swap B _ _ (inside a) (inside b)),he⟩,
    Or.inl ⟨fixed i (congrArg Prod.fst hcol),fixed j (congrArg Prod.snd hcol)⟩⟩

theorem alt_not_closed (hn : 3 ≤ n) (B : Set (Fin n)) (e : Fin 5 → Fin n)
    (inj : Function.Injective e) (inside : ∀ i, e i ∈ B) :
    orbitClosure (supportedAlt B) ≠ supportedAlt B := by
  rw [alt_closure hn B e inj inside]
  intro h
  have hS := supported_swap B _ _ (inside 0) (inside 1)
  rw [h] at hS
  exact WordParity.swap_not_even _ _ (fun he => (by decide : (0 : Fin 5) ≠ 1) (inj he)) hS.2

theorem supported_alt_excluded (em : ∀ P : Prop, P ∨ ¬ P) (hn : 3 ≤ n)
    (B : Set (Fin n)) (e : Fin 5 → Fin n) (inj : Function.Injective e) (inside : ∀ i, e i ∈ B)
    (q : ℕ) :
    ¬ ExactProjectiveRealization em (by omega : 2 ≤ n) (supportedAlt B) q ∧
    ¬ ExactConeRealization em (by omega : 2 ≤ n) (supportedAlt B) q := by
  have h := alt_not_closed hn B e inj inside
  exact ⟨fun hg => h (projective_exact_implies_closed em _ _ hg),
         fun hg => h (cone_exact_implies_closed em _ _ hg)⟩

theorem supported_alt_feasible (em : ∀ P : Prop, P ∨ ¬ P) (hn : 3 ≤ n)
    (B : Set (Fin n)) (e : Fin 5 → Fin n) (inj : Function.Injective e) (inside : ∀ i, e i ∈ B)
    (q : ℕ) :
    (ProjectiveGroupFeasible em (by omega : 2 ≤ n) (supportedAlt B) q ↔
      ProjectiveGroupFeasible em (by omega : 2 ≤ n) (supported B) q) ∧
    (ConeGroupFeasible em (by omega : 2 ≤ n) (supportedAlt B) q ↔
      ConeGroupFeasible em (by omega : 2 ≤ n) (supported B) q) := by
  have hp := projective_feasibility_iff_orbitClosure em (by omega : 2 ≤ n) (q := q) (supportedAlt B)
  have hc := cone_feasibility_iff_orbitClosure em (by omega : 2 ≤ n) (q := q) (supportedAlt B)
  rw [alt_closure hn B e inj inside] at hp hc
  exact ⟨hp,hc⟩

end PHI1Paper.SupportedClosure
