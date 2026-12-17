module
public import PHI1Paper.FourSupport
public import PHI1Paper.SupportedDimension

@[expose] public section
namespace PHI1Paper.SupportedClosure
open PhiMeans.ChoiceFree PHI1ACFree MaskAlgebra MaskPermutations ClusterHeights
open ProperTreeCoordinates ProperTreeSymmetry TreePairOrbits TreeFreePairClosure
open TreeAlternatingOrbits FinitePartialPermutation FiniteEvenPermutations
open TreeExactGroupRealization TreeEquivariantExistence BranchRestriction
set_option autoImplicit false
attribute [local instance 3000] leafGroup
variable {n k : ℕ}

/-- A free unordered cluster pair whose stabilizer fixes every
leaf except possibly u and v. -/
def Probe (u v : Fin n) (A B : Mask n) : Prop :=
  Proper A ∧ Proper B ∧ ¬Compat A B ∧
  (∀ x y : Fin n, x≠u → x≠v → bit A x=bit A y → bit B x=bit B y → x=y) ∧
  (card A=card B → ∀ x y : Fin n, x≠u → x≠v → bit A x=bit B y → bit B x=bit A y → x=y)

theorem free_of_bits {A B : Mask n} (a b t : Fin n) (aa : bit A a=true) (ba : bit B a=false)
    (ab : bit A b=false) (bb : bit B b=true) (at' : bit A t=true) (bt : bit B t=true) :
    ¬ Compat A B := by
  rintro (h|h|h)
  · exact h t at' bt
  · exact Bool.noConfusion (ba.symm.trans (member_of_below h (i:=a) aa))
  · exact Bool.noConfusion (ab.symm.trans (member_of_below h (i:=b) bb))

theorem probe_small (lo : 3 ≤ n) (hi : n ≤ 5) :
    ∃ (u v : Fin n) (A B : Mask n), u≠v ∧ Probe u v A B := by
  have cases : n=3 ∨ n=4 ∨ n=5 := by omega
  rcases cases with rfl|rfl|rfl
  · refine ⟨0,1,(true,false,true,PUnit.unit),(false,true,true,PUnit.unit),
        by decide,by decide,by decide,free_of_bits 0 1 2 rfl rfl rfl rfl rfl rfl,?_,?_⟩ <;> decide
  · refine ⟨0,1,(true,false,true,false,PUnit.unit),(false,true,true,false,PUnit.unit),
        by decide,by decide,by decide,free_of_bits 0 1 2 rfl rfl rfl rfl rfl rfl,?_,?_⟩ <;> decide
  · refine ⟨0,1,(true,true,false,true,false,PUnit.unit),(false,false,true,true,false,PUnit.unit),
        by decide,by decide,by decide,free_of_bits 0 2 3 rfl rfl rfl rfl rfl rfl,?_,?_⟩ <;> decide

theorem probe_relabel {u v : Fin n} {A B : Mask n} (hp : Probe u v A B) (ρ : Perm n) :
    Probe (ρ u) (ρ v) (relabel ρ A) (relabel ρ B) := by
  refine ⟨(proper_relabel_iff _ _).mpr hp.1,(proper_relabel_iff _ _).mpr hp.2.1,?_,?_,?_⟩
  · intro h
    have he := CanonicalTreeSymmetry.compat_relabel ρ.symm h
    rw [relabel_inverse,relabel_inverse] at he
    exact hp.2.2.1 he
  · intro x y hx hy he hf
    obtain ⟨i,rfl⟩ := ρ.surjective x
    obtain ⟨j,rfl⟩ := ρ.surjective y
    rw [bit_relabel_apply,bit_relabel_apply] at he hf
    exact congrArg ρ (hp.2.2.2.1 i j (fun h => hx (congrArg ρ h)) (fun h => hy (congrArg ρ h)) he hf)
  · intro h x y hx hy he hf
    rw [card_relabel,card_relabel] at h
    obtain ⟨i,rfl⟩ := ρ.surjective x
    obtain ⟨j,rfl⟩ := ρ.surjective y
    rw [bit_relabel_apply,bit_relabel_apply] at he hf
    exact congrArg ρ (hp.2.2.2.2 h i j (fun h => hx (congrArg ρ h)) (fun h => hy (congrArg ρ h)) he hf)

theorem probe_all (lo : 3 ≤ n) (hi : n ≤ 5) (a b : Fin n) (hab : a≠b) :
    ∃ (A B : Mask n), Probe a b A B := by
  obtain ⟨u,v,A,B,hu,hp⟩ := probe_small lo hi
  let f (x y : Fin n) (i : Fin 2) := if i=0 then x else y
  have inj (x y : Fin n) (h : x≠y) : Function.Injective (f x y) := by
    intro i j he
    unfold f at he
    split at he <;> split at he <;> omega
  obtain ⟨ρ,hρ⟩ := exists_permutation_matching_injections (f u v) (f a b) (inj u v hu) (inj a b hab)
  have h := probe_relabel hp ρ
  rw [show ρ u=a from hρ 0,show ρ v=b from hρ 1] at h
  exact ⟨_,_,h⟩

theorem identity_or_swap {a b : Fin n} (hab : a≠b) (τ σ : Perm n)
    (he : ∀ i, i≠a → i≠b → τ i = σ i) :
    τ=σ ∨ τ=(swap a b).trans σ := by
  have aux (i : Fin n) (h : i=a ∨ i=b) : τ i=σ a ∨ τ i=σ b := by
    obtain ⟨j,hj⟩ := σ.surjective (τ i)
    by_cases ha : j=a
    · exact Or.inl (ha ▸ hj.symm)
    by_cases hb : j=b
    · exact Or.inr (hb ▸ hj.symm)
    have ji := τ.injective ((he j ha hb).trans hj)
    rcases h with h|h
    · exact (ha (ji.trans h)).elim
    · exact (hb (ji.trans h)).elim
  have ha := aux a (Or.inl rfl)
  have hb := aux b (Or.inr rfl)
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact (hab (τ.injective (ha.trans hb.symm))).elim
  · left; apply Equiv.ext; intro i
    by_cases h : i=a
    · exact h.symm ▸ ha
    by_cases g : i=b
    · exact g.symm ▸ hb
    exact he i h g
  · right; apply Equiv.ext; intro i
    change τ i = σ (swap a b i)
    by_cases h : i=a
    · rw [h,swap_left,ha]
    by_cases g : i=b
    · rw [g,swap_right,hb]
    rw [swap_fixed h g,he i h g]
  · exact (hab (τ.injective (ha.trans hb.symm))).elim

theorem probe_coset (lo : 3 ≤ n) (hi : n ≤ 5) (H : Subgroup (Perm n)) (σ : Perm n)
    (h : σ ∈ orbitClosure H) (out : σ ∉ H) (a b : Fin n) (hab : a≠b) :
    (swap a b).trans σ ∈ H := by
  obtain ⟨A,B,pa,pb,hf,hs,ht⟩ := probe_all lo hi a b hab
  have hfree : Free (clusterIndex A pa) (clusterIndex B pb) := by
    rw [Free,cluster_clusterIndex,cluster_clusterIndex]
    exact hf
  obtain ⟨τ,hτ,eq⟩ := h _ _ hfree
  have aux (D E : Mask n) (hd : Proper D) (he : Proper E)
      (e : τ • clusterIndex D hd = σ • clusterIndex E he) :
      card D=card E ∧ ∀ x, bit D x=bit E (σ.symm (τ x)) := by
    have hh := congrArg cluster e
    rw [cluster_image,cluster_image,cluster_clusterIndex,cluster_clusterIndex] at hh
    constructor
    · rw [← card_relabel τ D,hh,card_relabel]
    · intro x; rw [← bit_relabel_apply τ D x,hh,bit_relabel]
  have he (i : Fin n) (ha : i≠a) (hb : i≠b) : τ i=σ i := by
    have y : i = σ.symm (τ i) := by
      rcases eq with ⟨p,q⟩|⟨p,q⟩
      · exact hs _ _ ha hb ((aux _ _ _ _ p).2 i) ((aux _ _ _ _ q).2 i)
      · exact ht (aux _ _ _ _ p).1 _ _ ha hb ((aux _ _ _ _ p).2 i) ((aux _ _ _ _ q).2 i)
    exact (σ.apply_symm_apply (τ i)).symm.trans (congrArg σ y.symm)
  rcases identity_or_swap hab τ σ he with rfl|rfl
  · exact (out hτ).elim
  · exact hτ

end PHI1Paper.SupportedClosure
