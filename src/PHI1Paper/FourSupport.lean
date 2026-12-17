module
public import PHI1Paper.SupportedClosure

@[expose] public section
namespace PHI1Paper.SupportedClosure
open PhiMeans.ChoiceFree PHI1ACFree MaskAlgebra MaskPermutations ClusterHeights
open ProperTreeCoordinates ProperTreeSymmetry TreePairOrbits TreeFreePairClosure
open TreeAlternatingOrbits FinitePartialPermutation FiniteEvenPermutations
open TreeExactGroupRealization TreeEquivariantExistence
set_option autoImplicit false
attribute [local instance 3000] leafGroup
variable {n : ℕ}

/-- On the full leaf set the exceptional cases n = 3,4 allow the two
members of a free pair to be interchanged. -/
theorem alternating_closure (hn : 3 ≤ n) :
    orbitClosure (alternating n) = TreeFullSymmetry.fullLeafGroup n := by
  apply Subgroup.ext
  intro σ
  refine ⟨fun _ => True.intro,fun _ i j _ => ?_⟩
  obtain ⟨τ,he,h⟩ := exists_even_same_unordered_images hn σ
    (cluster i) (cluster j) (cluster_proper i) (cluster_proper j)
  have transport (k l : Fin (ProperClusterIndex.size n))
      (hk : relabel τ (cluster k) = relabel σ (cluster l)) : τ • k = σ • l := by
    apply cluster_injective
    rw [cluster_image,cluster_image,hk]
  refine ⟨τ,he,?_⟩
  rcases h with ⟨h,g⟩|⟨h,g⟩
  · exact .inl ⟨transport _ _ h,transport _ _ g⟩
  · exact .inr ⟨transport _ _ h,transport _ _ g⟩

theorem alternating_never_exact (em : ∀ P : Prop, P ∨ ¬ P) (hn : 3 ≤ n) (q : ℕ) :
    ¬ ExactProjectiveRealization em (by omega : 2 ≤ n) (alternating n) q ∧
    ¬ ExactConeRealization em (by omega : 2 ≤ n) (alternating n) q := by
  have no : orbitClosure (alternating n) ≠ alternating n := by
    rw [alternating_closure hn]
    intro he
    let a : Fin n := ⟨0,by omega⟩
    let b : Fin n := ⟨1,by omega⟩
    have h : swap a b ∈ TreeFullSymmetry.fullLeafGroup n := True.intro
    rw [he] at h
    exact WordParity.swap_not_even a b (by intro hh; exact Nat.zero_ne_one (congrArg Fin.val hh)) h
  exact ⟨fun hg => no (projective_exact_implies_closed em _ _ hg),
         fun hg => no (cone_exact_implies_closed em _ _ hg)⟩

/-- A free unordered pair has trivial setwise stabilizer on the support
when a fixed leaf distinguishes its two members and the membership
columns separate the moving leaves. Then every subgroup on that support
is closed. -/
theorem distinguishing_pair (hn : 3 ≤ n) (B : Set (Fin n)) [DecidablePred (· ∈ B)]
    (H : Subgroup (Perm n)) (sub : H ≤ supported B)
    (A C : Mask n) (pa : Proper A) (pc : Proper C) (cross : ¬ Compat A C)
    (t : Fin n) (out : t ∉ B) (ta : Member t A) (tc : ¬ Member t C)
    (sep : ∀ i ∈ B, ∀ j ∈ B, (Member i A ↔ Member j A) → (Member i C ↔ Member j C) → i=j) :
    orbitClosure H = H := by
  apply Subgroup.ext
  intro σ
  refine ⟨?_,fun h => le_orbitClosure _ h⟩
  intro h
  have fix (x : Fin n) (hx : x ∉ B) : σ x = x :=
    fixed_leaf hn H σ h x (fun _ g => sub g x hx)
  have hf : Free (clusterIndex A pa) (clusterIndex C pc) := by
    unfold Free
    rw [cluster_clusterIndex,cluster_clusterIndex]
    exact cross
  obtain ⟨τ,hτ,eq⟩ := h _ _ hf
  have fix' (x : Fin n) (hx : x ∉ B) : τ x = x := sub hτ x hx
  have transport (D E : Mask n) (hd : Proper D) (he : Proper E)
      (e : τ • clusterIndex D hd = σ • clusterIndex E he)
      (x : Fin n) : Member (τ.symm x) D ↔ Member (σ.symm x) E := by
    have hh := congrArg cluster e
    rw [cluster_image,cluster_image,cluster_clusterIndex,cluster_clusterIndex] at hh
    unfold Member
    rw [← bit_relabel,← bit_relabel,hh]
  rcases eq with ⟨ha,hc⟩|⟨ha,_⟩
  · have aux (x : Fin n) : τ.symm x = σ.symm x := by
      by_cases ht : τ.symm x ∈ B
      · by_cases hs : σ.symm x ∈ B
        · exact sep _ ht _ hs (transport _ _ _ _ ha x) (transport _ _ _ _ hc x)
        have ex : x = σ.symm x := (σ.apply_symm_apply x).symm.trans (fix _ hs)
        exact τ.injective ((τ.apply_symm_apply x).trans (ex.trans (fix' _ hs).symm))
      have ex : x = τ.symm x := (τ.apply_symm_apply x).symm.trans (fix' _ ht)
      exact σ.injective ((fix _ ht).trans (ex.symm.trans (σ.apply_symm_apply x).symm))
    have eq' : τ = σ := by
      apply Equiv.ext
      intro x
      have hx := aux (σ x)
      rw [σ.symm_apply_apply] at hx
      exact (congrArg τ hx).symm.trans (τ.apply_symm_apply _)
    exact eq' ▸ hτ
  · have hbad := transport _ _ _ _ ha t
    have et : τ.symm t = t := τ.injective ((τ.apply_symm_apply t).trans (fix' t out).symm)
    have es : σ.symm t = t := σ.injective ((σ.apply_symm_apply t).trans (fix t out).symm)
    rw [et,es] at hbad
    exact (tc (hbad.mp ta)).elim

def four (a b c d : Fin n) : Set (Fin n) := {x | x=a ∨ x=b ∨ x=c ∨ x=d}

/-- All subgroups supported on four leaves acquire exact realizations
as soon as there is one further leaf. No enumeration of subgroups. -/
theorem four_supported_closed (hn : 3 ≤ n) (a b c d t : Fin n)
    (hab : a≠b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d)
    (ht : t ∉ four a b c d) (H : Subgroup (Perm n)) (sub : H ≤ supported (four a b c d)) :
    orbitClosure H = H := by
  letI : DecidablePred (· ∈ four a b c d) := fun x => inferInstanceAs (Decidable (x=a ∨ x=b ∨ x=c ∨ x=d))
  let A := fromBits (fun x => decide (x=a ∨ x=b ∨ x=t))
  let C := pairMask a c
  have ma (x : Fin n) : Member x A ↔ x=a ∨ x=b ∨ x=t := by
    simp only [A,Member,bit_fromBits,decide_eq_true_eq]
  have mc := member_pairMask_iff a c
  have ha : Member a A := (ma a).mpr (.inl rfl)
  have hb : Member b A := (ma b).mpr (.inr (.inl rfl))
  have hc : ¬ Member c A := by
    intro h
    rcases (ma c).mp h with h|h|h
    · exact hac h.symm
    · exact hbc h.symm
    · exact ht (.inr (.inr (.inl h.symm)))
  have hd : ¬ Member d A := by
    intro h
    rcases (ma d).mp h with h|h|h
    · exact had h.symm
    · exact hbd h.symm
    · exact ht (.inr (.inr (.inr h.symm)))
  have ca : Member a C := (mc a).mpr (.inl rfl)
  have cb : ¬ Member b C := fun h => ((mc b).mp h).elim hab.symm hbc
  have cc : Member c C := (mc c).mpr (.inr rfl)
  have cd : ¬ Member d C := fun h => ((mc d).mp h).elim had.symm hcd.symm
  have pa : Proper A := by
    refine ⟨two_le_card_of_members hab ha hb,?_⟩
    have ne : card A ≠ n := fun h => hc (member_of_below (full_below_of_card_eq A h) (member_full c))
    exact Nat.lt_of_le_of_ne (card_le A) ne
  have cross : ¬ Compat A C := by
    rintro (h|h|h)
    · exact h a ha ca
    · exact cb (member_of_below h hb)
    · exact hc (member_of_below h cc)
  have nt : ¬ Member t C := by
    intro h
    rcases (mc t).mp h with h|h
    · exact ht (.inl h)
    · exact ht (.inr (.inr (.inl h)))
  apply distinguishing_pair hn (four a b c d) H sub A C pa (pairMask_proper hn a c hac)
    cross t ht ((ma t).mpr (.inr (.inr rfl))) nt
  intro x hx y hy u v
  change x=a ∨ x=b ∨ x=c ∨ x=d at hx
  change y=a ∨ y=b ∨ y=c ∨ y=d at hy
  rcases hx with hx|hx|hx|hx <;> rcases hy with hy|hy|hy|hy <;> subst x <;> subst y
  all_goals first | rfl | exact (hc (u.mp ha)).elim | exact (hc (u.mp hb)).elim |
    exact (hd (u.mp ha)).elim | exact (hd (u.mp hb)).elim |
    exact (hc (u.mpr ha)).elim | exact (hc (u.mpr hb)).elim |
    exact (hd (u.mpr ha)).elim | exact (hd (u.mpr hb)).elim |
    exact (cb (v.mp ca)).elim | exact (cb (v.mpr ca)).elim |
    exact (cd (v.mp cc)).elim | exact (cd (v.mpr cc)).elim

def A4fixingFifth := supportedAlt (four (0 : Fin 5) 1 2 3)

theorem A4fixingFifth_closed : orbitClosure A4fixingFifth = A4fixingFifth :=
  four_supported_closed (by decide) 0 1 2 3 4 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by change ¬ ((4 : Fin 5)=0 ∨ (4 : Fin 5)=1 ∨ (4 : Fin 5)=2 ∨ (4 : Fin 5)=3); decide)
    A4fixingFifth (fun _ h => h.1)

theorem A4fixingFifth_exact (em : ∀ P : Prop, P ∨ ¬ P) :
    ExactProjectiveRealization em (by decide : 2 ≤ 5) A4fixingFifth 25 ∧
    ExactConeRealization em (by decide : 2 ≤ 5) A4fixingFifth 26 :=
  ⟨closed_projective_dimension_formula em _ _ A4fixingFifth_closed,
   closed_cone_dimension_formula em _ _ A4fixingFifth_closed⟩

end PHI1Paper.SupportedClosure
