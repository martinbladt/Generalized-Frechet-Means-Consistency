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

/-- Extend a transposition word by the identity off the image of e. -/
def send (e : Fin k → Fin n) (L : Word k) : Word n := L.map (fun p => (e p.1,e p.2))

theorem send_valid (e : Fin k → Fin n) (he : Function.Injective e) (L : Word k) (hv : Valid L) :
    Valid (send e L) := by
  intro p hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  exact fun h => hv r hr (he h)

theorem send_tracks (e : Fin k → Fin n) (he : Function.Injective e) (L : Word k) :
    Tracks e (evaluate L) (evaluate (send e L)) := by
  induction L with
  | nil => exact ⟨fun _ => rfl,fun _ _ => rfl⟩
  | cons p l ih =>
    constructor
    · intro i
      change swap (e p.1) (e p.2) (evaluate (send e l) (e i)) = e (swap p.1 p.2 (evaluate l i))
      rw [ih.1]
      by_cases hx : evaluate l i=p.1
      · rw [hx,swap_left,swap_left]
      by_cases hy : evaluate l i=p.2
      · rw [hy,swap_right,swap_right]
      rw [swap_fixed (fun h => hx (he h)) (fun h => hy (he h)),swap_fixed hx hy]
    · intro x h
      change swap (e p.1) (e p.2) (evaluate (send e l) x)=x
      rw [ih.2 x h,swap_fixed (h _).symm (h _).symm]

theorem tracks_unique (e : Fin k → Fin n) {σ : Perm k} {τ π : Perm n}
    (h : Tracks e σ τ) (g : Tracks e σ π) : τ=π := by
  apply Equiv.ext
  intro x
  by_cases hx : ∃ i, e i=x
  · obtain ⟨i,rfl⟩ := hx
    rw [h.1,g.1]
  · have he (i : Fin k) : e i≠x := fun hi => hx ⟨i,hi⟩
    rw [h.2 _ he,g.2 _ he]

theorem alt_contains (e : Fin k → Fin n) (he : Function.Injective e)
    (B : Set (Fin n)) (hb : ∀ i, e i ∈ B) :
    ContainsAction e (alternating k) (supportedAlt B) := by
  rintro ⟨σ,L,hv,hl,rfl⟩ τ ht
  refine ⟨fun x hx => ht.2 x (fun i hi => hx (hi ▸ hb i)),send e L,send_valid e he L hv,?_,?_⟩
  · rw [send,List.length_map,hl]
  · exact tracks_unique e (send_tracks e he L) ht

theorem supportedAlt_projective_lower (em : ∀ P : Prop, P ∨ ¬ P) (hk : 3 ≤ k) (hkn : k ≤ n)
    (e : Fin k → Fin n) (he : Function.Injective e) (B : Set (Fin n)) (hb : ∀ i, e i ∈ B)
    {q : ℕ} (hf : ProjectiveGroupFeasible em (by omega : 2 ≤ n) (supportedAlt B) q) :
    n-k+(k.choose 2-1) ≤ q :=
  supported_alternating_bound em _ hkn e he _ hk (alt_contains e he B hb) hf

theorem A4fixingFifth_lower (em : ∀ P : Prop, P ∨ ¬ P) {q : ℕ}
    (hf : ProjectiveGroupFeasible em (by decide : 2 ≤ 5) A4fixingFifth q) : 6 ≤ q := by
  let e : Fin 4 → Fin 5 := fun i => ⟨i.val,by omega⟩
  have he : Function.Injective e := fun _ _ h => Fin.ext (congrArg (@Fin.val 5) h)
  have hb (i : Fin 4) : e i ∈ four (0 : Fin 5) 1 2 3 := by
    change e i=0 ∨ e i=1 ∨ e i=2 ∨ e i=3
    unfold e
    revert i; decide
  exact supportedAlt_projective_lower em (by decide) (by decide) e he _ hb hf

theorem A4fixingFifth_minimum (em : ∀ P : Prop, P ∨ ¬ P) :
    ∃ d, Minimum (ExactProjectiveRealization em (by decide : 2≤5) A4fixingFifth) d ∧
      6 ≤ d ∧ d ≤ 25 ∧ Minimum (ExactConeRealization em (by decide : 2≤5) A4fixingFifth) (d+1) := by
  obtain ⟨dp,dc⟩ := A4fixingFifth_exact em
  obtain ⟨d,hd⟩ := minimum_exists em _ 25 dp
  obtain ⟨M,hM,hg⟩ := hd.1
  refine ⟨d,hd,A4fixingFifth_lower em ⟨M,hM⟩,Nat.le_of_not_gt (fun h => hd.2 25 h dp),
    ⟨M,(prescribed_group_dimension_shift em _ _ M).mpr hM,hg⟩,?_⟩
  rintro j hj ⟨N,hN,hk⟩
  cases j with
  | zero => exact no_zero_dimensional_group_cone em _ _ ⟨N,hN⟩
  | succ j => exact hd.2 j (by omega) ⟨N,(prescribed_group_dimension_shift em _ _ N).mp hN,hk⟩

end PHI1Paper.SupportedClosure
