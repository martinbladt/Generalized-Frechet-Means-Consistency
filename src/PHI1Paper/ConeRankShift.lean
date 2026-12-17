module

public import PHI1Paper.ConeFiniteGram

@[expose] public section

/-! # The exact extra rank of the nonzero height axis

The rank is the independent selected-row spanning rank introduced in
SharpGramFactor. Deleting a selected height row from any spanning family
proves that a nonzero scalar block increases this rank by exactly one.
The proof uses finite index deletion, not a basis or orthogonal-complement
selection. This yields the actual projective/conical feasibility shift.
-/

namespace PHI1Paper.ConeRankShift

open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Choice.FiniteGram PSDGram
open FiniteCoordinateSpan SharpGramFactor
open GeneralTreeGram ProjectiveGramClassification
open GeneralConeGram ConeAxis ConeGramClassification ConeFiniteGram
open SourceCentering SourceMetric SourceConeMetric TreeRayPoints

section Algebra
variable {K : Type*} [CommRing K]

def adjoinScalar {m : ℕ} (a : K) (M : Fin m → Fin m → K) :
    Fin (m+1) → Fin (m+1) → K :=
  Fin.cases (Fin.cases a (fun _ => 0)) (fun i => Fin.cases 0 (M i))

theorem dot_delete_index {k : ℕ} (a b : Fin (k+1) → K) (i : Fin (k+1)) :
    dot a b=a i*b i+dot (fun j => a (i.succAbove j)) (fun j => b (i.succAbove j)) := by
  induction k with
  | zero =>
    have hi : i=0 := Fin.eq_zero i
    subst i
    change a 0*b 0+0=a 0*b 0+0
    rfl
  | succ k ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · change a 0*b 0+dot (fun j => a j.succ) (fun j => b j.succ)=_
      rw [ih _ _ i]
      change _=a i.succ*b i.succ+
        (a (i.succ.succAbove 0)*b (i.succ.succAbove 0)+
          dot (fun j : Fin k => a (i.succ.succAbove j.succ))
            (fun j => b (i.succ.succAbove j.succ)))
      simp only [Fin.succ_succAbove_zero,Fin.succ_succAbove_succ]
      ring

theorem rankAtMost_adjoin_of_rankAtMost {m d : ℕ}
    (a : K) (M : Fin m → Fin m → K) (h : RankAtMost M d) :
    RankAtMost (adjoinScalar a M) (d+1) := by
  obtain ⟨r,hr,p,c,hc⟩ := h
  refine ⟨r+1,Nat.succ_le_succ hr,Fin.cases 0 (fun j => (p j).succ),
    Fin.cases (Fin.cases 1 (fun _ => 0)) (fun i => Fin.cases 0 (c i)),?_⟩
  intro i
  funext j
  rw [combine_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · change 1*a+dot (0 : Fin r → K) (0 : Fin r → K)=a
      rw [one_mul,dot_zero_left,add_zero]
    · change 1*0+dot (0 : Fin r → K) (fun t => M (p t) j)=0
      rw [mul_zero,dot_zero_left,add_zero]
  · refine Fin.cases ?_ (fun j => ?_) j
    · change 0*a+dot (c i) (0 : Fin r → K)=0
      rw [zero_mul,dot_comm,dot_zero_left,add_zero]
    · change 0*0+dot (c i) (fun t => M (p t) j)=M i j
      rw [zero_mul,zero_add]
      have hh := congrFun (hc i) j
      rwa [combine_apply] at hh

theorem adjoin_not_rank_zero {m : ℕ} (a : K) (ha : a≠0)
    (M : Fin m → Fin m → K) : ¬RankAtMost (adjoinScalar a M) 0 := by
  rintro ⟨r,hr,p,c,hc⟩
  have hr0 : r=0 := Nat.eq_zero_of_le_zero hr
  subst r
  have h := congrFun (hc 0) 0
  change 0=a at h
  exact ha h.symm

theorem rankAtMost_of_adjoin_rankAtMost
    (em : ∀ P : Prop, P ∨ ¬P) {m d : ℕ}
    (a : K) (ha : a≠0) (M : Fin m → Fin m → K)
    (h : RankAtMost (adjoinScalar a M) (d+1)) : RankAtMost M d := by
  obtain ⟨r,hr,p,c,hc⟩ := h
  have hp : ∃ j : Fin r, p j=0 := by
    rcases em (∃ j : Fin r, p j=0) with hp | hp
    · exact hp
    · have hzero (j : Fin r) : adjoinScalar a M (p j) 0=0 := by
        have hne : p j≠0 := fun he => hp ⟨j,he⟩
        have hh (t : Fin (m+1)) : t≠0 → adjoinScalar a M t 0=0 := by
          refine Fin.cases ?_ (fun _ _ => rfl) t
          intro ht
          exact False.elim (ht rfl)
        exact hh _ hne
      have hh := congrFun (hc 0) 0
      rw [combine_apply] at hh
      have he : (fun j => adjoinScalar a M (p j) 0)=(0 : Fin r → K) := funext hzero
      rw [he,dot_comm,dot_zero_left] at hh
      exact False.elim (ha hh.symm)
  cases r with
  | zero =>
    obtain ⟨j,_⟩ := hp
    exact Fin.elim0 j
  | succ r =>
    obtain ⟨j₀,hj₀⟩ := hp
    cases m with
    | zero =>
      refine ⟨0,Nat.zero_le d,(fun j => Fin.elim0 j),(fun i => Fin.elim0 i),?_⟩
      intro i
      exact Fin.elim0 i
    | succ m =>
      let p' : Fin r → Fin (m+1) := fun j =>
        Fin.cases 0 (fun i => i) (p (j₀.succAbove j))
      let c' : Fin (m+1) → Fin r → K := fun i j =>
        if p (j₀.succAbove j)=0 then 0 else c i.succ (j₀.succAbove j)
      refine ⟨r,Nat.le_of_succ_le_succ hr,p',c',?_⟩
      intro i
      funext t
      rw [combine_apply]
      have hh := congrFun (hc i.succ) t.succ
      rw [combine_apply,dot_delete_index _ _ j₀] at hh
      rw [hj₀] at hh
      change c i.succ j₀*0+dot (fun j => c i.succ (j₀.succAbove j))
        (fun j => adjoinScalar a M (p (j₀.succAbove j)) t.succ)=M i t at hh
      rw [mul_zero,zero_add] at hh
      calc
        _ = dot (fun j => c i.succ (j₀.succAbove j))
            (fun j => adjoinScalar a M (p (j₀.succAbove j)) t.succ) := by
          rw [IndexedCompletion.dot_eq_finSum,IndexedCompletion.dot_eq_finSum]
          apply congrArg MaskAlgebra.finSum
          funext j
          change (if p (j₀.succAbove j)=0 then 0 else c i.succ (j₀.succAbove j))*
            M (Fin.cases 0 (fun i => i) (p (j₀.succAbove j))) t =
              c i.succ (j₀.succAbove j)*adjoinScalar a M (p (j₀.succAbove j)) t.succ
          have he (u : Fin (m+2)) :
              (if u=0 then 0 else c i.succ (j₀.succAbove j))*M (Fin.cases 0 (fun i => i) u) t=
                c i.succ (j₀.succAbove j)*adjoinScalar a M u t.succ := by
            refine Fin.cases ?_ (fun u => ?_) u
            · rw [if_pos rfl,zero_mul]
              exact (mul_zero _).symm
            · rw [if_neg (Fin.succ_ne_zero u)]
              rfl
          exact he _
        _ = M i t := hh

theorem rankAtMost_adjoin_succ_iff
    (em : ∀ P : Prop, P ∨ ¬P) {m d : ℕ}
    (a : K) (ha : a≠0) (M : Fin m → Fin m → K) :
    RankAtMost (adjoinScalar a M) (d+1) ↔ RankAtMost M d :=
  ⟨rankAtMost_of_adjoin_rankAtMost em a ha M,rankAtMost_adjoin_of_rankAtMost a M⟩

theorem hasRank_adjoin
    (em : ∀ P : Prop, P ∨ ¬P) {m r : ℕ}
    (a : K) (ha : a≠0) (M : Fin m → Fin m → K) (hM : HasRank M r) :
    HasRank (adjoinScalar a M) (r+1) := by
  refine ⟨rankAtMost_adjoin_of_rankAtMost a M hM.1,?_⟩
  intro k hk h
  cases k with
  | zero => exact adjoin_not_rank_zero a ha M h
  | succ k =>
    exact hM.2 k (Nat.lt_of_succ_lt_succ hk)
      (rankAtMost_of_adjoin_rankAtMost em a ha M h)

end Algebra

theorem augmented_rankAtMost_succ_iff
    (em : ∀ P : Prop, P ∨ ¬P) {n d : ℕ} (hn : 2 ≤ n)
    (M : ProperMatrix n) :
    RankAtMost (augmented M) (d+1) ↔ RankAtMost M d :=
  rankAtMost_adjoin_succ_iff em _
    (NormalizedCompletion.natInverse_positive (Nat.choose_pos hn)).ne' M

theorem augmented_hasRank
    (em : ∀ P : Prop, P ∨ ¬P) {n r : ℕ} (hn : 2 ≤ n)
    (M : ProperMatrix n) (hM : HasRank M r) : HasRank (augmented M) (r+1) :=
  hasRank_adjoin em _
    (NormalizedCompletion.natInverse_positive (Nat.choose_pos hn)).ne' M hM

/-- Prescribing a proper-cluster Gram matrix gives an exact one-dimensional
shift between actual projective and full-cone realizations. -/
theorem prescribed_gram_dimension_shift
    (em : ∀ P : Prop, P ∨ ¬P) {n d : ℕ} (hn : 2 ≤ n)
    (M : ProperMatrix n) :
    (∃ J : ConeTree n → Fin (d+1) → CutReal,
      PreservesFullConeCells J ∧ J (origin n)=0 ∧
        ∀ i j, gram (coneRayImages em hn J) i j=M i j) ↔
    (∃ f : ProjectiveTree n → Fin d → CutReal,
      PreservesFullCells f ∧ f (star em hn)=0 ∧
        ∀ i j, gram (rayImages em hn f) i j=M i j) := by
  rw [exists_actual_full_cone_map_iff em hn M,
    exists_actual_full_cell_map_iff em hn M,augmented_rankAtMost_succ_iff em hn M]

theorem prescribed_injective_gram_dimension_shift
    (em : ∀ P : Prop, P ∨ ¬P) {n d : ℕ} (hn : 2 ≤ n)
    (M : ProperMatrix n) :
    (∃ J : ConeTree n → Fin (d+1) → CutReal,
      Function.Injective J ∧ PreservesFullConeCells J ∧ J (origin n)=0 ∧
        ∀ i j, gram (coneRayImages em hn J) i j=M i j) ↔
    (∃ f : ProjectiveTree n → Fin d → CutReal,
      Function.Injective f ∧ PreservesFullCells f ∧ f (star em hn)=0 ∧
        ∀ i j, gram (rayImages em hn f) i j=M i j) := by
  rw [exists_actual_injective_full_cone_map_iff em hn M,
    exists_actual_injective_full_cell_map_iff em hn M,augmented_rankAtMost_succ_iff em hn M]

theorem cone_realization_iff_rank_successor_bound
    (em : ∀ P : Prop, P ∨ ¬P) {n d r : ℕ} (hn : 2 ≤ n)
    (M : ProperMatrix n) (hM : HasRank M r) :
    (∃ J : ConeTree n → Fin d → CutReal,
      Function.Injective J ∧ PreservesFullConeCells J ∧ J (origin n)=0 ∧
        ∀ i j, gram (coneRayImages em hn J) i j=M i j) ↔
      PositiveSemidefinite M ∧ r+1 ≤ d ∧ CompatibleEntries M ∧ NoCompatibleCollisions M := by
  rw [exists_actual_injective_full_cone_map_iff em hn M,
    rankAtMost_iff_of_hasRank (augmented M) (augmented_hasRank em hn M hM)]

def ProjectiveFeasible (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2 ≤ n) (d : ℕ) : Prop :=
  ∃ f : ProjectiveTree n → Fin d → CutReal,
    Function.Injective f ∧ PreservesFullCells f ∧ f (star em hn)=0

def ConeFeasible (n d : ℕ) : Prop :=
  ∃ J : ConeTree n → Fin d → CutReal,
    Function.Injective J ∧ PreservesFullConeCells J ∧ J (origin n)=0

theorem cone_projective_feasibility_shift
    (em : ∀ P : Prop, P ∨ ¬P) {n d : ℕ} (hn : 2 ≤ n) :
    ConeFeasible n (d+1) ↔ ProjectiveFeasible em hn d := by
  constructor
  · rintro ⟨J,hi,hJ,hJ0⟩
    obtain ⟨f,hfi,hf,hfs,_⟩ :=
      (prescribed_injective_gram_dimension_shift em hn (gram (coneRayImages em hn J))).mp
        ⟨J,hi,hJ,hJ0,fun _ _ => rfl⟩
    exact ⟨f,hfi,hf,hfs⟩
  · rintro ⟨f,hi,hf,hfs⟩
    obtain ⟨J,hJi,hJ,hJ0,_⟩ :=
      (prescribed_injective_gram_dimension_shift em hn (gram (rayImages em hn f))).mpr
        ⟨f,hi,hf,hfs,fun _ _ => rfl⟩
    exact ⟨J,hJi,hJ,hJ0⟩

theorem no_zero_dimensional_cone_realization
    (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2 ≤ n) : ¬ConeFeasible n 0 := by
  rintro ⟨J,_,hJ,hJ0⟩
  have hc := cone_map_axis_conditions em hn J hJ hJ0
  have hz : dot (axisVector em hn J) (axisVector em hn J)=0 := rfl
  exact (NormalizedCompletion.natInverse_positive (Nat.choose_pos hn)).ne' (hc.1.symm.trans hz)

/-- The least target dimension of actual injective full-cell maps increases
by exactly one on passing from the projective slice to the full cone. -/
theorem least_dimension_shift
    (em : ∀ P : Prop, P ∨ ¬P) {n d : ℕ} (hn : 2 ≤ n) :
    (ProjectiveFeasible em hn d ∧
      ∀ k : ℕ, k<d → ¬ProjectiveFeasible em hn k) ↔
    (ConeFeasible n (d+1) ∧
      ∀ k : ℕ, k<d+1 → ¬ConeFeasible n k) := by
  constructor
  · rintro ⟨hf,hmin⟩
    refine ⟨(cone_projective_feasibility_shift em hn).mpr hf,?_⟩
    intro k hk hcone
    cases k with
    | zero => exact no_zero_dimensional_cone_realization em hn hcone
    | succ k =>
      exact hmin k (Nat.lt_of_succ_lt_succ hk)
        ((cone_projective_feasibility_shift em hn).mp hcone)
  · rintro ⟨hcone,hmin⟩
    refine ⟨(cone_projective_feasibility_shift em hn).mp hcone,?_⟩
    intro k hk hf
    exact hmin (k+1) (Nat.succ_lt_succ hk)
      ((cone_projective_feasibility_shift em hn).mpr hf)

end PHI1Paper.ConeRankShift
