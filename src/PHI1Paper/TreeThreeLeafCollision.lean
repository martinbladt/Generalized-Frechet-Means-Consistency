module

public import PHI1Paper.TreeThreeLeafSource

@[expose] public section

/-! # Exact three-leaf collision and prescribed-matrix criterion -/

namespace PHI1Paper.TreeThreeLeafCollision

open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open ProperTreeCoordinates GeneralTreeGram TreeRayPoints ProjectiveGramClassification
open FiniteOrthogonalCongruence StructuredGramBounds TreeThreeLeafSource
open CanonicalAmbientAction NormalizedCompletion

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

theorem combine_scaled_unit {m q : ℕ} (v : Fin m → Fin q → CutReal)
    (t : CutReal) (i : Fin m) :
    combine v (fun j => t*(unitCoefficient i : Fin m → CutReal) j)=fun k => t*v i k := by
  change combine v (t • unitCoefficient i)=_
  rw [combine_smul_coefficients,combine_unit]
  rfl

theorem scaled_equal_parameters {q : ℕ} (P Q : Fin q → CutReal)
    (hP : dot P P=diagonal) (hQ : dot Q Q=diagonal)
    (s t : CutReal) (hs : 0≤s) (ht : 0≤t)
    (he : (fun i => s*P i)=(fun i => t*Q i)) : s=t := by
  have hn := congrArg (fun v : Fin q → CutReal => dot v v) he
  rw [dot_scale_left,dot_scale_right_explicit,dot_scale_left,dot_scale_right_explicit,hP,hQ] at hn
  have hdiag : (6 : CutReal)*diagonal=1 := natInverse_cancel (by decide)
  have hx (u : CutReal) : (6 : CutReal)*(u*(u*diagonal))=u*u := by
    calc
      _ = (u*u)*(6*diagonal) := by ring
      _ = _ := by rw [hdiag,mul_one]
  have hsq := congrArg (fun x : CutReal => 6*x) hn
  rw [hx,hx] at hsq
  exact le_antisymm (BracketedReal.le_of_cutMul_self_le_cutMul_self ht hsq.le)
    (BracketedReal.le_of_cutMul_self_le_cutMul_self hs hsq.ge)

theorem no_collisions_implies_distinct_rays {q : ℕ}
    (v : Fin (ProperClusterIndex.size 3) → Fin q → CutReal)
    (hNo : NoCompatibleCollisions (gram v)) : Function.Injective v := by
  intro i j hij
  have hcomb : combine v (unitCoefficient i)=combine v (unitCoefficient j) := by
    rw [combine_unit,combine_unit,hij]
  have he := hNo _ _ (unit_admissible i) (unit_admissible j)
    ((CutEuclideanGram.coordinate_collision_iff (gram v) v (fun _ _ => rfl) _ _).mp hcomb)
  by_cases h : i=j
  · exact h
  · have hh := congrFun he i
    change (if i=i then (1 : CutReal) else 0)=(if i=j then 1 else 0) at hh
    rw [if_pos rfl,if_neg h] at hh
    exact False.elim (CutAtomCompletion.one_positive.ne' hh)

theorem distinct_rays_implies_no_collisions (em : ∀ P : Prop, P ∨ ¬P)
    {q : ℕ} (v : Fin (ProperClusterIndex.size 3) → Fin q → CutReal)
    (hv : ∀ i, gram v i i=diagonal) (hi : Function.Injective v) :
    NoCompatibleCollisions (gram v) := by
  intro a b ha hb hker
  obtain ⟨i,hai⟩ := admissible_single_support em a ha
  obtain ⟨j,hbj⟩ := admissible_single_support em b hb
  have hcomb := (CutEuclideanGram.coordinate_collision_iff (gram v) v
    (fun _ _ => rfl) a b).mpr hker
  have hA : combine v a=(fun k => a i*v i k) :=
    (congrArg (combine v) hai).trans (combine_scaled_unit v (a i) i)
  have hB : combine v b=(fun k => b j*v j k) :=
    (congrArg (combine v) hbj).trans (combine_scaled_unit v (b j) j)
  have he : (fun k => a i*v i k)=(fun k => b j*v j k) := hA.symm.trans (hcomb.trans hB)
  have ht := scaled_equal_parameters (v i) (v j) (hv i) (hv j) (a i) (b j) (ha.1 i) (hb.1 j) he
  rcases em (a i=0) with hz | hz
  · funext k
    have hAk := congrFun hai k
    have hBk := congrFun hbj k
    rw [hz,zero_mul] at hAk
    rw [← ht,hz,zero_mul] at hBk
    exact hAk.trans hBk.symm
  · obtain ⟨u,hu⟩ := SharpGramFactor.cut_inverse_witness em (a i) hz
    have hvec : v i=v j := by
      funext k
      have hk := congrFun he k
      rw [← ht] at hk
      have hh := congrArg (fun x : CutReal => u*x) hk
      simpa only [← mul_assoc,hu,one_mul] using hh
    have hij := hi hvec
    subst j
    exact hai.trans ((congrArg (fun t : CutReal =>
      fun k => t*(unitCoefficient i : Fin (ProperClusterIndex.size 3) → CutReal) k) ht).trans hbj.symm)

theorem no_collisions_iff_distinct_rays (em : ∀ P : Prop, P ∨ ¬P)
    {q : ℕ} (v : Fin (ProperClusterIndex.size 3) → Fin q → CutReal)
    (hv : ∀ i, gram v i i=diagonal) :
    NoCompatibleCollisions (gram v) ↔ Function.Injective v :=
  ⟨no_collisions_implies_distinct_rays v,distinct_rays_implies_no_collisions em v hv⟩

theorem distinct_rays_iff_strict_offdiagonal (em : ∀ P : Prop, P ∨ ¬P)
    {q : ℕ} (v : Fin (ProperClusterIndex.size 3) → Fin q → CutReal)
    (hv : ∀ i, gram v i i=diagonal) :
    Function.Injective v ↔ ∀ i j, i≠j → gram v i j<diagonal := by
  constructor
  · intro hi i j hij
    have hne : v i-v j≠0 := fun h => hij (hi (sub_eq_zero.mp h))
    have hp := dot_positive_of_ne_zero _ hne
    have he : dot (v i-v j) (v i-v j)=2*(diagonal-gram v i j) := by
      rw [dot_sub_self,dot_comm (v j) (v i)]
      change gram v i i-gram v i j-gram v i j+gram v j j=_
      rw [hv i,hv j]
      ring
    rw [he] at hp
    have ht := CutScalars.product_positive em _ _ (natInverse_positive (by decide : 0<2)) hp
    have hc : natInverse 2*(2 : CutReal)=1 := by
      rw [mul_comm]; exact natInverse_cancel (by decide)
    rw [← mul_assoc,hc,one_mul] at ht
    apply lt_of_le_of_ne (sub_nonneg.mp ht.le)
    intro heq
    rw [heq,sub_self] at ht
    exact lt_irrefl _ ht
  · intro h i j he
    by_cases hij : i=j
    · exact hij
    · have hh := h i j hij
      change dot (v i) (v j)<diagonal at hh
      rw [he] at hh
      change gram v j j<diagonal at hh
      rw [hv j] at hh
      exact False.elim (lt_irrefl _ hh)

theorem no_collisions_iff_strict_offdiagonal (em : ∀ P : Prop, P ∨ ¬P)
    (M : ProperMatrix 3) (hPSD : PositiveSemidefinite M)
    (hdiag : ∀ i, M i i=diagonal) :
    NoCompatibleCollisions M ↔ ∀ i j, i≠j → M i j<diagonal := by
  obtain ⟨v,hv⟩ := CutCoordinates.exists_gram_factor em M hPSD
  have he : gram v=M := funext (fun i => funext (hv i))
  have hvd : ∀ i, gram v i i=diagonal := fun i => (hv i i).trans (hdiag i)
  have h := (no_collisions_iff_distinct_rays em v hvd).trans
    (distinct_rays_iff_strict_offdiagonal em v hvd)
  rwa [he] at h

/-- The actual three-leaf prescribed-matrix criterion, including global
injectivity of the full-cell realization, has only diagonal and pair inequalities. -/
theorem actual_three_leaf_realization_iff (em : ∀ P : Prop, P ∨ ¬P)
    {q : ℕ} (M : ProperMatrix 3) :
    (∃ f : SourceCentering.ProjectiveTree 3 → Fin q → CutReal,
      Function.Injective f ∧ PreservesFullCells f ∧ f (star em (by decide : 2≤3))=0 ∧
      ∀ i j, gram (rayImages em (by decide : 2≤3) f) i j=M i j) ↔
    PositiveSemidefinite M ∧ SharpGramFactor.RankAtMost M q ∧
      (∀ i, M i i=diagonal) ∧ ∀ i j, i≠j → M i j<diagonal := by
  rw [exists_actual_injective_full_cell_map_iff em (by decide : 2≤3) M]
  constructor
  · rintro ⟨hPSD,hRank,hCompat,hNo⟩
    have hd := (compatible_entries_iff_diagonal M).mp hCompat
    exact ⟨hPSD,hRank,hd,(no_collisions_iff_strict_offdiagonal em M hPSD hd).mp hNo⟩
  · rintro ⟨hPSD,hRank,hd,hOff⟩
    exact ⟨hPSD,hRank,(compatible_entries_iff_diagonal M).mpr hd,
      (no_collisions_iff_strict_offdiagonal em M hPSD hd).mpr hOff⟩

end PHI1Paper.TreeThreeLeafCollision
