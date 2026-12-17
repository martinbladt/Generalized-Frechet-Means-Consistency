module

public import PHI1Paper.FiniteCoordinateSpan
public import PHI1ACFree.CutEuclideanGram
public import PHI1ACFree.CutQuotientMetric

@[expose] public section

/-! # Sharp finite rank and prescribed-dimensional Gram realizations

The rank bound is expressed by at most d actual matrix rows spanning all
matrix rows. This is finite linear algebra, independently of positivity
or inner products. Explicit elimination proves the bound for families in
d coordinates. A PSD matrix has a Gram realization in d coordinates
exactly when this row-rank bound holds.
-/

namespace PHI1Paper.SharpGramFactor

open PhiMeans.ChoiceFree
open PHI1Choice.FiniteGram
open PHI1ACFree.PSDGram
open PHI1Paper.FiniteCoordinateSpan

section Algebra
variable {K : Type*} [CommRing K] {m : ℕ}

/-- At most d of the matrix's own rows span every row. -/
def RankAtMost (M : Fin m → Fin m → K) (d : ℕ) : Prop :=
  SpannedByAtMost M d

theorem rankAtMost_mono (M : Fin m → Fin m → K)
    {d e : ℕ} (hde : d ≤ e) (h : RankAtMost M d) : RankAtMost M e := by
  obtain ⟨r,hr,p,c,hc⟩ := h
  exact ⟨r,Nat.le_trans hr hde,p,c,hc⟩

/-- Rank is the least finite spanning-row bound, rather than a dimension
defined through Gram factorizations. -/
def HasRank (M : Fin m → Fin m → K) (r : ℕ) : Prop :=
  RankAtMost M r ∧ ∀ k : ℕ, k < r → ¬ RankAtMost M k

theorem hasRank_unique (M : Fin m → Fin m → K)
    {r s : ℕ} (hr : HasRank M r) (hs : HasRank M s) : r=s := by
  apply Nat.le_antisymm
  · rcases Nat.lt_or_ge s r with h | h
    · exact False.elim (hr.2 s h hs.1)
    · exact h
  · rcases Nat.lt_or_ge r s with h | h
    · exact False.elim (hs.2 r h hr.1)
    · exact h

theorem rankAtMost_iff_of_hasRank (M : Fin m → Fin m → K)
    {r d : ℕ} (hr : HasRank M r) : RankAtMost M d ↔ r ≤ d := by
  constructor
  · intro hd
    rcases Nat.lt_or_ge d r with h | h
    · exact False.elim (hr.2 d h hd)
    · exact h
  · intro h
    exact rankAtMost_mono M h hr.1

theorem exists_rank_of_bound (em : ∀ P : Prop, P ∨ ¬P)
    (M : Fin m → Fin m → K) (b : ℕ) (hb : RankAtMost M b) :
    ∃ r : ℕ, r ≤ b ∧ HasRank M r := by
  induction b with
  | zero =>
    exact ⟨0,Nat.le_refl 0,hb,fun k hk => False.elim (Nat.not_lt_zero k hk)⟩
  | succ b ih =>
    rcases em (RankAtMost M b) with h | h
    · obtain ⟨r,hr,hRank⟩ := ih h
      exact ⟨r,Nat.le_trans hr (Nat.le_succ b),hRank⟩
    · refine ⟨b+1,Nat.le_refl _,hb,?_⟩
      intro k hk hRank
      exact h (rankAtMost_mono M (Nat.le_of_lt_succ hk) hRank)

theorem rank_bound_of_factor
    (em : ∀ P : Prop, P ∨ ¬P)
    (inverse_witness : ∀ a : K, a ≠ 0 → ∃ t : K, t*a=1)
    {d : ℕ} (M : Fin m → Fin m → K) (v : Fin m → Fin d → K)
    (hv : ∀ i j, gram v i j=M i j) : RankAtMost M d := by
  obtain ⟨r,hr,p,c,hc⟩ := exists_spanning_subfamily em inverse_witness v
  refine ⟨r,hr,p,c,?_⟩
  intro i
  funext j
  rw [combine_apply]
  calc
    dot (c i) (fun t => M (p t) j) = dot (c i) (fun t => dot (v (p t)) (v j)) := by
      apply congrArg (dot (c i))
      funext t
      exact (hv (p t) j).symm
    _ = dot (combine (fun t => v (p t)) (c i)) (v j) := (dot_combine_left _ _ _).symm
    _ = dot (v i) (v j) := by rw [hc]
    _ = M i j := hv i j

/-- A symmetric matrix is recovered from a principal submatrix and any
spanning-row coefficients. -/
theorem principal_reconstruction (M : Fin m → Fin m → K) (hM : Symmetric M)
    {r : ℕ} (p : Fin r → Fin m) (c : Fin m → Fin r → K)
    (hc : ∀ i, combine (fun t => M (p t)) (c i)=M i) (i j : Fin m) :
    form (fun a b => M (p a) (p b)) (c i) (c j)=M i j := by
  have hrow (a b : Fin m) : dot (c a) (fun t => M (p t) b)=M a b := by
    have h := congrFun (hc a) b
    rwa [combine_apply] at h
  rw [form_nested]
  calc
    dot (c i) (fun a => dot (fun b => M (p a) (p b)) (c j)) =
        dot (c i) (fun a => M (p a) j) := by
      apply congrArg (dot (c i))
      funext a
      rw [dot_comm]
      have he : (fun b => M (p a) (p b))=(fun b => M (p b) (p a)) := by
        funext b
        exact hM (p a) (p b)
      rw [he,hrow,hM j (p a)]
    _ = M i j := hrow i j

end Algebra

local instance : IsOrderedRing CutReal := PHI1ACFree.CutScalars.orderedRing

/-- A nonzero native real has an individual inverse witness. It is obtained
from the positive square, without defining an arbitrary-real inverse selector. -/
theorem cut_inverse_witness (em : ∀ P : Prop, P ∨ ¬P)
    (a : CutReal) (ha : a ≠ 0) : ∃ t : CutReal, t*a=1 := by
  obtain ⟨s,t,hs,ht⟩ := PHI1ACFree.CutRoots.positive_square_root_inverse em (a*a)
    (PHI1ACFree.CutScalars.square_positive em a ha)
  refine ⟨t*t*a,?_⟩
  have h := PHI1ACFree.PSDCoordinates.reciprocal_square_identity hs ht
  calc
    (t*t*a)*a = t*t*(a*a) := by ring
    _ = 1 := h

theorem cut_family_spanned_by_dimension (em : ∀ P : Prop, P ∨ ¬P)
    {m d : ℕ} (v : Fin m → Fin d → CutReal) : SpannedByAtMost v d :=
  exists_spanning_subfamily em (cut_inverse_witness em) v

/-- Every finite native-real matrix has a unique algebraic row rank. -/
theorem exists_unique_rank (em : ∀ P : Prop, P ∨ ¬P)
    {m : ℕ} (M : Fin m → Fin m → CutReal) :
    ∃! r : ℕ, r ≤ m ∧ HasRank M r := by
  obtain ⟨r,hr,hRank⟩ := exists_rank_of_bound em M m (cut_family_spanned_by_dimension em M)
  exact ⟨r,⟨hr,hRank⟩,fun s hs => hasRank_unique M hs.2 hRank⟩

theorem principal_positiveSemidefinite {m r : ℕ}
    (M : Fin m → Fin m → CutReal) (hM : PositiveSemidefinite M)
    (p : Fin r → Fin m) : PositiveSemidefinite (fun i j => M (p i) (p j)) := by
  have he : (fun i j => M (p i) (p j))=
      PHI1ACFree.PSDCoordinates.pullback M
        (fun i => PHI1Equivariance.PermutationRepresentation.unitCoefficient (p i)) := by
    funext i j
    exact (form_unit M (p i) (p j)).symm
  rw [he]
  exact PHI1ACFree.PSDCoordinates.pullback_positiveSemidefinite M hM _

/-- The sufficient prescribed-dimension theorem uses a genuine finite
row-rank bound, not an already supplied Euclidean factor. -/
theorem exists_factor_of_rank_bound (em : ∀ P : Prop, P ∨ ¬P)
    {m d : ℕ} (M : Fin m → Fin m → CutReal) (hM : PositiveSemidefinite M)
    (hd : RankAtMost M d) :
    ∃ v : Fin m → Fin d → CutReal, ∀ i j, gram v i j=M i j := by
  obtain ⟨r,hr,p,c,hc⟩ := hd
  let S : Fin r → Fin r → CutReal := fun i j => M (p i) (p j)
  obtain ⟨w,hw⟩ := PHI1ACFree.CutCoordinates.exists_gram_factor em S
    (principal_positiveSemidefinite M hM p)
  let v : Fin m → Fin r → CutReal := fun i => combine w (c i)
  have hv (i j : Fin m) : gram v i j=M i j := by
    change dot (combine w (c i)) (combine w (c j))=M i j
    rw [← PHI1ACFree.CutCoordinates.form_eq_coordinate_pairing S w hw]
    exact principal_reconstruction M hM.1 p c hc i j
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le hr
  subst d
  refine ⟨fun i => zeroPad q (v i),?_⟩
  intro i j
  change dot (zeroPad q (v i)) (zeroPad q (v j))=M i j
  rw [dot_zeroPad]
  exact hv i j

/-- Exact realization criterion for every finite target dimension. -/
theorem factor_iff_positiveSemidefinite_rank_bound
    (em : ∀ P : Prop, P ∨ ¬P) {m d : ℕ}
    (M : Fin m → Fin m → CutReal) :
    (∃ v : Fin m → Fin d → CutReal, ∀ i j, gram v i j=M i j) ↔
      PositiveSemidefinite M ∧ RankAtMost M d := by
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨PHI1ACFree.CutEuclideanGram.positiveSemidefinite_of_factor M v hv,
      rank_bound_of_factor em (cut_inverse_witness em) M v hv⟩
  · rintro ⟨hM,hd⟩
    exact exists_factor_of_rank_bound em M hM hd

/-- A PSD matrix of algebraic rank r has a factor in d coordinates exactly
when r≤d. In particular its minimal coordinate dimension is its rank. -/
theorem factor_iff_rank_le (em : ∀ P : Prop, P ∨ ¬P)
    {m r d : ℕ} (M : Fin m → Fin m → CutReal) (hM : PositiveSemidefinite M)
    (hr : HasRank M r) :
    (∃ v : Fin m → Fin d → CutReal, ∀ i j, gram v i j=M i j) ↔ r ≤ d := by
  rw [factor_iff_positiveSemidefinite_rank_bound em M,
    rankAtMost_iff_of_hasRank M hr]
  exact ⟨fun h => h.2, fun h => ⟨hM,h⟩⟩

/-- At every admissible dimension the literal kernel quotient obtains an
injective, distance-preserving coordinate realization. -/
theorem exists_quotient_realization_of_rank_bound
    (em : ∀ P : Prop, P ∨ ¬P) {m d : ℕ}
    (M : Fin m → Fin m → CutReal) (hM : PositiveSemidefinite M)
    (hd : RankAtMost M d) :
    ∃ v : Fin m → Fin d → CutReal, ∃ hv : ∀ i j, gram v i j=M i j,
      Function.Injective (PHI1ACFree.CutQuotientMetric.factorMap M v hv) ∧
      ∀ x y, PHI1ACFree.CutQuotientMetric.distance M hM x y =
        CutEuclidean.distanceData.dist
          (PHI1ACFree.CutQuotientMetric.factorMap M v hv x)
          (PHI1ACFree.CutQuotientMetric.factorMap M v hv y) := by
  obtain ⟨v,hv⟩ := exists_factor_of_rank_bound em M hM hd
  exact ⟨v,hv,PHI1ACFree.CutQuotientMetric.factorMap_injective M v hv,
    PHI1ACFree.CutQuotientMetric.distance_eq_coordinate_distance M hM v hv⟩

end PHI1Paper.SharpGramFactor
