module

public import PHI1Paper.TwoLeafSpaces
public import PHI1Paper.TreeSourceCompactness

@[expose] public section

/-! The zero- and one-leaf matrix cones are singletons. Their mass-one
sections are empty, so they are excluded explicitly from the normalized
nonempty classification. The two-leaf nonempty boundary is handled separately. -/
namespace PHI1Paper.DegenerateLeafSpaces

open PhiMeans.ChoiceFree PHI1ACFree SourceCentering SourceConeMetric
open GeneralConeGram ConeAxis ConeRankShift SourceEuclidean

theorem cone_eq_origin_of_le_one {n : ℕ} (hn : n≤1) (x : ConeTree n) : x=origin n := by
  apply Subtype.ext
  funext i j
  have hij : i=j := Fin.ext (by omega)
  subst j
  exact x.property.1 i

theorem projective_empty_of_le_one {n : ℕ} (hn : n≤1) (x : ProjectiveTree n) : False := by
  have he := congrArg (fun y : ConeTree n => mass y.val)
    (cone_eq_origin_of_le_one hn (includeProjective x))
  change mass x.val=mass (origin n).val at he
  rw [origin_mass,(mass_eq_one_iff_projectiveSlice x.val).mpr x.property.2] at he
  exact (not_le_of_gt ConstructiveRational.zero_lt_fraction_one)
    (BracketedReal.ofBase_le_iff.mp he.le)

theorem cone_le_one_feasible_zero {n : ℕ} (hn : n≤1) : ConeFeasible n 0 := by
  let J : ConeTree n → Fin 0 → CutReal := fun _ i => Fin.elim0 i
  have hi : Function.Injective J := fun x y _ =>
    (cone_eq_origin_of_le_one hn x).trans (cone_eq_origin_of_le_one hn y).symm
  refine ⟨J,hi,?_,?_⟩
  · intro k F hF x y hx hy
    have he : x=y := (cone_eq_origin_of_le_one hn x).trans (cone_eq_origin_of_le_one hn y).symm
    subst y
    rw [(CutEuclidean.distanceData.eq_zero_iff (J x) (J x)).mpr rfl]
    exact ((treeDistanceData n).eq_zero_iff x x).mpr rfl |>.symm
  · funext i
    exact Fin.elim0 i

theorem cone_le_one_least_dimension_zero {n : ℕ} (hn : n≤1) :
    ConeFeasible n 0 ∧ ∀ d : ℕ, d<0 → ¬ConeFeasible n d :=
  ⟨cone_le_one_feasible_zero hn,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

end PHI1Paper.DegenerateLeafSpaces
