module
public import PHI1Paper.BranchMasks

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


variable (hn : 2 ≤ n) (ρ : P (n+1)) (v : Family (n+1) q)

def W (A : Mask n) (ha : 2 ≤ card A) := D (up A) • v (idx ρ A ha)
def axis := W ρ v (full n) (hfull hn)
def Y (i : Idx n) := W ρ v (cluster i) (cluster_proper i).1 - (s (cluster i)*p n) • axis hn ρ v
def proj (i : Idx n) := diagonalScale (cluster i) • Y hn ρ v i

theorem W_dot {A B : Mask n} (ha : 2 ≤ card A) (hb : 2 ≤ card B) :
    dot (W ρ v A ha) (W ρ v B hb) =
    D (up A)*D (up B)*gram v (idx ρ A ha) (idx ρ B hb) := by
  rw [W,W,dot_smul_left,dot_smul_right,gram,mul_assoc]

theorem W_compat (hc : CompatibleEntries (gram v)) {A B : Mask n}
    (ha : 2 ≤ card A) (hb : 2 ≤ card B) (h : Compat A B) :
    dot (W ρ v A ha) (W ρ v B hb) = D (up A)*D (up B)*completion (up A) (up B) := by
  have hh := CanonicalTreeSymmetry.compat_relabel ρ (compat_up h)
  rw [W_dot,hc _ _ (by rw [cluster_idx,cluster_idx]; exact hh),
    cluster_idx,cluster_idx,AtomSymmetry.completion_relabel]

theorem W_axis (hc : CompatibleEntries (gram v)) (A : Mask n) (ha : 2 ≤ card A) :
    dot (W ρ v A ha) (axis hn ρ v) = s A - s A*(n.choose 2 : C)*p (n+1) := by
  rw [axis,W_compat ρ v hc _ _ (.inr (.inl (below_full _))),
    nested_raw (n:=n+1) (by omega) (proper_up ha) (proper_up (hfull hn))
      ⟨fun e => e,below_full _⟩,sup_eq,sup_eq,sfull]

theorem ortho (hc : CompatibleEntries (gram v)) (i : Idx n) :
    dot (Y hn ρ v i) (axis hn ρ v) = 0 := by
  have hax : dot (axis hn ρ v) (axis hn ρ v) =
      (n.choose 2 : C) - (n.choose 2 : C)*(n.choose 2 : C)*p (n+1) := by
    exact (W_axis hn ρ v hc _ (hfull hn)).trans (by rw [sfull])
  rw [Y,dot_sub_left_pi,dot_smul_left,W_axis hn ρ v hc,hax]
  have h : (n.choose 2 : C)*p n = 1 := natInverse_cancel (Nat.choose_pos hn)
  calc
    _ = (s (cluster i)-s (cluster i)*(n.choose 2 : C)*p (n+1)) *
        (1 - (n.choose 2 : C)*p n) := by ring
    _ = 0 := by rw [h,sub_self,mul_zero]

theorem proj_ortho (hc : CompatibleEntries (gram v)) (i : Idx n) :
    dot (proj hn ρ v i) (axis hn ρ v) = 0 := by
  rw [proj,dot_smul_left,ortho hn ρ v hc,mul_zero]

theorem Y_dot (hc : CompatibleEntries (gram v)) (i j : Idx n) :
    dot (Y hn ρ v i) (Y hn ρ v j) =
    dot (W ρ v (cluster i) (cluster_proper i).1) (W ρ v (cluster j) (cluster_proper j).1) -
     (s (cluster i)*s (cluster j)*p n - s (cluster i)*s (cluster j)*p (n+1)) := by
  rw [Y.eq_def hn ρ v j,dot_sub_right_pi,dot_smul_right,ortho hn ρ v hc,mul_zero,sub_zero,
    Y,dot_sub_left_pi,dot_smul_left,dot_comm (axis hn ρ v),W_axis hn ρ v hc]
  have h : (n.choose 2 : C)*p n = 1 := natInverse_cancel (Nat.choose_pos hn)
  congr 1
  calc
    _ = s (cluster i)*s (cluster j)*p n -
      s (cluster i)*s (cluster j)*p (n+1)*((n.choose 2 : C)*p n) := by ring
    _ = _ := by rw [h,mul_one]

theorem proj_compatible (hc : CompatibleEntries (gram v)) :
    CompatibleEntries (gram (proj hn ρ v)) := by
  intro i j h
  rw [gram,proj,proj,dot_smul_left,dot_smul_right,Y_dot hn ρ v hc,
    W_compat ρ v hc _ _ h,compatible_shift hn (cluster_proper i) (cluster_proper j) h]
  calc
    _ = (D (cluster i)*diagonalScale (cluster i))*(D (cluster j)*diagonalScale (cluster j))*
        completion (cluster i) (cluster j) := by ring
    _ = _ := by
      rw [D,D,diagonalScale,diagonalScale,natInverse_cancel (denominator_positive (cluster_proper i)),
        natInverse_cancel (denominator_positive (cluster_proper j)),one_mul,one_mul]

theorem proj_nc (em : ∀ P : Prop, P ∨ ¬ P) (hv : NoCompatibleCollisions (gram v)) :
    NoCompatibleCollisions (gram (proj hn ρ v)) := by
  let c : Idx n → C := fun i => diagonalScale (cluster i) * D (up (cluster i))
  let b : Idx n → C := fun i => diagonalScale (cluster i) * (s (cluster i) * p n) * D (up (full n))
  have hd (i : Idx n) : 0 ≤ diagonalScale (cluster i) :=
    (natInverse_positive (denominator_positive (cluster_proper i))).le
  have eq : proj hn ρ v = fun i => c i • v ((fan hn ρ).f i) - b i • v ((fan hn ρ).r) := by
    funext i
    funext l
    simp only [proj,Y,W,axis,mul_sub,c,b,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]
    rfl
  rw [eq]
  refine no_projected_collision em (fan hn ρ) v hv c b
    (fun i => mul_nonneg (hd i) (SourceCentering.nat_cut_nonnegative _))
    (fun i => mul_nonneg (mul_nonneg (hd i) (mul_nonneg (SourceCentering.nat_cut_nonnegative _)
     (natInverse_positive (Nat.choose_pos hn)).le)) (SourceCentering.nat_cut_nonnegative _)) ?_
  intro i x y he
  have aux (a : C) : D (cluster i)*(a*c i) = D (up (cluster i))*a := by
    calc
      _ = (D (cluster i)*diagonalScale (cluster i))*(D (up (cluster i))*a) := by unfold c; ring
      _ = _ := by
        rw [D.eq_def (cluster i),diagonalScale,natInverse_cancel (denominator_positive (cluster_proper i)),one_mul]
  apply nat_left_cancel (denominator_positive (proper_up (cluster_proper i).1))
  exact (aux x).symm.trans ((congrArg (D (cluster i) * ·) he).trans (aux y))

end PHI1Paper.BranchRestriction
