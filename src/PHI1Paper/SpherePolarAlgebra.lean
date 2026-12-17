module

public import PHI1Paper.RoundAngularMeans

@[expose] public section

/-! # The polar of an actual Cartesian great circle

Orthogonality to every unit vector in the plane perpendicular to a pole
characterizes its two antipodes. The proof normalizes one explicitly
specified projection inside an existential argument; it selects no frame.
-/
namespace PhiMeans.ChoiceFree.CutEuclidean

open BracketedReal PHI1ACFree.CompactAnalysis

local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "V₃" => Point Q 3

private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

private theorem spherePolar_dot_smul_right (x y : V₃) (t : C) :
    dot x (t • y) = t*dot x y := by
  rw [dot_comm x (t • y),dot_smul,dot_comm y x]

/-- The polar of the pole's entire great circle consists exactly of its
pole and antipode, for the literal Cartesian unit sphere. -/
theorem cutCartesianUnitSphere_equator_polar
    (em : ∀ P : Prop, P ∨ ¬P) (p z : CutCartesianUnitSphere) :
    (∀ y : CutCartesianUnitSphere, dot y.1 p.1=0 → dot z.1 y.1=0) ↔
      z=p ∨ z=cutCartesianAntipode p := by
  constructor
  · intro h
    let a : C := dot z.1 p.1
    let w : V₃ := z.1-a • p.1
    have hwp : dot w p.1=0 := by
      change dot (z.1-a • p.1) p.1=0
      rw [dot_sub,dot_smul,cutCartesianUnitSphere_dot_self,mul_one]
      exact sub_self _
    have hw : w=0 := by
      rcases em (norm w=0) with hz | hn
      · exact (norm_eq_zero_iff w).mp hz
      · have hp : HasPositiveLowerBound (norm w) :=
          sphereScalar_positive_of_nonzero_of_em em (norm_nonnegative w) hn
        let j := reciprocalPositive (norm w) hp
        have hj : 0 ≤ j := (reciprocalPositive_hasPositiveLowerBound hp).nonneg
        have hjabs : cutAbs j=j := BracketedReal.le_antisymm
          ((cutAbs_le_iff hj).mpr ⟨le_rfl,(neg_nonpos.mpr hj).trans hj⟩) (le_cutAbs j)
        have hinv : j*norm w=1 := reciprocalPositive_signedMul hp
        have hy : norm (j • w)=1 := by rw [norm_smul,hjabs,hinv]
        have hzj : j*dot z.1 w=0 := by
          have hyperp : dot (j • w) p.1=0 := by rw [dot_smul,hwp,mul_zero]
          have hz := h ⟨j • w,hy⟩ hyperp
          change dot z.1 (j • w)=0 at hz
          rwa [spherePolar_dot_smul_right] at hz
        have hzw : dot z.1 w=0 := calc
          _ = (j*norm w)*dot z.1 w := by rw [hinv,one_mul]
          _ = norm w*(j*dot z.1 w) := by ring
          _ = 0 := by rw [hzj,mul_zero]
        have hww : normSq w=0 := by
          change dot (z.1-a • p.1) w=0
          rw [dot_sub,dot_smul,hzw,dot_comm p.1 w,hwp,mul_zero,sub_zero]
        exact False.elim (hn ((norm_eq_zero_iff w).mpr ((normSq_eq_zero_iff w).mp hww)))
    have hz : z.1=a • p.1 := sub_eq_zero.mp hw
    have haa : a*a=1*1 := by
      have hh := cutCartesianUnitSphere_dot_self z
      rw [hz,dot_smul,spherePolar_dot_smul_right,cutCartesianUnitSphere_dot_self,mul_one] at hh
      exact hh.trans (one_mul 1).symm
    have hone : (0 : C) ≤ 1 :=
      ofBase_le_iff.mpr ConstructiveRational.zero_lt_fraction_one.le
    rcases cut_le_total_of_em em 0 a with ha | ha
    · have he : a=1 := BracketedReal.le_antisymm
        (le_of_cutMul_self_le_cutMul_self hone haa.le)
        (le_of_cutMul_self_le_cutMul_self ha haa.ge)
      left
      apply Subtype.ext
      rw [hz,he,one_smul]
    · have hna : 0 ≤ -a := neg_nonneg.mpr ha
      have hnaa : (-a)*(-a)=1*1 := (show (-a)*(-a)=a*a by ring).trans haa
      have he : -a=1 := BracketedReal.le_antisymm
        (le_of_cutMul_self_le_cutMul_self hone hnaa.le)
        (le_of_cutMul_self_le_cutMul_self hna hnaa.ge)
      have he' : a = -1 := by
        have he' := congrArg Neg.neg he
        simpa only [neg_neg] using he'
      right
      apply Subtype.ext
      change z.1 = -p.1
      rw [hz,he',neg_one_smul]
  · intro h y hy
    rcases h with h | h
    · rw [h,dot_comm p.1 y.1,hy]
    · rw [h]
      change dot (-p.1) y.1=0
      rw [← neg_one_smul C p.1,dot_smul,dot_comm p.1 y.1,hy,mul_zero]

end PhiMeans.ChoiceFree.CutEuclidean
