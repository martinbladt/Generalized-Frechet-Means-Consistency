module

public import PHI1Paper.LossElementary
public import PHI1Paper.Native.ChoiceFreeCutRationalAveragePresentation
public import PHI1ACFree.CompactMinimum

@[expose] public section
namespace PhiMeans.ChoiceFree
open Set BracketedReal PHI1ACFree.CompactAnalysis
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2000) : IsOrderedRing Q := BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q := ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
variable {X Θ Ω : Type*}
private theorem centeredScalar_onePositive : HasPositiveLowerBound (1 : C) := ofBase_hasPositiveLowerBound ConstructiveRational.zero_lt_fraction_one
private theorem soft_one_nonneg : (0 : C) ≤ 1 := centeredScalar_onePositive.nonneg

/-- A convex monotone loss can decrease under a radial change of size
`s` by at most `s` times the unit increment at the original radius. -/
theorem cutLoss_increment_lower_of_triangle {φ : C → C}
    (hφ : HasNonnegativeCutChordConvexity φ)
    (hmon : ∀ a b, 0 ≤ a → a ≤ b → φ a ≤ φ b)
    {r u s : C} (hr : 0 ≤ r) (hu : 0 ≤ u) (hs : 0 ≤ s) (htri : r ≤ u+s) :
    -(s*(φ (r+1)-φ r)) ≤ φ u-φ r := by
  let b := s+1
  have hb : HasPositiveLowerBound b := centeredScalar_onePositive.mono
    (le_add_of_nonneg_left hs)
  let t := cutRatio s b hb
  have ht₀ : 0 ≤ t := mul_nonneg hs (reciprocalPositive_hasPositiveLowerBound hb).nonneg
  have htB : t*b = s := cutRatio_mul_cancel _ _ hb
  have h1tB : (1-t)*b = 1 := by rw [sub_mul,one_mul,htB]; dsimp [b]; abel
  have ht₁ : t ≤ 1 := by
    apply le_of_cut_mul_le_mul_right hb
    rw [htB,one_mul]
    exact le_add_of_nonneg_right centeredScalar_onePositive.nonneg
  have harg : r ≤ (1-t)*u+t*(r+1) := by
    apply le_of_cut_mul_le_mul_right hb
    rw [show ((1-t)*u+t*(r+1))*b = ((1-t)*b)*u+(t*b)*(r+1) by ring,
      h1tB,htB,one_mul]
    calc
      r*b = r+s*r := by dsimp [b]; ring
      _ ≤ (u+s)+s*r := BracketedReal.add_le_add htri le_rfl
      _ = _ := by ring
  have hchord := (hmon _ _ hr harg).trans
    (hφ u (r+1) t hu (BracketedReal.add_nonneg hr centeredScalar_onePositive.nonneg) ht₀ ht₁)
  have H := cut_mul_le_mul_right hchord hb.nonneg
  rw [show ((1-t)*φ u+t*φ (r+1))*b = ((1-t)*b)*φ u+(t*b)*φ (r+1) by ring,
    h1tB,htB,one_mul] at H
  have hSubtract := BracketedReal.add_le_add H (BracketedReal.le_refl (-(s*φ (r+1)+φ r)))
  exact (show -(s*(φ (r+1)-φ r)) = φ r*b+ -(s*φ (r+1)+φ r) by dsimp [b]; ring).trans_le
    (hSubtract.trans_eq (by ring))

/-- A distant candidate incurs at least the linear tail bound on every inlier. -/
theorem cutRadialLoss_inlier_le_of_far_center
    (d : DistanceData C X) {φ : C → C} (hφ : HasNonnegativeCutChordConvexity φ)
    (hφ0 : φ 0 = 0) {α : C} (hα : 0 ≤ α) (hα₁ : α ≤ φ 1)
    {I : Set X} {z x : X} {R S : C} (hinlier : ∀ y ∈ I, d.dist z y ≤ R)
    (hRS : 1 ≤ S - R) (hfar : S ≤ d.dist x z) {y : X} (hy : y ∈ I) :
    α * (S - R) ≤ φ (d.dist x y) := by
  have h := hfar.trans (d.triangle x y z)
  have h' : S ≤ d.dist x y + R :=
    h.trans (BracketedReal.add_le_add le_rfl
      ((d.symmetric y z).trans_le (hinlier _ hy)))
  have hd : S - R ≤ d.dist x y := sub_le_iff_le_add.mpr h'
  calc
    _ ≤ α * d.dist x y := cut_mul_le_mul_left hd hα
    _ ≤ φ 1 * d.dist x y := cut_mul_le_mul_right hα₁ (d.nonnegative _ _)
    _ = d.dist x y * φ 1 := mul_comm _ _
    _ ≤ _ := cutLoss_linear_lower hφ hφ0 (hRS.trans hd)

/-- The sublevel radius from a positive linear growth coefficient and an
inlier radius. -/
def cutRadialSublevelRadius (K : C) (hK : HasPositiveLowerBound K) (R M : C) : C :=
  R + 1 + cutRatio (posPart M + 1) K hK

/-- Linear growth beyond the inlier radius bounds an arbitrary sublevel. -/
theorem le_cutRadialSublevelRadius {K R M D A : C} (hK : HasPositiveLowerBound K)
    (hA : A ≤ M) (hTail : ∀ S : C, 1 ≤ S - R → S ≤ D → (S - R) * K ≤ A) :
    D ≤ cutRadialSublevelRadius K hK R M := by
  let b := posPart M + 1
  have hb : HasPositiveLowerBound b := centeredScalar_onePositive.mono (le_add_of_nonneg_left (posPart_nonneg M))
  let r := cutRatio b K hK
  have hr := cutRatio_positive hb hK
  have hrK : r * K = b := cutRatio_mul_cancel _ _ hK
  let S := cutRadialSublevelRadius K hK R M
  have hSR : S - R = 1 + r := by unfold S cutRadialSublevelRadius r b; ring
  have hRS : 1 ≤ S - R := hSR.symm ▸ le_add_of_nonneg_right hr.nonneg
  apply sub_nonpos.mp
  apply cut_le_zero_of_not_hasPositiveLowerBound
  intro hfar
  have h := hTail S hRS (sub_nonneg.mp hfar.nonneg)
  rw [hSR, _root_.add_mul, one_mul, hrK] at h
  have hcontra : M + 1 ≤ M := calc
    M + 1 ≤ b := BracketedReal.add_le_add (le_posPart M) le_rfl
    _ ≤ K + b := le_add_of_nonneg_left hK.nonneg
    _ ≤ M := h.trans hA
  have hone : (1 : C) ≤ 0 := by
    have hc := BracketedReal.add_le_add (BracketedReal.le_refl (-M)) hcontra
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using hc
  obtain ⟨r, hr, hl⟩ := centeredScalar_onePositive
  exact (not_lt_of_ge hr.le) (hone r hl)

private theorem soft_average_scale (c : C) (f : ℕ → C) (n : ℕ) :
    cutAverage (fun i => c*f i) n = c*cutAverage f n := by
  have H (j : ℕ) : partialSum (fun i => c*f i) j = c*partialSum f j := by
    induction j with
    | zero => exact (mul_zero _).symm
    | succ j ih => rw [partialSum,partialSum,ih,mul_add]
  rw [cutAverage,cutAverage,H,mul_assoc]

/-- Averaging any pointwise soft-score lower inequality gives the same
bound for the corresponding empirical objective. -/
theorem cutAverage_lower_of_softScoreBound {χ W f : X → C} {k D s : C}
    (h : ∀ y, k*χ y-D-s*W y ≤ f y) (sample : ℕ → X) {n : ℕ} (hn : 0 < n) :
    k*cutAverage (fun i => χ (sample i)) n-D-s*cutAverage (fun i => W (sample i)) n ≤
      cutAverage (fun i => f (sample i)) n := by
  rw [← soft_average_scale,← soft_average_scale,← cutAverage_const_of_pos D hn,
    ← cutAverage_sub,← cutAverage_sub]
  exact cutAverage_mono (fun i => h (sample i)) n

/-- A deterministic common radius from two score bounds and a positive
coercivity slope. Applies to a population integral or to a finite sample. -/
theorem le_cutSoftScoreRadius {a B D p b m t M A : C}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hSlope : HasPositiveLowerBound (a*p-b))
    (hA : A ≤ M)
    (hTail : ∀ S : C, 1 ≤ S-B → S ≤ t → a*(t-B)*m-D-t*b ≤ A)
    (hp : p ≤ m) :
    t ≤ cutRadialSublevelRadius (a*p-b) hSlope B (M+D+B*b) := by
  apply le_cutRadialSublevelRadius hSlope (A := M+D+B*b) le_rfl
  intro S hSB hSt
  have hDiff : S-B ≤ t-B := sub_le_sub_right hSt _
  have hCoeff : 0 ≤ a*(t-B) := mul_nonneg ha (soft_one_nonneg.trans (hSB.trans hDiff))
  have H : a*(t-B)*p-D-t*b ≤ M :=
    (sub_le_sub_right (sub_le_sub_right (mul_le_mul_of_nonneg_left hp hCoeff) D) (t*b)).trans
      ((hTail S hSB hSt).trans hA)
  have hShift := BracketedReal.add_le_add H (BracketedReal.le_refl (D+B*b))
  exact (mul_le_mul_of_nonneg_right hDiff hSlope.nonneg).trans
    ((show (t-B)*(a*p-b) = (a*(t-B)*p-D-t*b)+(D+B*b) by ring).trans_le
      (hShift.trans_eq (by ring)))

/-- A positive gap between a lower threshold and a scalar limit gives an
eventual weak lower bound; no decision or selection of a stopping-time
function is required. -/
theorem cutConvergesTo_eventually_above_of_positiveGap {f : ℕ → C} {m p : C}
    (h : CutConvergesTo f m) (hg : HasPositiveLowerBound (m-p)) :
    ∃ N : ℕ, ∀ n ≥ N, p ≤ f n := by
  obtain ⟨r,hr,hlo⟩ := hg
  obtain ⟨N,hN⟩ := cutConvergesTo_iff_dist.mp h r hr
  refine ⟨N,fun n hn => ?_⟩
  have hh : q r+p ≤ m := le_sub_iff_add_le.mp (ofBase_le_of_lower hlo)
  have hClose := (cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hr.le)).mp (hN n hn)
  apply cut_le_of_add_left_le (a := q r)
  exact (hh.trans hClose.2).trans_eq (_root_.add_comm _ _)

/-- Upper version of the same scalar convergence comparison. -/
theorem cutConvergesTo_eventually_below_of_positiveGap {f : ℕ → C} {m b : C}
    (h : CutConvergesTo f m) (hg : HasPositiveLowerBound (b-m)) :
    ∃ N : ℕ, ∀ n ≥ N, f n ≤ b := by
  obtain ⟨r,hr,hlo⟩ := hg
  obtain ⟨N,hN⟩ := cutConvergesTo_iff_dist.mp h r hr
  refine ⟨N,fun n hn => ?_⟩
  have hh : q r+m ≤ b := le_sub_iff_add_le.mp (ofBase_le_of_lower hlo)
  have hClose := (cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hr.le)).mp (hN n hn)
  exact hClose.1.trans ((_root_.add_comm _ _).trans_le hh)

/-- A strictly positive limiting coercivity slope admits a common
positive margin for the two scalar convergence tests. All witnesses
are existential, inside this proposition. -/
theorem exists_softScoreMargins {a m w : C}
    (hSlope : HasPositiveLowerBound (a*m-w)) :
    ∃ p b : C, p ≤ m ∧ w ≤ b ∧ HasPositiveLowerBound (m-p) ∧
      HasPositiveLowerBound (b-w) ∧ HasPositiveLowerBound (a*p-b) := by
  obtain ⟨r,hr,hlo⟩ := hSlope
  obtain ⟨t,ht,htt⟩ := UniformSimpleApproximation.exists_rational_half hr
  obtain ⟨η,hη,hSmall⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance (a+1) ht
  have hηP : HasPositiveLowerBound (q η) := ofBase_hasPositiveLowerBound hη
  have hProduct : (a+1)*q η ≤ q t :=
    (cut_mul_le_mul_right (le_cutAbs (a+1)) hηP.nonneg).trans hSmall
  have hHalf : q t + q t = q r := by rw [← ofBase_add,htt]
  have hMargin : q t ≤ a*(m-q η)-(w+q η) := by
    calc
      q t = q r-q t := by rw [← hHalf,add_sub_cancel_right]
      _ ≤ (a*m-w)-(a+1)*q η := sub_le_sub (ofBase_le_of_lower hlo) hProduct
      _ = _ := by
        rw [add_mul,one_mul,sub_add_eq_sub_sub,mul_sub,sub_add_eq_sub_sub,
          sub_right_comm (a*m) w (a*q η)]
  refine ⟨m-q η,w+q η,sub_le_self _ hηP.nonneg,le_add_of_nonneg_right hηP.nonneg,?_,?_,
    (ofBase_hasPositiveLowerBound ht).mono hMargin⟩
  · rwa [sub_sub_cancel]
  · rwa [add_sub_cancel_left]

/-- From two scalar limits and the pointwise coercivity inequality, all
sublevels at height M are eventually trapped in one deterministic ball.
The radius is independent of outcomes and of the active parameter.
No measurable-space structure or decision of inlier membership is used. -/
theorem cutSoftScoreSublevels_eventually_bounded_on_outcomes
    (d : DistanceData C X) (z : X) {active : Set Θ} {f : Θ → X → X → C}
    {χ W : X → C} {a B D m w : C} (ha : 0 ≤ a)
    (hSlope : HasPositiveLowerBound (a*m-w))
    (hLower : ∀ θ ∈ active, ∀ x : X, 1 ≤ d.dist x z-B → ∀ y : X,
      a*(d.dist x z-B)*χ y-D-d.dist x z*W y ≤ f θ x y)
    (T : ℕ → Ω → X) (outcomes : Set Ω)
    (hχ : ∀ ω ∈ outcomes, CutConvergesTo (fun n => cutAverage (fun i => χ (T i ω)) n) m)
    (hW : ∀ ω ∈ outcomes, CutConvergesTo (fun n => cutAverage (fun i => W (T i ω)) n) w)
    (M : C) :
    ∃ R : C, ∀ ω ∈ outcomes, ∃ N : ℕ, ∀ n ≥ N, ∀ θ ∈ active, ∀ x : X,
      cutAverage (fun i => f θ x (T i ω)) n ≤ M → d.dist x z ≤ R := by
  obtain ⟨p,b,_,_,hp,hb,hSlope'⟩ := exists_softScoreMargins hSlope
  refine ⟨cutRadialSublevelRadius (a*p-b) hSlope' B (M+D+B*b),fun ω hω => ?_⟩
  obtain ⟨Nχ,hNχ⟩ := cutConvergesTo_eventually_above_of_positiveGap (hχ ω hω) hp
  obtain ⟨NW,hNW⟩ := cutConvergesTo_eventually_below_of_positiveGap (hW ω hω) hb
  refine ⟨max 1 (max Nχ NW),fun n hn θ hθ x hx => ?_⟩
  have hnPos : 0 < n := (Nat.zero_lt_succ 0).trans_le ((le_max_left 1 (max Nχ NW)).trans hn)
  have hnχ : Nχ ≤ n := (le_max_left Nχ NW).trans ((le_max_right 1 _).trans hn)
  have hnW : NW ≤ n := (le_max_right Nχ NW).trans ((le_max_right 1 _).trans hn)
  apply le_cutSoftScoreRadius ha (d.nonnegative _ _) hSlope' hx ?_ (hNχ n hnχ)
  intro S hSB hSx
  have hFar : 1 ≤ d.dist x z-B := hSB.trans (sub_le_sub_right hSx _)
  have h := cutAverage_lower_of_softScoreBound (hLower θ hθ x hFar) (fun i => T i ω) hnPos
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (hNW n hnW) (d.nonnegative x z)) _).trans h

end PhiMeans.ChoiceFree
