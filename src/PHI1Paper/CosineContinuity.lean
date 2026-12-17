module

public import PHI1Paper.TrigReflection
public import PHI1Paper.ScalarIntermediateValue

@[expose] public section

/-! Continuity and actual cosine range coverage on the closed half-turn,
derived solely from the Taylor estimates and scalar intermediate values. -/
namespace PhiMeans.ChoiceFree.CutEuclidean
open BracketedReal
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

private theorem halfTurn_abs_of_nonnegative {t : C} (h : 0 ≤ t) : cutAbs t = t :=
  BracketedReal.le_antisymm
    ((cutAbs_le_iff h).mpr ⟨le_rfl,(neg_nonpos.mpr h).trans h⟩) (le_cutAbs t)

/-- The actual Taylor cosine has a local modulus on [0,pi]. -/
theorem cutCos_localModulus_closedHalfTurn {r : C} (hr : 0 ≤ r) (hr' : r ≤ cutPi)
    {η : Q} (hη : 0 < η) :
    ∃ e : Q, 0 < e ∧ ∀ t, 0 ≤ t → t ≤ cutPi →
      cutDistanceData.dist r t ≤ q e →
        cutDistanceData.dist (cutCos r) (cutCos t) ≤ q η := by
  obtain ⟨B,hB,hVal,hTaylor⟩ := cutTrig_uniformTaylor_estimate 4 (by decide)
  have hBB : 0 < B+B := add_pos hB hB
  let δ := fieldRatio η (B+B)
  have hδ : 0 < δ := fieldRatio_pos hη hBB
  let e := min 1 δ
  have he : 0 < e := lt_min ConstructiveRational.zero_lt_fraction_one hδ
  refine ⟨e,he,fun t ht ht' hrt => ?_⟩
  have hBound (x : C) (hx : 0 ≤ x) (hx' : x ≤ cutPi) : cutAbs x ≤ q 4 := by
    rw [halfTurn_abs_of_nonnegative hx]
    exact hx'.trans (cutPi_bracket.2.trans (ofBase_le_iff.mpr (by decide : sineRootUpper ≤ 4)))
  let h := t-r
  have hh : cutAbs h ≤ q e := by
    change cutDistanceData.dist t r ≤ q e
    rw [cutDistanceData.symmetric t r]
    exact hrt
  have hh1 : cutAbs h ≤ 1 := hh.trans (ofBase_le_iff.mpr (min_le_left 1 δ))
  have hhδ : cutAbs h ≤ q δ := hh.trans (ofBase_le_iff.mpr (min_le_right 1 δ))
  have heq : r+h=t := by dsimp [h]; ring
  have hRem := (hTaylor r h (hBound r hr hr') (by rw [heq]; exact hBound t ht ht')).1
  rw [heq] at hRem
  have hSin := (hVal r (hBound r hr hr')).2
  have hB0 : (0 : C) ≤ q B := ofBase_le_iff.mpr hB.le
  have hDiff : cutDistanceData.dist (cutCos t) (cutCos r) ≤ q η := by
    change cutAbs (cutCos t-cutCos r) ≤ q η
    calc
      _ = cutAbs ((cutCos t-cutCos r+h*cutSin r)+ -(h*cutSin r)) := by congr 1; ring
      _ ≤ cutAbs (cutCos t-cutCos r+h*cutSin r)+cutAbs (-(h*cutSin r)) := cutAbs_add_le _ _
      _ = cutAbs (cutCos t-cutCos r+h*cutSin r)+cutAbs (h*cutSin r) := by rw [cutAbs_neg]
      _ ≤ (cutAbs h*cutAbs h)*q B+cutAbs h*q B := BracketedReal.add_le_add hRem
        ((cutAbs_mul_le _ _).trans (mul_le_mul_of_nonnegative (cutAbs_nonneg h)
          (cutAbs_nonneg (cutSin r)) le_rfl hSin))
      _ ≤ (1*cutAbs h)*q B+cutAbs h*q B := BracketedReal.add_le_add
        (cut_mul_le_mul_right (cut_mul_le_mul_right hh1 (cutAbs_nonneg h)) hB0) le_rfl
      _ = (q B+q B)*cutAbs h := by ring
      _ ≤ (q B+q B)*q δ := cut_mul_le_mul_left hhδ (BracketedReal.add_nonneg hB0 hB0)
      _ = q η := by
        rw [← ofBase_add,← ofBase_mul,mul_comm]
        exact congrArg q (fieldRatio_mul_cancel η (B+B) hBB.ne')
  exact (cutDistanceData.symmetric (cutCos r) (cutCos t)).trans_le hDiff

/-- Surjectivity onto the full cosine interval, proved without sphere
coordinates, angular representatives, or a supplied inverse function. -/
theorem exists_cutCos_closedHalfTurn_of_intermediateValue
    (em : ∀ P : Prop, P ∨ ¬P) (u : C) (hu : cutAbs u ≤ 1) :
    ∃ a : C, 0 ≤ a ∧ a ≤ cutPi ∧ cutCos a = u := by
  have hu1 : u ≤ 1 := (le_cutAbs u).trans hu
  have hum : -u ≤ 1 := ((le_cutAbs (-u)).trans_eq (cutAbs_neg u)).trans hu
  obtain ⟨a,ha,ha',heq⟩ := cutScalar_intermediateValue_of_localModulus em
    (fun t => -cutCos t) 0 cutPi (-u) cutPi_positive.nonneg
    (by simpa only [cutCos_zero] using neg_le_neg hu1)
    (by simpa only [cutCos_cutPi,neg_neg] using hum) (by
      intro r hr hr' η hη
      obtain ⟨e,he,hMod⟩ := cutCos_localModulus_closedHalfTurn hr hr' hη
      refine ⟨e,he,fun t ht ht' hrt => ?_⟩
      have hn : cutDistanceData.dist (-cutCos r) (-cutCos t) =
          cutDistanceData.dist (cutCos r) (cutCos t) := by
        change cutAbs (-cutCos r- -cutCos t) = cutAbs (cutCos r-cutCos t)
        rw [show -cutCos r- -cutCos t = -(cutCos r-cutCos t) by ring,cutAbs_neg]
      rw [hn]
      exact hMod t ht ht' hrt)
  refine ⟨a,ha,ha',?_⟩
  exact neg_injective heq

end PhiMeans.ChoiceFree.CutEuclidean
