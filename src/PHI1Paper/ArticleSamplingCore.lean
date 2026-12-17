module

public import PHI1Paper.EmpiricalMeasure
public import PHI1Paper.Native.ChoiceFreeCutFiniteIntegralSLLN

@[expose] public section

/-! Focused finite-net and actual radial point-law extraction. -/
namespace PhiMeans.ChoiceFree.PHI1

open Set BracketedReal ExtendedCutIntegral PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u v
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

private theorem sampling_one_nonnegative : (0 : C) ≤ 1 :=
  ofBase_le_iff.mpr ConstructiveRational.zero_lt_fraction_one.le

private theorem sampling_nat_nonnegative (n : ℕ) : (0 : C) ≤ q (n : Q) := by
  apply ofBase_le_iff.mpr
  induction n with
  | zero => rw [Nat.cast_zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    exact _root_.add_nonneg ih ConstructiveRational.zero_lt_fraction_one.le

private theorem sampling_natCast_mono : Monotone (fun n : ℕ => (n : Q)) := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step k _ ih =>
    apply ih.trans
    change (k : Q) ≤ (k.succ : Q)
    rw [Nat.cast_succ]
    exact le_add_of_nonneg_right ConstructiveRational.zero_lt_fraction_one.le

private theorem sampling_exists_nat_bound (a : C) : ∃ n : ℕ, a ≤ q (n : Q) := by
  obtain ⟨b, _, hab⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge a
  obtain ⟨n, hn⟩ := Archimedean.arch b ConstructiveRational.zero_lt_fraction_one
  change b ≤ n • (1 : Q) at hn
  exact ⟨n, hab.trans (ofBase_le_iff.mpr (by simpa only [nsmul_one] using hn))⟩

variable {X : Type u}

/-- Compactness gives a finite net, one accuracy at a time. The index type is
K itself. No decisions concerning membership or a net-valued sequence occur. -/
theorem compact_exists_finite_net (d : DistanceData C X) {K : Set X}
    (hK : HasFiniteCutOpenSubcovers.{u,u} d K) {r : Q} (hr : 0 < r) :
    ∃ L : List K, ∀ x ∈ K, ∃ t ∈ L, d.dist x t.val ≤ q r := by
  obtain ⟨L,hL⟩ := hK K (fun t => cutRationalOpenBall d t.val r)
    (fun t => isCutOpenIn_cutRationalOpenBall d K t.val r) (by
      intro x hx
      refine ⟨⟨x,hx⟩,0,hr,?_⟩
      rw [(d.eq_zero_iff x x).mpr rfl]
      exact le_rfl)
  refine ⟨L,fun x hx => ?_⟩
  obtain ⟨t,ht,s,hs,hDist⟩ := hL x hx
  refine ⟨t,ht,?_⟩
  rw [d.symmetric x t.val]
  exact hDist.trans (ofBase_le_iff.mpr hs.le)

/-- Every compact set lies in one integer ball around any supplied anchor.
The finite list of cover indices is used only in this proposition. -/
theorem compact_exists_integer_bound (d : DistanceData C X) {K : Set X}
    (hK : HasFiniteCutOpenSubcovers.{u,u} d K) (z : X) :
    ∃ R : ℕ, ∀ x ∈ K, d.dist z x ≤ q (R : Q) := by
  let U (i : ULift.{u} ℕ) := cutRationalOpenBall d z ((i.down+1 : ℕ) : Q)
  have hCover : ∀ x ∈ K, ∃ i : ULift.{u} ℕ, x ∈ U i := by
    intro x _
    obtain ⟨n,hn⟩ := sampling_exists_nat_bound (d.dist z x)
    refine ⟨⟨n⟩,(n : Q),?_,hn⟩
    rw [Nat.cast_succ]
    exact lt_add_of_pos_right _ ConstructiveRational.zero_lt_fraction_one
  obtain ⟨L,hL⟩ := hK (ULift.{u} ℕ) U
    (fun i => isCutOpenIn_cutRationalOpenBall d K z ((i.down+1 : ℕ) : Q)) hCover
  have hList : ∀ l : List (ULift.{u} ℕ), ∃ R : ℕ, ∀ i ∈ l, i.down+1 ≤ R := by
    intro l
    induction l with
    | nil => exact ⟨0,fun _ hi => (List.not_mem_nil hi).elim⟩
    | cons i l ih =>
      obtain ⟨R,hR⟩ := ih
      refine ⟨max (i.down+1) R,fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · exact le_max_left _ _
      · exact (hR j hj).trans (le_max_right _ _)
  obtain ⟨R,hR⟩ := hList L
  refine ⟨R,fun x hx => ?_⟩
  obtain ⟨i,hi,s,hs,hDist⟩ := hL x hx
  exact hDist.trans (ofBase_le_iff.mpr (hs.le.trans (sampling_natCast_mono (hR i hi))))

/-- A one-sided uniform scalar modulus yields the corresponding distance
bound by applying the same modulus twice. -/
theorem compact_modulus_dist {d : DistanceData C X} {K : Set X} {F : X → C}
    {η r : Q} (hη : 0 ≤ η)
    (hMod : ∀ x ∈ K, ∀ y ∈ K, d.dist x y ≤ q r → F x ≤ F y+q η)
    {x y : X} (hx : x ∈ K) (hy : y ∈ K) (hxy : d.dist x y ≤ q r) :
    cutDistanceData.dist (F x) (F y) ≤ q η := by
  apply (cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hη)).mpr
  refine ⟨hMod x hx y hy hxy, hMod y hy x hx ?_⟩
  rwa [d.symmetric y x]

variable {Ω : Type v} [MeasurableSpace X] [MeasurableSpace Ω]

/-- A fixed finiteness proof is enough for the scalar radial law; useful
when all population values in a uniform law have already been constructed. -/
theorem radial_pointLaw (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (ν : CutMeasure Ω) (hProb : μ.total = 1)
    (d : DistanceData C X) (hBorel : BorelCompatible d)
    (φ : C → C) (hφ : AdmissibleLoss φ) (hFin : ∀ x, FiniteAt μ d φ x)
    (T : ℕ → Ω → X) (hT : ∀ k, Measurable (T k))
    (hMap : ∀ k, ν.map (T k) (hT k) = μ)
    (hind : ∀ i j, i ≠ j → CutEventIndependent ν (hT i) (hT j)) (z : X) :
    ∃ E : Set Ω, ∃ hE : MeasurableSet E, ν.value E hE = 0 ∧
      ∀ ω ∉ E, CutConvergesTo (fun n => cutEmpiricalRadialCost d φ (fun i => T i ω) n z)
        (finiteObjective em μ d φ hφ hFin z) := by
  exact cutAverage_almostSure_converges_of_pairwiseIndependent_finiteValue ν
    (fun y => hφ.nonnegative _ (d.nonnegative z y))
    (measurableCutLowerRays_radial_convexLoss d hBorel z hφ.convex hφ.nonnegative (hφ.monotone em))
    (hFin z) hProb T hT hMap hind em

end PhiMeans.ChoiceFree.PHI1
