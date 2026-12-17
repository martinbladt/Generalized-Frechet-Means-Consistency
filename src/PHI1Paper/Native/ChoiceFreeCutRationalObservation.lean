module

public import PHI1Paper.Native.ChoiceFreeCutThresholdApproximation
@[expose] public section

/-! # Integrability from measurable rational approximation -/

namespace PhiMeans.ChoiceFree

open Set BracketedReal

set_option autoImplicit false

local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
local notation "Accuracy" => {δ : Q // 0 < δ}

private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder

variable {X : Type*} [MeasurableSpace X]

/-- At each accuracy a nonnegative observable has measurable rational
lower approximations. The required threshold decisions are comparisons
of rationals. -/
structure CutRationalLowerPresentation (f : X → C) where
  estimate : Accuracy → X → Q
  measurable : ∀ δ a, MeasurableSet {x | a ≤ estimate δ x}
  nonnegative : ∀ δ x, 0 ≤ estimate δ x
  below : ∀ δ x, q (estimate δ x) ≤ f x
  above : ∀ δ x, f x ≤ q (estimate δ x+δ.1)

namespace CutRationalLowerPresentation

variable {f : X → C} (P : CutRationalLowerPresentation f)

/-- A rational approximant has decidable embedded rational thresholds. -/
def estimateThresholds (δ : Accuracy) : CutThresholdPresentation (fun x => q (P.estimate δ x)) where
  measurable a := by
    have h : {x | q a ≤ q (P.estimate δ x)} = {x | a ≤ P.estimate δ x} :=
      Set.ext fun _ => ofBase_le_iff
    rw [h]
    exact P.measurable δ a
  decideMem a x :=
    decidable_of_iff (a ≤ P.estimate δ x) ofBase_le_iff.symm

private def mesh (n : ℕ) : Accuracy := ⟨natReciprocal n,natReciprocal_pos n⟩

private def height (n : ℕ) : C := q (((n+1 : ℕ) : Q))

private theorem rational_cast_nonneg (n : ℕ) : (0 : Q) ≤ n := by
  induction n with
  | zero => rw [Nat.cast_zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    exact _root_.add_nonneg ih ConstructiveRational.zero_lt_fraction_one.le

private theorem rational_cast_mono {n m : ℕ} (h : n ≤ m) : (n : Q) ≤ m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.cast_add]
  exact le_add_of_nonneg_right (rational_cast_nonneg k)

private theorem height_mono {n m : ℕ} (h : n ≤ m) : height n ≤ height m := by
  apply ofBase_le_iff.mpr
  exact rational_cast_mono (Nat.succ_le_succ h)

private theorem exists_height_ge (b : C) : ∃ n, b ≤ height n := by
  obtain ⟨r,_,hr⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge b
  obtain ⟨n,hn⟩ := Archimedean.arch r ConstructiveRational.zero_lt_fraction_one
  rw [nsmul_eq_mul] at hn
  change r ≤ (n : Q)*1 at hn
  rw [mul_one] at hn
  exact ⟨n,hr.trans (ofBase_le_iff.mpr (hn.trans (rational_cast_mono (Nat.le_succ n))))⟩

/-- A finite staircase for the rational approximation. Its top rises
with the index and its mesh tends to zero. -/
def step (n : ℕ) : CutSimpleFunction X :=
  (P.estimateThresholds (mesh n)).staircase (natReciprocal n) ((n+1)*(n+1))

theorem step_nonnegative (n : ℕ) (x : X) : 0 ≤ (P.step n).toFun x :=
  (P.estimateThresholds (mesh n)).staircase_nonneg (natReciprocal_pos n).le _ x

theorem step_le (n : ℕ) (x : X) : (P.step n).toFun x ≤ f x :=
  ((P.estimateThresholds (mesh n)).staircase_le
    (fun x => ofBase_le_iff.mpr (P.nonnegative _ x)) (natReciprocal n) _ x).trans (P.below _ x)

/-- On the rising bounded window, both the rational approximation and
its staircase cost at most one mesh width. -/
theorem step_dist_le (n : ℕ) (x : X) (hx : f x ≤ height n) :
    cutDistanceData.dist ((P.step n).toFun x) (f x) ≤ q (natReciprocal n+natReciprocal n) := by
  let δ := natReciprocal n
  let s := (P.step n).toFun x
  have hδ : 0 ≤ δ := (natReciprocal_pos n).le
  have hH : ((↑((n+1)*(n+1)) : Q)*δ) = ((n+1 : ℕ) : Q) := by
    rw [Nat.cast_mul,mul_assoc,mul_comm _ δ]
    change ((n+1 : ℕ) : Q)*(natReciprocal n*((n+1 : ℕ) : Q)) = _
    rw [natReciprocal_mul_cast,mul_one]
  have hEstimate : q (P.estimate (mesh n) x) ≤ s+q δ := by
    apply (P.estimateThresholds (mesh n)).target_le_staircase_add hδ _ x
    change q (P.estimate (mesh n) x) ≤ q ((↑((n+1)*(n+1)) : Q)*δ)
    rw [hH]
    exact (P.below _ x).trans hx
  have hS : f x ≤ s+q (δ+δ) := by
    have h : f x ≤ q (P.estimate (mesh n) x)+q δ := (P.above (mesh n) x).trans_eq (ofBase_add _ _)
    exact (h.trans (BracketedReal.add_le_add hEstimate le_rfl)).trans_eq (by rw [ofBase_add]; abel)
  have h₂ : (0 : C) ≤ q (δ+δ) := ofBase_le_iff.mpr (_root_.add_nonneg hδ hδ)
  exact (cutDistanceData_dist_le_iff h₂).mpr
    ⟨(P.step_le n x).trans (le_add_of_nonneg_right h₂),hS⟩

include P in
/-- An integrable dominating function supplies small high-value events
using only the coarse rational approximation of the observable. -/
theorem observationTails_of_domination {μ : CutMeasure X} {H : X → C}
    (A : SimpleL1Representation μ H) (hdom : ∀ x, f x ≤ H x) :
    HasCutObservationTails μ f := by
  intro ε hε
  obtain ⟨B,hB,hI⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge A.absolute.integral
  obtain ⟨k,hk⟩ := exists_mul_natReciprocal_lt B hε
  let a := ((k+1 : ℕ) : Q)
  let δ : Accuracy := ⟨1,ConstructiveRational.zero_lt_fraction_one⟩
  let E : Set X := {x | a ≤ P.estimate δ x}
  let hE : MeasurableSet E := P.measurable _ _
  let dE (x : X) : Decidable (a ≤ P.estimate δ x) := inferInstance
  have ha : (0 : C) ≤ q a := ofBase_le_iff.mpr (rational_cast_nonneg _)
  have hJ := A.markov hE dE ha (fun x hx =>
    (ofBase_le_iff.mpr hx).trans ((P.below δ x).trans ((hdom x).trans (le_cutAbs _))))
  let r := q (natReciprocal k)
  have hr : 0 ≤ r := ofBase_le_iff.mpr (natReciprocal_pos k).le
  have haR : r*q a = 1 := by rw [← ofBase_mul,natReciprocal_mul_cast]; rfl
  have hM := cut_mul_le_mul_left (hJ.trans hI) hr
  rw [← mul_assoc,haR,one_mul,mul_comm r,← ofBase_mul] at hM
  refine ⟨E,hE,⟨dE⟩,hM.trans (ofBase_le_iff.mpr (hk k le_rfl).le),q (a+1),?_⟩
  exact fun x hx => (P.above δ x).trans (ofBase_le_iff.mpr
    (_root_.add_le_add (le_of_not_ge (show ¬ a ≤ P.estimate δ x from hx)) le_rfl))

theorem mapStep_approaches {μ : CutMeasure X}
    (hTail : HasCutObservationTails μ f) (φ : C → C)
    (hLip : ∀ B : C, 0 ≤ B → ∃ K : C, 0 ≤ K ∧
      ∀ u v : C, 0 ≤ u → u ≤ B → 0 ≤ v → v ≤ B →
        cutDistanceData.dist (φ u) (φ v) ≤ K*cutDistanceData.dist u v) :
    ApproachesInMeasure μ (fun n => (P.step n).map φ) (φ ∘ f) := by
  intro ε hε η hη
  obtain ⟨E,hE,hD,hMass,B,hB⟩ := hTail η hη
  let B₀ := posPart B
  have hB₀ : 0 ≤ B₀ := posPart_nonneg B
  obtain ⟨K,hK,hLocal⟩ := hLip B₀ hB₀
  obtain ⟨δ,hδ,hScale⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance K hε
  obtain ⟨M,hM⟩ := exists_height_ge B₀
  obtain ⟨N,hN⟩ := exists_mul_natReciprocal_lt 2 hδ
  refine ⟨max M N,fun n hn => ⟨E,hE,hD,hMass,fun x hx => ?_⟩⟩
  have hb : f x ≤ B₀ := (hB x hx).trans (le_posPart B)
  have hStep := P.step_le n x
  have hNear := P.step_dist_le n x (hb.trans (hM.trans
    (height_mono ((le_max_left _ _).trans hn))))
  have hNum : natReciprocal n+natReciprocal n ≤ δ := by
    exact (show natReciprocal n+natReciprocal n = (2 : Q)*natReciprocal n by ring).trans_le
      (hN n ((le_max_right _ _).trans hn)).le
  have hLocal' := hLocal _ _ (P.step_nonnegative n x) (hStep.trans hb)
    ((P.step_nonnegative n x).trans hStep) hb
  exact hLocal'.trans ((cut_mul_le_mul_left (hNear.trans (ofBase_le_iff.mpr hNum)) hK).trans
    ((cut_mul_le_mul_right (le_cutAbs K) (ofBase_le_iff.mpr hδ.le)).trans hScale))

/-- A transform with a Lipschitz bound on every bounded nonnegative interval
is represented in the integral from rational approximations and small tails.
The envelope bounds the transform on the interval below each observation. -/
def mapLocallyLipschitzL1 {μ : CutMeasure X} {H : X → C}
    (A : SimpleL1Representation μ H) (hTail : HasCutObservationTails μ f)
    (φ : C → C) (h₀ : ∀ y, 0 ≤ y → 0 ≤ φ y)
    (hdom : ∀ x y, 0 ≤ y → y ≤ f x → φ y ≤ H x)
    (hLip : ∀ B : C, 0 ≤ B → ∃ K : C, 0 ≤ K ∧
      ∀ u v : C, 0 ≤ u → u ≤ B → 0 ≤ v → v ≤ B →
        cutDistanceData.dist (φ u) (φ v) ≤ K*cutDistanceData.dist u v) :
    SimpleL1Representation μ (φ ∘ f) :=
  A.ofDominatedSimpleApproximation (fun n => (P.step n).map φ)
    (fun n x => h₀ _ (P.step_nonnegative n x))
    (fun n x => hdom x _ (P.step_nonnegative n x) (P.step_le n x)) (P.mapStep_approaches hTail φ hLip)

/-- Bounded nonnegative Lipschitz transforms need only small observation
tails and a rational approximation of the input. -/
def mapBoundedLipschitzL1 {μ : CutMeasure X} (hTail : HasCutObservationTails μ f)
    (φ : C → C) (h₀ : ∀ y, 0 ≤ y → 0 ≤ φ y) (hB : ∃ B : C, ∀ y, φ y ≤ B)
    (hLip : ∃ K : C, 0 ≤ K ∧ ∀ u v, cutDistanceData.dist (φ u) (φ v) ≤ K*cutDistanceData.dist u v) :
    SimpleL1Representation μ (φ ∘ f) := by
  let S n := (P.step n).map φ
  have hApproach : ApproachesInMeasure μ S (φ ∘ f) :=
    P.mapStep_approaches hTail φ (fun _ _ =>
      hLip.elim (fun K ⟨hK,hKlip⟩ => ⟨K,hK,fun u v _ _ _ _ => hKlip u v⟩))
  refine ⟨⟨S,?_⟩,hApproach⟩
  obtain ⟨B,hBound⟩ := hB
  exact (SimpleL1Representation.ofDominatedSimpleApproximation
    ((UniformSimpleApproximation.const (X := X) B).toSimpleL1Representation μ) S
    (fun n x => h₀ _ (P.step_nonnegative n x)) (fun _ x => hBound _) hApproach).approximation.cauchy

/-- Nonnegative observables dominated by a represented integrable function
are integrable from rational approximations alone. -/
def dominatedL1 {μ : CutMeasure X} {H : X → C}
    (A : SimpleL1Representation μ H) (hdom : ∀ x, f x ≤ H x) :
    SimpleL1Representation μ f :=
  P.mapLocallyLipschitzL1 A (P.observationTails_of_domination A hdom) id
    (fun _ h => h) (fun x _ _ h => h.trans (hdom x))
    (fun _ _ => ⟨1,ofBase_le_iff.mpr (by decide : (0 : Q) ≤ 1),
      fun u v _ _ _ _ => (one_mul (cutDistanceData.dist u v)).symm.le⟩)

end CutRationalLowerPresentation


/-- A measurable countable quantizer returns a reference point at any
requested accuracy. Only its discrete fibers need to be measurable. -/
structure CutMeasurableMetricQuantization (d : DistanceData C X) (c : ℕ → X) where
  index : Accuracy → X → ℕ
  measurable_fiber : ∀ δ i, MeasurableSet {x | index δ x = i}
  close : ∀ δ x, d.dist (c (index δ x)) x ≤ q δ.1

namespace CutMeasurableMetricQuantization

variable {d : DistanceData C X} {c : ℕ → X} (M : CutMeasurableMetricQuantization d c)

/-- The first containing cell in a decidable measurable countable cover
provides a measurable quantizer. Coverage is an existential proof, and
the search uses only the supplied cell decisions. -/
def ofDecidableCover (d : DistanceData C X) (c : ℕ → X)
    (E : Accuracy → ℕ → Set X) (hE : ∀ δ i, MeasurableSet (E δ i))
    (dE : ∀ δ i x, Decidable (x ∈ E δ i)) (hCover : ∀ δ x, ∃ i, x ∈ E δ i)
    (hNear : ∀ δ i x, x ∈ E δ i → d.dist (c i) x ≤ q δ.1) :
    CutMeasurableMetricQuantization d c := by
  let index (δ : Accuracy) (x : X) := @Nat.find (fun i => x ∈ E δ i) (fun i => dE δ i x) (hCover δ x)
  have hFirst (δ : Accuracy) (x : X) : x ∈ E δ (index δ x) :=
    @Nat.find_spec (fun i => x ∈ E δ i) (fun i => dE δ i x) (hCover δ x)
  refine ⟨index,?_,fun δ x => hNear δ _ x (hFirst δ x)⟩
  intro δ i
  let prev : Set X := ⋃ j : Fin i, E δ j.1
  have hPrev : MeasurableSet prev := measurableSet_iUnion_fin _ (fun j => hE δ j.1)
  have hFiber : {x | index δ x = i} = E δ i \ prev := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      change index δ x = i at hx
      refine ⟨hx ▸ hFirst δ x,?_⟩
      intro hp
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hp
      exact (@Nat.find_min (fun k => x ∈ E δ k) (fun k => dE δ k x) (hCover δ x)
        j.1 (hx.symm ▸ j.2)) hj
    · rintro ⟨hx,hp⟩
      change index δ x = i
      have h := @Nat.find_min' (fun k => x ∈ E δ k) (fun k => dE δ k x) (hCover δ x) i hx
      apply Nat.le_antisymm h
      by_contra hn
      have hi : index δ x < i := Nat.lt_of_not_ge hn
      exact hp (Set.mem_iUnion.mpr ⟨⟨index δ x,hi⟩,hFirst δ x⟩)
  rw [hFiber]
  exact measurableSet_diff_of_stable hPrev (hE δ i) (fun x h => @Decidable.byContradiction _ (dE δ i x) h)

theorem measurable_index_threshold (δ : Accuracy) (v : ℕ → Q) (a : Q) :
    MeasurableSet {x | a ≤ v (M.index δ x)} := by
  let E (i : ℕ) : Set X := if a ≤ v i then {x | M.index δ x = i} else ∅
  have hE (i : ℕ) : MeasurableSet (E i) := by
    unfold E
    split
    · exact M.measurable_fiber δ i
    · exact MeasurableSet.empty
  have hset : {x | a ≤ v (M.index δ x)} = ⋃ i, E i := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      change a ≤ v (M.index δ x) at hx
      refine Set.mem_iUnion.mpr ⟨M.index δ x,?_⟩
      change x ∈ if a ≤ v (M.index δ x) then {y | M.index δ y = M.index δ x} else ∅
      rw [if_pos hx]
      rfl
    · intro hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      by_cases h : a ≤ v i
      · have he : M.index δ x = i := by simpa only [E,if_pos h,Set.mem_setOf_eq] using hi
        change a ≤ v (M.index δ x)
        rwa [he]
      · have he : x ∈ (∅ : Set X) := by simpa only [E,if_neg h] using hi
        exact False.elim he
  rw [hset]
  exact MeasurableSpace.measurableSet_iUnion _ _ hE

private def quarterAccuracy (ε : Accuracy) : Accuracy :=
  ⟨ε.1*natReciprocal 3,mul_pos ε.2 (natReciprocal_pos 3)⟩

private theorem quarter_total (ε : Accuracy) :
    q (quarterAccuracy ε).1+q (quarterAccuracy ε).1+q (quarterAccuracy ε).1+q (quarterAccuracy ε).1 = q ε.1 := by
  rw [← ofBase_add,← ofBase_add,← ofBase_add]
  congr 1
  change ε.1*natReciprocal 3+ε.1*natReciprocal 3+ε.1*natReciprocal 3+ε.1*natReciprocal 3 = ε.1
  calc
    _ = ε.1*(natReciprocal 3+natReciprocal 3+natReciprocal 3+natReciprocal 3) := by ring
    _ = _ := by rw [show natReciprocal 3+natReciprocal 3+natReciprocal 3+natReciprocal 3 = (1 : Q) by decide,mul_one]

theorem ofBase_sub (a b : Q) : q (a-b) = q a-q b := by
  rw [sub_eq_add_neg, ofBase_add, ofBase_neg, sub_eq_add_neg]

/-- A countable quantizer and rational distance estimates to its reference
points give rational approximations to the distance from an anchor. -/
def radiusPresentation (a : X) (lookup : Accuracy → ℕ → Q)
    (hLookup : ∀ δ i, q (lookup δ i) ≤ d.dist a (c i) ∧
      d.dist a (c i) ≤ q (lookup δ i)+q δ.1) :
    CutRationalLowerPresentation (fun x => d.dist a x) := by
  let score (δ : Accuracy) (i : ℕ) : Q := max 0 (lookup δ i-δ.1)
  let est (ε : Accuracy) (x : X) := score (quarterAccuracy ε) (M.index (quarterAccuracy ε) x)
  refine ⟨est,fun ε b => M.measurable_index_threshold (quarterAccuracy ε) (score (quarterAccuracy ε)) b,
    fun _ _ => le_max_left _ _,?_,?_⟩
  · intro ε x
    let δ := quarterAccuracy ε
    let i := M.index δ x
    have hNear := M.close δ x
    have hLow := (hLookup δ i).1.trans ((d.triangle a x (c i)).trans
      (BracketedReal.add_le_add le_rfl ((d.symmetric _ _).trans_le hNear)))
    change q (score δ i) ≤ d.dist a x
    unfold score
    rcases le_total (0 : Q) (lookup δ i-δ.1) with h | h
    · rw [max_eq_right h,ofBase_sub]
      exact sub_le_iff_le_add.mpr hLow
    · rw [max_eq_left h]
      exact d.nonnegative a x
  · intro ε x
    let δ := quarterAccuracy ε
    let i := M.index δ x
    have hδ : 0 ≤ q δ.1 := ofBase_le_iff.mpr δ.2.le
    have hNear := M.close δ x
    have hLookup' : q (lookup δ i) ≤ q (score δ i)+q δ.1 := by
      apply sub_le_iff_le_add.mp
      rw [← ofBase_sub]
      exact ofBase_le_iff.mpr (le_max_right _ _)
    change d.dist a x ≤ q (score δ i+ε.1)
    calc
      _ ≤ d.dist a (c i)+q δ.1 := (d.triangle _ _ _).trans (BracketedReal.add_le_add le_rfl hNear)
      _ ≤ q (lookup δ i)+q δ.1+q δ.1 := BracketedReal.add_le_add (hLookup δ i).2 le_rfl
      _ ≤ q (score δ i)+q δ.1+q δ.1+q δ.1 :=
        BracketedReal.add_le_add (BracketedReal.add_le_add hLookup' le_rfl) le_rfl
      _ ≤ q (score δ i)+q δ.1+q δ.1+q δ.1+q δ.1 := le_add_of_nonneg_right hδ
      _ = q (score δ i+ε.1) := by
        rw [ofBase_add,← quarter_total ε]
        change q (score δ i)+q δ.1+q δ.1+q δ.1+q δ.1 = q (score δ i)+(q δ.1+q δ.1+q δ.1+q δ.1)
        ring

end CutMeasurableMetricQuantization

end PhiMeans.ChoiceFree
