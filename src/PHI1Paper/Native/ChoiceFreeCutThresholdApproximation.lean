module

public import PHI1Paper.Native.ChoiceFreeLocalizedBrackets
@[expose] public section

/-! # Constructive simple approximation from measurable rational thresholds -/

namespace PhiMeans.ChoiceFree

open Set BracketedReal

local notation "C" => CutReal
local notation "Q" => ConstructiveRational

private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder

private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h

private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h

variable {X : Type*} [MeasurableSpace X]

/-- Measurability and membership decisions for the rational lower thresholds
used by the simple approximation. -/
structure CutThresholdPresentation (f : X → C) where
  measurable : ∀ q : Q, MeasurableSet {x | ofBase q ≤ f x}
  decideMem : ∀ (q : Q) (x : X), Decidable (ofBase q ≤ f x)

namespace SimpleL1Representation

/-- Nonnegative simple approximants under one integrable envelope are L¹
Cauchy when they approach their target in measure. -/
def ofDominatedSimpleApproximation {μ : CutMeasure X} {f H : X → C}
    (A : SimpleL1Representation μ H) (S : ℕ → CutSimpleFunction X)
    (hn : ∀ n x, 0 ≤ (S n).toFun x) (hdom : ∀ n x, (S n).toFun x ≤ H x)
    (hApprox : ApproachesInMeasure μ S f) : SimpleL1Representation μ f where
  approximation := {
    step := S
    cauchy := by
      intro ε hε
      obtain ⟨e,he,hee⟩ := UniformSimpleApproximation.exists_rational_half hε
      obtain ⟨η,hη,hTail⟩ := A.integral_restrict_small_of_small_mass he
      obtain ⟨η',hη',hη'η⟩ := UniformSimpleApproximation.exists_rational_half hη
      obtain ⟨u,hu,huMass⟩ := UniformSimpleApproximation.exists_twice_mul_total_tolerance μ he
      obtain ⟨N,hN⟩ := hApprox u hu η' hη'
      refine ⟨N,fun m hm n hn' => ?_⟩
      obtain ⟨E,hE,⟨dE⟩,hEm,hEa⟩ := hN m hm
      obtain ⟨G,hG,⟨dG⟩,hGm,hGa⟩ := hN n hn'
      let J := E ∪ G
      let hJ : MeasurableSet J := measurableSet_union hE hG
      let dJ (x : X) : Decidable (x ∈ J) := @instDecidableOr _ _ (dE x) (dG x)
      have hMass : μ.value J hJ ≤ ofBase η :=
        (value_union_le_add μ hE hG dE dG).trans
          ((BracketedReal.add_le_add hEm hGm).trans_eq (by rw [← ofBase_add,hη'η]))
      let T := (UniformSimpleApproximation.ofSimple ((S m).pointwiseDistance (S n))).toSimpleL1Representation μ
      let B := (UniformSimpleApproximation.const (X := X) (ofBase (u+u))).toSimpleL1Representation μ
      let R := A.restrict J hJ dJ
      have hR : R.integral ≤ ofBase e := hTail J hJ dJ hMass
      have hB : B.integral ≤ ofBase e := (UniformSimpleApproximation.integral_const μ _).trans_le huMass
      have heB : (0 : C) ≤ ofBase (u+u) := ofBase_le_iff.mpr (_root_.add_nonneg hu.le hu.le)
      have hle : T.integral ≤ (B.add R).integral := by
        apply integral_mono
        intro x
        rw [CutSimpleFunction.pointwiseDistance_apply]
        change cutDistanceData.dist ((S m).toFun x) ((S n).toFun x) ≤ ofBase (u+u)+cutEventRestrict J dJ H x
        cases dJ x with
        | isTrue hx =>
          rw [cutEventRestrict_of_mem _ _ hx]
          have hH : 0 ≤ H x := (hn m x).trans (hdom m x)
          have hd : cutDistanceData.dist ((S m).toFun x) ((S n).toFun x) ≤ H x :=
            (cutDistanceData_dist_le_iff hH).mpr
              ⟨(hdom m x).trans (le_add_of_nonneg_left (hn n x)),
                (hdom n x).trans (le_add_of_nonneg_left (hn m x))⟩
          exact hd.trans (le_add_of_nonneg_left heB)
        | isFalse hx =>
          rw [cutEventRestrict_of_not_mem _ _ hx,_root_.add_zero,ofBase_add]
          exact (cutDistanceData.triangle _ (f x) _).trans (BracketedReal.add_le_add
            (hEa x (fun H => hx (Or.inl H))) ((cutDistanceData.symmetric _ _).trans_le
              (hGa x (fun H => hx (Or.inr H)))))
      rw [integral_add] at hle
      have hT : T.integral = CutSimpleFunction.l1Distance μ (S m) (S n) :=
        UniformSimpleApproximation.integral_ofSimple μ _
      exact hT.symm.trans_le (hle.trans ((BracketedReal.add_le_add hB hR).trans_eq
        (by rw [← ofBase_add,hee]))) }
  approaches := hApprox

end SimpleL1Representation

/-- A nonnegative observable has measurable decidable high tails of arbitrarily
small mass, with a finite bound on the complement of each selected tail event. -/
def HasCutObservationTails (μ : CutMeasure X) (f : X → C) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ (E : Set X) (hE : MeasurableSet E),
    Nonempty (∀ x, Decidable (x ∈ E)) ∧ μ.value E hE ≤ ofBase ε ∧
      ∃ B : C, ∀ x ∉ E, f x ≤ B

namespace CutThresholdPresentation

variable {f : X → C} (P : CutThresholdPresentation f)

private theorem natCast_nonneg (n : ℕ) : (0 : Q) ≤ n := by
  induction n with
  | zero => rw [Nat.cast_zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    exact _root_.add_nonneg ih ConstructiveRational.zero_lt_fraction_one.le

private theorem natCast_mono {n m : ℕ} (h : n ≤ m) : (n : Q) ≤ m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.cast_add]
  exact le_add_of_nonneg_right (natCast_nonneg k)

private def stepValue (δ : Q) (j : ℕ) : Q := (j : Q)*δ

omit [MeasurableSpace X] in
private theorem stepValue_nonneg {δ : Q} (hδ : 0 ≤ δ) (i : ℕ) :
    0 ≤ stepValue δ i :=
  mul_nonneg (natCast_nonneg i) hδ

omit [MeasurableSpace X] in
private theorem stepValue_mono {δ : Q} (hδ : 0 ≤ δ) {i j : ℕ} (h : i ≤ j) :
    stepValue δ i ≤ stepValue δ j :=
  mul_le_mul_of_nonneg_right (natCast_mono h) hδ

omit [MeasurableSpace X] in
private theorem stepValue_succ (δ : Q) (i : ℕ) : stepValue δ (i+1) = stepValue δ i+δ := by
  simp only [stepValue,Nat.cast_succ,add_mul,one_mul]

private def index (δ : Q) (x : X) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
      @ite ℕ (ofBase (stepValue δ (n+1)) ≤ f x) (P.decideMem _ x) (n+1) (index δ x n)

theorem index_le (δ : Q) (x : X) (n : ℕ) : P.index δ x n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    unfold index
    split
    · exact Nat.le_refl _
    · exact ih.trans (Nat.le_succ n)

theorem measurable_index (δ : Q) (n i : ℕ) : MeasurableSet {x | P.index δ x n = i} := by
  induction n with
  | zero =>
    by_cases h : i = 0
    · subst i
      have H : {x : X | P.index δ x 0 = 0} = univ :=
        Set.ext fun _ => ⟨fun _ => trivial,fun _ => rfl⟩
      exact H.symm ▸ measurableSet_univ
    · have H : {x | P.index δ x 0 = i} = (∅ : Set X) :=
        Set.ext fun _ => ⟨fun hx => (h hx.symm).elim,False.elim⟩
      rw [H]
      exact MeasurableSet.empty
  | succ n ih =>
    let E : Set X := {x | ofBase (stepValue δ (n+1)) ≤ f x}
    have hE : MeasurableSet E := P.measurable _
    by_cases h : i = n+1
    · have H : {x | P.index δ x (n+1) = i} = E := by
        ext x
        rw [show i = n+1 from h]
        change (@ite ℕ (x ∈ E) (P.decideMem _ x) (n+1) (P.index δ x n) = n+1) ↔ x ∈ E
        split
        · exact ⟨fun _ => ‹x ∈ E›,fun _ => rfl⟩
        · exact ⟨fun hbad => ((Nat.not_succ_le_self n) (hbad ▸ (P.index_le δ x n) : n+1 ≤ n)).elim,
            fun hx => (‹x ∉ E› hx).elim⟩
      exact H.symm ▸ hE
    · have H : {x | P.index δ x (n+1) = i} = {x | P.index δ x n = i} ∩ Eᶜ := by
        ext x
        change (@ite ℕ (x ∈ E) (P.decideMem _ x) (n+1) (P.index δ x n) = i) ↔
          P.index δ x n = i ∧ x ∉ E
        split
        · exact ⟨fun hb => (h hb.symm).elim,fun hb => (hb.2 ‹x ∈ E›).elim⟩
        · exact ⟨fun hx => ⟨hx,‹x ∉ E›⟩,fun hx => hx.1⟩
      rw [H]
      exact FiniteMeasurablePartition.measurableSet_inter_of_stable ih hE.compl
        (fun x hd => Decidable.byContradiction hd) (fun _ hd hx => hd (fun hn => hn hx))

private theorem index_value_le (δ : Q) (x : X) (hx : 0 ≤ f x) (n : ℕ) :
    ofBase (stepValue δ (P.index δ x n)) ≤ f x := by
  induction n with
  | zero =>
    simp only [index,stepValue,Nat.cast_zero,zero_mul]
    exact hx
  | succ n ih =>
    unfold index
    split
    · exact ‹ofBase (stepValue δ (n+1)) ≤ f x›
    · exact ih

private theorem le_next_index_value (δ : Q) (x : X) (n : ℕ) (h : P.index δ x n ≠ n) :
    f x ≤ ofBase (stepValue δ (P.index δ x n+1)) := by
  induction n with
  | zero => exact (h rfl).elim
  | succ n ih =>
    cases P.decideMem (stepValue δ (n+1)) x with
    | isTrue ht =>
      have he : P.index δ x (n+1) = n+1 :=
        @if_pos _ (P.decideMem _ _) ht ℕ _ _
      exact (h he).elim
    | isFalse ht =>
      have he : P.index δ x (n+1) = P.index δ x n :=
        @if_neg _ (P.decideMem _ _) ht ℕ _ _
      rw [he]
      by_cases he' : P.index δ x n = n
      · rw [he']
        exact FiniteMeasurablePartition.cut_le_of_not_ge ht
      · exact ih he'

/-- The saturating lower step approximation has one partition cell per
selected threshold index. -/
def staircase (δ : Q) (n : ℕ) : CutSimpleFunction X where
  count := n+1
  partition := {
    cell := fun i => {x | P.index δ x n = i.val}
    measurable_cell := fun i => P.measurable_index δ n i.val
    disjoint_cells := by
      intro i j hij x hi hj
      exact hij (Fin.ext (hi.symm.trans hj))
    covers := fun x => ⟨⟨P.index δ x n,Nat.lt_succ_of_le (P.index_le δ x n)⟩,rfl⟩ }
  coeff := fun i => ofBase (stepValue δ i.val)
  toFun := fun x => ofBase (stepValue δ (P.index δ x n))
  represents := fun _ _ h => congrArg (fun i => ofBase (stepValue δ i)) h
  stable_cell := fun _ _ hd => Decidable.byContradiction hd

theorem staircase_nonneg {δ : Q} (hδ : 0 ≤ δ) (n : ℕ) (x : X) :
    0 ≤ (P.staircase δ n).toFun x :=
  ofBase_le_iff.mpr (stepValue_nonneg hδ _)

theorem staircase_le (h : ∀ x, 0 ≤ f x) (δ : Q) (n : ℕ) (x : X) :
    (P.staircase δ n).toFun x ≤ f x :=
  P.index_value_le δ x (h x) n

theorem target_le_staircase_add {δ : Q} (hδ : 0 ≤ δ) (n : ℕ) (x : X)
    (hx : f x ≤ ofBase (stepValue δ n)) :
    f x ≤ (P.staircase δ n).toFun x+ofBase δ := by
  by_cases h : P.index δ x n = n
  · have H : f x ≤ (P.staircase δ n).toFun x := by
      change f x ≤ ofBase (stepValue δ (P.index δ x n))
      rwa [h]
    exact H.trans (le_add_of_nonneg_right (ofBase_le_iff.mpr hδ))
  · have H := P.le_next_index_value δ x n h
    rw [stepValue_succ,ofBase_add] at H
    exact H

private def quantization (n : ℕ) : CutSimpleFunction X :=
  P.staircase (natReciprocal n) ((n+1)*(n+1))

private def height (n : ℕ) : C := ofBase (((n+1 : ℕ) : Q))

private theorem stepValue_quantization (n : ℕ) :
    stepValue (natReciprocal n) ((n+1)*(n+1)) = (((n+1 : ℕ) : Q)) := by
  rw [stepValue,Nat.cast_mul,mul_assoc,mul_comm _ (natReciprocal n),natReciprocal_mul_cast,mul_one]

private theorem height_nonneg (n : ℕ) : 0 ≤ height n :=
  ofBase_le_iff.mpr (natCast_nonneg _)

private theorem height_mono {n m : ℕ} (h : n ≤ m) : height n ≤ height m :=
  ofBase_le_iff.mpr (natCast_mono (Nat.succ_le_succ h))

private theorem quantization_dist (h : ∀ x, 0 ≤ f x) (n : ℕ) (x : X) (hx : f x ≤ height n) :
    cutDistanceData.dist ((P.quantization n).toFun x) (f x) ≤ ofBase (natReciprocal n) := by
  have H := P.staircase_le h (natReciprocal n) ((n+1)*(n+1)) x
  have hδ : (0 : C) ≤ ofBase (natReciprocal n) := ofBase_le_iff.mpr (natReciprocal_pos n).le
  apply (cutDistanceData_dist_le_iff hδ).mpr
  refine ⟨H.trans (le_add_of_nonneg_right hδ),P.target_le_staircase_add (natReciprocal_pos n).le _ x ?_⟩
  rw [stepValue_quantization]
  exact hx

private theorem exists_small_high_event {μ : CutMeasure X} {H : X → C}
    (A : SimpleL1Representation μ H) (hdom : ∀ x, f x ≤ H x) {ε : Q} (hε : 0 < ε) :
    ∃ k : ℕ, μ.value {x | height k ≤ f x} (P.measurable _) ≤ ofBase ε := by
  obtain ⟨B,hB,hI⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge A.absolute.integral
  obtain ⟨k,hk⟩ := exists_mul_natReciprocal_lt B hε
  let E : Set X := {x | height k ≤ f x}
  have hE : MeasurableSet E := P.measurable _
  have hJ := A.markov hE (P.decideMem _) (height_nonneg k) fun x hx =>
    (hx.trans (hdom x)).trans (le_cutAbs _)
  let r : C := ofBase (natReciprocal k)
  have hr : 0 ≤ r := ofBase_le_iff.mpr (natReciprocal_pos k).le
  have hre : r*height k = 1 := by rw [height,← ofBase_mul,natReciprocal_mul_cast]; rfl
  have hM := mul_le_mul_of_nonneg_left (hJ.trans hI) hr
  rw [← mul_assoc,hre,one_mul,mul_comm r,← ofBase_mul] at hM
  exact ⟨k,hM.trans (ofBase_le_iff.mpr (hk k le_rfl).le)⟩

theorem observationTails_of_domination (P : CutThresholdPresentation f) {μ : CutMeasure X} {H : X → C}
    (A : SimpleL1Representation μ H) (hdom : ∀ x, f x ≤ H x) :
    HasCutObservationTails μ f := by
  intro ε hε
  obtain ⟨k,hk⟩ := P.exists_small_high_event A hdom hε
  exact ⟨{x | height k ≤ f x},P.measurable _,⟨P.decideMem _⟩,hk,
    height k,fun _ hx => FiniteMeasurablePartition.cut_le_of_not_ge hx⟩

private theorem exists_height_ge (b : C) : ∃ n, b ≤ height n := by
  obtain ⟨B,hB,hb⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge b
  obtain ⟨n,hn⟩ := Archimedean.arch B ConstructiveRational.zero_lt_fraction_one
  rw [nsmul_eq_mul] at hn
  change B ≤ (n : Q)*1 at hn
  rw [mul_one] at hn
  exact ⟨n,hb.trans (ofBase_le_iff.mpr (hn.trans (natCast_mono (Nat.le_succ n))))⟩

theorem quantization_approaches {μ : CutMeasure X} (hn : ∀ x, 0 ≤ f x)
    (hTail : HasCutObservationTails μ f) : ApproachesInMeasure μ P.quantization f := by
  intro ε hε η hη
  obtain ⟨E,hE,hD,hMass,B,hB⟩ := hTail η hη
  obtain ⟨k,hk⟩ := exists_height_ge B
  obtain ⟨N,hN⟩ := exists_mul_natReciprocal_lt 1 hε
  refine ⟨max k N,fun n hn' => ⟨E,hE,hD,hMass,fun x hx => ?_⟩⟩
  have H := P.quantization_dist hn n x ((hB x hx).trans (hk.trans
    (height_mono ((le_max_left _ _).trans hn'))))
  exact H.trans (ofBase_le_iff.mpr
    (by simpa only [one_mul] using (hN n ((le_max_right _ _).trans hn')).le))

/-- A nonnegative observable with presented rational thresholds is integrable
whenever it is dominated by a represented integrable envelope. -/
def dominatedL1 {μ : CutMeasure X} {H : X → C} (A : SimpleL1Representation μ H)
    (hn : ∀ x, 0 ≤ f x) (hdom : ∀ x, f x ≤ H x) : SimpleL1Representation μ f :=
  A.ofDominatedSimpleApproximation P.quantization
    (fun n => P.staircase_nonneg (natReciprocal_pos n).le _)
    (fun n x => (P.staircase_le hn (natReciprocal n) _ x).trans (hdom x))
    (P.quantization_approaches hn (P.observationTails_of_domination A hdom))

/-- A bounded nonnegative Lipschitz transform is integrable when the input
has presented thresholds and small tails in measure. The input itself
can have infinite integral. -/
def mapBoundedLipschitzL1 {μ : CutMeasure X} (hn : ∀ x, 0 ≤ f x) (hTail : HasCutObservationTails μ f)
    (φ : C → C) (h₀ : ∀ y, 0 ≤ φ y) (hB : ∃ B : C, ∀ y, φ y ≤ B)
    (hLip : ∃ L : C, 0 ≤ L ∧ ∀ x y, cutDistanceData.dist (φ x) (φ y) ≤ L*cutDistanceData.dist x y) :
    SimpleL1Representation μ (φ ∘ f) := by
  let S n := (P.quantization n).map φ
  have hApproach : ApproachesInMeasure μ S (φ ∘ f) := by
    obtain ⟨L,hL,hLip⟩ := hLip
    intro ε hε η hη
    obtain ⟨δ,hδ,hScale⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance L hε
    obtain ⟨N,hN⟩ := P.quantization_approaches hn hTail δ hδ η hη
    refine ⟨N,fun n hn' => ?_⟩
    obtain ⟨E,hE,hD,hMass,hEδ⟩ := hN n hn'
    refine ⟨E,hE,hD,hMass,fun x hx => ?_⟩
    exact (hLip _ _).trans ((mul_le_mul_of_nonneg_left (hEδ x hx) hL).trans
      ((mul_le_mul_of_nonneg_right (le_cutAbs L) (ofBase_le_iff.mpr hδ.le)).trans hScale))
  refine ⟨⟨S,?_⟩,hApproach⟩
  obtain ⟨B,hB⟩ := hB
  exact (SimpleL1Representation.ofDominatedSimpleApproximation
    ((UniformSimpleApproximation.const (X := X) B).toSimpleL1Representation μ) S
    (fun _ _ => h₀ _) (fun _ _ => hB _) hApproach).approximation.cauchy

/-- A bounded nonnegative observable with presented thresholds has a
simple L¹ representation for every finite cut-valued measure. -/
def boundedL1 (μ : CutMeasure X) (hn : ∀ x, 0 ≤ f x) {B : C} (hB : ∀ x, f x ≤ B) :
    SimpleL1Representation μ f :=
  P.dominatedL1 ((UniformSimpleApproximation.const B).toSimpleL1Representation μ) hn hB

end CutThresholdPresentation

end PhiMeans.ChoiceFree
