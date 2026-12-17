module

public import PHI1ACFree.Native.ChoiceFreeCutExtendedEquivariance
public import PHI1Paper.Native.ChoiceFreeCutRelationalSimple
public import PHI1Paper.Native.ChoiceFreeCutMeasureFiniteGluing
@[expose] public section

/-!
# Actual finite atomic measures and their extended integrals

Propositional excluded middle realizes event values as cut-valued
relational indicators. Countable additivity of a weighted Dirac measure
is proved from the fact that at most one disjoint event can contain its
atom. Finite sums are therefore genuine countably additive measures.

If the finitely many atom singletons are measurable, every nonnegative
observable has its exact finite weighted sum as extended lower integral.
The lower bound uses one finite simple interpolant, without event
membership decisions, equality decisions, or a chosen approximation
sequence. Repeated atoms are allowed.
-/

namespace PhiMeans.ChoiceFree

open Set BracketedReal

set_option autoImplicit false

local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)

private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

variable {X : Type*} [MeasurableSpace X]

private def pointEventValue (em : ∀ P : Prop, P ∨ ¬ P) (p : X) (c : C)
    (E : Set X) (hE : MeasurableSet E) : C :=
  (CutSimpleFunction.relationalIndicator em E hE c).toFun p

private theorem pointEventValue_mem (em : ∀ P : Prop, P ∨ ¬ P) (p : X) (c : C)
    (E : Set X) (hE : MeasurableSet E) (hp : p ∈ E) :
    pointEventValue em p c E hE = c :=
  CutSimpleFunction.relationalIndicator_mem em E hE c hp

theorem pointEventValue_not_mem (em : ∀ P : Prop, P ∨ ¬ P) (p : X) (c : C)
    (E : Set X) (hE : MeasurableSet E) (hp : p ∉ E) :
    pointEventValue em p c E hE = 0 :=
  CutSimpleFunction.relationalIndicator_not_mem em E hE c hp

private theorem partialSum_zero_of_prefix (a : ℕ → C) : ∀ N,
    (∀ i, i < N → a i = 0) → partialSum a N = 0 := by
  intro N
  induction N with
  | zero => exact fun _ => rfl
  | succ N ih =>
    intro h
    rw [partialSum, ih (fun i hi => h i (hi.trans (Nat.lt_succ_self N))),
      h N (Nat.lt_succ_self N), _root_.add_zero]

private theorem partialSum_eq_single (a : ℕ → C) : ∀ N i, i < N →
    (∀ j, j < N → j ≠ i → a j = 0) → partialSum a N = a i := by
  intro N
  induction N with
  | zero => exact fun i hi _ => (Nat.not_lt_zero i hi).elim
  | succ N ih =>
    intro i hi h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hiN | hiN
    · rw [partialSum, ih i hiN (fun j hj => h j (hj.trans (Nat.lt_succ_self N))),
        h N (Nat.lt_succ_self N) (Nat.ne_of_gt hiN), _root_.add_zero]
    · subst i
      rw [partialSum,
        partialSum_zero_of_prefix a N (fun j hj =>
          h j (hj.trans (Nat.lt_succ_self N)) (Nat.ne_of_lt hj)), _root_.zero_add]

/-- A nonnegative weighted point mass, on any supplied measurable space.
No measurable-set membership decision procedure is required. -/
def cutWeightedDirac (em : ∀ P : Prop, P ∨ ¬ P) (p : X) (c : C) (hc : 0 ≤ c) :
    CutMeasure X where
  value E hE := pointEventValue em p c E hE
  value_empty := pointEventValue_not_mem em p c ∅ MeasurableSet.empty (fun h => h)
  nonnegative E hE := by
    rcases em (p ∈ E) with h | h
    · rw [pointEventValue_mem em p c E hE h]
      exact hc
    · rw [pointEventValue_not_mem em p c E hE h]
  countablyAdditive E hD hE := by
    let a (i : ℕ) := pointEventValue em p c (E i) (hE i)
    have hsingle (i N : ℕ) (hi : i < N) (hpi : p ∈ E i) : partialSum a N = c := by
      apply (partialSum_eq_single a N i hi ?_).trans
        (pointEventValue_mem em p c (E i) (hE i) hpi)
      intro j _ hji
      exact pointEventValue_not_mem em p c (E j) (hE j)
        (fun hpj => hD hji p hpj hpi)
    have hzero (N : ℕ) (h : ¬ ∃ i, i < N ∧ p ∈ E i) : partialSum a N = 0 := by
      apply partialSum_zero_of_prefix a N
      intro i hi
      exact pointEventValue_not_mem em p c (E i) (hE i) (fun hp => h ⟨i, hi, hp⟩)
    have hUnionMeas : MeasurableSet (⋃ i, E i) :=
      MeasurableSpace.measurableSet_iUnion _ E (fun i => hE i)
    change IsLUB (range (partialSum a))
      (pointEventValue em p c (⋃ i, E i) hUnionMeas)
    rcases em (p ∈ ⋃ i, E i) with hUnion | hUnion
    · rw [pointEventValue_mem em p c _ hUnionMeas hUnion]
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hUnion
      constructor
      · rintro _ ⟨N, rfl⟩
        rcases em (∃ j, j < N ∧ p ∈ E j) with h | h
        · obtain ⟨j, hj, hpj⟩ := h
          exact (hsingle j N hj hpj).le
        · exact (hzero N h).le.trans hc
      · intro b hb
        exact (hsingle i (i+1) (Nat.lt_succ_self i) hi).symm.le.trans
          (hb ⟨i+1, rfl⟩)
    · rw [pointEventValue_not_mem em p c _ hUnionMeas hUnion]
      constructor
      · rintro _ ⟨N, rfl⟩
        exact (hzero N (fun ⟨i, _, hi⟩ => hUnion (Set.mem_iUnion.mpr ⟨i, hi⟩))).le
      · intro b hb
        exact hb ⟨0, rfl⟩

theorem cutWeightedDirac_value_mem (em : ∀ P : Prop, P ∨ ¬ P) (p : X) (c : C) (hc : 0 ≤ c)
    (E : Set X) (hE : MeasurableSet E) (hp : p ∈ E) :
    (cutWeightedDirac em p c hc).value E hE = c :=
  pointEventValue_mem em p c E hE hp

theorem cutWeightedDirac_value_not_mem (em : ∀ P : Prop, P ∨ ¬ P) (p : X) (c : C) (hc : 0 ≤ c)
    (E : Set X) (hE : MeasurableSet E) (hp : p ∉ E) :
    (cutWeightedDirac em p c hc).value E hE = 0 :=
  pointEventValue_not_mem em p c E hE hp

theorem cutWeightedDirac_total (em : ∀ P : Prop, P ∨ ¬ P) (p : X) (c : C) (hc : 0 ≤ c) :
    (cutWeightedDirac em p c hc).total = c :=
  cutWeightedDirac_value_mem em p c hc univ measurableSet_univ trivial

private theorem sumFin_eq_single {n : ℕ} (a : Fin n → C) (i : Fin n)
    (h : ∀ j, j ≠ i → a j = 0) : sumFin a = a i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ ?_ i h
    · intro hz
      have ha : (fun j : Fin n => a j.succ) = fun _ => 0 :=
        funext (fun j => hz _ (Fin.succ_ne_zero _))
      change a 0 + sumFin (fun j : Fin n => a j.succ) = a 0
      rw [ha, sumFin_zero, _root_.add_zero]
    · intro j hz
      change a 0 + sumFin (fun k : Fin n => a k.succ) = a j.succ
      rw [hz 0 (Fin.succ_ne_zero j).symm, _root_.zero_add]
      exact ih (fun k => a k.succ) j (fun k hk => hz _ (fun he => hk (Fin.succ_inj.mp he)))

/-- The simple integral against a weighted Dirac measure is evaluation. -/
theorem CutSimpleFunction.integral_cutWeightedDirac
    (s : CutSimpleFunction X) (em : ∀ P : Prop, P ∨ ¬ P)
    (p : X) (c : C) (hc : 0 ≤ c) :
    s.integral (cutWeightedDirac em p c hc) = c*s.toFun p := by
  obtain ⟨i, hi⟩ := s.partition.covers p
  change sumFin (fun j => s.coeff j *
    (cutWeightedDirac em p c hc).value (s.partition.cell j) (s.partition.measurable_cell j)) = _
  rw [sumFin_eq_single _ i]
  · rw [cutWeightedDirac_value_mem em p c hc _ _ hi, s.represents i p hi, mul_comm]
  · intro j hji
    rw [cutWeightedDirac_value_not_mem em p c hc _ _
      (fun hj => s.partition.disjoint_cells hji p hj hi), mul_zero]

theorem CutSimpleFunction.integral_addFinite (s : CutSimpleFunction X) (μ ν : CutMeasure X) :
    s.integral (μ.addFinite ν) = s.integral μ+s.integral ν := by
  change sumFin (fun i => s.coeff i*(μ.value (s.partition.cell i) (s.partition.measurable_cell i)+
    ν.value (s.partition.cell i) (s.partition.measurable_cell i))) = _
  have he : (fun i => s.coeff i*(μ.value (s.partition.cell i) (s.partition.measurable_cell i)+
      ν.value (s.partition.cell i) (s.partition.measurable_cell i))) =
      (fun i => s.coeff i*μ.value (s.partition.cell i) (s.partition.measurable_cell i)+
        s.coeff i*ν.value (s.partition.cell i) (s.partition.measurable_cell i)) :=
    funext (fun _ => mul_add _ _ _)
  rw [he, sumFin_add]
  rfl

/-- An atom with a supplied nonnegative cut weight. -/
abbrev CutNonnegativeAtom (X : Type*) := X × {c : C // 0 ≤ c}

/-- The genuine finite measure obtained by summing a finite list of atoms. -/
def cutFiniteAtomicMeasure (em : ∀ P : Prop, P ∨ ¬ P) :
    List (CutNonnegativeAtom X) → CutMeasure X
  | [] => FiniteOrderedMeasure.zero
  | a :: rest => (cutWeightedDirac em a.1 a.2.1 a.2.2).addFinite (cutFiniteAtomicMeasure em rest)

def cutFiniteAtomicExpectation (L : List (CutNonnegativeAtom X)) (f : X → C) : C :=
  (L.map (fun a => a.2.1*f a.1)).sum

theorem cutFiniteAtomicMeasure_total (em : ∀ P : Prop, P ∨ ¬ P)
    (L : List (CutNonnegativeAtom X)) :
    (cutFiniteAtomicMeasure em L).total = (L.map (fun a => a.2.1)).sum := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    change (cutWeightedDirac em a.1 a.2.1 a.2.2).total+
      (cutFiniteAtomicMeasure em rest).total = a.2.1+(rest.map (fun a => a.2.1)).sum
    rw [cutWeightedDirac_total, ih]

theorem CutSimpleFunction.integral_cutFiniteAtomicMeasure (s : CutSimpleFunction X)
    (em : ∀ P : Prop, P ∨ ¬ P) (L : List (CutNonnegativeAtom X)) :
    s.integral (cutFiniteAtomicMeasure em L) = cutFiniteAtomicExpectation L s.toFun := by
  induction L with
  | nil =>
    change sumFin (fun i : Fin s.count => s.coeff i*0) = 0
    simp only [mul_zero, sumFin_zero]
  | cons a rest ih =>
    change s.integral ((cutWeightedDirac em a.1 a.2.1 a.2.2).addFinite
      (cutFiniteAtomicMeasure em rest)) = a.2.1*s.toFun a.1+cutFiniteAtomicExpectation rest s.toFun
    rw [s.integral_addFinite, s.integral_cutWeightedDirac, ih]

theorem cutFiniteAtomicExpectation_mono (L : List (CutNonnegativeAtom X))
    {f g : X → C} (h : ∀ x, f x ≤ g x) :
    cutFiniteAtomicExpectation L f ≤ cutFiniteAtomicExpectation L g := by
  induction L with
  | nil => exact le_rfl
  | cons a rest ih =>
    exact BracketedReal.add_le_add (mul_le_mul_of_nonneg_left (h a.1) a.2.2) ih

private theorem exists_simple_interpolant (em : ∀ P : Prop, P ∨ ¬ P)
    (f : X → C) (hf : ∀ x, 0 ≤ f x) : ∀ L : List X,
    (∀ x ∈ L, MeasurableSet ({x} : Set X)) →
    ∃ s : CutSimpleFunction X, ExtendedCutIntegral.Minorant f s ∧
      ∀ x ∈ L, s.toFun x = f x := by
  intro L
  induction L with
  | nil =>
    intro _
    exact ⟨CutSimpleFunction.const 0, fun x => ⟨le_rfl, hf x⟩,
      fun _ h => (List.not_mem_nil h).elim⟩
  | cons p rest ih =>
    intro hSingle
    obtain ⟨t, ht, htValues⟩ := ih (fun x hx => hSingle x (List.mem_cons_of_mem _ hx))
    let hP := hSingle p List.mem_cons_self
    let I := CutSimpleFunction.relationalIndicator em ({p} : Set X) hP (f p-t.toFun p)
    let s := t.add I
    have hAt : s.toFun p = f p := by
      change t.toFun p+I.toFun p = f p
      rw [CutSimpleFunction.relationalIndicator_mem em ({p} : Set X) hP _ (show p ∈ ({p} : Set X) from rfl)]
      ring
    have hAway (x : X) (hx : x ≠ p) : s.toFun x = t.toFun x := by
      change t.toFun x+I.toFun x = t.toFun x
      rw [CutSimpleFunction.relationalIndicator_not_mem em ({p} : Set X) hP _ hx, _root_.add_zero]
    refine ⟨s, ?_, ?_⟩
    · intro x
      rcases em (x=p) with hx | hx
      · subst x
        rw [hAt]
        exact ⟨hf p, le_rfl⟩
      · rw [hAway x hx]
        exact ht x
    · intro x hx
      rcases em (x=p) with he | he
      · subst x
        exact hAt
      · rw [hAway x he]
        rcases List.mem_cons.mp hx with hx | hx
        · exact (he hx).elim
        · exact htValues x hx

/-- The actual extended lower integral of any nonnegative observable
under a finite atomic measure is its finite weighted expectation. -/
theorem lowerIntegral_cutFiniteAtomicMeasure (em : ∀ P : Prop, P ∨ ¬ P)
    (L : List (CutNonnegativeAtom X)) (hSingle : ∀ a ∈ L, MeasurableSet ({a.1} : Set X))
    (f : X → C) (hf : ∀ x, 0 ≤ f x) :
    ExtendedCutIntegral.lowerIntegral (cutFiniteAtomicMeasure em L) f =
      {r : Q | (cutFiniteAtomicExpectation L f).lower r} := by
  apply Set.ext
  intro r
  constructor
  · rintro ⟨s, hs, hr⟩
    rw [s.integral_cutFiniteAtomicMeasure em L] at hr
    exact cutFiniteAtomicExpectation_mono L (fun x => (hs x).2) r hr
  · intro hr
    obtain ⟨s, hs, hValues⟩ := exists_simple_interpolant em f hf (L.map Prod.fst) (by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact hSingle a ha)
    have hInt : s.integral (cutFiniteAtomicMeasure em L) = cutFiniteAtomicExpectation L f := by
      rw [s.integral_cutFiniteAtomicMeasure em L]
      apply congrArg List.sum
      apply List.map_congr_left
      intro a ha
      exact congrArg (fun t => a.2.1*t) (hValues a.1 (List.mem_map.mpr ⟨a, ha, rfl⟩))
    exact ⟨s, hs, hInt.symm ▸ hr⟩

/-- The probability with equal weights on two supplied atoms. -/
def cutEqualTwoAtomMeasure (em : ∀ P : Prop, P ∨ ¬ P) (p r : X) : CutMeasure X :=
  cutFiniteAtomicMeasure em
    [(p, ⟨q (natReciprocal 1), ofBase_le_iff.mpr (natReciprocal_pos 1).le⟩),
      (r, ⟨q (natReciprocal 1), ofBase_le_iff.mpr (natReciprocal_pos 1).le⟩)]

theorem cutEqualTwoAtomMeasure_total (em : ∀ P : Prop, P ∨ ¬ P) (p r : X) :
    (cutEqualTwoAtomMeasure em p r).total = 1 := by
  rw [cutEqualTwoAtomMeasure, cutFiniteAtomicMeasure_total]
  change q (natReciprocal 1)+(q (natReciprocal 1)+0) = 1
  rw [_root_.add_zero, ← ofBase_add,
    show natReciprocal 1+natReciprocal 1 = (1 : Q) by decide]
  rfl

theorem lowerIntegral_cutEqualTwoAtomMeasure (em : ∀ P : Prop, P ∨ ¬ P)
    (p r : X) (hp : MeasurableSet ({p} : Set X)) (hr : MeasurableSet ({r} : Set X))
    (f : X → C) (hf : ∀ x, 0 ≤ f x) :
    ExtendedCutIntegral.lowerIntegral (cutEqualTwoAtomMeasure em p r) f =
      {t : Q | (q (natReciprocal 1)*(f p+f r)).lower t} := by
  let L : List (CutNonnegativeAtom X) :=
    [(p, ⟨q (natReciprocal 1), ofBase_le_iff.mpr (natReciprocal_pos 1).le⟩),
      (r, ⟨q (natReciprocal 1), ofBase_le_iff.mpr (natReciprocal_pos 1).le⟩)]
  have hL : ∀ a ∈ L, MeasurableSet ({a.1} : Set X) := by
    intro a ha
    rcases List.mem_cons.mp ha with h | ha
    · subst a
      exact hp
    · rcases List.mem_cons.mp ha with h | ha
      · subst a
        exact hr
      · exact (List.not_mem_nil ha).elim
  have H := lowerIntegral_cutFiniteAtomicMeasure em L hL f hf
  have hE : cutFiniteAtomicExpectation L f = q (natReciprocal 1)*(f p+f r) := by
    change q (natReciprocal 1)*f p+(q (natReciprocal 1)*f r+0) = _
    rw [_root_.add_zero, mul_add]
  rw [hE] at H
  exact H

end PhiMeans.ChoiceFree
