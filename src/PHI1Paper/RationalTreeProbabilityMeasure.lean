module

public import PHI1Paper.RationalTreeJointFormula
public import PHI1Paper.Native.ChoiceFreeCutFiniteAtomicIntegral

@[expose] public section

/-! # A genuine finite probability measure for the rational tree completion

The atom list is enumerated by finite recursion. Its weights define an
actual countably additive native-real measure on all subsets, and its
nonnegative-observable lower integral is the previously computed expectation.
-/

namespace PHI1Paper.RationalTreeProbabilityMeasure
open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra TreeAtoms RationalTreeCompletion RationalTreeJointFormula
set_option autoImplicit false
local notation "Q" => ConstructiveRational
local notation "C" => CutReal
local instance : IsOrderedRing C := CutScalars.orderedRing

def masks : (n : ℕ) → List (Mask n)
  | 0 => [PUnit.unit]
  | n+1 => (masks n).map (fun A => (false,A))++(masks n).map (fun A => (true,A))

theorem sum_map_masks {K : Type*} [CommRing K] (n : ℕ) (f : Mask n → K) :
    ((masks n).map f).sum=sum f := by
  induction n with
  | zero => simp only [masks,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,sum]
  | succ n ih =>
    erw [masks,List.map_append,List.sum_append,List.map_map,List.map_map,ih,ih]
    rfl

theorem sum_map_finRange {K : Type*} [CommRing K] (n : ℕ) (f : Fin n → K) :
    ((List.finRange n).map f).sum=finSum f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ,List.map_cons,List.sum_cons,List.map_map]
    change f 0+((List.finRange n).map (fun i => f i.succ)).sum=
      f 0+finSum (fun i => f i.succ)
    rw [ih]

theorem sum_map_flatMap {K X Y : Type*} [AddCommMonoid K]
    (L : List X) (g : X → List Y) (f : Y → K) :
    ((L.flatMap g).map f).sum=(L.map (fun x => ((g x).map f).sum)).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]

def atoms (n : ℕ) : List (Atom n) :=
  (List.finRange n).flatMap (fun i =>
    (masks n).map (principal i)++(List.finRange n).map (threshold i))

theorem sum_map_atoms {K : Type*} [CommRing K] {n : ℕ} (f : Atom n → K) :
    ((atoms n).map f).sum=atomSum f := by
  rw [atoms,sum_map_flatMap,sum_map_finRange]
  apply congrArg finSum
  funext i
  simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,
    sum_map_masks,sum_map_finRange]

@[reducible] def atomSpace (n : ℕ) : MeasurableSpace (Atom n) where
  MeasurableSet' _ := True
  measurableSet_empty := trivial
  measurableSet_compl _ _ := trivial
  measurableSet_iUnion _ _ := trivial

local instance (n : ℕ) : MeasurableSpace (Atom n) := atomSpace n

def weightedAtoms {n : ℕ} (hn : 2≤n) : List (CutNonnegativeAtom (Atom n)) :=
  (atoms n).map (fun ω => (ω,⟨BracketedReal.ofBase (probability ω),
    BracketedReal.ofBase_le_iff.mpr (probability_nonnegative hn ω)⟩))

theorem total_weight_one {n : ℕ} (hn : 2≤n) :
    ((weightedAtoms hn).map (fun a => a.2.1)).sum=(1 : C) := by
  simp only [weightedAtoms,List.map_map,Function.comp_def,sum_map_atoms]
  rw [← ofBase_atomSum,probability_sum_one hn]
  rfl

/-- No external probability law is assumed: the explicitly normalized
atom weights construct this countably additive measure. -/
def law (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2≤n) : CutProbability (Atom n) :=
  ⟨cutFiniteAtomicMeasure em (weightedAtoms hn),
    (cutFiniteAtomicMeasure_total em _).trans (total_weight_one hn)⟩

theorem finite_expectation_eq {n : ℕ} (hn : 2≤n) (f : Atom n → Q) :
    cutFiniteAtomicExpectation (weightedAtoms hn) (fun ω => BracketedReal.ofBase (f ω))=
      BracketedReal.ofBase (expectation f) := by
  unfold cutFiniteAtomicExpectation
  simp only [weightedAtoms,List.map_map,Function.comp_def,sum_map_atoms]
  rw [expectation_eq_probability_sum,ofBase_atomSum]
  apply congrArg atomSum
  funext ω
  exact (BracketedReal.ofBase_mul _ _).symm

theorem actual_lower_integral_eq (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2≤n)
    (f : Atom n → Q) (hf : ∀ ω, 0≤f ω) :
    ExtendedCutIntegral.lowerIntegral (law em hn).val (fun ω => BracketedReal.ofBase (f ω))=
      {r : Q | (BracketedReal.ofBase (expectation f) : C).lower r} := by
  have hs : ∀ a∈weightedAtoms hn, MeasurableSet ({a.1} : Set (Atom n)) := by
    intro a ha
    change True
    trivial
  rw [show (law em hn).val=cutFiniteAtomicMeasure em (weightedAtoms hn) from rfl,
    lowerIntegral_cutFiniteAtomicMeasure em (weightedAtoms hn) hs _
      (fun ω => BracketedReal.ofBase_le_iff.mpr (hf ω)),finite_expectation_eq]

theorem actual_indicator_integral_eq (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2≤n) (A : Mask n) (hA : 0<card A) :
    ExtendedCutIntegral.lowerIntegral (law em hn).val
      (fun ω => BracketedReal.ofBase (indicator A ω))=
      {r : Q | (BracketedReal.ofBase (marginalProbability A) : C).lower r} := by
  rw [actual_lower_integral_eq em hn (indicator A) (by
    intro ω
    unfold indicator
    split <;> exact le_rfl.trans (by decide)),expectation_indicator hn A hA]

theorem actual_joint_integral_eq (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2≤n) (A B : Mask n) :
    ExtendedCutIntegral.lowerIntegral (law em hn).val
      (fun ω => BracketedReal.ofBase (indicator A ω*indicator B ω))=
      {r : Q | (BracketedReal.ofBase (jointClosedForm A B) : C).lower r} := by
  rw [actual_lower_integral_eq em hn (fun ω => indicator A ω*indicator B ω) (by
    intro ω
    unfold indicator
    split <;> split <;> simp only [mul_one,mul_zero] <;> decide)]
  change {r : Q | (BracketedReal.ofBase (jointProbability A B) : C).lower r}=_
  rw [jointProbability_closed_formula hn]

end PHI1Paper.RationalTreeProbabilityMeasure
