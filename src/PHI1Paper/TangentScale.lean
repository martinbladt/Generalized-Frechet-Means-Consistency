module
public import PHI1Paper.HausdorffPacking
public import PHI1Paper.LossSequenceCompact
public import PHI1ACFree.Native.Geometry.ChoiceFreeCutEuclideanMetric

@[expose] public section
namespace PhiMeans.ChoiceFree.PHI1.Hausdorff
open PHI1ACFree.CompactAnalysis
open Set BracketedReal ExtendedCutIntegral
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2500) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2500) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H
universe u
variable {X : Type u}

open PHI1ACFree CutEuclidean
abbrev Tangent (n : ℕ) := Point Q n
abbrev euclid (n : ℕ) : DistanceData C (Tangent n) := CutEuclidean.distanceData
variable {n : ℕ}

def stretch (i : ℕ) : C := 1 + ofBase (natReciprocal i)
theorem stretch_ge (i : ℕ) : 1 ≤ stretch i :=
  le_add_of_nonneg_right (ofBase_le_iff.mpr (natReciprocal_pos i).le)
theorem stretch_pos (i : ℕ) : 0 < stretch i :=
  lt_of_lt_of_le CutAtomCompletion.one_positive (stretch_ge i)
theorem stretch_le (i : ℕ) : stretch i ≤ 1+1 :=
  BracketedReal.add_le_add le_rfl (ofBase_le_iff.mpr (example_reciprocal_le_one i))

theorem stretch_inj : Function.Injective stretch := by
  intro i j h
  have q : ofBase (natReciprocal i) = ofBase (natReciprocal j) := add_left_cancel h
  have he : natReciprocal i = natReciprocal j :=
    _root_.le_antisymm (ofBase_le_iff.mp q.le) (ofBase_le_iff.mp q.ge)
  have hn := natReciprocal_mul_cast i
  rw [he] at hn
  have t : ((i+1 : ℕ) : Q) = ((j+1 : ℕ) : Q) :=
    calc
      _ = ((i+1 : ℕ) : Q) * (natReciprocal j * ((j+1 : ℕ) : Q)) := by
        rw [natReciprocal_mul_cast,mul_one]
      _ = _ := by rw [←mul_assoc,mul_comm _ (natReciprocal j),hn,one_mul]
  have strict {a b : ℕ} (u : a<b) : (a : Q) < (b : Q) := by
    apply lt_of_lt_of_le _ (example_natCast_mono u)
    change (a : Q) < ((a.succ : ℕ) : Q)
    rw [Nat.cast_succ]
    exact lt_add_of_pos_right _ ConstructiveRational.zero_lt_fraction_one
  rcases Nat.lt_trichotomy (i+1) (j+1) with a|a|a
  · exact ((strict a).ne t).elim
  · exact Nat.succ.inj a
  · exact ((strict a).ne t.symm).elim

theorem abs_nonneg_eq {x : C} (h : 0≤x) : cutAbs x=x := by
  have e := neg_nonpos.mpr h
  rw [cutAbs,posPart_of_nonneg h,posPart_of_nonpos e,_root_.add_zero]

theorem scaled_norm {t : C} (ht : 0≤t) (x : Tangent n) :
    norm (t • x) = t * norm x := by rw [norm_smul,abs_nonneg_eq ht]

theorem scaled_dist {t : C} (ht : 0≤t) (x y : Tangent n) :
    (euclid n).dist (t • x) (t • y) = t * (euclid n).dist x y := by
  change norm (t • x - t • y)=t*norm (x-y)
  rw [←smul_sub,scaled_norm ht]

theorem expand_norm {t : C} (ht : 1≤t) (x : Tangent n) : norm x ≤ norm (t • x) := by
  rw [scaled_norm (CutAtomCompletion.one_positive.le.trans ht)]
  have h := mul_le_mul_of_nonneg_right ht (norm_nonnegative x)
  rwa [one_mul] at h

theorem stretch_onto (em : ∀ P : Prop, P ∨ ¬P) (i : ℕ) (x : Tangent n) :
    ∃ y : Tangent n, stretch i • y=x := by
  obtain ⟨a,_,ha⟩ := divide_pos em (stretch_pos i) CutAtomCompletion.one_positive
  refine ⟨a • x,?_⟩
  funext j
  change stretch i * (a * x j) = x j
  rw [←mul_assoc,ha,one_mul]

end PhiMeans.ChoiceFree.PHI1.Hausdorff
