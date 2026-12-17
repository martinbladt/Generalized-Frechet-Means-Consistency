module
public import PHI1Paper.PositiveExchange
public import PHI1Paper.HomogeneousMeans
public import PHI1Paper.GermExchange
@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1.Hausdorff
open Set BracketedReal ExtendedCutIntegral
open PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational

private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2500) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2500) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2500) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2500) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H
open PHI1ACFree PHI1Paper.Specialize
set_option maxHeartbeats 1300000
variable (em : ∀ P : Prop, P ∨ ¬P)
variable {X : Type} {d : DistanceData C X} {a b x y z w : X}


namespace Germ
open CountableCharts Track Rinow LengthConverse
variable {U : ℕ → Set X} {p q : X} {F G : C → X → Prop} {s t : C}


variable {M Y Z : Type} [Group M] {D : DistanceData C M}

include em in
theorem transvection_mean (h : Transvections d p) (x : X) (n : ℕ) (c : C) :
    CenterConclusion d x n c :=
  Mass.center em x (fun y _ => transvection_exchange h x y) n c

include em in
theorem invariant_group_mean (h : BiInvariant D) (x : M) (n : ℕ) (c : C) :
    CenterConclusion D x n c :=
  transvection_mean em (group_transvections h) x n c

theorem product_exchange {a : DistanceData C X} {b : DistanceData C Y}
    {d : DistanceData C (X × Y)} (f : C → C → C)
    (pair : ∀ x y, d.dist x y=f (a.dist x.1 y.1) (b.dist x.2 y.2))
    (sx : ∀ x y, Nonempty (CutMetricSwap a x y))
    (sy : ∀ x y, Nonempty (CutMetricSwap b x y))
    (x y : X × Y) : Nonempty (CutMetricSwap d x y) := by
  obtain ⟨A⟩ := sx x.1 y.1
  obtain ⟨B⟩ := sy x.2 y.2
  refine ⟨⟨Equiv.prodCongr A.equiv B.equiv,?_,Prod.ext A.center B.center,
    Prod.ext A.competitor B.competitor⟩⟩
  intro i j
  rw [pair,pair]
  exact congrArg₂ f (A.isometry _ _) (B.isometry _ _)

include em in
theorem product_mean {a : DistanceData C X} {b : DistanceData C Y}
    {d : DistanceData C (X × Y)} (f : C → C → C)
    (pair : ∀ x y, d.dist x y=f (a.dist x.1 y.1) (b.dist x.2 y.2))
    (sx : ∀ x y, Nonempty (CutMetricSwap a x y))
    (sy : ∀ x y, Nonempty (CutMetricSwap b x y))
    (x : X × Y) (n : ℕ) (c : C) : CenterConclusion d x n c :=
  Mass.center em x (fun y _ => product_exchange f pair sx sy x y) n c

end Germ
end PhiMeans.ChoiceFree.PHI1.Hausdorff
