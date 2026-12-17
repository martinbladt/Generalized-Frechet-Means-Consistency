module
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

/-- Symmetry at one origin, and a transvection to each point.
It suffices to check reversal of the transvection at the origin. -/
def Transvections (d : DistanceData C X) (p : X) :=
  ∃ S : X ≃ X, (∀ a b, d.dist (S a) (S b)=d.dist a b) ∧ S p=p ∧
   ∀ y, ∃ T : X ≃ X, (∀ a b, d.dist (T a) (T b)=d.dist a b) ∧ T p=y ∧ T (S y)=p

theorem transitive (h : Transvections d p) : Homogeneous d := by
  intro x y
  obtain ⟨_,_,_,g⟩ := h
  obtain ⟨A,i,a,_⟩ := g x
  obtain ⟨B,j,b,_⟩ := g y
  refine ⟨A.symm.trans B,fun s t => (j _ _).trans (inverse_iso A i s t),?_⟩
  change B (A.symm x)=y
  rw [←a,A.symm_apply_apply,b]

theorem transvection_exchange (h : Transvections d p) (x y : X) :
    Nonempty (CutMetricSwap d x y) := by
  obtain ⟨S,j,f,g⟩ := h
  obtain ⟨A,i,a,_⟩ := g x
  obtain ⟨T,k,b,v⟩ := g (A.symm y)
  let R := ((A.symm.trans S).trans T).trans A
  refine ⟨⟨R,fun s t => (i _ _).trans ((k _ _).trans ((j _ _).trans (inverse_iso A i s t))),?_,?_⟩⟩
  · change A (T (S (A.symm x)))=y
    rw [←a,A.symm_apply_apply,f,b,A.apply_symm_apply]
  change A (T (S (A.symm y)))=x
  rw [v,a]

include em in
theorem homogeneous_mean (l : Intrinsic d) (loc : CompactAt d p) (h : Transvections d p)
    (x : X) (n : ℕ) (c : C) : CenterConclusion d x n c :=
  center_of_swaps em (homogeneous_proper em l loc (transitive h)) x
    (fun y _ => transvection_exchange h x y) n c

variable {M : Type} [Group M] {D : DistanceData C M}

def BiInvariant (D : DistanceData C M) :=
  (∀ a x y, D.dist (a*x) (a*y)=D.dist x y) ∧
  (∀ a x y, D.dist (x*a) (y*a)=D.dist x y)

theorem inversion_isometry (h : BiInvariant D) (x y : M) : D.dist x⁻¹ y⁻¹=D.dist x y := by
  rw [←h.1 y, mul_inv_cancel,←h.2 x, mul_assoc,inv_mul_cancel,mul_one,one_mul,D.symmetric]

theorem group_transvections (h : BiInvariant D) : Transvections D 1 := by
  let S : M ≃ M := ⟨Inv.inv,Inv.inv,inv_inv,inv_inv⟩
  refine ⟨S,inversion_isometry h,inv_one,fun y => ?_⟩
  let T : M ≃ M := ⟨fun x => y*x,fun x => y⁻¹*x,
    fun x => by simp only [←mul_assoc,inv_mul_cancel,one_mul],
    fun x => by simp only [←mul_assoc,mul_inv_cancel,one_mul]⟩
  exact ⟨T,h.1 y,mul_one y,mul_inv_cancel y⟩

include em in
theorem group_mean (l : Intrinsic D) (loc : CompactAt D 1) (h : BiInvariant D)
    (x : M) (n : ℕ) (c : C) : CenterConclusion D x n c :=
  homogeneous_mean em l loc (group_transvections h) x n c

include em in
theorem proper_group_mean (k : BallCompact D) (h : BiInvariant D)
    (x : M) (n : ℕ) (c : C) : CenterConclusion D x n c :=
  center_of_swaps em k x (fun y _ => transvection_exchange (group_transvections h) x y) n c

end Germ

end PhiMeans.ChoiceFree.PHI1.Hausdorff
