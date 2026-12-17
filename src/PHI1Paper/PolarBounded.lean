module
public import PHI1Paper.PolarDistribution
public import PHI1Paper.RelationalMeasure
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




namespace Polar
open CoordinateAtlas Energy CutEuclidean Track LocalFlow LengthConverse
set_option maxHeartbeats 4900000
set_option maxRecDepth 8200
variable {n : ℕ} {p q : X} {r s t u h l k δ σ τ ε : C}
local notation "E" => Tangent n

open PHI1Paper.AntipodalProbability CutSimpleFunction
variable [MeasurableSpace X] {V : CutMeasure X} {K : C} {ν : Set X → Q → Prop}
  {f : X → C} {A B D : Set X}

include em in
/-- Finite additivity and a uniform domination bound suffice for the
least-upper-bound form of countable additivity. -/
theorem dominated_series (q : 0<K) (V : CutMeasure X)
    (v : ∀ A : Set X, MeasurableSet A → C)
    (u : ∀ A e, 0≤v A e ∧ v A e≤K*V.value A e)
    (a : ∀ A B e i, DisjointEvents A B →
        v (A ∪ B) (measurableSet_union e i)=v A e+v B i)
    (F : ℕ → Set X) (j : Pairwise (fun i k => DisjointEvents (F i) (F k)))
    (m : ∀ i, MeasurableSet (F i)) :
    IsLUB (range (partialSum fun i => v (F i) (m i)))
      (v (⋃ i, F i) (MeasurableSpace.measurableSet_iUnion _ F m)) := by
  let U := ⋃ i, F i
  have hU : MeasurableSet U := MeasurableSpace.measurableSet_iUnion _ F m
  let b := partialSum fun i => v (F i) (m i)
  let c := partialSum fun i => V.value (F i) (m i)
  have cong {D S : Set X} (p : S=D) (e : MeasurableSet S) (h : MeasurableSet D) : v S e=v D h := by subst D;rfl
  have tail (n : ℕ) : ∃ S, ∃ e : MeasurableSet S, (∀ i, n≤ i → F i ⊆ S) ∧
      v U hU=b n+v S e ∧ V.value U hU=c n+V.value S e := by
    induction n with
    | zero =>
      exact ⟨U,hU,fun i _ _ h => Set.mem_iUnion.mpr ⟨i,h⟩,(_root_.zero_add _).symm,
        (_root_.zero_add _).symm⟩
    | succ n ih =>
      obtain ⟨S,e,r,d,g⟩ := ih
      let D := S ∩ (F n)ᶜ
      have i : MeasurableSet D := measurableSet_inter_of_em em e (m n).compl
      have k : F n ∪ D=S := by
        apply Set.ext
        intro x
        exact ⟨fun h => h.elim (fun t => r n le_rfl t) And.left,
          fun t => (em (x∈F n)).elim Or.inl (fun w => Or.inr ⟨t,w⟩)⟩
      have z : DisjointEvents (F n) D := fun _ p h => h.2 p
      have ve : v S e=v (F n) (m n)+v D i :=
        (show v S e=v (F n ∪ D) (measurableSet_union (m n) i) from cong k.symm _ _).trans (a _ _ _ _ z)
      have me := (V.value_congr k.symm e _).trans (V.value_union_of_disjoint (m n) i z)
      refine ⟨D,i,fun l t x h => ⟨r _ (Nat.le_of_succ_le t) h,j (Nat.ne_of_gt t) x h⟩,?_,?_⟩
      · exact d.trans ((congrArg (b n+·) ve).trans (_root_.add_assoc _ _ _).symm)
      exact g.trans ((congrArg (c n+·) me).trans (_root_.add_assoc _ _ _).symm)
  constructor
  · rintro _ ⟨n,rfl⟩
    obtain ⟨S,e,_,p,_⟩ := tail n
    exact (le_add_of_nonneg_right (u S e).1).trans_eq p.symm
  intro y hy
  obtain ⟨w,pw,t⟩ := divide_pos em q CutAtomCompletion.one_positive
  let z := y-v U hU+K*V.value U hU
  have h := V.countablyAdditive F j m
  have sup : V.value U hU≤w*z := by
    apply h.2
    rintro _ ⟨n,rfl⟩
    obtain ⟨S,e,_,p,r⟩ := tail n
    have d : K*c n≤z := by
      unfold z
      rw [p,r]
      exact calc_le (join (show b n≤y from hy ⟨n,rfl⟩) (u S e).2) (by ring)
    have a := mul_le_mul_of_nonneg_left d pw.le
    rwa [←_root_.mul_assoc,mul_comm w K,t,one_mul] at a
  have l := mul_le_mul_of_nonneg_left sup q.le
  rw [←_root_.mul_assoc,t,one_mul] at l
  exact calc_le l (by unfold z;ring)

end Polar
end PhiMeans.ChoiceFree.PHI1.Hausdorff
