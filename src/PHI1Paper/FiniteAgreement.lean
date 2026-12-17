module
public import PHI1Paper.OuterMean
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

open CutEuclidean PHI1Paper.FiniteCoordinateCompactness
variable {n : ℕ} {p : X} {f : Tangent n → X}



variable [MeasurableSpace X] {ν : Set X → Q → Prop} {g : X → C} {E F : Set X} {l : C}
    {M : CutMeasure X}

/-- M is the finite restriction of the given extended mass to E. -/
def Restricted (ν : Set X → Q → Prop) (E : Set X) (M : CutMeasure X) :=
  ∀ S, ∀ e : MeasurableSet S, ν (S ∩ E)=(M.value S e).lower

include em in
theorem PieceSum.simple (r : Restricted ν E M) (hg : ∀ x, 0≤g x)
    (t : PieceSum ν g F l) (i : F ⊆ E) :
    ∃ s : CutSimpleFunction X, Minorant g s ∧ (∀ x, x∉F → s.toFun x=0) ∧ l≤s.integral M := by
  induction t with
  | zero =>
    exact ⟨CutSimpleFunction.const 0,fun x => ⟨le_rfl,hg x⟩,fun _ _ => rfl,by
      rw [CutSimpleFunction.integral_const,zero_mul]⟩
  | @add F S a m l e j h pa b _ ih =>
    obtain ⟨s,u,z,q⟩ := ih (fun _ x => i x.1)
    have w := r S e
    have eq : S ∩ E=S := Set.ext fun _ => ⟨And.left,fun x => ⟨x,i (j x)⟩⟩
    rw [eq] at w
    have le : m≤M.value S e := by
      have m := h.2
      rw [w] at m
      exact m
    let J := CutSimpleFunction.relationalIndicator em S e a
    have off (x : X) (no : x∉S) : J.toFun x=0 :=
      CutSimpleFunction.relationalIndicator_not_mem em S e a no
    refine ⟨J.add s,?_,?_,?_⟩
    · intro x
      change 0≤J.toFun x+s.toFun x ∧ J.toFun x+s.toFun x≤g x
      rcases em (x∈S) with yes|no
      · rw [show J.toFun x=a from CutSimpleFunction.relationalIndicator_mem em S e a yes,
          z x (fun y => y.2 yes),_root_.add_zero]
        exact ⟨pa,b x yes⟩
      rw [off x no,_root_.zero_add]
      exact u x
    · intro x no
      change J.toFun x+s.toFun x=0
      rw [off x (fun y => no (j y)),z x (fun y => no y.1),_root_.zero_add]
    · rw [CutSimpleFunction.integral_add,show J.integral M=a*M.value S e from
        CutSimpleFunction.relationalIndicator_integral em M S e a]
      exact BracketedReal.add_le_add (mul_le_mul_of_nonneg_left le pa) q

theorem Restricted.empty (r : Restricted ν E M) {S : Set X} (e : MeasurableSet S)
    (no : ¬(S ∩ E).Nonempty) : M.value S e=0 := by
  have eq : S ∩ E=∅ := Set.ext fun x => ⟨fun y => (no ⟨x,y⟩).elim,fun y => y.elim⟩
  have a := r S e
  have b := r ∅ MeasurableSet.empty
  rw [eq] at a
  rw [empty_inter,M.value_empty] at b
  exact ext_lower (fun t => by rw [←a,←b])

include em in
theorem Restricted.cells (r : Restricted ν E M) (m : MeasurableSet E)
    {k : ℕ} (S : Fin k → Set X) (e : ∀ i, MeasurableSet (S i))
    (dis : Pairwise (fun i j => DisjointEvents (S i) (S j)))
    (a : Fin k → C) (bd : ∀ i, ∀ x∈S i, 0≤a i ∧ a i≤g x)
    (inc : ∀ i, S i ∩ E ⊆ F) :
    PieceSum ν g F (sumFin (fun i => a i*M.value (S i) (e i))) := by
  induction k generalizing F with
  | zero => exact .zero _
  | succ k ih =>
    have tail (D : Set X) (h : ∀ i : Fin k, S i.succ ∩ E ⊆ D) :
        PieceSum ν g D (sumFin (fun i : Fin k => a i.succ*M.value (S i.succ) (e i.succ))) :=
      ih (fun i => S i.succ) (fun i => e i.succ)
        (fun _ _ n => dis (fun c => n (Fin.succ_injective _ c)))
        (fun i => a i.succ) (fun i => bd i.succ) h
    rw [sumFin]
    rcases em ((S 0 ∩ E).Nonempty) with ⟨x,hx,_⟩|no
    · have h : MassBound (ν (S 0 ∩ E)) (M.value (S 0) (e 0)) := by
        rw [r _ (e 0)]
        exact ⟨M.nonnegative _ _,fun _ t => t⟩
      refine .add (inter_event em (e 0) m) (inc 0) h (bd _ x hx).1
        (fun y hy => (bd _ y hy.1).2) (tail _ ?_)
      intro i y hy
      exact ⟨inc _ hy,fun t => dis (Fin.succ_ne_zero i) y hy.1 t.1⟩
    rw [r.empty (e 0) no,mul_zero,_root_.zero_add]
    exact tail F (fun i => inc i.succ)

include em in
theorem Restricted.integral (r : Restricted ν E M) (m : MeasurableSet E)
    (hg : ∀ x, 0≤g x) : extendedArea ν g E=lowerIntegral M g := by
  apply Set.ext
  intro t
  constructor
  · rintro ⟨l,u,b⟩
    obtain ⟨s,j,_,v⟩ := u.simple em r hg (Set.Subset.refl _)
    exact ⟨s,j,v t b⟩
  rintro ⟨s,h,q⟩
  refine ⟨s.integral M,?_,q⟩
  apply r.cells em m s.partition.cell s.partition.measurable_cell s.partition.disjoint_cells s.coeff
  · intro i x hx
    rw [←s.represents _ _ hx]
    exact h x
  exact fun _ _ i => i.2


end PhiMeans.ChoiceFree.PHI1.Hausdorff
