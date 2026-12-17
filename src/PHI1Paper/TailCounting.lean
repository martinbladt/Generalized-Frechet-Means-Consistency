module
public import PHI1Paper.TailObstruction
public import PHI1Paper.BorelSingleton
public import PHI1Paper.RelationalMeasure
public import PHI1Paper.SpreadTests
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




namespace TailSelection
open CoordinateAtlas Energy CutEuclidean Track LocalFlow LengthConverse
set_option maxHeartbeats 4900000
set_option maxRecDepth 8200
variable {n : ℕ} {p q : X} {r s t u h l k δ σ τ ε : C}

open MeasureBoundary Spread
variable {Y : Type} {A : Y → Set X}

def ListBound (S : Set X) := ∃ L : List X, ∀ x∈S, x∈L

variable [MeasurableSpace X] {S : Set X} {μ : CutMeasure X}

/-- Unit mass at each member, zero on all events missing the set. -/
def Counts (s : ∀ x : X, MeasurableSet ({x} : Set X)) (S : Set X) (μ : CutMeasure X) :=
  (∀ x∈S, μ.value _ (s x)=1) ∧
    ∀ E, ∀ e : MeasurableSet E, DisjointEvents E S → μ.value E e=0

include em in
theorem counting (s : ∀ x : X, MeasurableSet ({x} : Set X)) (u : ListBound S) :
    ∃! μ, Counts s S μ := by
  obtain ⟨L,l⟩ := u
  induction L generalizing S with
  | nil =>
    have h (x : X) (j : x∈S) : False := List.not_mem_nil (l x j)
    refine ⟨FiniteOrderedMeasure.zero,⟨fun x j => (h x j).elim,fun _ _ _ => rfl⟩,?_⟩
    intro μ g
    exact CutMeasure.eq_of_event_values _ _ (fun E e => g.2 _ e (fun x _ => h x))
  | cons x L ih =>
    rcases em (x∈S) with k|k
    · let T : Set X := {y | y∈S ∧ y≠x}
      obtain ⟨M,m,w⟩ := ih (S:=T) (fun y h => (List.mem_cons.mp (l _ h.1)).resolve_left h.2)
      let D := cutWeightedDirac em x 1 one
      refine ⟨D.addFinite M,⟨?_,?_⟩,?_⟩
      · intro y i
        change D.value _ (s y)+M.value _ (s y)=1
        rcases em (y=x) with rfl|b
        · have e : M.value _ (s y)=0 :=
            m.2 _ _ (fun a t r => r.2 t)
          rw [e,_root_.add_zero]
          exact cutWeightedDirac_value_mem em _ _ one _ _ rfl
        have z : D.value _ (s y)=0 :=
          cutWeightedDirac_value_not_mem em x 1 one _ _ (fun r => b (Eq.symm r))
        rw [z,_root_.zero_add]
        exact m.1 _ ⟨i,b⟩
      · intro E e j
        change D.value _ e+M.value _ e=0
        exact (congrArg₂ (·+·) (cutWeightedDirac_value_not_mem em x 1 one _ e (fun a => j x a k))
          (m.2 _ e (fun y t i => j y t i.1))).trans (_root_.zero_add _)
      intro η g
      let N := CutMeasure.restrictEvent em η _ (s x).compl
      have c : Counts s T N := by
        constructor
        · intro y i
          have a : ({y} : Set X) ∩ ({x} : Set X)ᶜ={y} := by
            apply Set.ext
            intro z
            exact ⟨And.left,fun h => ⟨h,fun t => i.2 ((Eq.symm h).trans t)⟩⟩
          exact (η.value_congr a _ _).trans (g.1 y i.1)
        intro E e j
        exact g.2 _ (measurableSet_inter_of_em em e (s x).compl)
          (fun y i b => j y i.1 ⟨b,i.2⟩)
      have eN := w N c
      apply CutMeasure.eq_of_event_values
      intro E e
      have a : η.value _ (measurableSet_inter_of_em em e (s x))=D.value _ e := by
        rcases em (x∈E) with z|z
        · have q : E ∩ ({x} : Set X)={x} := Set.ext fun y =>
            ⟨And.right,fun h => ⟨(show y=x from h).symm ▸ z,h⟩⟩
          exact ((η.value_congr q _ _).trans (g.1 _ k)).trans
            (cutWeightedDirac_value_mem em x 1 one _ e z).symm
        have q : E ∩ ({x} : Set X)=∅ := Set.ext fun y =>
          ⟨fun h => (z ((show y=x from h.2) ▸ h.1)).elim,fun h => h.elim⟩
        exact ((η.value_congr q _ _).trans η.value_empty).trans
          (cutWeightedDirac_value_not_mem em x 1 one _ e z).symm
      exact (CutMeasure.value_split em η e (s x)).trans
        (congrArg₂ (·+·) a (congrArg (fun Q₀ : CutMeasure X => Q₀.value E e) eN))
    exact ih fun y t => (List.mem_cons.mp (l _ t)).resolve_left (fun h => k (h ▸ t))

/-- Cut-valued unique specification avoids extracting enumerations. -/
def countingMeasure (s : ∀ x : X, MeasurableSet ({x} : Set X)) (S : Set X) (u : ListBound S) :=
  CutMeasure.ofUnique (Counts s S) (counting em s u)

theorem counting_spec (s : ∀ x : X, MeasurableSet ({x} : Set X)) (u : ListBound S) :
    Counts s S (countingMeasure em s S u) := by
  obtain ⟨μ,h,_⟩ := counting em s u
  rw [countingMeasure,CutMeasure.ofUnique_eq _ _ h]
  exact h

include em in
theorem simultaneous (s : ∀ x : X, MeasurableSet ({x} : Set X)) (p : X)
    (T : ℕ → Set X) (f : ∀ n, ListBound (T n)) :
    ∃ μ : CutMeasure X, ∀ n, ∀ x∈T n, 0<μ.value _ (s x) := by
  let M (n) := countingMeasure em s (T n) (f n)
  let D := cutWeightedDirac em p 1 one
  let A (n) := (M n).addFinite D
  have good (n) : HasPositiveLowerBound (A n).total := by
    apply cutScaleBalance_onePositive.mono
    change (1:C)≤(M n).total+D.total
    unfold D
    rw [cutWeightedDirac_total]
    exact le_add_of_nonneg_left ((M n).nonnegative _ _)
  let row (n) := portion em (A n) univ measurableSet_univ (good n)
    (rayBudget12.term n) (budgetPos n)
  have bd (n : ℕ) (E : Set X) (e : MeasurableSet E) : (row n).value E e≤rayBudget12.term n :=
    (CutMeasure.value_le_subset_of_em em (row n) e measurableSet_univ (Set.subset_univ _)).trans_eq
      (portion_exact em (A n) univ measurableSet_univ (good n) (rayBudget12.term n) (budgetPos n) univ measurableSet_univ (Set.Subset.refl _))
  let V := CutMeasure.budgetedSum rayBudget12 row bd
  refine ⟨V,?_⟩
  intro n x i
  apply lt_of_le_of_ne (V.nonnegative _ _)
  intro z
  have u := (CutMeasure.budgetedSum_value_eq_zero_iff rayBudget12 row bd _ (s x)).mp z.symm n
  let b := cutRatio (A n).total (rayBudget12.term n) (budgetPos n)
  have j : (row n).value _ (s x)*b=(A n).value _ (s x) :=
    (cutRatio_mul_cancel ((A n).value _ (measurableSet_inter_of_em em (s x) measurableSet_univ)) b (cutRatio_positive (good n) (budgetPos n))).trans ((A n).value_congr (Set.inter_univ _) _ _)
  rw [u,zero_mul] at j
  apply not_le_of_gt CutAtomCompletion.one_positive
  apply _root_.le_trans _ j.ge
  change (1:C)≤(M n).value _ (s x)+D.value _ (s x)
  exact ((counting_spec em s (f n)).1 x i).ge.trans (le_add_of_nonneg_right (D.nonnegative _ _))

end TailSelection
end PhiMeans.ChoiceFree.PHI1.Hausdorff
