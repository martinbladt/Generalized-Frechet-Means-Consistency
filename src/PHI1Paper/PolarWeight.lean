module
public import PHI1Paper.PolarBounded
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

theorem enlarge (h : PieceSum ν f A l) (i : A ⊆ B) : PieceSum ν f B l := by
  induction h generalizing B with
  | zero => exact .zero _
  | add e s m p u _ ih =>
    exact .add e (fun _ h => i (s h)) m p u (ih (fun _ h => ⟨i h.1,h.2⟩))

theorem merge (h : PieceSum ν f A l) (g : PieceSum ν f B k)
    (j : DisjointEvents A B) (i : A ⊆ D) (w : B ⊆ D) : PieceSum ν f D (l+k) := by
  induction h generalizing D with
  | zero => rw [_root_.zero_add]; exact enlarge g w
  | add e s m p u _ ih =>
    rw [_root_.add_assoc]
    exact .add e (fun _ t => i (s t)) m p u (ih (fun x t => j x t.1)
      (fun _ t => ⟨i t.1,t.2⟩) (fun x t => ⟨w t,fun c => j x (s c) t⟩))

theorem finite_restriction (v : Restricted ν univ V) (e : MeasurableSet A) :
    Restricted ν A (CutMeasure.restrictEvent em V A e) := by
  intro S i
  have h := v (S ∩ A) (measurableSet_inter_of_em em i e)
  rw [inter_univ] at h
  exact h

theorem restriction_add (V : CutMeasure X) (e : MeasurableSet A) (i : MeasurableSet B)
    (h : DisjointEvents A B) :
    CutMeasure.restrictEvent em V (A ∪ B) (measurableSet_union e i)=
      (CutMeasure.restrictEvent em V A e).addFinite (CutMeasure.restrictEvent em V B i) := by
  apply CutMeasure.eq_of_event_values
  intro S m
  have j : S ∩ (A ∪ B)=(S ∩ A) ∪ (S ∩ B) := by
    apply Set.ext
    intro x
    constructor
    · exact fun t => t.2.elim (fun z => Or.inl ⟨t.1,z⟩) (fun z => Or.inr ⟨t.1,z⟩)
    exact fun t => t.elim (fun z => ⟨z.1,Or.inl z.2⟩) (fun z => ⟨z.1,Or.inr z.2⟩)
  exact (V.value_congr j _ _).trans (V.value_union_of_disjoint (measurableSet_inter_of_em em m e)
    (measurableSet_inter_of_em em m i) (fun x a b => h x a.2 b.2))

def eventIntegral (V : CutMeasure X) (p : ∀ x, 0≤f x) (b : ∀ x, f x≤K)
    (A : Set X) (e : MeasurableSet A) :=
  finiteValue em (CutMeasure.restrictEvent em V A e) f p (bounded_finite _ b)

variable (p₀ : ∀ x, 0≤f x) (b₀ : ∀ x, f x≤K)

theorem event_law (v : Restricted ν univ V) (e : MeasurableSet A) :
    extendedArea ν f A={t | (eventIntegral em V p₀ b₀ A e).lower t} :=
  ((finite_restriction em v e).integral em e p₀).trans
    (finiteValue_lower em _ p₀ (bounded_finite _ b₀))

theorem event_bounds (V : CutMeasure X) (A : Set X) (e : MeasurableSet A) :
    0≤eventIntegral em V p₀ b₀ A e ∧ eventIntegral em V p₀ b₀ A e≤K*V.value A e := by
  let M := CutMeasure.restrictEvent em V A e
  refine ⟨finiteValue_nonnegative em M p₀ (bounded_finite M b₀),?_⟩
  apply (finiteValue_spec em M p₀ (bounded_finite M b₀)).2
  intro s h
  have r : M.total=V.value A e := V.value_congr (Set.univ_inter A) _ _
  have z := CutSimpleFunction.integral_mono M (t:=CutSimpleFunction.const K)
    (fun x => (h x).2.trans (b₀ x))
  rwa [integral_const,r] at z

theorem event_add (v : Restricted ν univ V) (e : MeasurableSet A) (i : MeasurableSet B)
    (j : DisjointEvents A B) :
    eventIntegral em V p₀ b₀ (A ∪ B) (measurableSet_union e i)=
      eventIntegral em V p₀ b₀ A e+eventIntegral em V p₀ b₀ B i := by
  let m := eventIntegral em V p₀ b₀
  have least {S : Set X} (s : MeasurableSet S) (y : C)
      (d : ∀ l, PieceSum ν f S l → l≤y) : m S s≤y := by
    intro r t
    obtain ⟨l,p,k⟩ := (Set.ext_iff.mp (event_law em p₀ b₀ v s) r).mpr t
    exact d l p r k
  have upper {S : Set X} (s : MeasurableSet S) {y : C}
      (d : PieceSum ν f S y) : y≤m S s :=
    fun r t => (Set.ext_iff.mp (event_law em p₀ b₀ v s) r).mp ⟨y,d,t⟩
  let g := measurableSet_union e i
  apply BracketedReal.le_antisymm
  · let M (S : Set X) (s : MeasurableSet S) := CutMeasure.restrictEvent em V S s
    apply (finiteValue_spec em (M _ g) p₀ (bounded_finite _ b₀)).2
    intro s h
    unfold M
    rw [restriction_add em V e i j,s.integral_addFinite]
    exact join ((finiteValue_spec em (M A e) p₀ (bounded_finite _ b₀)).1 _ h)
      ((finiteValue_spec em (M B i) p₀ (bounded_finite _ b₀)).1 _ h)
  have a : m A e≤m _ g-m B i := by
    apply least
    intro x hx
    have b : m B i≤m _ g-x := by
      apply least
      intro y hy
      exact calc_le (upper g (merge hx hy j Set.subset_union_left Set.subset_union_right)) (by ring)
    exact calc_le b (by ring)
  exact calc_le a (by ring)

include em p₀ b₀ in
/-- The lower simple integral on each event defines a finite measure.
Only boundedness and positivity enter this construction. -/
theorem density_exists (q : 0<K) (v : Restricted ν univ V) :
    ∃ μ : CutMeasure X, ExtendedDensity μ ν f := by
  have h := event_bounds em p₀ b₀ V
  have empty := h ∅ MeasurableSet.empty
  rw [V.value_empty,mul_zero] at empty
  let μ : CutMeasure X :=
    { value := eventIntegral em V p₀ b₀
      value_empty := BracketedReal.le_antisymm empty.2 empty.1
      nonnegative := fun A e => (h A e).1
      countablyAdditive := dominated_series em q V _ h
        (fun _ _ e i => event_add em p₀ b₀ v e i) }
  exact ⟨μ,fun _ e => event_law em p₀ b₀ v e⟩

theorem density_unique {μ η : CutMeasure X} (h : ExtendedDensity μ ν f)
    (k : ExtendedDensity η ν f) : μ=η := by
  apply CutMeasure.eq_of_event_values
  intro A e
  have g := Set.ext_iff.mp ((h A e).symm.trans (k A e))
  exact BracketedReal.le_antisymm (fun r => (g r).mp) (fun r => (g r).mpr)

end Polar
end PhiMeans.ChoiceFree.PHI1.Hausdorff
