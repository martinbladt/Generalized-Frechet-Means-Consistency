module
public import PHI1Paper.HausdorffVolume
public import PHI1Paper.SharpGramFactor
public import PHI1ACFree.CutAtomCompletion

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

open PHI1ACFree PHI1Paper.SharpGramFactor
universe v
variable {Y : Type v} {D : DistanceData C Y} {d : DistanceData C X}
variable {n : ℕ} {c L : C}
variable (em : ∀ P : Prop, P ∨ ¬P)

theorem costs (n : ℕ) (c L : C) (r : ℕ → C) (b : ℕ → Bool) (k : ℕ) :
    partialSum (fun i => if b i then c*(L*r i)^n else 0) k =
      L^n * partialSum (fun i => if b i then c*(r i)^n else 0) k := by
  induction k with
  | zero => rw [partialSum,partialSum,mul_zero]
  | succ k h =>
    rw [partialSum,partialSum,h,mul_add]
    cases e : b k
    · simp only [Bool.false_eq_true,if_false,mul_zero]
    · simp only [if_true,mul_pow]
      ring

/-- Forward transport of covers by a map Lipschitz only on the set A. -/
theorem budget_image {A : Set Y} {E : Set X} {δ b : C} (hL : 0≤L)
    (F : Y → X) (sur : ∀ x ∈ E, ∃ y ∈ A, F y=x)
    (lip : ∀ y ∈ A, ∀ z ∈ A, d.dist (F y) (F z) ≤ L*D.dist y z)
    (h : Budget D n c A δ b) : Budget d n c E (L*δ) (L^n*b) := by
  obtain ⟨U,r,a,cover,scale,diam,cost⟩ := h
  refine ⟨fun i => F '' (U i ∩ A),fun i => L*r i,a,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,he⟩ := sur x hx
    obtain ⟨i,hi,hu⟩ := cover y hy
    exact ⟨i,hi,y,⟨hu,hy⟩,he⟩
  · exact fun i => ⟨mul_nonneg hL (scale i).1,mul_le_mul_of_nonneg_left (scale i).2 hL⟩
  · rintro i _ ⟨y,⟨hy,ha⟩,rfl⟩ _ ⟨z,⟨hz,hb⟩,rfl⟩
    exact (lip _ ha _ hb).trans (mul_le_mul_of_nonneg_left (diam i _ hy _ hz) hL)
  · intro k
    rw [costs]
    exact mul_le_mul_of_nonneg_left (cost k) (pow_nonneg hL n)

include em in
theorem divide_pos {x y : C} (hx : 0<x) (hy : 0<y) : ∃ t, 0<t ∧ x*t=y := by
  obtain ⟨a,ha⟩ := cut_inverse_witness em x hx.ne'
  have hp : 0<a := by
    rcases cut_le_total_of_em em 0 a with h|h
    · apply lt_of_le_of_ne h
      intro e
      rw [←e,zero_mul] at ha
      exact CutAtomCompletion.one_positive.ne ha
    · have le := mul_nonpos_of_nonpos_of_nonneg h hx.le
      rw [ha] at le
      exact (not_le_of_gt CutAtomCompletion.one_positive le).elim
  exact ⟨a*y,CutScalars.product_positive em _ _ hp hy,by rw [←mul_assoc,mul_comm x a,ha,one_mul]⟩

include em in
theorem cost_pos (n : ℕ) (hL : 0<L) : 0<L^n := by
  induction n with
  | zero => rw [pow_zero];exact CutAtomCompletion.one_positive
  | succ n ih => rw [pow_succ];exact CutScalars.product_positive em _ _ ih hL

theorem small_member [MeasurableSpace Y] (μ : CutMeasure Y) (A : ℕ → Set Y)
    (sep : Pairwise (fun i j => DisjointEvents (A i) (A j)))
    (m : ∀ i, MeasurableSet (A i)) {a : Q} (ha : 0<a)
    (h : ∀ i, ofBase a ≤ μ.value (A i) (m i)) : False := by
  let f := fun i => μ.value (A i) (m i)
  have lower (k : ℕ) : ofBase (k • a) ≤ partialSum f k := by
    induction k with
    | zero => rw [zero_smul,partialSum];exact le_rfl
    | succ k ih =>
      rw [succ_nsmul,ofBase_add,partialSum]
      exact BracketedReal.add_le_add ih (h k)
  have upper := (μ.countablyAdditive A sep m).1
  let x := μ.value (⋃ i, A i) (MeasurableSpace.measurableSet_iUnion _ A m)
  obtain ⟨_,b,_,hb,_⟩ := x.bracket ConstructiveRational.zero_lt_fraction_one
  obtain ⟨k,hk⟩ := Archimedean.arch (b+1) ha
  have h' : ofBase (k • a) ≤ x := (lower k).trans (upper ⟨k,rfl⟩)
  have u : k • a ≤ b := ofBase_le_iff.mp (h'.trans (le_ofBase_of_not_lower hb))
  exact not_le_of_gt (lt_add_of_pos_right b ConstructiveRational.zero_lt_fraction_one) (hk.trans u)

include em in
theorem packing_null [MeasurableSpace Y] {z : Y} (V : Volume D z n c)
    {K : Set Y} (hK : K ∈ cutMetricWindowSets D z)
    (A : ℕ → Set Y) (m : ∀ i, MeasurableSet (A i)) (sub : ∀ i, A i ⊆ K)
    (sep : Pairwise (fun i j => DisjointEvents (A i) (A j)))
    (hL : 0<L) (E : Set X) (F : ℕ → Y → X)
    (sur : ∀ i, ∀ x ∈ E, ∃ y ∈ A i, F i y=x)
    (lip : ∀ i, ∀ y ∈ A i, ∀ w ∈ A i, d.dist (F i y) (F i w) ≤ L*D.dist y w) :
    ¬Lower d n c E 0 := by
  rintro ⟨δ,b,hδ,hb,no⟩
  obtain ⟨t,ht,eq⟩ := divide_pos em hL hδ
  obtain ⟨s,hs,eb⟩ := divide_pos em (cost_pos em n hL) hb
  obtain ⟨a,ha,ha'⟩ := CutScalars.positive_lower_of_pos em hs
  apply small_member (V.restrict K hK) A sep m ha
  intro i
  apply ofBase_le_of_lower
  rw [V.spec]
  have eqA : A i ∩ K = A i := Set.ext fun x => ⟨fun h => h.1,fun h => ⟨h, sub i h⟩⟩
  rw [eqA]
  have lt : ofBase a < s := by
    apply lt_of_le_of_ne (ofBase_le_of_lower ha')
    intro e
    rw [←e] at ha'
    exact (lt_irrefl a) ha'
  refine ⟨t,s,ht,lt,fun g => no ?_⟩
  rw [←eq,←eb]
  exact budget_image hL.le (F i) (sur i) (lip i) g

end PhiMeans.ChoiceFree.PHI1.Hausdorff
