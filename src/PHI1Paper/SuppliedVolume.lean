module
public import PHI1Paper.NormalReach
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

open CutEuclidean
variable {n : ℕ} {p : X} {c : C}

/-- The value none represents infinite mass. The additive law uses
partial sums whenever the individual terms are finite, allowing an
infinite union value. It makes no local finiteness assumption. -/
def below : Option C → Q → Prop
  | none, _ => True
  | some x, r => x.lower r

structure Supplied [MeasurableSpace X] (d : DistanceData C X) (n : ℕ) (c : C) where
  mass : Set X → Option C
  spec : ∀ E, MeasurableSet E → ∀ r, below (mass E) r ↔ Lower d n c E r
  empty : mass ∅=some 0
  positive : ∀ E, MeasurableSet E → ∀ a, mass E=some a → 0≤a
  additive : ∀ A : ℕ → Set X, Pairwise (fun i j => DisjointEvents (A i) (A j)) →
    (∀ i, MeasurableSet (A i)) → ∀ g : ℕ → C, (∀ i, mass (A i)=some (g i)) →
      ∀ r : Q, below (mass (⋃ i, A i)) r ↔ ∃ k, (partialSum g k).lower r

variable [MeasurableSpace X]
include em in
theorem inter_event {A B : Set X} (a : MeasurableSet A) (b : MeasurableSet B) :
    MeasurableSet (A ∩ B) :=
  FiniteMeasurablePartition.measurableSet_inter_of_stable a b
    (fun x t => (em (x∈A)).elim id (fun e => (t e).elim))
    (fun x t => (em (x∈B)).elim id (fun e => (t e).elim))

def FiniteWindows (H : Supplied d n c) (p : X) :=
  ∀ E ∈ cutMetricWindowSets d p, H.mass E≠none

variable (H : Supplied d n c)
include em in
theorem read_window (w : FiniteWindows H p) (K : Set X) (k : K∈cutMetricWindowSets d p)
    (E : Set X) (e : MeasurableSet E) :
    H.mass (E ∩ K)=some ((H.mass (E ∩ K)).getD 0) := by
  obtain ⟨m,R,a,b⟩ := k
  have t := w (E ∩ K) ⟨inter_event em e m,R,a,fun x h => b x h.2⟩
  cases h : H.mass (E ∩ K) with
  | none => exact (t h).elim
  | some v => rfl

theorem lower_lub {a : C} {f : ℕ → C} (h : ∀ r, a.lower r ↔ ∃ k, (f k).lower r) :
    IsLUB (range f) a := by
  constructor
  · rintro _ ⟨k,rfl⟩ r e
    exact (h r).mpr ⟨k,e⟩
  intro b g r e
  obtain ⟨k,t⟩ := (h r).mp e
  exact g (show f k∈range f from ⟨k,rfl⟩) r t

def Supplied.restriction (w : FiniteWindows H p) (K : Set X) (k : K∈cutMetricWindowSets d p) :
    CutMeasure X where
  value E _ := (H.mass (E ∩ K)).getD 0
  value_empty := by rw [empty_inter,H.empty];rfl
  nonnegative E e := H.positive _ (inter_event em e k.1) _ (read_window em H w K k E e)
  countablyAdditive := by
    intro A a m
    let B := fun i => A i ∩ K
    have sep : Pairwise (fun i j => DisjointEvents (B i) (B j)) :=
      fun i j h x e t => a h x e.1 t.1
    have u : (⋃ i, A i) ∩ K = ⋃ i, B i := by
      apply Set.ext
      intro x
      constructor
      · rintro ⟨e,b⟩
        obtain ⟨i,g⟩ := Set.mem_iUnion.mp e
        exact Set.mem_iUnion.mpr ⟨i,g,b⟩
      intro e
      obtain ⟨i,g,t⟩ := Set.mem_iUnion.mp e
      exact ⟨Set.mem_iUnion.mpr ⟨i,g⟩,t⟩
    have z := H.additive B sep (fun i => inter_event em (m i) k.1)
      (fun i => (H.mass (B i)).getD 0) (fun i => read_window em H w K k _ (m i))
    have y := read_window em H w K k _ (MeasurableSpace.measurableSet_iUnion _ A m)
    rw [←u,y] at z
    exact lower_lub z

def Supplied.volume (w : FiniteWindows H p) : Volume d p n c where
  restrict := H.restriction em w
  spec K k E e r := by
    have t := H.spec _ (inter_event em e k.1) r
    rw [read_window em H w K k E e] at t
    exact t

include em in
theorem finite_from_tangent [MeasurableSpace (Tangent n)] {f : Tangent n → X}
    (borel : CutBorelMeasurable (euclid n)) (V : Volume (euclid n) 0 n c)
    (rad : Radial d p f) : FiniteWindows H p := by
  intro E b no
  obtain ⟨R,hr,t⟩ := cutMetricWindowSets_boundedFrom d p b p
  obtain ⟨L,hL,hf⟩ := rad.lip R hr
  let K : Set (Tangent n) := {v | norm v≤R}
  have hK : K ∈ cutMetricWindowSets (euclid n) 0 := by
    constructor
    · apply near_measurable em _ borel
      intro x near
      apply close_le em CutAtomCompletion.one_positive
      intro r h
      obtain ⟨y,hy,g⟩ := near r h
      rw [one_mul]
      exact (norm_le x y).trans (BracketedReal.add_le_add hy g)
    · exact ⟨R,hr,fun x hx => (rad_eq x).trans_le hx⟩
  obtain ⟨_,u,_,upper,_⟩ := ((V.restrict K hK).value K hK.1).bracket
    ConstructiveRational.zero_lt_fraction_one
  let B := ofBase u + (1:C)
  obtain ⟨_,v,_,big,_⟩ := (L^n*B).bracket ConstructiveRational.zero_lt_fraction_one
  have l := H.spec _ b.1 v
  rw [no] at l
  obtain ⟨δ,w,a,h,neg⟩ := l.mp trivial
  obtain ⟨s,hs,g⟩ := divide_pos em hL a
  have tk : Budget (euclid n) n c K s B := by
    rcases em (Budget (euclid n) n c K s B) with y|y
    · exact y
    apply False.elim
    apply upper
    apply (V.spec _ hK K hK.1 u).mpr
    rw [inter_self]
    exact ⟨s,B,hs,lt_add_of_pos_right _ CutAtomCompletion.one_positive,y⟩
  have sur : ∀ x∈E, ∃ y∈K, f y=x := by
    intro x e
    obtain ⟨y,fy,ny⟩ := rad.reach x
    exact ⟨y,ny.trans_le ((d.symmetric _ _).trans_le (t x e)),fy⟩
  have j := budget_image (d:=d) hL.le f sur hf tk
  rw [g] at j
  obtain ⟨U,r,o,m,sc,di,z⟩ := j
  exact neg ⟨U,r,o,m,sc,di,fun k => (z k).trans
    ((le_ofBase_of_not_lower big).trans h.le)⟩

end PhiMeans.ChoiceFree.PHI1.Hausdorff

