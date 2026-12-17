module
public import PHI1Paper.AtlasArticle
public import PHI1Paper.AnnulusMass
public import PHI1Paper.AtomlessCountableCover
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
local notation "E" => Tangent n

open MeasureBoundary Spread
variable {Y : Type} {A : Y → Set X}

/-- A countable union of countable sets. There is no simultaneous
sequence of injections. -/
def Layered (Y : Type) :=
  ∃ L : ℕ → Set Y, (∀ n, CountableByInjection (L n)) ∧ ∀ y, ∃ n, y∈L n

variable [MeasurableSpace X] {μ : CutMeasure X}

include em in
theorem null_layers (f : Layered Y) (m : ∀ y, MeasurableSet (A y))
    (z : ∀ y, μ.value _ (m y)=0) :
    ∃ S, ∃ e : MeasurableSet S, μ.value S e=0 ∧ ∀ y, A y ⊆ S := by
  obtain ⟨L,g,b⟩ := f
  let S (n) : Set X := {x | ∃ y ∈ L n, x∈A y}
  have level (n : ℕ) : ∃ e : MeasurableSet (S n), μ.value _ e=0 := by
    obtain ⟨j,hj⟩ := g n
    let D (i : ℕ) : Set X := {x | ∃ y : ↥(L n), j y=i ∧ x∈A y.val}
    have cell (i) : ∃ e : MeasurableSet (D i), μ.value _ e=0 := by
      rcases em (∃ y, j y=i) with ⟨y,p⟩|no
      · have eq : D i=A y.val := by
          apply Set.ext
          intro x
          refine ⟨?_,fun h => ⟨y,p,h⟩⟩
          rintro ⟨u,v,w⟩
          have e := hj (v.trans p.symm)
          subst u
          exact w
        rw [eq]
        exact ⟨m _,z _⟩
      have eq : D i=∅ := Set.ext fun _ =>
        ⟨fun ⟨y,e,_⟩ => (no ⟨y,e⟩).elim,fun a => a.elim⟩
      rw [eq]
      exact ⟨MeasurableSet.empty,μ.value_empty⟩
    have e (i) : MeasurableSet (D i) := (cell i).elim fun t _ => t
    have k (i) : μ.value _ (e i)=0 := (cell i).elim fun _ t => t
    have eq : S n=⋃ i, D i := by
      apply Set.ext
      intro x
      constructor
      · rintro ⟨y,i,r⟩
        exact Set.mem_iUnion.mpr ⟨j ⟨y,i⟩,⟨y,i⟩,rfl,r⟩
      intro t
      obtain ⟨_,y,_,r⟩ := Set.mem_iUnion.mp t
      exact ⟨y.val,y.property,r⟩
    rw [eq]
    exact ⟨_,countable_null_union em μ D e k⟩
  have e (n) : MeasurableSet (S n) := (level n).elim fun t _ => t
  have k (n) : μ.value _ (e n)=0 := (level n).elim fun _ t => t
  refine ⟨_,_,countable_null_union em μ S e k,?_⟩
  intro y x h
  obtain ⟨n,u⟩ := b y
  exact Set.mem_iUnion.mpr ⟨n,y,u,h⟩

include em in
theorem finitely_many (μ : CutMeasure X) (m : ∀ y, MeasurableSet (A y))
    (j : Pairwise (fun y z => DisjointEvents (A y) (A z))) (p : 0<t) :
    ∃ L : List Y, ∀ y, t≤μ.value _ (m y) → y∈L := by
  rcases em (∃ L : List Y, ∀ y, t≤μ.value _ (m y) → y∈L) with ok|no
  · exact ok
  have large (n : ℕ) : ∃ S, ∃ e : MeasurableSet S, numeral n*t≤μ.value S e ∧
      ∃ L : List Y, ∀ x∈S, ∃ y∈L, x∈A y := by
    induction n with
    | zero =>
      refine ⟨∅,MeasurableSet.empty,?_,[],fun _ h => h.elim⟩
      rw [numeral,Nat.cast_zero,μ.value_empty]
      exact (zero_mul _).le
    | succ n ih =>
      obtain ⟨S,e,h,L,u⟩ := ih
      have y : ∃ y, t≤μ.value _ (m y) ∧ y∉L := by
        rcases em (∃ y, t≤μ.value _ (m y) ∧ y∉L) with ok|k
        · exact ok
        exact (no ⟨L,fun z c => (em (z∈L)).elim id (fun r => (k ⟨z,c,r⟩).elim)⟩).elim
      obtain ⟨y,q,r⟩ := y
      have dis : DisjointEvents S (A y) := by
        intro x i a
        obtain ⟨z,b,c⟩ := u _ i
        exact j (fun (f : z=y) => r (f ▸ b)) x c a
      refine ⟨_,measurableSet_union e (m y),?_,y::L,?_⟩
      · rw [Annuli.next,add_mul,one_mul,μ.value_union_of_disjoint e (m y) dis]
        exact join h q
      rintro x (i|i)
      · obtain ⟨z,b,c⟩ := u _ i
        exact ⟨z,List.mem_cons_of_mem _ b,c⟩
      exact ⟨y,List.mem_cons_self,i⟩
  have u := μ.nonnegative univ measurableSet_univ
  obtain ⟨k,pk,l⟩ := divide_pos em p (add_pos_of_pos_of_nonneg CutAtomCompletion.one_positive u)
  obtain ⟨n,h,_⟩ := ceiling em pk.le
  obtain ⟨S,e,r,_⟩ := large n
  have i := (mul_le_mul_of_nonneg_left h.le p.le).trans
    ((mul_comm t _).trans_le (r.trans (CutMeasure.value_le_subset_of_em em μ e measurableSet_univ
      (Set.subset_univ _))))
  rw [l] at i
  exact (not_le_of_gt CutAtomCompletion.one_positive (calc_le i (by ring))).elim

omit [MeasurableSpace X] in
include em in
theorem finite_peak (g : Y → C) (y : Y) (L : List Y) :
    ∃ z, g y≤g z ∧ ∀ x∈L, g x≤g z := by
  induction L with
  | nil => exact ⟨y,le_rfl,fun _ h => (List.not_mem_nil h).elim⟩
  | cons x L ih =>
    obtain ⟨z,a,h⟩ := ih
    rcases cut_le_total_of_em em (g x) (g z) with i|i
    · refine ⟨z,a,?_⟩
      intro w r
      rcases List.mem_cons.mp r with rfl|b
      · exact i
      exact h _ b
    refine ⟨x,a.trans i,?_⟩
    intro w r
    rcases List.mem_cons.mp r with rfl|b
    · exact le_rfl
    exact (h _ b).trans i

include em in
theorem heaviest (μ : CutMeasure X) (m : ∀ y, MeasurableSet (A y))
    (j : Pairwise (fun y z => DisjointEvents (A y) (A z)))
    (h : ∃ y, 0<μ.value _ (m y)) :
    let S := {y | ∀ z, μ.value _ (m z)≤μ.value _ (m y)}
    S.Nonempty ∧ ∃ L : List Y, ∀ y∈S, y∈L := by
  obtain ⟨y,p⟩ := h
  obtain ⟨L,f⟩ := finitely_many em μ m j p
  obtain ⟨z,a,b⟩ := finite_peak em (fun i => μ.value _ (m i)) y L
  refine ⟨⟨z,?_⟩,L,fun x hx => f x (hx y)⟩
  intro w
  rcases cut_le_total_of_em em (μ.value _ (m w)) (μ.value _ (m y)) with u|u
  · exact u.trans a
  exact b _ (f w u)

end TailSelection
end PhiMeans.ChoiceFree.PHI1.Hausdorff
