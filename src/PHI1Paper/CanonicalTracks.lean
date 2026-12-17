module
public import PHI1Paper.RadialIntervals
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


namespace Track
open CountableCharts
variable {p : X} {K : Set X} {T : Set C} {U : ℕ → Set X} {t : C}

/-- Each basis test imposes comparability with at most one point. -/
def candidates (d : DistanceData C X) (U : ℕ → Set X) (i : ℕ) (K : Set X) :=
  {x | x∈hull d (U i) ∧ x∈K}

def step (d : DistanceData C X) (p : X) (U : ℕ → Set X) (i : ℕ) (K : Set X) :=
  {x | x∈K ∧ ∀ z, Last U (candidates d U i K) z → Comparable d p z x}

def levels (d : DistanceData C X) (p : X) (U : ℕ → Set X) (K : Set X) : ℕ → Set X
  | 0 => K
  | i+1 => step d p U i (levels d p U K i)

def pathSet (d : DistanceData C X) (p : X) (U : ℕ → Set X) (K : Set X) :=
  {x | ∀ i, x∈levels d p U K i}

theorem nested {i j : ℕ} (u : i≤j) : levels d p U K j ⊆ levels d p U K i := by
  induction u with
  | refl => exact fun _ a => a
  | step _ ih => exact fun _ a => ih a.1

include em in
theorem Family.level (h : Family d p T K) (basis : Basis d U) (i : ℕ) :
    Family d p T (levels d p U K i) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    let M := levels d p U K i
    change Family d p T (step d p U i M)
    rcases em (∃ z, Last U (candidates d U i M) z) with ⟨z,g⟩|none
    · have eq : step d p U i M=narrow d p z M := by
        apply Set.ext
        intro x
        refine ⟨fun h => ⟨h.1,h.2 z g⟩,fun h => ⟨h.1,?_⟩⟩
        intro y v
        rw [last_unique basis v g]
        exact h.2
      rw [eq]
      exact ih.narrowing em (g 0).2
    have eq : step d p U i M=M :=
      Set.ext fun _ => ⟨fun v => v.1,fun v => ⟨v,fun z t => (none ⟨z,t⟩).elim⟩⟩
    rw [eq];exact ih

include em in
theorem compact_filter {K : Set X} (k : HasFiniteCutOpenSubcovers.{0,0} d K)
    {P : X → Prop} (c : StaysClosed d P) :
    HasFiniteCutOpenSubcovers.{0,0} d {x | x∈K ∧ P x} := by
  apply k.closed_subset_of_em em (fun _ t => t.1)
  intro x hx n
  obtain ⟨r,p,v⟩ := c x (fun l => n ⟨hx,l⟩)
  exact ⟨r,p,fun y _ t j => v y t j.2⟩

include em in
theorem intersection (A : ℕ → Set X) (k : HasFiniteCutOpenSubcovers.{0,0} d K)
    (c : ∀ i, StaysClosed d (fun x => x∈A i))
    (sub : ∀ i j, i≤j → A j ⊆ A i) (live : ∀ i, ∃ x∈K, x∈A i) :
    ∃ x∈K, ∀ i, x∈A i := by
  rcases em (∃ x∈K, ∀ i, x∈A i) with h|no
  · exact h
  exfalso
  let V (i : ULift.{0} ℕ) := (A i.down)ᶜ
  have cover : ∀ x∈K, ∃ i, x∈V i := by
    intro x h
    rcases em (∃ i, x∈V i) with yes|bad
    · exact yes
    exact (no ⟨x,h,fun i => (em _).elim id (fun e => (bad ⟨⟨i⟩,e⟩).elim)⟩).elim
  have op : ∀ i, IsCutOpenIn d K (V i) := by
    intro i x _ b
    obtain ⟨r,p,t⟩ := c i.down x b
    exact ⟨r,p,fun _ _ h => t _ h⟩
  obtain ⟨I,w⟩ := k _ V op cover
  obtain ⟨n,g⟩ := bounded_indices I
  obtain ⟨x,hx,t⟩ := live n
  obtain ⟨i,hi,e⟩ := w _ hx
  exact e (sub _ n (g _ hi) t)

include em in
theorem Family.ordered (h : Family d p T K) (basis : Basis d U) (proper : BallCompact d)
    (u : x∈pathSet d p U K) (v : y∈pathSet d p U K) : Comparable d p x y := by
  rcases em (Comparable d p y x) with a|b
  · exact Or.symm a
  obtain ⟨r,pr,g⟩ := comparable_closed em d p y x b
  obtain ⟨i,m,e⟩ := basis.refines x r pr
  have sub : hull d (U i) ⊆ {z | d.dist x z≤ofBase r} := fun _ hz => hz x r e
  have k := hull_compact em (proper x _ (ofBase_le_iff.mpr pr.le)) sub
  have f := compact_filter em k (h.level em basis i).closed
  obtain ⟨z,t⟩ := compact_last (K:=candidates d U i (levels d p U K i)) em basis ⟨x,hull_contains _ m,u i⟩ f
  have w : Comparable d p z y := (v (i+1)).2 z t
  exact (g z (sub (t 0).1) (Or.symm w)).elim

include em in
theorem Family.unique_at (h : Family d p T K) (basis : Basis d U) (proper : BallCompact d)
    (ht : t∈T) (pt : 0≤t) :
    ∃! x, x∈pathSet d p U K ∧ d.dist p x=t := by
  have f := h.level em basis
  have b := compact_filter em (proper p t pt) ((distance_scalar d p).closed em (Scalar.const d t))
  have ok (i : ℕ) : ∃ x∈{x | d.dist p x≤t ∧ d.dist p x=t}, x∈levels d p U K i := by
    obtain ⟨x,v,_,e⟩ := (f i).forward (f i).start ht (((d.eq_zero_iff p p).mpr rfl).trans_le pt)
    exact ⟨x,⟨e.le,e⟩,v⟩
  obtain ⟨x,j,w⟩ := intersection em _ b (fun i => (f i).closed) (fun _ _ t => nested t) ok
  refine ⟨x,⟨w,j.2⟩,?_⟩
  rintro y ⟨g,e⟩
  have r := precedes_distance (orient (h.ordered em basis proper g w) (e.trans j.2.symm).le)
  rw [e,j.2,sub_self] at r
  exact (d.eq_zero_iff _ _).mp r

end Track

end PhiMeans.ChoiceFree.PHI1.Hausdorff
