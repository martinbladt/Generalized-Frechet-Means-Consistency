module
public import PHI1Paper.CompactPoint
public import PHI1Paper.BorelDistanceTools
@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral
open PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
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

namespace CountableCharts
open LengthConverse IntegralDomination
variable {X : Type u} {d : DistanceData C X} {U : ℕ → Set X} (em : ∀ P : Prop, P ∨ ¬P)

/-- Intersect all rational closed balls containing a basic open set.
These hulls are defined without choosing a center or a radius. -/
def hull (d : DistanceData C X) (A : Set X) : Set X :=
  {y | ∀ z : X, ∀ t : Q, (∀ a∈A, d.dist z a≤q t) → d.dist z y≤q t}

theorem hull_contains (A : Set X) : A ⊆ hull d A :=
  fun x hx _ _ g => g x hx

include em in
theorem hull_compact {K A : Set X} (k : HasFiniteCutOpenSubcovers.{u,u} d K)
    (sub : hull d A ⊆ K) : HasFiniteCutOpenSubcovers.{u,u} d (hull d A) := by
  apply k.closed_subset_of_em em sub
  intro x hx no
  have t : ∃ z : X, ∃ r : Q, (∀ a∈A, d.dist z a≤q r) ∧ ¬d.dist z x≤q r := by
    rcases em (∃ z : X, ∃ r : Q, (∀ a∈A, d.dist z a≤q r) ∧ ¬d.dist z x≤q r) with ok|bad
    · exact ok
    apply False.elim
    apply no
    exact fun z r h => (em _).elim id (fun e => (bad ⟨z,r,h,e⟩).elim)
  obtain ⟨z,r,h,a⟩ := t
  obtain ⟨s,ps,b⟩ := isCutOpenIn_compl_closedBall_of_em d em z r x trivial a
  exact ⟨s,ps,fun y _ e hy => b y trivial e (hy z r h)⟩

def sites (d : DistanceData C X) (U : ℕ → Set X) : Set X :=
  {x | ∃ i, Last U (hull d (U i)) x}

include em in
theorem dense_sites (h : Basis d U) (loc : ∀ x, CompactAt d x) :
    DenseTest d (sites d U) := by
  intro x r pr
  obtain ⟨K,k,t,pt,g⟩ := loc x
  obtain ⟨i,hi,b⟩ := h.refines x (min r t) (lt_min pr pt)
  have sub : hull d (U i) ⊆ K :=
    fun y hy => g y ((hy x _ b).trans (ofBase_le_iff.mpr (min_le_right _ _)))
  obtain ⟨y,v⟩ := compact_last em h ⟨x,hull_contains _ hi⟩ (hull_compact em k sub)
  have p : y∈hull d (U i) := v 0
  exact ⟨y,⟨i,v⟩,(p x _ b).trans (ofBase_le_iff.mpr (min_le_left _ _))⟩

include em in
theorem site_tests (h : Basis d U) : Tests (sites d U) := by
  intro P avail
  let W i := Last U (hull d (U i))
  let good n i := ∃ x, W i x ∧ P n x
  let first n i := good n i ∧ ∀ j<i, ¬good n j
  have pick (n : ℕ) : ∃! i, first n i := by
    apply existsUnique_leastHit em (good n)
    obtain ⟨x,⟨i,hx⟩,hp⟩ := avail n
    exact ⟨i,x,hx,hp⟩
  refine ⟨fun n x => ∃ i, first n i ∧ W i x ∧ P n x,?_,?_⟩
  · intro n
    obtain ⟨i,hi,k⟩ := pick n
    obtain ⟨x,hx,p⟩ := hi.1
    refine ⟨x,⟨i,hi,hx,p⟩,?_⟩
    rintro y ⟨j,hj,hy,_⟩
    rw [k j hj] at hy
    exact last_unique h hy hx
  rintro n x ⟨_,_,_,p⟩
  exact p

/-- No sequence of points, description principle, completeness or
countable choice. A countable local basis suffices. -/
theorem growth_from_basis (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (p : X) (length : Intrinsic d)
    (hu : ∀ R : C, ∃ x, R ≤ d.dist p x) (loc : ∀ x, CompactAt d x)
    (second : ∃ A : ℕ → Set X, Basis d A)
    (φ : C → C) (hφ : AdmissibleLoss φ) :
    letI : MeasurableSpace X := cutBorelSpace d
    (∀ μ : CutMeasure X, μ.total = 1 → FiniteSomewhere μ d φ → ∀ x, FiniteAt μ d φ x) →
      FiniteGrowthLoss φ := by
  obtain ⟨A,h⟩ := second
  exact LengthConverse.growth em d p length hu (loc p) (sites d A)
    (dense_sites em h loc) (site_tests em h) φ hφ

end CountableCharts

end PhiMeans.ChoiceFree.PHI1
