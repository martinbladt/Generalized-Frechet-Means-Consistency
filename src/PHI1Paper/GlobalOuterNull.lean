module
public import PHI1Paper.CodedRows
public import PHI1Paper.DiagonalBudget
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


open SquareIndexing Lee.Constructive.CountableCoding
open PHI1Paper.CutUniqueValue
variable {q : X} {c s t L : C}

/- Countably many named families suffice. The available finite covers
can depend on both mesh and cost. No choice of covers is passed in. -/
include em in
theorem countable_named_union (E : ℕ → Set X) (D : ℕ → ℕ → Set X) (S : Set X)
    (cover : ∀ x∈S, ∃ i, x∈E i)
    (hn : n≠0) (hc : 0≤c)
    (small : ∀ i, ∀ δ b : C, 0<δ → 0<b → NamedBudget d n c (E i) (D i) δ b)
    (δ b : C) (hδ : 0<δ) (hb : 0<b) : Budget d n c S δ b := by
  obtain ⟨B,hB,total⟩ := disjoint_allocations em hb
  obtain ⟨U,r,H⟩ := coded_rows em E D B hn hc (fun i => small i δ (B i) hδ (hB i))
  refine ⟨fun l => U (unpair l).1 (unpair l).2,fun l => r (unpair l).1 (unpair l).2,
    fun _ => true,?_,fun l => (H _).2.1 _,fun l => (H _).2.2.1 _,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := cover x hx
    obtain ⟨j,hj⟩ := (H i).1 x hi
    exact ⟨pair i j,rfl,by simp only [unpair_pair];exact hj⟩
  · intro k
    let M i j := c*(r i j)^n
    have nonneg (i j : ℕ) : 0≤M i j :=
      mul_nonneg hc (power_bound ((H i).2.1 j).1 le_rfl n).1
    exact (prefix_diagonal M nonneg k).trans
      ((prefix_le (f:=fun i => partialSum (M i) k) (g:=B) (fun i => (H i).2.2.2 k) k).trans (total k))

/- The entire bisector has arbitrarily cheap countable covers at each
mesh, without any ambient or tangent volume or additivity assumption. -/
include em in
theorem bisector_budget (nb : Nonbranching d) (rad : Radial d p f) (ne : p≠q)
    (hc : 0≤c) (δ b : C) (hδ : 0<δ) (hb : 0<b) : Budget d n c (bisector d p q) δ b := by
  have hn : n≠0 := by
    intro e
    obtain ⟨v,hv,_⟩ := rad.reach p
    obtain ⟨w,hw,_⟩ := rad.reach q
    have ew : v=w := by
      funext i
      exact False.elim (Nat.not_lt_zero i.val (e ▸ i.isLt))
    exact ne (hv.symm.trans ((congrArg f ew).trans hw))
  let R (i : ℕ) : C := ofBase ((i+1 : ℕ) : Q)
  have pr (i : ℕ) : 0≤R i := ofBase_le_iff.mpr (constructiveRational_natCast_nonnegative _)
  apply countable_named_union em (fun i => boundedBisector d p q (R i))
    (fun i => bisectorCell d p q f (R i)) _ _ hn hc _ δ b hδ hb
  · intro x hx
    let : MeasurableSpace X := cutBorelSpace d
    have hx' : x∈⋃ i, cutIntegerClosedBall d p i := by
      rw [iUnion_cutIntegerClosedBall]
      exact trivial
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx'
    exact ⟨i,hi,hx⟩
  · exact fun i _ _ u v => bounded_named_grid em hc nb rad ne (R i) (pr i) u v

/- Zero global Hausdorff outer measure, directly in terms of covers.
The canonical Borel structure is constructed from the input distance. -/
include em in
theorem bisector_outer_zero (a : NormalAtlas d n) (length : LengthConverse.Intrinsic d)
    (ne : p≠q) (hc : 0≤c) :
    letI : MeasurableSpace X := cutBorelSpace d
    MeasurableSet (bisector d p q) ∧
      (∀ δ b : C, 0<δ → 0<b → Budget d n c (bisector d p q) δ b) ∧
      ¬Lower d n c (bisector d p q) 0 := by
  let : MeasurableSpace X := cutBorelSpace d
  obtain ⟨_,h,_⟩ := a p
  have proper := proper_of_atlas em a length
  have opp := opposites_of_atlas em a
  have rad := h.radial em opp proper length
  have nb := nonbranching_of_local em proper (divide_chord em proper length) opp
  have small := bisector_budget em nb rad ne hc
  refine ⟨bisector_measurable em (cutBorelSpace_open_measurable d) p q,small,?_⟩
  rintro ⟨δ,b,hδ,hb,no⟩
  exact no (small δ b hδ hb)


end PhiMeans.ChoiceFree.PHI1.Hausdorff
