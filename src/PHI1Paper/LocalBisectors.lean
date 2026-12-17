module
public import PHI1Paper.RelationPacking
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


namespace LocalFlow
open Track
variable {p q : X} {R L s t a₀ b₀ : C} {n : ℕ}

open CutEuclidean PHI1Paper.FiniteCoordinateCompactness
variable {c : C}

/- Local estimates suffice. The patch can be an ordinary Lipschitz chart
at one of the foci and need not be an exponential map. -/
include em in
theorem bisector_covers (proper : BallCompact d) (length : LengthConverse.Intrinsic d)
    (h : LocalEstimate d) (patch : Patch d p n) (ne : p≠q) (hc : 0≤c)
    (δ b : C) (hδ : 0<δ) (hb : 0<b) : Budget d n c (bisector d p q) δ b := by
  obtain ⟨f,B,L,r,bp,pl,rp,lip,sur⟩ := patch
  have div := divide_chord em proper length
  have hn : n≠0 := by
    intro e
    obtain ⟨s,a,t,w,_⟩ := smaller em (positive_gap rp) (positive_distance d ne) (positive_gap rp)
    obtain ⟨y,v,_⟩ := div p q s a.le w
    obtain ⟨i,_,u⟩ := sur p (((d.eq_zero_iff p p).mpr rfl).trans_le (ofBase_le_iff.mpr rp.le))
    obtain ⟨j,_,z⟩ := sur y (v.le.trans t)
    have l : i=j := by
      funext k
      exact False.elim (Nat.not_lt_zero k.val (e ▸ k.isLt))
    exact (a.trans_eq v.symm).ne' ((d.eq_zero_iff _ _).mpr (u.symm.trans ((congrArg f l).trans z)))
  let R (i : ℕ) : C := ofBase ((i+1 : ℕ) : Q)
  have pr (i : ℕ) : 0≤R i := ofBase_le_iff.mpr (constructiveRational_natCast_nonnegative _)
  apply countable_named_union em (fun i => boundedBisector d p q (R i))
    (fun i => patchCell d p q (R i) B f) _ _ hn hc _ δ b hδ hb
  · intro x hx
    let : MeasurableSpace X := cutBorelSpace d
    have hx' : x∈⋃ i, cutIntegerClosedBall d p i := by
      rw [iUnion_cutIntegerClosedBall];exact trivial
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx'
    exact ⟨i,hi,hx⟩
  exact fun i _ _ u v => bounded em proper div h ne (pr i) hc bp pl rp lip sur u v

include em in
theorem local_bisector_outer (proper : BallCompact d) (length : LengthConverse.Intrinsic d)
    (h : LocalEstimate d) (patch : Patch d p n) (ne : p≠q) (hc : 0≤c) :
    letI : MeasurableSpace X := cutBorelSpace d
    MeasurableSet (bisector d p q) ∧
      (∀ δ b : C, 0<δ → 0<b → Budget d n c (bisector d p q) δ b) ∧
      ¬Lower d n c (bisector d p q) 0 := by
  let : MeasurableSpace X := cutBorelSpace d
  have small := bisector_covers em proper length h patch ne hc
  refine ⟨bisector_measurable em (cutBorelSpace_open_measurable d) p q,small,?_⟩
  rintro ⟨δ,b,hδ,hb,no⟩
  exact no (small δ b hδ hb)

include em in
theorem local_bisector [MeasurableSpace X] (borel : CutBorelMeasurable d)
    (H : Supplied d n c) (proper : BallCompact d) (length : LengthConverse.Intrinsic d)
    (h : LocalEstimate d) (patch : Patch d p n) (ne : p≠q) (hc : 0≤c) :
    MeasurableSet (bisector d p q) ∧ H.mass (bisector d p q)=some 0 := by
  have m := bisector_measurable em borel p q
  exact ⟨m,mass_zero H m (fun u => (local_bisector_outer em proper length h patch ne hc).2.2
    ((H.spec _ m _).mp u))⟩

include em in
theorem local_center (loc : ∀ z, LengthConverse.CompactAt d z)
    (length : LengthConverse.Intrinsic d) (h : LocalEstimate d) (sym : LocalReflections d)
    (z : X) (n : ℕ) (c : C) : CenterConclusion d z n c :=
  outer_mean em z length loc (opposites h) sym n c

include em in
theorem reflection_bisector [MeasurableSpace X] (borel : CutBorelMeasurable d)
    (H : Supplied d n c) (length : LengthConverse.Intrinsic d)
    (h : LocalEstimate d) (sym : LocalReflections d) (patches : ∀ a, Patch d a n)
    (ne : p≠q) (hc : 0≤c) :
    MeasurableSet (bisector d p q) ∧ H.mass (bisector d p q)=some 0 :=
  local_bisector em borel H (reflections_proper em (fun z => (patches z).compact_at em)
    length (opposites h) sym) length h (patches p) ne hc

end LocalFlow

end PhiMeans.ChoiceFree.PHI1.Hausdorff
