module
public import PHI1Paper.RadialPacking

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

open PHI1ACFree
variable {n : ℕ} {c : C} {d : DistanceData C X} {p q z : X}
variable (em : ∀ P : Prop, P ∨ ¬P)

def bisector (d : DistanceData C X) (p q : X) := {x | d.dist p x=d.dist q x}

theorem lower_mono {E F : Set X} (sub : E ⊆ F) {a : Q}
    (h : Lower d n c E a) : Lower d n c F a := by
  obtain ⟨δ,b,hδ,hb,no⟩ := h
  refine ⟨δ,b,hδ,hb,fun g => no ?_⟩
  obtain ⟨U,r,t,cov,u,v,w⟩ := g
  exact ⟨U,r,t,fun x hx => cov _ (sub hx),u,v,w⟩

include em in
theorem bisector_measurable [MeasurableSpace X] (borel : CutBorelMeasurable d) (p q : X) :
    MeasurableSet (bisector d p q) := by
  apply near_measurable em d borel
  intro x near
  have le (a b : X) (eq : ∀ y ∈ bisector d p q, d.dist a y=d.dist b y) :
      d.dist a x ≤ d.dist b x := by
    apply close_le em (add_pos CutAtomCompletion.one_positive CutAtomCompletion.one_positive)
    intro r hr
    obtain ⟨y,h,g⟩ := near r hr
    apply (d.triangle a y x).trans
    rw [eq y h,d.symmetric y x,add_mul,one_mul,←_root_.add_assoc]
    exact BracketedReal.add_le_add ((d.triangle b x y).trans (BracketedReal.add_le_add le_rfl g)) g
  exact BracketedReal.le_antisymm (le p q (fun _ h => h)) (le q p (fun _ h => Eq.symm h))

variable [MeasurableSpace X]
/-- A null event for a locally finite volume vanishes on every bounded
restriction, including the whole increasing exhaustion by integer balls. -/
def Volume.Null (V : Volume d z n c) (E : Set X) : Prop :=
  ∃ hE : MeasurableSet E, ∀ K hK, (V.restrict K hK).value E hE = 0

include em in
/-- Bisector nullity under the indicated exponential-map hypotheses.
No assumptions on the cut locus or on regular values are used. -/
theorem bisector_null [MeasurableSpace (Tangent n)]
    (borel : CutBorelMeasurable d) (tBorel : CutBorelMeasurable (euclid n))
    (vol : Volume d z n c) (tVol : Volume (euclid n) 0 n c)
    (nb : Nonbranching d) {f : Tangent n → X} (exp : Radial d p f) (ne : p≠q) :
    vol.Null (bisector d p q) := by
  refine ⟨bisector_measurable em borel p q,?_⟩
  intro K hK
  obtain ⟨R,hr,h⟩ := cutMetricWindowSets_boundedFrom d z hK p
  have sub : bisector d p q ∩ K ⊆ boundedBisector d p q R :=
    fun x hx => ⟨(d.symmetric p x).trans_le (h x hx.2),hx.1⟩
  apply BracketedReal.le_antisymm _ ((vol.restrict K hK).nonnegative _ _)
  apply CutScalars.nonpos_of_no_positive_lower
  rintro ⟨a,ha,v⟩
  let t := (vol.restrict K hK).value (bisector d p q) (bisector_measurable em borel p q)
  have zero : t.lower 0 := t.downward ha.le v
  exact bounded_null em tBorel tVol nb exp ne R hr
    (lower_mono sub ((vol.spec _ hK _ _ 0).mp zero))

end PhiMeans.ChoiceFree.PHI1.Hausdorff
