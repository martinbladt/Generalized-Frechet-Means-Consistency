module
public import PHI1Paper.RealizedRadii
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



/-- Positive mass on all open neighborhoods of just the central point.
No local finiteness is imposed. -/
def PositiveAt (d : DistanceData C X) (ν : Set X → Q → Prop) (p : X) :=
  ∀ E, IsCutOpenIn d univ E → p∈E → ∃ m, 0<m ∧ MassBound (ν E) m

variable {ρ φ : C → C} {ν : Set X → Q → Prop}

include em in
theorem extended_exchange [MeasurableSpace X] (μ : CutMeasure X)
    (borel : CutBorelMeasurable d) (y : X) (ne : y≠p)
    (hρ : ∀ t, 0≤t → 0≤ρ t) (dec : StrictAntiOn ρ (range (d.dist p)))
    (inc : StrictMonoOn φ (Ici 0))
    (h : ExtendedDensity μ ν (fun x => ρ (d.dist p x))) (pos : PositiveAt d ν p)
    (R : CutMetricSwap d p y) (mt : Measurable R.equiv) (inv : Measurable R.equiv.symm)
    (cov : ∀ E, MeasurableSet E → ν (R.equiv ⁻¹' E)=ν E) :
    MetricSwapEventGap μ d φ p y := by
  have far (x : X) : d.dist y (R.equiv x)=d.dist p x :=
    (d.symmetric _ _).trans ((R.radius_competitor x).trans (d.symmetric x p))
  refine ⟨R,mt,inv,?_,?_⟩
  · intro E e i
    apply h.compare R.equiv mt inv cov e
    intro x u
    exact anti_realized em dec ⟨R.equiv x,rfl⟩ ⟨x,rfl⟩
      ((show d.dist p (R.equiv x)≤d.dist y (R.equiv x) from i u).trans_eq (far x))
  obtain ⟨U,a,b,o,pU,ra,rb,lt,g⟩ := radius_gap em d ne
  have i : 0≤a := (d.nonnegative p p).trans (g p pU).1
  have j := i.trans lt.le
  have lo : ρ b<ρ a := dec ra rb lt
  have l : 0<φ b-φ a := sub_pos.mpr (inc i j lt)
  have e := borel U o
  have u : 0<μ.value U e := h.positive em e (pos _ o pU)
    ((hρ _ j).trans_lt lo) (fun x hx => anti_realized em dec ⟨x,rfl⟩ ra (g x hx).1)
  obtain ⟨k,pk,q⟩ := factor_gap em (hρ b j) lo
  have t : (μ.map R.equiv mt).value U e<μ.value U e := by
    refine h.strict em R.equiv mt inv cov e u pk ?_
    intro x hx
    obtain ⟨ax,bx⟩ := g (R.equiv x) hx
    have r := anti_realized em dec rb ⟨x,rfl⟩ (bx.trans_eq (far x))
    exact ((mul_le_mul_of_nonneg_left r (CutAtomCompletion.one_positive.trans pk).le).trans q).trans
      (anti_realized em dec ⟨_,rfl⟩ ra ax)
  refine ⟨U,e,φ b-φ a,fun x hx => ((g _ hx).1.trans lt.le).trans (g x hx).2,
    CutScalars.positive_lower_of_pos em l,CutScalars.positive_lower_of_pos em (sub_pos.mpr t),?_⟩
  intro x hx
  obtain ⟨ax,bx⟩ := g x hx
  exact (sub_le_sub (loss_mono em inc j bx)
    (loss_mono em inc (d.nonnegative p x) ax)).trans (le_posPart _)

include em in
/-- The unrestricted metric symmetry remark. The reference set
function may take infinite values even on bounded sets. Its countable
additivity is unnecessary once the density equation holds on events. -/
theorem unrestricted_symmetry (d : DistanceData C X) (p : X) :
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ (μ : CutMeasure X) (ν : Set X → Q → Prop) (ρ φ : C → C),
    (∀ t, 0≤t → 0≤ρ t) → (∀ t, 0≤t → 0≤φ t) →
    StrictAntiOn ρ (range (d.dist p)) → StrictMonoOn φ (Ici 0) →
    ExtendedDensity μ ν (fun x => ρ (d.dist p x)) → PositiveAt d ν p →
    (∀ y, y≠p → ∃ R : CutMetricSwap d p y,
      ∀ E, MeasurableSet E → ν (R.equiv ⁻¹' E)=ν E) →
    (∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) →
    radialMinimizers μ d φ = {p} := by
  letI : MeasurableSpace X := cutBorelSpace d
  intro μ ν ρ φ hr hf dec inc law pos swap fin
  refine symm_of_metricSwapEventGap em μ d (cutBorelSpace_open_measurable d) φ hf
    (fun _ _ => loss_mono em inc) fin p ?_
  intro y ne
  obtain ⟨R,cov⟩ := swap y ne
  exact extended_exchange em μ (cutBorelSpace_open_measurable d) y ne hr dec inc
    law pos R R.borel_measurable.1 R.borel_measurable.2 cov


end PhiMeans.ChoiceFree.PHI1.Hausdorff
