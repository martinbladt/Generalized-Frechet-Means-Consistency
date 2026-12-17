module
public import PHI1Paper.TailAtoms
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

/-- The measure cannot concentrate on a bounded measurable set. -/
def Escapes [MeasurableSpace X] (d : DistanceData C X) (μ : CutMeasure X) :=
  ∀ p : X, ∀ R : C, ∀ S : Set X, ∀ e : MeasurableSet S, μ.value S e=0 →
    ∃ x, x∉S ∧ R≤d.dist p x

theorem integer_gaps : Annuli.Spaced (fun i => numeral i+1) := by
  constructor
  · exact le_add_of_nonneg_left (numeral_nonneg 0)
  intro i
  rw [Annuli.next]

include em in
theorem infinite_objective [MeasurableSpace X] {μ : CutMeasure X} {φ : C → C}
    (h : AdmissibleLoss φ) (u : ¬FiniteAt μ d φ p) : Escapes d μ := by
  intro y R S e z
  rcases em (∃ x, x∉S ∧ R≤d.dist y x) with r|r
  · exact r
  have nul : μ.value _ e.compl.compl=0 := by
    have g : Sᶜᶜ=S := Set.ext fun x => ⟨fun b =>
      (em (x∈S)).elim id (fun j => (b j).elim),fun b j => j b⟩
    exact (μ.value_congr g _ e).trans z
  let D := d.dist p y+posPart R
  have i : 0≤D := BracketedReal.add_nonneg (d.nonnegative _ _) (posPart_nonneg _)
  apply False.elim
  apply u
  apply support_hasFiniteValue_of_bound em μ e.compl nul (h.nonnegative D i)
  intro x hx
  apply h.monotone em _ _ (d.nonnegative _ _)
  rcases cut_le_total_of_em em R (d.dist y x) with a|a
  · exact (r ⟨x,hx,a⟩).elim
  exact (d.triangle p y x).trans (join le_rfl (a.trans (le_posPart _)))

include em in
/-- Failure of the transfer for just one admissible loss gives one
probability with mass arbitrarily far out, simultaneously at every basepoint. -/
theorem probability {φ : C → C} (h : AdmissibleLoss φ) (a : ¬Annuli.Transfer d φ) :
    letI : MeasurableSpace X := cutBorelSpace d
    ∃ μ : CutMeasure X, μ.total=1 ∧ Escapes d μ := by
  letI : MeasurableSpace X := cutBorelSpace d
  rcases em (∃ μ : CutMeasure X, μ.total=1 ∧ Escapes d μ) with r|r
  · exact r
  apply False.elim
  apply a
  intro μ w _ p
  rcases em (FiniteAt μ d φ p) with k|k
  · exact k
  exact (r ⟨μ,w,infinite_objective em h k⟩).elim

include em in
theorem converse_probability (c : Annuli.Converse d) :
    letI : MeasurableSpace X := cutBorelSpace d
    ∃ μ : CutMeasure X, μ.total=1 ∧ Escapes d μ :=
  probability em (Annuli.admissible em integer_gaps)
    (fun t => Annuli.unbounded em integer_gaps (c _ (Annuli.admissible em integer_gaps) t))

/-- The indices can be arbitrary. Finiteness says that a list covers
each selected subset. No simultaneous lists or enumerations are selected. -/
def FiniteSelections {ι : Type u} (Z : ι → Type) :=
  ∃ S : ∀ i, Set (Z i), ∀ i, (S i).Nonempty ∧ ∃ L : List (Z i), ∀ y∈S i, y∈L

variable {ι : Type u} {Z : ι → Type} {F : ∀ i, Z i → Set X}

structure Sectors (d : DistanceData C X) (F : ∀ i, Z i → Set X) : Prop where
  small : ∀ i, Layered (Z i)
  measurable : letI : MeasurableSpace X := cutBorelSpace d
               ∀ i y, MeasurableSet (F i y)
  disjoint : ∀ i, Pairwise (fun y z => DisjointEvents (F i y) (F i z))
  covers : ∀ i, ∃ p R, ∀ x, R≤d.dist p x → ∃ y, x∈F i y

include em in
theorem Sectors.select (g : Sectors d F) :
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ μ : CutMeasure X, Escapes d μ → FiniteSelections Z := by
  letI : MeasurableSpace X := cutBorelSpace d
  intro μ e
  have pos (i : ι) : ∃ y, 0<μ.value _ (g.measurable i y) := by
    rcases em (∃ y, 0<μ.value _ (g.measurable i y)) with ok|no
    · exact ok
    have zero (y) : μ.value _ (g.measurable i y)=0 := by
      rcases em (μ.value _ (g.measurable i y)=0) with r|r
      · exact r
      exact (no ⟨y,lt_of_le_of_ne (μ.nonnegative _ _) (Ne.symm r)⟩).elim
    obtain ⟨S,s,j,k⟩ := null_layers em (g.small i) (g.measurable i) zero
    obtain ⟨p,R,h⟩ := g.covers i
    obtain ⟨x,t,l⟩ := e p R S s j
    obtain ⟨y,u⟩ := h x l
    exact (t (k y u)).elim
  exact ⟨fun i => {y | ∀ z, μ.value _ (g.measurable i z)≤μ.value _ (g.measurable i y)},
    fun i => heaviest em μ (g.measurable i) (g.disjoint i) (pos i)⟩

include em in
theorem Sectors.necessary (g : Sectors d F) (c : Annuli.Converse d) : FiniteSelections Z := by
  obtain ⟨μ,_,h⟩ := converse_probability em c
  exact g.select em μ h

include em in
theorem Sectors.bounded_laws (g : Sectors d F) (no : ¬FiniteSelections Z) :
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ μ : CutMeasure X, ∀ φ, AdmissibleLoss φ → ∀ x, FiniteAt μ d φ x := by
  letI : MeasurableSpace X := cutBorelSpace d
  intro μ φ h x
  rcases em (FiniteAt μ d φ x) with k|k
  · exact k
  exact (no (g.select em μ (infinite_objective em h k))).elim

theorem Sectors.obstruction (g : Sectors d F) (no : ¬FiniteSelections Z) :
    AdmissibleLoss (Annuli.ramp em integer_gaps) ∧
    ¬FiniteGrowthLoss (Annuli.ramp em integer_gaps) ∧
    Annuli.Transfer d (Annuli.ramp em integer_gaps) :=
  ⟨Annuli.admissible em integer_gaps,Annuli.unbounded em integer_gaps,
    fun μ _ _ => g.bounded_laws em no μ _ (Annuli.admissible em integer_gaps)⟩

end TailSelection
end PhiMeans.ChoiceFree.PHI1.Hausdorff
