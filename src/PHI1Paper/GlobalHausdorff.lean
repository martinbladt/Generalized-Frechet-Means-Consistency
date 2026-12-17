module
public import PHI1Paper.SuppliedVolume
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

variable {n : ℕ} {p : X} {c : C}
section
variable [MeasurableSpace X] (H : Supplied d n c)

theorem mass_zero {A : Set X} (m : MeasurableSet A) (h : ¬below (H.mass A) 0) :
    H.mass A=some 0 := by
  cases t : H.mass A with
  | none => rw [t] at h;exact (h trivial).elim
  | some a =>
    rw [t] at h
    apply congrArg some
    apply BracketedReal.le_antisymm _ (H.positive A m a t)
    apply CutScalars.nonpos_of_no_positive_lower
    rintro ⟨r,j,k⟩
    exact h (a.downward j.le k)

theorem null_disjoint (A : ℕ → Set X) (m : ∀ i, MeasurableSet (A i))
    (l : Pairwise (fun i j => DisjointEvents (A i) (A j)))
    (e : ∀ i, H.mass (A i)=some 0) : H.mass (⋃ i, A i)=some 0 := by
  apply mass_zero H (MeasurableSpace.measurableSet_iUnion _ A m)
  intro k
  obtain ⟨i,t⟩ := (H.additive A l m (fun _ => 0) e 0).mp k
  have g : partialSum (fun _ => (0:C)) i=0 := by
    clear t
    induction i with
    | zero => rfl
    | succ i ih => rw [partialSum,ih,_root_.add_zero]
  rw [g] at t
  exact lt_irrefl (0:Q) t

def previous (A : ℕ → Set X) : ℕ → Set X
  | 0 => ∅
  | i+1 => A i

include em in
theorem shells (A : ℕ → Set X) (h : ∀ ⦃i j⦄, i≤j → A i ⊆ A j) (m : ∀ i, MeasurableSet (A i)) :
    let B := fun i => A i \ previous A i
    (∀ i, MeasurableSet (B i)) ∧ Pairwise (fun i j => DisjointEvents (B i) (B j)) ∧
      (⋃ i, B i)=⋃ i, A i := by
  let B := fun i => A i \ previous A i
  have early {i j : ℕ} (a : i<j) (x : X) (v : x∈B i) (w : x∈B j) : False := by
    cases j with
    | zero => exact (Nat.not_lt_zero i a).elim
    | succ j => exact w.2 (h (Nat.le_of_lt_succ a) v.1)
  refine ⟨?_,?_,?_⟩
  · intro i
    have q : MeasurableSet (previous A i) := by
      cases i with
      | zero => exact MeasurableSet.empty
      | succ j => exact m j
    exact measurableSet_diff_of_stable q (m i)
      (fun x t => (em (x∈A i)).elim id (fun e => (t e).elim))
  · intro i j n x v w
    rcases Nat.lt_or_gt_of_ne n with a|a
    · exact early a x v w
    exact early a x w v
  apply Set.ext
  intro x
  constructor
  · intro t
    obtain ⟨i,g⟩ := Set.mem_iUnion.mp t
    exact Set.mem_iUnion.mpr ⟨i,g.1⟩
  intro t
  obtain ⟨i,g⟩ := Set.mem_iUnion.mp t
  induction i with
  | zero => exact Set.mem_iUnion.mpr ⟨0,g,fun h => h.elim⟩
  | succ i ih =>
    rcases em (x∈A i) with a|a
    · exact ih a
    exact Set.mem_iUnion.mpr ⟨i+1,g,a⟩

include em in
theorem global_null (borel : CutBorelMeasurable d) (w : FiniteWindows H p)
    {A : Set X} (h : (H.volume em w).Null A) : H.mass A=some 0 := by
  obtain ⟨m,e⟩ := h
  let D := cutIntegerClosedBall d p
  let B := fun i => D i \ previous D i
  obtain ⟨b,t,u⟩ := shells em D (cutIntegerClosedBall_monotone d p)
    (measurableSet_cutIntegerClosedBall_of_borel d em borel p)
  have ex : A=⋃ i, A ∩ B i := by
    apply Set.ext
    intro x
    constructor
    · intro a
      have g : x∈⋃ i, B i := by rw [u,iUnion_cutIntegerClosedBall];exact trivial
      obtain ⟨i,k⟩ := Set.mem_iUnion.mp g
      exact Set.mem_iUnion.mpr ⟨i,a,k⟩
    intro j
    obtain ⟨i,k,_⟩ := Set.mem_iUnion.mp j
    exact k
  rw [ex]
  apply null_disjoint H (fun i => A ∩ B i) (fun i => inter_event em m (b i))
    (fun i j l x a c => t l x a.2 c.2)
  intro i
  have wk : B i ∈ cutMetricWindowSets d p :=
    ⟨b i,ofBase ((i+1:ℕ):Q),ofBase_le_iff.mpr (constructiveRational_natCast_nonnegative _),
      fun x g => (d.symmetric _ _).trans_le g.1⟩
  exact (read_window em H w _ wk A m).trans (congrArg some (e _ wk))
end

include em in
theorem global_bisector [MeasurableSpace X] [MeasurableSpace (Tangent n)]
    {f : Tangent n → X} {q : X}
    (proper : BallCompact d) (length : LengthConverse.Intrinsic d)
    (opp : LocalOpposites d) (normal : NormalData d p f)
    (borel : CutBorelMeasurable d) (tBorel : CutBorelMeasurable (euclid n))
    (H : Supplied d n c) (V : Volume (euclid n) 0 n c) (ne : p≠q) :
    MeasurableSet (bisector d p q) ∧ H.mass (bisector d p q)=some 0 := by
  have rad := normal.radial em opp proper length
  have nb := nonbranching_of_local em proper (divide_chord em proper length) opp
  have w := finite_from_tangent em H tBorel V rad
  exact ⟨bisector_measurable em borel p q,global_null em H borel w
    (bisector_null em borel tBorel (H.volume em w) V nb rad ne)⟩

include em in
theorem symm_supplied [MeasurableSpace (Tangent n)] {f : Tangent n → X}
    (proper : BallCompact d) (length : LengthConverse.Intrinsic d) (opp : LocalOpposites d)
    (normal : NormalData d p f) (sy : LocalReflections d)
    (tBorel : CutBorelMeasurable (euclid n)) (V : Volume (euclid n) 0 n c) :
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ (H : Supplied d n c) (μ : CutMeasure X) (ρ φ : C → C),
    HasPositiveLowerBound μ.total →
    (∀ t, 0≤t → 0≤ρ t) → (∀ t, 0≤t → 0≤φ t) →
    StrictAntiOn ρ (metricDistanceInterval d) → StrictMonoOn φ (Ici 0) →
    HasCoherentWindowDensity μ (H.volume em (finite_from_tangent em H tBorel V
      (normal.radial em opp proper length))).windows (fun x => ρ (d.dist p x)) →
    (∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) →
    radialMinimizers μ d φ = {p} := by
  letI : MeasurableSpace X := cutBorelSpace d
  intro H
  exact symm_local em d p proper length opp sy n c
    (H.volume em (finite_from_tangent em H tBorel V (normal.radial em opp proper length)))

end PhiMeans.ChoiceFree.PHI1.Hausdorff

