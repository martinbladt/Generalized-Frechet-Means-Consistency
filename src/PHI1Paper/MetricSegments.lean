module
public import PHI1Paper.CanonicalTracks
public import PHI1Paper.MeanFunction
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

/-- Parametrization by distance using only the graph of a function. -/
def graphAt (d : DistanceData C X) (p : X) (U : ℕ → Set X) (K : Set X)
    (r : C) (x : X) := x∈pathSet d p U K ∧ d.dist p x=r

include em in
theorem Family.speed (h : Family d p T K) (basis : Basis d U) (proper : BallCompact d)
    {r s : C} (rs : r≤s) (a : graphAt d p U K r x) (b : graphAt d p U K s y) :
    d.dist x y=s-r := by
  have t := orient (h.ordered em basis proper a.1 b.1) (a.2.le.trans (rs.trans b.2.ge))
  rw [precedes_distance t,a.2,b.2]


/-- Totalize a uniquely specified graph at inadmissible times by returning p. -/
def total (P : C → X → Prop) (p : X) (t : C) (x : X) :=
  ((∃! y, P t y) → P t x) ∧ (¬(∃! y, P t y) → x=p)

include em in
theorem total_one (P : C → X → Prop) (p : X) (t : C) : ∃! x, total P p t x := by
  rcases em (∃! y, P t y) with h|h
  · obtain ⟨x,a,b⟩ := h
    exact ⟨x,⟨fun _ => a,fun no => (no ⟨x,a,b⟩).elim⟩,fun y g => b y (g.1 ⟨x,a,b⟩)⟩
  exact ⟨p,⟨fun u => (h u).elim,fun _ => rfl⟩,fun y g => g.2 h⟩

include em in
theorem actual (hx : HasDescriptions X) (P : C → X → Prop) (p : X) :
    ∃ γ : C → X, ∀ t, (∃! x, P t x) → P t (γ t) := by
  obtain ⟨f,g⟩ := hx
  exact ⟨fun t => f _ (total_one em P p t),fun t h => (g _ (total_one em P p t)).1 h⟩

/-- A metric segment specified without choosing representatives in X. -/
structure SegmentGraph (d : DistanceData C X) (p y : X) (G : C → X → Prop) : Prop where
  unique : ∀ t, 0≤t → t≤1 → ∃! z, G t z
  initial : G 0 p
  terminal : G 1 y
  constantSpeed : ∀ {s t x z}, 0≤s → s≤t → t≤1 → G s x → G t z →
    d.dist x z=(t-s)*d.dist p y

include em in
theorem segment_graph (proper : BallCompact d) (length : LengthConverse.Intrinsic d)
    (basis : Basis d U) (p y : X) :
    ∃ G, SegmentGraph d p y G := by
  let K := {x | Between d p x y}
  let G := fun t : C => graphAt d p U K (t*d.dist p y)
  have f := interval em (divide_chord em proper length) p y
  have j := d.nonnegative p y
  have u (t : C) (b : 0≤t) (v : t≤1) : ∃! x, G t x :=
    f.unique_at em basis proper ((mul_le_mul_of_nonneg_right v j).trans_eq (one_mul _))
      (mul_nonneg b j)
  have o := CutAtomCompletion.one_positive.le
  refine ⟨G,u,?_,?_,?_⟩
  · obtain ⟨x,hx,_⟩ := u 0 le_rfl o
    have e := hx.2
    rw [zero_mul] at e
    exact ((d.eq_zero_iff p x).mp e).symm ▸ hx
  · obtain ⟨x,hx,_⟩ := u 1 o le_rfl
    have b : Between d p x y := hx.1 0
    have e := precedes_distance b
    rw [hx.2,one_mul,sub_self] at e
    exact (d.eq_zero_iff x y).mp e ▸ hx
  intro s t x z _ st _ a b
  rw [sub_mul]
  exact f.speed em basis proper (mul_le_mul_of_nonneg_right st j) a b

include em in
theorem joined (proper : BallCompact d) (length : LengthConverse.Intrinsic d)
    (basis : Basis d U) (hx : HasDescriptions X) : Joined d := by
  intro x y _
  obtain ⟨G,h⟩ := segment_graph em proper length basis x y
  obtain ⟨γ,hγ⟩ := actual em hx G x
  have g (t) (a : 0≤t) (b : t≤1) := hγ t (h.unique t a b)
  have o := CutAtomCompletion.one_positive.le
  have a := (h.unique _ le_rfl o).unique (g _ le_rfl o) h.initial
  have b := (h.unique _ o le_rfl).unique (g _ o le_rfl) h.terminal
  refine ⟨γ,?_,a,b⟩
  intro s t u v w
  rw [a,b]
  exact h.constantSpeed u v w (g _ u (v.trans w)) (g _ (u.trans v) w)

/-- Point symmetries acting on distance-parametrized minimizing segments.
This version is applicable even if the Lean carrier has no description operator. -/
def Reverses (d : DistanceData C X) :=
  ∀ z, ∃ R : X ≃ X, (∀ a b, d.dist (R a) (R b)=d.dist a b) ∧
    ∀ x y G, SegmentGraph d x y G → G cutHalf z →
      ∀ t u, 0≤t → t≤1 → G t u → G (1-t) (R u)

include em in
theorem swap (proper : BallCompact d) (length : LengthConverse.Intrinsic d)
    (basis : Basis d U) (sy : Reverses d) (p y : X) : Nonempty (CutMetricSwap d p y) := by
  obtain ⟨G,h⟩ := segment_graph em proper length basis p y
  have hp := (positive_gap (natReciprocal_pos 1)).le
  have hl : cutHalf≤1 := (le_add_of_nonneg_right hp).trans_eq cutHalf_add_self
  obtain ⟨z,hz,_⟩ := h.unique _ hp hl
  obtain ⟨R,i,r⟩ := sy z
  have o := CutAtomCompletion.one_positive.le
  have a := r _ _ _ h hz 0 p le_rfl o h.initial
  have b := r _ _ _ h hz 1 y o le_rfl h.terminal
  rw [sub_zero] at a
  rw [sub_self] at b
  exact ⟨⟨R,i,(h.unique _ o le_rfl).unique a h.terminal,
    (h.unique _ le_rfl o).unique b h.initial⟩⟩

include em in
theorem center_of_swaps (proper : BallCompact d) (z : X)
    (swap : ∀ y, y≠z → Nonempty (CutMetricSwap d z y)) (n : ℕ) (c : C) :
    CenterConclusion d z n c := by
  letI : MeasurableSpace X := cutBorelSpace d
  intro μ ρ φ mass hr hf dec inc law fin
  refine proper_reference em d z proper μ _ ρ φ mass (outer_increasing d n c) hr hf dec inc law ?_ fin
  intro y ne
  obtain ⟨R⟩ := swap y ne
  exact ⟨R,fun E _ => funext fun r => propext (lower_preserved d n c R.equiv R.isometry E r)⟩

include em in
theorem graph_center (proper : BallCompact d) (length : LengthConverse.Intrinsic d)
    (basis : Basis d U) (sy : Reverses d) (z : X) (n : ℕ) (c : C) :
    CenterConclusion d z n c :=
  center_of_swaps em proper z (fun y _ => swap em proper length basis sy z y) n c

include em in
theorem segment_center (proper : BallCompact d) (length : LengthConverse.Intrinsic d)
    (basis : Basis d U) (hx : HasDescriptions X) (sy : Symmetries d)
    (z : X) (n : ℕ) (c : C) : CenterConclusion d z n c :=
  center_of_swaps em proper z (has_swap (joined em proper length basis hx) sy z) n c

end Track

end PhiMeans.ChoiceFree.PHI1.Hausdorff
