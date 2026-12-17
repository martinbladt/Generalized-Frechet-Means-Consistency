module
public import PHI1Paper.LocalBallBounds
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

variable [MeasurableSpace X] (V : BorelBounds X)

include em in
theorem finite_ball_bound (borel : CutBorelMeasurable d)
    {K : Set X} {r : Q} {u : C} (pu : 0≤u)
    (bound : ∀ x∈K, ∀ h : MeasurableSet {z | d.dist x z≤ofBase r}, AtMost (V.mass _ h) u)
    (U : List (Set X)) (cell : Cells d (ofBase r) U) {E : Set X}
    (m : MeasurableSet E) (sub : E ⊆ K) (cov : Covers E U) :
    AtMost (V.mass E m) ((U.length:C)*u) := by
  induction U generalizing E with
  | nil =>
    have e : E = ∅ := by
      apply Set.ext
      intro x
      exact ⟨fun hx => by obtain ⟨W,h,_⟩ := cov x hx; exact (List.not_mem_nil h).elim,fun h => h.elim⟩
    subst E
    rw [List.length_nil,Nat.cast_zero,zero_mul]
    exact ⟨0,V.empty,le_rfl,le_rfl⟩
  | cons W U ih =>
    have tail : Cells d (ofBase r) U := fun A h => cell A (List.mem_cons_of_mem _ h)
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul]
    rcases em (∃ x∈E, x∈W) with yes|no
    · obtain ⟨x,hx,xw⟩ := yes
      let F := {y | d.dist x y≤ofBase r}
      have mb : MeasurableSet F := measurableSet_cutClosedBall_of_borel d em borel x r
      have mt : MeasurableSet (E ∩ Fᶜ) := inter_event em m mb.compl
      have ct : Covers (E ∩ Fᶜ) U := by
        intro y hy
        obtain ⟨A,h,ya⟩ := cov y hy.1
        rcases List.mem_cons.mp h with e|h
        · subst A
          exact (hy.2 (cell W List.mem_cons_self x xw y ya)).elim
        exact ⟨A,h,ya⟩
      have l : E ⊆ (E ∩ Fᶜ) ∪ F :=
        fun y h => (em (y∈F)).elim Or.inr (fun a => .inl ⟨h,a⟩)
      exact V.two m mt mb l (ih tail mt (fun _ a => sub a.1) ct) (bound x (sub hx) mb)
    · apply AtMost.increase _ (le_add_of_nonneg_right pu)
      apply ih tail m sub
      intro x hx
      obtain ⟨A,h,xa⟩ := cov x hx
      rcases List.mem_cons.mp h with e|h
      · subst A
        exact (no ⟨x,hx,xa⟩).elim
      exact ⟨A,h,xa⟩

include em in
theorem named_volume_zero (borel : CutBorelMeasurable d)
    (growth : LocalBallGrowth d V n)
    {K : Set X} (compact : HasFiniteCutOpenSubcovers.{0,0} d K)
    {E : Set X} (m : MeasurableSet E) (sub : E ⊆ K) (D : ℕ → Set X)
    (small : ∀ c : C, 0≤c → ∀ δ b : C, 0<δ → 0<b → NamedBudget d n c E D δ b) :
    V.mass E m=some 0 := by
  obtain ⟨t,L,pt,pl,g⟩ := compact_ball_growth V growth compact
  apply atMost_zero em
  intro b hb
  obtain ⟨r,l,p,g',a,h,k⟩ := small _ pl.le _ b (positive_gap pt) hb
  have r0 : 0≤r := ofBase_le_iff.mp p
  have rt : r≤t := ofBase_le_iff.mp g'
  have w := finite_ball_bound em V borel (r:=r) (mul_nonneg pl.le (power_bound p le_rfl n).1)
    (fun x hx => g x hx r r0 rt) (l.map D) a m sub h
  rw [List.length_map] at w
  exact w.increase k

include em in
theorem bisector_local_volume (borel : CutBorelMeasurable d)
    (a : NormalAtlas d n) (length : LengthConverse.Intrinsic d)
    (growth : LocalBallGrowth d V n) (ne : p≠q) :
    ∃ m : MeasurableSet (bisector d p q), V.mass _ m=some 0 := by
  obtain ⟨f,h,_⟩ := a p
  have proper := proper_of_atlas em a length
  have opp := opposites_of_atlas em a
  have rad := h.radial em opp proper length
  have nb := nonbranching_of_local em proper (divide_chord em proper length) opp
  let R (i : ℕ) : C := ofBase ((i+1 : ℕ) : Q)
  have pr (i : ℕ) : 0≤R i := ofBase_le_iff.mpr (constructiveRational_natCast_nonnegative _)
  let A i := boundedBisector d p q (R i)
  have m (i : ℕ) : MeasurableSet (A i) :=
    inter_event em (measurableSet_cutIntegerClosedBall_of_borel d em borel p i)
      (bisector_measurable em borel p q)
  have zero (i : ℕ) : V.mass (A i) (m i)=some 0 := by
    refine named_volume_zero em V borel growth (proper p _ (pr i)) (m i)
      (fun _ hx => hx.1) (bisectorCell d p q f (R i)) ?_
    exact fun _ hc _ _ u v => bounded_named_grid em hc nb rad ne (R i) (pr i) u v
  have eq : bisector d p q=⋃ i, A i := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      have t : x∈⋃ i, cutIntegerClosedBall d p i := by
        rw [iUnion_cutIntegerClosedBall]
        exact trivial
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp t
      exact Set.mem_iUnion.mpr ⟨i,hi,hx⟩
    intro hx
    obtain ⟨_,_,u⟩ := Set.mem_iUnion.mp hx
    exact u
  rw [eq]
  exact ⟨_,V.null A m zero⟩


end PhiMeans.ChoiceFree.PHI1.Hausdorff
