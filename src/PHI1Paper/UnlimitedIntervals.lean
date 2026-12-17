module
public import PHI1Paper.MetricSegments
public import PHI1Paper.NormalRay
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

/-- There is a minimizing extension out to radius R or beyond. -/
def Reaches (d : DistanceData C X) (p : X) (R : C) (x : X) :=
  ∃ y, R≤d.dist p y ∧ Between d p x y

def Unlimited (d : DistanceData C X) (p x : X) := ∀ R : C, 0<R → Reaches d p R x

theorem inherited (e : Between d p x y) (a : Unlimited d p y) : Unlimited d p x := by
  intro t pt
  obtain ⟨z,l,b⟩ := a t pt
  exact ⟨z,l,precedes_trans e b⟩

include em in
theorem reaches_closed (proper : BallCompact d) (div : Divisible d)
    (hu : ∀ R, ∃ y, R≤d.dist p y) {R : C} (pr : 0<R) :
    StaysClosed d (Reaches d p R) := by
  intro x no
  have sm : d.dist p x<R := by
    have ne : ¬R≤d.dist p x := fun v => no ⟨x,v,precedes_self _ _ _⟩
    exact lt_of_le_of_ne (CutScalars.le_of_not_reverse_le ne) (fun u => ne u.ge)
  obtain ⟨b,v⟩ := hu R
  obtain ⟨w,e,_⟩ := div p b R pr.le v
  obtain ⟨y,_,r,m⟩ := minimize em (proper p _ pr.le)
    ((distance_scalar d p).closed em (Scalar.const d R)) (distance_scalar d x) ⟨w,e.le,e⟩
  have lt : R<d.dist p x+d.dist x y :=
    lt_of_le_of_ne (r.ge.trans (d.triangle p x y)) (fun h => no ⟨y,r.ge,r.trans h⟩)
  have f := ((fixed (localAt x d.dist) R).sub (distance_scalar d p x)).pos em (sub_pos.mpr sm)
  have l : R+(d.dist x x+d.dist x x)<d.dist p x+d.dist x y := by
    rw [(d.eq_zero_iff _ _).mpr rfl,_root_.add_zero,_root_.add_zero];exact lt
  have g := ((fixed (localAt x d.dist) (d.dist p x+d.dist x y)).sub
    ((fixed _ R).add ((distance_scalar d x x).add (distance_scalar d x x)))).pos em (sub_pos.mpr l)
  apply (localAt x d.dist).imp ((localAt x d.dist).both f g)
  rintro a ⟨sa,la⟩ ⟨c,cr,t⟩
  obtain ⟨z,u,_,j⟩ := interpolate div t (sub_pos.mp sa).le cr
  have j' := m z j.le j
  have b1 := d.triangle p a x
  rw [d.symmetric a x] at b1
  have b2 := (j').trans (d.triangle x a z)
  have zz : d.dist p a+d.dist a z=R := (show d.dist p z=_ from u).symm.trans j
  apply not_le_of_gt (sub_pos.mp la)
  calc
    _ ≤ d.dist p a+d.dist x a+(d.dist x a+d.dist a z) := BracketedReal.add_le_add b1 b2
    _ = _ := by rw [←zz];ring

include em in
theorem unlimited_closed (proper : BallCompact d) (div : Divisible d)
    (hu : ∀ R, ∃ y, R≤d.dist p y) : StaysClosed d (Unlimited d p) := by
  intro x no
  have fail : ∃ R, 0<R ∧ ¬Reaches d p R x := by
    rcases em (∃ R, 0<R ∧ ¬Reaches d p R x) with t|t
    · exact t
    exact (no (fun R h => (em _).elim id (fun v => (t ⟨R,h,v⟩).elim))).elim
  obtain ⟨R,pr,g⟩ := fail
  exact (localAt x d.dist).imp (reaches_closed em proper div hu pr x g)
    (fun _ q h => q (h R pr))

include em in
theorem unlimited_next (proper : BallCompact d) (div : Divisible d)
    (hu : ∀ R, ∃ y, R≤d.dist p y) (u : Unlimited d p x) (v : d.dist p x≤t) :
    ∃ z, Unlimited d p z ∧ Between d p x z ∧ d.dist p z=t := by
  let K := {z | d.dist p z≤t ∧ d.dist p z=t ∧ Between d p x z}
  have closed := ((distance_scalar d p).closed em (Scalar.const d t)).both em
    ((distance_scalar d p).closed em ((Scalar.const d (d.dist p x)).plus (distance_scalar d x)))
  have ht := (d.nonnegative p x).trans v
  have k : HasFiniteCutOpenSubcovers.{0,0} d K := compact_filter em (proper p t ht) closed
  rcases em (∃ z, Unlimited d p z ∧ Between d p x z ∧ d.dist p z=t) with ok|no
  · exact ok
  let I := {r : C // 0<r}
  let A (i : I) := {z | ¬Reaches d p i.val z}
  have cov : ∀ z∈K, ∃ i, z∈A i := by
    intro z f
    rcases em (∃ i, z∈A i) with h|h
    · exact h
    exact (no ⟨z,fun r h' => (em _).elim id (fun b => (h ⟨⟨r,h'⟩,b⟩).elim), f.2.2,f.2.1⟩).elim
  have op : ∀ i, IsCutOpenIn d K (A i) := by
    intro i a _ b
    obtain ⟨r,pr,g⟩ := reaches_closed em proper div hu i.property a b
    exact ⟨r,pr,fun _ _ l => g _ l⟩
  obtain ⟨J,g⟩ := k I A op cov
  obtain ⟨R,pR,b⟩ := finite_upper (fun i : I => i.val) (fun i => i.property) J
  obtain ⟨y,l,m⟩ := u (t+R) (add_pos_of_nonneg_of_pos ht pR)
  obtain ⟨z,s,a,e⟩ := interpolate div m v ((le_add_of_nonneg_right pR.le).trans l)
  obtain ⟨i,f,n⟩ := g z ⟨e.le,e,s⟩
  exact (n ⟨y,(b i f).trans ((le_add_of_nonneg_left ht).trans l),a⟩).elim

include em in
theorem unbounded_family (proper : BallCompact d) (div : Divisible d)
    (hu : ∀ R, ∃ y, R≤d.dist p y) : Family d p univ {x | Unlimited d p x} := by
  refine ⟨?_,unlimited_closed em proper div hu,?_,?_⟩
  · intro R _
    obtain ⟨x,a⟩ := hu R
    exact ⟨x,a,starts _ _ _⟩
  · intro x y t _ b k f g
    obtain ⟨z,m,n,w⟩ := interpolate div k f g
    exact ⟨z,inherited n b,m,n,w⟩
  exact fun h _ j => unlimited_next em proper div hu h j

end Track

end PhiMeans.ChoiceFree.PHI1.Hausdorff
