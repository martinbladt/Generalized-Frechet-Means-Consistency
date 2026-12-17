module
public import PHI1Paper.ContractionSites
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

/- A compact second coordinate gives a simultaneous cluster point.
Only finite subcovers are used, so no sequence of lifts is required. -/
include em in
theorem cluster_pair {K : Set X} (c : HasFiniteCutOpenSubcovers.{0,0} d K)
    (P : X → X → Prop) (sub : ∀ a b, P a b → b∈K)
    (h : Near d {w | ∃ y, P w y} z) :
    ∃ x∈K, ∀ r : Q, 0<r → ∃ w y, P w y ∧ d.dist z w≤ofBase r ∧ d.dist x y≤ofBase r := by
  let good := fun x => ∀ r : Q, 0<r → ∃ w y, P w y ∧ d.dist z w≤ofBase r ∧ d.dist x y≤ofBase r
  rcases em (∃ x∈K, good x) with t|t
  · exact t
  let I := {a : X × Q // 0<a.2 ∧ ¬∃ w y, P w y ∧ d.dist z w≤ofBase a.2 ∧ d.dist a.1 y≤ofBase a.2}
  let U := fun i : I => cutRationalOpenBall d i.val.1 i.val.2
  have cov : ∀ x∈K, ∃ i, x∈U i := by
    intro x u
    rcases em (∃ i, x∈U i) with b|b
    · exact b
    apply False.elim
    apply t
    refine ⟨x,u,?_⟩
    intro r pr
    exact (em _).elim id (fun e => (b ⟨⟨(x,r),pr,e⟩,0,pr,((d.eq_zero_iff x x).mpr rfl).le⟩).elim)
  obtain ⟨J,g⟩ := c I U (fun _ => isCutOpenIn_cutRationalOpenBall _ _ _ _) cov
  obtain ⟨r,pr,b⟩ := exists_positive_rational_lowerBound_of_list (fun i : I => i.val.2)
    (fun i => i.property.1) J
  obtain ⟨w,⟨y,e⟩,l⟩ := h r pr
  obtain ⟨i,m,a,k,f⟩ := g y (sub _ _ e)
  exact (i.property.2 ⟨w,y,e,l.trans (ofBase_le_iff.mpr (b i m)),f.trans (ofBase_le_iff.mpr k.le)⟩).elim

include em in
theorem closed_site (proper : BallCompact d) (pr : 0≤R) {k : C} (pk : 0<k) :
    ClosedMesh d {z | ∃ x, Site d p q R k z x} := by
  intro z a
  have comp : HasFiniteCutOpenSubcovers.{0,0} d (boundedBisector d p q R) :=
    compact_filter em (proper p _ pr) ((distance_scalar d p).closed em (distance_scalar d q))
  obtain ⟨x,hx,g⟩ := cluster_pair em comp (Site d p q R k) (fun _ _ h => h.1) a
  refine ⟨x,hx,BracketedReal.le_antisymm (d.triangle p z x) ?_,BracketedReal.le_antisymm ?_ ?_⟩
  · have o := CutAtomCompletion.one_positive
    apply close_le em (add_pos (add_pos o o) (add_pos o o))
    intro r u
    obtain ⟨w,y,h,m,n⟩ := g r u
    have e := (d.triangle p w z).trans (BracketedReal.add_le_add le_rfl ((d.symmetric _ _).trans_le m))
    have f := (d.triangle z w x).trans (BracketedReal.add_le_add m
      ((d.triangle w y x).trans (BracketedReal.add_le_add le_rfl ((d.symmetric _ _).trans_le n))))
    calc
      _ ≤ _ := BracketedReal.add_le_add e f
      _ = d.dist p y+(ofBase r+ofBase r+ofBase r) := by rw [show d.dist p y=_ from h.2.1];ring
      _ ≤ d.dist p x+ofBase r+(ofBase r+ofBase r+ofBase r) :=
        BracketedReal.add_le_add ((d.triangle p x y).trans (BracketedReal.add_le_add le_rfl n)) le_rfl
      _ = _ := by ring
  · apply close_le em (add_pos pk CutAtomCompletion.one_positive)
    intro r u
    obtain ⟨w,y,h,m,n⟩ := g r u
    calc
      _ ≤ d.dist p y+ofBase r :=
        (d.triangle p y x).trans (BracketedReal.add_le_add le_rfl ((d.symmetric _ _).trans_le n))
      _ ≤ k*(d.dist p z+ofBase r)+ofBase r := by
        rw [h.2.2]
        exact BracketedReal.add_le_add (mul_le_mul_of_nonneg_left
          ((d.triangle p z w).trans (BracketedReal.add_le_add le_rfl m)) pk.le) le_rfl
      _ = _ := by ring
  apply close_le em (add_pos pk CutAtomCompletion.one_positive)
  intro r u
  obtain ⟨w,y,h,m,n⟩ := g r u
  calc
    _ ≤ k*(d.dist p w+ofBase r) :=
      mul_le_mul_of_nonneg_left ((d.triangle p w z).trans
        (BracketedReal.add_le_add le_rfl ((d.symmetric _ _).trans_le m))) pk.le
    _ = d.dist p y+k*ofBase r := by rw [h.2.2,mul_add]
    _ ≤ d.dist p x+ofBase r+k*ofBase r :=
      BracketedReal.add_le_add ((d.triangle p x y).trans (BracketedReal.add_le_add le_rfl n)) le_rfl
    _ = _ := by ring

include em in
theorem pull_closed {A : Set X} (h : ClosedMesh d A) {f : Tangent n → X} (pL : 0<L)
    (lip : LipBall d f R L) : ClosedMesh (euclid n) {v | norm v≤R ∧ f v∈A} := by
  intro v t
  have m : norm v≤R := by
    apply close_le em CutAtomCompletion.one_positive
    intro r a
    obtain ⟨w,⟨u,_⟩,g⟩ := t r a
    rw [one_mul,←rad_eq,_root_.add_comm R]
    exact ((euclid n).triangle v w 0).trans (BracketedReal.add_le_add g ((rad_eq w).trans_le u))
  refine ⟨m,h _ ?_⟩
  intro r a
  obtain ⟨b,j,l⟩ := divide_pos em pL (positive_gap a)
  obtain ⟨u,i,g⟩ := CutScalars.positive_lower_of_pos em j
  obtain ⟨w,⟨p,q'⟩,e⟩ := t u i
  exact ⟨_,q',(lip v m w p).trans ((mul_le_mul_of_nonneg_left
    (e.trans (ofBase_le_of_lower g)) pL.le).trans_eq l)⟩

end LocalFlow

end PhiMeans.ChoiceFree.PHI1.Hausdorff
