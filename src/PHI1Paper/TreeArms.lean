module
public import PHI1Paper.TreePadding
@[expose] public section

namespace PHI1Paper.Tripod
open PhiMeans.ChoiceFree PHI1ACFree MaskAlgebra ClusterHeights
open ProperTreeCoordinates TreeRayPoints TreeRayCoordinateBridge NormalizedCompletion SourceCentering
open TreeSourceCompactness SourceMetric SourceConeMetric SourceEuclidean FiniteCutContinuity FiniteCoordinateCompactness
open PHI1ACFree.CompactAnalysis
open BracketedReal (cutDistanceData)
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 2300000
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
private local instance : IsOrderedRing C := CutScalars.orderedRing
private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
variable (em : ∀ P : Prop, P ∨ ¬P)
variable {n : ℕ} {S : Set (Matrix C n)} {x y z : Matrix C n} {l m : C}

def three (a b c : C) : Matrix C 3 := ![![0,a,b],![a,0,c],![b,c,0]]
theorem cases3 (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by omega
theorem tri_box {a b c H : C} (pa : 0≤a) (pb : 0≤b) (pc : 0≤c)
    (ua : a≤H) (ub : b≤H) (uc : c≤H) (x : a≤b ∨ a≤c) (y : b≤a ∨ b≤c)
    (z : c≤a ∨ c≤b) : box H (three a b c) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro i;rcases cases3 i with rfl|rfl|rfl <;> rfl
  · intro i j
    rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;> rfl
  · intro i j
    rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
      first | exact le_rfl | exact pa | exact pb | exact pc
  · intro i j k
    rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
      rcases cases3 k with rfl|rfl|rfl <;>
        first | exact .inl le_rfl | exact .inr le_rfl | exact .inl pa | exact .inl pb |
          exact .inl pc | exact x | exact y | exact z | exact Or.symm x | exact Or.symm y | exact Or.symm z
  intro i j
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
    first | exact pa.trans ua | exact ua | exact ub | exact uc

theorem tri_sum (a b c : C) : matSum (three a b c)=2*(a+b+c) := by
  change (0+(a+(b+0)))+((a+(0+(c+0)))+((b+(c+(0+0)))+0))=_
  ring

theorem tri_sq (a b c t : C) :
    squaredDistance (three a b c) (three t t t)=(a-t)^2+(b-t)^2+(c-t)^2 := by
  have q : (fun i j => (three a b c i j-three t t t i j)*(three a b c i j-three t t t i j))=
      three ((a-t)^2) ((b-t)^2) ((c-t)^2) := by
    funext i j
    have d : ((0:C)-0)*(0-0)=0 := by ring
    rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
      first | exact d | exact (pow_two (a-t)).symm | exact (pow_two (b-t)).symm | exact (pow_two (c-t)).symm
  unfold squaredDistance matDot
  rw [q,tri_sum,←mul_assoc,inverse_two,one_mul]

theorem tie_eq {d : Matrix C 3} (p : Ultra d) (q : tie 0 1 2 d) :
    d=three (d 0 1) (d 0 1) (d 0 1) := by
  funext i j
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
    first | exact p.1 _ | rfl | exact q.1.symm | exact q.2.symm | exact p.2.1 1 0 |
      exact (p.2.1 2 0).trans q.1.symm | exact (p.2.1 2 1).trans q.2.symm

def A (u : C) := three (2*u) (5*u) (5*u)
def B (u : C) := three (5*u) (2*u) (5*u)
def D (u : C) := three (5*u) (5*u) (2*u)
def O (u : C) := three (4*u) (4*u) (4*u)
def Arm (u : C) (x : Matrix C 3) := x=A u ∨ x=B u ∨ x=D u
variable {u : C} {a : Matrix C 3}
theorem small_le (h : 0≤u) : 0≤2*u ∧ 2*u≤5*u ∧ 5*u≤8*u := by
  have t := add_nonneg h (add_nonneg h h)
  exact ⟨(add_nonneg h h).trans_eq (by ring),sub_nonneg.mp (t.trans_eq (by ring)),
    sub_nonneg.mp (t.trans_eq (by ring))⟩

theorem arm_box (p : 0≤u) (h : Arm u a) : box (8*u) a := by
  obtain ⟨f,g,j⟩ := small_le p
  have b := f.trans g
  rcases h with rfl|rfl|rfl
  · exact tri_box f b b (g.trans j) j j (.inl g) (.inr le_rfl) (.inr le_rfl)
  · exact tri_box b f b j (g.trans j) j (.inr le_rfl) (.inl g) (.inl le_rfl)
  exact tri_box b b f j j (g.trans j) (.inl le_rfl) (.inl le_rfl) (.inl g)

theorem arm_mix (p : 0≤u) (h : Arm u a) (t : C) (pt : 0≤t) (ut : t≤1) :
    box (8*u) (mix (O u) a t) := by
  have r : 0≤4*u := (add_nonneg (small_le p).1 (small_le p).1).trans_eq (by ring)
  have f : O u=equi (4*u) := by
    funext i j
    rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;> rfl
  have b := arm_box p h
  rw [f]
  refine ⟨mix_star r pt ut b.1,?_⟩
  intro i j
  have k : equi (4*u) i j ≤ 8*u := by
    have m : 4*u≤8*u := sub_nonneg.mp (r.trans_eq (by ring))
    unfold equi; split <;> first | exact m | exact r.trans m
  have d := add_le_add (mul_le_mul_of_nonneg_right k (sub_nonneg.mpr ut))
    (mul_le_mul_of_nonneg_right (b.2 i j) pt)
  rw [mix]
  exact (le_of_eq (by ring)).trans (d.trans_eq (by ring))

theorem arm_sum (h : Arm u a) : matSum a=24*u := by
  rcases h with rfl|rfl|rfl <;> simp only [A,B,D,tri_sum] <;> ring

theorem arm_sq (h : Arm u a) (t : C) :
    squaredDistance a (three t t t)=6*(u*u)+3*((4*u-t)*(4*u-t)) := by
  rcases h with rfl|rfl|rfl <;> simp only [A,B,D,tri_sq] <;> ring

theorem arm_center (h : Arm u a) : squaredDistance a (O u)=6*(u*u) := by
  rw [O,arm_sq h];ring

end PHI1Paper.Tripod
