module
public import PHI1Paper.TreeArms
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

/-- The extra leaves contribute eight units for each new unordered pair.
For three leaves the mass before normalization is twelve units. -/
def unitStep (k : ℕ) := natInverse (12+8*extra k)
theorem step_pos (k : ℕ) : 0<unitStep k :=
  natInverse_positive (by omega : 0<12+8*extra k)
theorem step_norm (k : ℕ) : (12+8*(extra k:C))*unitStep k=1 := by
  have t := natInverse_cancel (by omega : 0<12+8*extra k)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat] at t
  exact t

variable {k : ℕ} {u : C} {a b : Matrix C 3}

def atHeight (k : ℕ) (a : Matrix C 3) := pad (8*unitStep k) a k

theorem norm_mass (h : matSum a=24*unitStep k) : mass (atHeight k a)=1 := by
  have q : matSum (atHeight k a)=2 := by
    rw [atHeight,pad_sum,h]
    calc
      _ = 2*((12+8*(extra k:C))*unitStep k) := by ring
      _ = _ := by rw [step_norm,mul_one]
  rw [mass,q,inverse_two]

theorem padded_arm (h : Arm (unitStep k) a) : atHeight k a ∈ slice (3+k) := by
  have p := (step_pos k).le
  have r := small_le p
  exact ⟨(pad_box (r.1.trans (r.2.1.trans r.2.2)) (arm_box p h) k).1,norm_mass (arm_sum h)⟩

theorem padded_segment (h : Arm (unitStep k) a) {t : C} (pt : 0≤t) (ut : t≤1) :
    mix (atHeight k (O (unitStep k))) (atHeight k a) t ∈ slice (3+k) := by
  have p := (step_pos k).le
  have r := small_le p
  have q := (pad_box (r.1.trans (r.2.1.trans r.2.2)) (arm_mix p h t pt ut) k).1
  refine ⟨by rw [atHeight,atHeight,pad_mix]; exact q,?_⟩
  have e : matSum (O (unitStep k))=24*unitStep k := by rw [O,tri_sum];ring
  rw [mix_mass,norm_mass e,norm_mass (arm_sum h),sub_self,mul_zero,add_zero]

theorem padded_center (k : ℕ) : atHeight k (O (unitStep k)) ∈ slice (3+k) := by
  let a := A (unitStep k)
  have f := padded_segment (k:=k) (a:=a) (.inl rfl) le_rfl CutAtomCompletion.one_positive.le
  rw [show mix (atHeight k (O (unitStep k))) (atHeight k a) 0=atHeight k (O (unitStep k)) by
    funext i j;rw [mix,mul_zero,add_zero]] at f
  exact f

def Separated (x y : Matrix C 3) :=
  ∃ i j l : Fin 3, (i=0 ∧ j=1 ∧ l=2 ∨ i=0 ∧ j=2 ∧ l=1) ∧
    Straddles (gate i j l x) (gate i j l y)
theorem sep_AB (p : 0≤u) : Separated (A u) (B u) := by
  have v := (small_le p).2.1
  refine ⟨0,1,2,.inl ⟨rfl,rfl,rfl⟩,.inl ⟨?_,?_⟩⟩
  · exact sup_le (sub_nonpos.mpr v) (sub_nonpos.mpr v)
  exact (sub_nonneg.mpr v).trans le_sup_left
theorem sep_AD (p : 0≤u) : Separated (A u) (D u) := by
  have v := (small_le p).2.1
  refine ⟨0,1,2,.inl ⟨rfl,rfl,rfl⟩,.inl ⟨?_,?_⟩⟩
  · exact sup_le (sub_nonpos.mpr v) (sub_nonpos.mpr v)
  exact (sub_nonneg.mpr v).trans le_sup_right
theorem sep_BD (p : 0≤u) : Separated (B u) (D u) := by
  have v := (small_le p).2.1
  refine ⟨0,2,1,.inr ⟨rfl,rfl,rfl⟩,.inl ⟨?_,?_⟩⟩
  · exact sup_le (sub_nonpos.mpr v) (sub_nonpos.mpr v)
  exact (sub_nonneg.mpr v).trans le_sup_right

include em in
theorem meets_star {T : Set (Matrix C (3+k))} (sub : T ⊆ cone (3+k))
    (p : Separated a b) (h : Walk T (atHeight k a) (atHeight k b) l) :
    ∃ z ∈ T, tie 0 1 2 (trim z) ∧ distance (atHeight k a) z + distance z (atHeight k b)≤l := by
  obtain ⟨i,j,m,q,v⟩ := p
  have u : Straddles (gate (leaf i k) (leaf j k) (leaf m k) (atHeight k a))
      (gate (leaf i k) (leaf j k) (leaf m k) (atHeight k b)) := by
    change Straddles (gate i j m (trim (atHeight k a))) (gate i j m (trim (atHeight k b)))
    rw [atHeight,atHeight,trim_pad,trim_pad]
    exact v
  obtain ⟨z,t,g,d⟩ := bottleneck em _ _ _ sub h u
  refine ⟨z,t,?_,d⟩
  change tie i j m (trim z) at g
  rcases q with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact g
  exact ⟨g.1.symm,g.1.symm.trans (g.2.trans ((trim_ultra (sub t)).2.1 2 1))⟩

theorem star_lower {z : Matrix C (3+k)} (p : Ultra z) (t : tie 0 1 2 (trim z))
    (h : Arm (unitStep k) a) :
    distance (atHeight k a) (atHeight k (O (unitStep k)))≤distance (atHeight k a) z := by
  apply BracketedReal.le_of_cutMul_self_le_cutMul_self (distance_nonnegative _ _)
  rw [distance_squared,distance_squared]
  apply le_trans _ (trim_bound _ _)
  rw [atHeight,atHeight,pad_chord,arm_center h,trim_pad,tie_eq (trim_ultra p) t,arm_sq h]
  have r := nat_cut_nonnegative 3
  rw [Nat.cast_ofNat] at r
  exact le_add_of_nonneg_right (mul_nonneg r (BracketedReal.cutMul_self_nonneg _))

end PHI1Paper.Tripod
