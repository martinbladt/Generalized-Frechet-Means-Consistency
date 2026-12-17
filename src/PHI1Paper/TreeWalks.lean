module
public import PHI1Paper.TreeTopologicalEmbeddings
public import PHI1Paper.ScalarIntermediateValue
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

abbrev Ultra {n : ℕ} (x : Matrix C n) := TreeClusterGeometry.IsUltrametric x
def cone (n : ℕ) : Set (Matrix C n) := {x | Ultra x}
def slice (n : ℕ) : Set (Matrix C n) := {x | Ultra x ∧ mass x=1}
def mix (x y : Matrix C n) (t : C) : Matrix C n :=
  fun i j => x i j + (y i j-x i j)*t

/-- A continuous piece of a path on [0,1] with a cumulative length budget.
Summing the last inequality over any partition telescopes. No regularity of
the budget is assumed. The pieces may be traversed in either direction. -/
inductive Walk (S : Set (Matrix C n)) : Matrix C n → Matrix C n → C → Prop
  | leg (f : C → Matrix C n) (w : C → C)
      (cont : ∀ i j, ScalarModulus cutDistanceData (fun t => f t i j))
      (ins : ∀ t, 0≤t → t≤1 → f t ∈ S)
      (cost : ∀ t u, 0≤t → t≤u → u≤1 → distance (f t) (f u)≤w u-w t) :
      Walk S (f 0) (f 1) (w 1-w 0)
  | back {x y : Matrix C n} {l : C} : Walk S x y l → Walk S y x l
  | join {x y z : Matrix C n} {l m : C} : Walk S x y l → Walk S y z m → Walk S x z (l+m)

theorem chord_sym (a : Ultra x) (b : Ultra y) : distance x y=distance y x :=
  (treeDistanceData n).symmetric ⟨x,a⟩ ⟨y,b⟩
theorem chord_tri (a : Ultra x) (b : Ultra y) (c : Ultra z) :
    distance x z ≤ distance x y + distance y z :=
  (treeDistanceData n).triangle ⟨x,a⟩ ⟨y,b⟩ ⟨z,c⟩

theorem walk_bound (sub : S ⊆ cone n) (h : Walk S x y l) :
    x ∈ S ∧ y ∈ S ∧ distance x y≤l := by
  induction h with
  | leg f w _ ins cost =>
    have p := CutAtomCompletion.one_positive.le
    exact ⟨ins _ le_rfl p,ins _ p le_rfl,cost _ _ le_rfl p le_rfl⟩
  | back _ ih =>
    exact ⟨ih.2.1,ih.1,(chord_sym (sub ih.2.1) (sub ih.1)).le.trans ih.2.2⟩
  | join _ _ a b =>
    exact ⟨a.1,b.2.1,(chord_tri (sub a.1) (sub b.1) (sub b.2.1)).trans
      (add_le_add a.2.2 b.2.2)⟩

theorem mix_dist (x y : Matrix C n) {t u : C} (h : t≤u) :
    distance (mix x y t) (mix x y u)=(u-t)*distance x y := by
  have q : (fun i j => mix x y t i j-mix x y u i j)=
      (fun i j => (u-t)*(x i j-y i j)) := by
    funext i j; unfold mix; ring
  have e : distance (mix x y t) (mix x y u)*distance (mix x y t) (mix x y u)=
      ((u-t)*distance x y)*((u-t)*distance x y) := by
    rw [distance_squared,mul_mul_mul_comm (u-t) (distance x y),distance_squared]
    unfold squaredDistance
    rw [q,matDot_mul_left,matDot_mul_right]
    ring
  exact le_antisymm (BracketedReal.le_of_cutMul_self_le_cutMul_self
    (mul_nonneg (sub_nonneg.mpr h) (distance_nonnegative _ _)) e.le)
    (BracketedReal.le_of_cutMul_self_le_cutMul_self (distance_nonnegative _ _) e.ge)

theorem segment (h : ∀ t : C, 0≤t → t≤1 → mix x y t ∈ S) :
    Walk S x y (distance x y) := by
  have k := Walk.leg (S:=S) (mix x y) (fun u => u*distance x y) (by
    intro i j
    have q : ScalarModulus cutDistanceData (fun t => t) :=
      fun ε p => ⟨ε,p,fun _ _ _ _ a => a⟩
    exact scalar_add (scalar_const _ _) (scalar_mul_const _ q)) h (by
      intro t u _ v _; rw [mix_dist _ _ v,sub_mul])
  rw [show mix x y 0=x by funext i j; rw [mix,mul_zero,add_zero],
    show mix x y 1=y by funext i j; rw [mix,mul_one,add_sub_cancel],
    one_mul,zero_mul,sub_zero] at k
  exact k

theorem mix_star {c t : C} (pc : 0≤c) (ht : 0≤t) (ut : t≤1) (h : Ultra y) :
    Ultra (mix (equi c) y t) := by
  have off (i j : Fin n) (ne : i≠j) :
      mix (equi c) y t i j=c*(1-t)+y i j*t := by
    rw [mix,equi,if_neg ne];ring
  have diag (i : Fin n) : mix (equi c) y t i i=0 := by
    rw [mix,equi,if_pos rfl,h.1];ring
  have sym (i j : Fin n) : mix (equi c) y t i j=mix (equi c) y t j i := by
    by_cases ne : i=j
    · subst j; rfl
    rw [off i j ne,off j i (Ne.symm ne),h.2.1 i j]
  have pos (i j : Fin n) : 0≤mix (equi c) y t i j := by
    by_cases ne : i=j
    · subst j;exact (diag i).symm.le
    rw [off i j ne]
    exact add_nonneg (mul_nonneg pc (sub_nonneg.mpr ut)) (mul_nonneg (h.2.2.1 i j) ht)
  refine ⟨diag,sym,pos,?_⟩
  intro i j k
  by_cases a : i=j
  · subst j;exact .inl ((diag i).le.trans (pos i k))
  by_cases b : i=k
  · subst k;exact .inr (sym i j).le
  by_cases d : j=k
  · subst k;exact .inl le_rfl
  rw [off i j a,off i k b,off j k d]
  exact (h.2.2.2 i j k).imp (fun u => add_le_add_right (mul_le_mul_of_nonneg_right u ht) _)
    (fun u => add_le_add_right (mul_le_mul_of_nonneg_right u ht) _)

theorem mix_mass (x y : Matrix C n) (t : C) :
    mass (mix x y t)=mass x+t*(mass y-mass x) := by
  have q : mix x y t=fun i j => x i j+t*(y i j-x i j) := by
    funext i j;rw [mix,mul_comm]
  unfold mass
  rw [q,matSum_add,matSum_mul,matSum_sub]
  ring

def Reachable (S : Set (Matrix C n)) := ∀ x ∈ S, ∀ y ∈ S, ∃ l, Walk S x y l

theorem cone_reachable (n : ℕ) : Reachable (cone n) := by
  intro x hx y hy
  exact ⟨_,.join (.back (segment (x:=equi 0) (y:=x) (fun _ a b => mix_star le_rfl a b hx)))
    (segment (x:=equi 0) (y:=y) (fun _ a b => mix_star le_rfl a b hy))⟩

include em in
theorem slice_reachable (hn : 2≤n) : Reachable (slice n) := by
  let c := natInverse (n.choose 2)
  have f : mass (equi (n:=n) c)=1 := by
    have q := (mass_eq_one_iff_projectiveSlice _).mpr (star em hn).property.2
    rw [star_matrix] at q; exact q
  have w (d) (hd : d ∈ slice n) : Walk (slice n) (equi c) d (distance (equi c) d) := by
    apply segment
    intro t a b
    exact ⟨mix_star (natInverse_positive (Nat.choose_pos hn)).le a b hd.1,
      by rw [mix_mass,f,hd.2,sub_self,mul_zero,add_zero]⟩
  exact fun x hx y hy => ⟨_,.join (.back (w x hx)) (w y hy)⟩

end PHI1Paper.Tripod
