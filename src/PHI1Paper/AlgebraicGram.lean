module
public import PHI1Paper.CollisionOpenness
public import PHI1Paper.AlgebraicLift

@[expose] public section
namespace PHI1Paper.Specialize
open PhiMeans.ChoiceFree PHI1ACFree CompactAnalysis
open AlgebraicSelection
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (BracketedReal.ofBase : Q → C)
private local instance : IsOrderedRing C := CutScalars.orderedRing
private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
variable (em : ∀ P : Prop, P ∨ ¬P)
variable {I : Type} {s : I → Prop}

open PHI1Choice.FiniteGram PSDGram LinkParity NormalizedCompletion
open GeneralTreeGram BranchRestriction ProperTreeSymmetry TreeGramStabilizers
open UniformAlgebraicTrees FiniteOrthogonalCongruence
open TreeEquivariantExistence TreeExactGroupRealization
attribute [local instance 3000] branchGroup
variable {n d : ℕ} {u : I → C}

theorem Poly.dotProd {a b : (I → C) → Fin d → C}
    (h : ∀ i, Poly Full (fun v => a v i)) (k : ∀ i, Poly Full (fun v => b v i)) :
    Poly Full (fun v => dot (a v) (b v)) := by
  induction d with
  | zero => exact Poly.zero
  | succ d ih =>
    exact ((h 0).mul (k 0)).add (ih (a:=fun v i => a v i.succ)
      (b:=fun v i => b v i.succ) (fun i => h i.succ) (fun i => k i.succ))

theorem Poly.equal {a b : (I → C) → C} (h : Poly Full a) (k : Poly Full b) (e : a u=b u) :
    Good u (fun v => a v=b v) :=
  ((h.sub k).pin (sub_eq_zero.mpr e)).good.map (fun _ t => sub_eq_zero.mp t)

include em in
theorem Poly.rational {a : (I → C) → C} (h : Poly Full a) {b : C}
    (k : RatCut b) (e : a u=b) : Good u (fun v => a v=b) := by
  obtain ⟨r,hr⟩ := k
  obtain ⟨m,l,y,hm,t⟩ := fraction_clear r
  have z : (m:C)*b=(l:C)-y := by
    rw [hr,←ofBase_natCast,←BracketedReal.ofBase_mul,t,sub_eq_add_neg,BracketedReal.ofBase_add,
      BracketedReal.ofBase_neg,ofBase_natCast,ofBase_natCast,sub_eq_add_neg]
  have w := ((Poly.nat m).mul h).equal (u:=u) ((Poly.nat l).sub (Poly.nat y))
    (by rw [e,z])
  apply w.map
  intro v hv
  apply sub_eq_zero.mp
  apply TreeAtoms.Partial.zero_of_nonzero_mul (CutAtomCompletion.positiveScalars em)
    (TreeAtoms.Partial.natCast_positive (CutAtomCompletion.positiveScalars em) hm).ne'
  rw [mul_sub,hv,z,sub_self]

include em in
theorem Poly.test {a b : (I → C) → C} (h : Poly Full a) (k : Poly Full b) :
    Good u (fun v => a v=b v ↔ a u=b u) := by
  rcases em (a u=b u) with e|e
  · exact (h.equal k e).map (fun _ t => ⟨fun _ => e,fun _ => t⟩)
  have w := ((h.sub k).cont u).nz em (fun t => e (sub_eq_zero.mp t))
  exact Good.near ((atVec u).imp w (fun v z =>
    ⟨fun t => (z (sub_eq_zero.mpr t)).elim,fun t => (e t).elim⟩))

include em in
theorem Good.perm {R : (I → C) → P n → Prop} (h : ∀ σ, Good u (fun v => R v σ)) :
    Good u (fun v => ∀ σ, R v σ) := by
  have a : Good u (fun v => ∀ f : Fin n → Fin n, ∀ σ : P n, σ.toFun=f → R v σ) := by
    apply Good.fn em
    intro f
    rcases em (∃ σ : P n, σ.toFun=f) with ⟨σ,rfl⟩|no
    · apply (h σ).map
      intro v t τ e
      rw [show τ=σ from Equiv.ext (fun i => congrFun e i)]
      exact t
    exact Good.all (fun _ σ e => (no ⟨σ,e⟩).elim)
  exact a.map (fun _ t σ => t _ σ rfl)

include em in
theorem stabilizer_local {M : (I → C) → ProperMatrix n}
    (h : ∀ i j, Poly Full (fun v => M v i j)) :
    Good u (fun v => stabilizer (M v)=stabilizer (M u)) := by
  have w : Good u (fun v => ∀ σ : P n, ∀ i j,
      M v (indexPermutation σ i) (indexPermutation σ j)=M v i j ↔
      M u (indexPermutation σ i) (indexPermutation σ j)=M u i j) :=
    Good.perm em (fun σ => Good.fin em (fun i => Good.fin em (fun j =>
      Poly.test em (h _ _) (h _ _))))
  apply w.map
  intro v t
  apply Subgroup.ext
  exact fun σ => ⟨fun e i j => (t σ i j).mp (e i j),fun e i j => (t σ i j).mpr (e i j)⟩

include em in
theorem compatible_local (hn : 2≤n) {M : (I → C) → ProperMatrix n}
    (h : ∀ i j, Poly Full (fun v => M v i j)) (k : CompatibleEntries (M u)) :
    Good u (fun v => CompatibleEntries (M v)) := by
  unfold CompatibleEntries
  apply Good.fin em
  intro i
  apply Good.fin em
  intro j
  rcases em (ClusterHeights.Compat (ProperTreeCoordinates.cluster i)
      (ProperTreeCoordinates.cluster j)) with l|l
  · have r := RationalSystems.rational_canonical em hn i j
    rw [(CanonicalSourceEmbedding.matrix_valid_and_rank_bound em hn).2.2.1 i j l] at r
    exact (Poly.rational em (h i j) r (k i j l)).map (fun _ t _ => t)
  exact Good.all (fun _ t => (l t).elim)

abbrev Keys (n d : ℕ) := Fin (ProperClusterIndex.size n) × Fin d
def family (x : Keys n d → C) : Family n d := fun i j => x (i,j)
theorem gram_poly (i j : Fin (ProperClusterIndex.size n)) :
    Poly Full (fun v : Keys n d → C => gram (family v) i j) :=
  Poly.dotProd (a:=fun v => family v i) (b:=fun v => family v j)
    (fun t => Poly.var (i,t) trivial) (fun t => Poly.var (j,t) trivial)

include em in
theorem valid_local (hn : 2≤n) (G : Subgroup (P n)) :
    LocalEquations (fun x : Keys n d → C => Valid G (family x)) := by
  rintro u ⟨c,k,t⟩
  let M := fun v : Keys n d → C => gram (family v)
  have h : ∀ i j, Poly Full (fun v => M v i j) := gram_poly
  have a := compatible_local em hn (M:=M) (u:=u) h c
  have b := Good.near (collision_open em (M:=M) (u:=u) h
    (fun v i j => dot_comm (family v i) (family v j)) k)
  have z := stabilizer_local em (M:=M) (u:=u) h
  exact (a.both em (b.both em z)).map (fun _ y => ⟨y.1,y.2.1,y.2.2.trans t⟩)

end PHI1Paper.Specialize

