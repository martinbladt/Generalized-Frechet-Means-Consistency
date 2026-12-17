module
public import CutLocus47.ProjectiveConnection
@[expose] public noncomputable section
namespace CutLocus47.ProjectiveNoChoice.Fields
open Calculus Scalar Ambient Affine Filter Topology
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] modelSpace
attribute [local instance 2150] prodSpace

variable {R K J : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R]
  [IsOrderedRing R] [AddLeftStrictMono R] [AddRightStrictMono R]
  [Reciprocal R] [SupSet R] [Scalar.Complete R] [TopologicalSpace R]
  [IntervalBasis R] [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
  [Collect J] [Listing J] [DecidableEq J]
local notation "M" => Mat (Fin (n+1)) K
local notation "S" => Section B n
local notation "Base" => image n K R

/-- Covariant derivative along a curve, tested by the derivative of the
metric pairing against arbitrary smooth fields. The velocity extension X
is only required to agree at the single point. -/
def Along (z v w : R → M) (t : R) (a : M) : Prop :=
  Tangent (z t) a ∧
  ∀ (p : Base) (_ : z t = p.val) (X Y : S), X.val p.val = v t →
    Slope (fun h => form D (w (t+h)) (Y.val (z (t+h))))
      (form D a (Y.val p.val) + form D (connection B X Y p) (w t))

/-- Acceleration vanishes for the section connection. -/
def Geodesic (z v : R → M) : Prop :=
  (∀ t, z t ∈ Base) ∧ Derives z v ∧ (∃ j, Derives v j) ∧ ∀ t, Along B z v v t 0

def ExpLC (p v q : M) : Prop :=
  ∃ z w, Geodesic B z w ∧ z 0 = p ∧ w 0 = v ∧ z 1 = q

def CutLC (p q : M) : Prop :=
  ∃ (V : M) (γ : R → M) (T : R), Tangent p V ∧ form D V V = 1 ∧
    (∀ t, ExpLC B p (t • V) (γ t)) ∧ LastUnit (dist D) γ T ∧ γ T = q

variable [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
    {z v w j : R → Mat (Fin (n+1)) K}

theorem projected (hm : ∀ t, z t ∈ Base) (hz : Derives z v)
    (hw : ∀ t, Tangent (z t) (w t)) (hj : Derives w j) (t : R) :
    Along B z v w t (off (z t) (j t)) := by
  let : ClusterZero R := cluster
  let : PathActions R R := scalar_actions
  have hp := projector (hm t)
  have he := herm_derivative (matRealStar D.norm.conjugate) (fun t => (hw t).herm) hj t
  refine ⟨off_tangent hp he,?_⟩
  rintro ⟨p,hp'⟩ h X Y hx
  change z t = p at h
  subst p
  have hd : Slope (fun s => z (t+s)) (X.val (z t)) := by
    change X.val (z t) = v t at hx
    rw [hx]
    exact hz t
  have hy := velocity_response B hp' (X.property.1 _ hp') Y (fun s => z (t+s))
    (by rw [add_zero]) hd (fun _ => hm _)
  have ha := (frob_laws D).slope (hj t) hy
  let G := frobenius D (ι := Fin (n+1))
  let b := velocity B Y.val (z t) (X.val (z t))
  change Slope (fun s => G.g (w (t+s)) (Y.val (z (t+s))))
    (G.g (j t) (Y.val (z (t+0))) + G.g (w (t+0)) b) at ha
  change Slope (fun s => G.g (w (t+s)) (Y.val (z (t+s))))
    (G.g (off (z t) (j t)) (Y.val (z t)) + G.g (off (z t) b) (w t))
  rw [G.projection hp _ (Y.property.1 _ hp'),G.projection hp _ (hw t),G.symm b]
  rwa [add_zero] at ha

theorem cancel_sum {A : Type} [AddCommGroup A] {x y z : A} (h : x+z = y+z) : x = y :=
  add_right_cancel h

theorem along_iff (hm : ∀ t, z t ∈ Base) (hz : Derives z v)
    (hw : ∀ t, Tangent (z t) (w t)) (hj : Derives w j) (t : R) (a : M) :
    Along B z v w t a ↔ a = off (z t) (j t) := by
  let : ClusterZero R := cluster
  let : Separated R := separated
  have ht := path_tangent (matRealStar D.norm.conjugate) (fun t => projector (hm t)) hz
  have ha := projected B hm hz hw hj t
  constructor
  · intro h
    let p : Base := ⟨z t,hm t⟩
    obtain ⟨X,hx⟩ := extension B (hm t) (ht t)
    obtain ⟨Y,hy⟩ := extension B (hm t) (h.1.sub ha.1)
    have e := cancel_sum ((h.2 p rfl X Y hx).unique (ha.2 p rfl X Y hx))
    let G := frobenius D (ι := Fin (n+1))
    change G.g a (Y.val (z t)) = G.g (off (z t) (j t)) (Y.val (z t)) at e
    rw [hy] at e
    apply sub_eq_zero.mp
    apply G.separating
    rw [map_diff G.g,AddMonoidHom.sub_apply,e,sub_self]
  · rintro rfl
    exact ha

theorem geodesic_iff (hm : ∀ t, z t ∈ Base) (hz : Derives z v) (hj : Derives v j) :
    Geodesic B z v ↔ Solution z v j := by
  let : ClusterZero R := cluster
  have hp := fun t => projector (hm t)
  have ht := path_tangent (matRealStar D.norm.conjugate) hp hz
  have he := herm_derivative (matRealStar D.norm.conjugate) (fun t => (ht t).herm) hj
  have law (t : R) : Along B z v v t 0 ↔ ∀ W, Tangent (z t) W → form D (j t) W = 0 := by
    rw [along_iff B hm hz ht hj,eq_comm]
    exact ((frobenius D).normal_iff (hp t) (he t)).symm
  rw [geodesic_equation D]
  exact ⟨fun h => ⟨hp,hz,hj,fun t => (law t).mp (h.2.2.2 t)⟩,
    fun h => ⟨hm,hz,⟨j,hj⟩,fun t => (law t).mpr (h.2.2.2 t)⟩⟩

include D in
theorem solution_image (hp : z 0 ∈ Base) (h : Solution z v j) (t : R) : z t ∈ Base := by
  let : ClusterZero R := cluster
  let : PathActions R R := scalar_actions
  have he := (time_one (frob_laws D) scalar_constancy (matRealStar D.norm.conjugate) h t _).mpr rfl
  have ht : Tangent (z 0) (t • v 0) := by
    have hv := h.tan 0
    exact ⟨by rw [matRealStar D.norm.conjugate,hv.herm],
      by rw [mul_smul_comm,smul_mul_assoc,← smul_add,hv.lin]⟩
  exact ((Maps.exp_iff D hp ht _).mp he) ▸ Maps.exp_image D hp ht

theorem exp_graph {p : M} (hp : p ∈ Base) (V q : M) : ExpLC B p V q ↔ Exp R p V q := by
  constructor
  · rintro ⟨g,u,h,h0,hv,hq⟩
    obtain ⟨a,ha⟩ := h.2.2.1
    exact ⟨g,u,a,(geodesic_iff B h.1 h.2.1 ha).mp h,h0,hv,hq⟩
  · rintro ⟨g,u,a,h,h0,hv,hq⟩
    have hm := solution_image (D := D) (show g 0 ∈ Base by rwa [h0]) h
    exact ⟨g,u,(geodesic_iff B hm h.vel h.acc).mpr h,h0,hv,hq⟩

theorem exp_formula {p V : M} (hp : p ∈ Base) (hv : Tangent p V) (q : M) :
    ExpLC B p V q ↔ Maps.exponential D p V = q :=
  (exp_graph B hp V q).trans (Maps.exp_iff D hp hv q)

theorem cut_iff {p : M} (hp : p ∈ Base) (q : M) :
    CutLC B p q ↔ metricCut D p q := by
  unfold CutLC metricCut
  simp only [exp_graph B hp]

theorem full_cut {x : Fin (n+1) → K} (hx : corr x x = 1) :
    {q | CutLC B (put (P x)) q} =
      {q | ∃ y : Fin (n+1) → K, corr y y = 1 ∧ corr x y = 0 ∧ put (P y) = q} := by
  rw [← full_cut_set D hx]
  exact Set.ext fun q => cut_iff B ⟨x,hx,rfl⟩ q

theorem cut_fixed {x : Fin (n+1) → K} (hx : corr x x = 1) :
    {q | CutLC B (put (P x)) q} =
      {q | q ∈ Base ∧ q ≠ put (P x) ∧ Symmetry.reflect (put (P x)) q = q} :=
  (Set.ext fun q => cut_iff B (p := put (P x)) ⟨x,hx,rfl⟩ q).trans
    (Symmetry.noncentral_fixed D hx)

end CutLocus47.ProjectiveNoChoice.Fields
