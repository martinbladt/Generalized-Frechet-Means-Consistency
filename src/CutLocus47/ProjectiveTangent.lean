module
public import CutLocus47.ProjectiveDerivative
@[expose] public noncomputable section
namespace CutLocus47.ProjectiveNoChoice.Affine
open Calculus Scalar Ambient Reciprocal Filter Topology
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] modelSpace

/-- Only finite simultaneous witness assembly is needed. -/
class Collect (L : Type) : Prop where
  all : ∀ {Y : Type} (P : L → Y → Prop), (∀ l, ∃ y, P l y) → ∃ a : L → Y, ∀ l, P l (a l)

instance unitCollect : Collect Unit where
  all P h := by obtain ⟨a,ha⟩ := h (); exact ⟨fun _ => a,fun _ => ha⟩

instance boolCollect : Collect Bool where
  all P h := by
    obtain ⟨a,ha⟩ := h false
    obtain ⟨b,hb⟩ := h true
    exact ⟨fun j => Bool.rec a b j,by intro j;cases j;exact ha;exact hb⟩

instance finCollect (n : ℕ) : Collect (Fin n) where
  all _ h := Lee.Constructive.ChoiceBoundary.exists_fin_witnesses (fun _ => _) _ h

instance pairCollect {A B : Type} [Collect A] [Collect B] : Collect (A × B) where
  all {Y} P h := by
    obtain ⟨a,ha⟩ := Collect.all (fun i (b : B → Y) => ∀ j, P (i,j) (b j))
      (fun i => Collect.all (fun j => P (i,j)) (fun j => h (i,j)))
    exact ⟨fun ij => a ij.1 ij.2,fun ij => ha ij.1 ij.2⟩

variable {R K J : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R]
  [IsOrderedRing R] [AddLeftStrictMono R] [AddRightStrictMono R]
  [Reciprocal R] [SupSet R] [Scalar.Complete R] [TopologicalSpace R]
  [IntervalBasis R] [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}

section AxesModel
variable [Collect J]

def modelAxes (R J : Type) [CommRing R] [TopologicalSpace R] [Collect J] (n : ℕ) :
    Axes R (Model n J R) (Fin n × J) where
  read l v := v l
  fill := id
  decode _ _ := rfl
  separate _ _ h := funext h
  plus _ _ _ := rfl
  scale _ _ _ := rfl
  cont h := assemble_cont (fun l (v : Model n J R) => v l) h
  collect := Collect.all

def matAxes (n : ℕ) : Axes R (Mat (Fin (n+1)) K) (Fin (n+1) × Fin (n+1) × J) where
  read l p := B.get l.2.2 (entry p l.1 l.2.1)
  fill a := put (fun i j => B.make (fun k => a (i,j,k)))
  decode a l := B.read_make _ l.2.2
  separate p q h := by
    apply Ambient.ext
    intro i j
    exact (B.make_read (entry p i j)).symm.trans ((congrArg B.make (funext (fun k => h (i,j,k)))).trans
      (B.make_read (entry q i j)))
  plus l _ _ := B.add l.2.2 _ _
  scale l _ _ := B.scale l.2.2 _ _
  cont h := assemble_cont atIndex (fun ij => B.assemble (fun k => h (ij.1,ij.2,k)))
  collect := Collect.all

def RegMat {X : Type} [AddCommGroup X] [Module R X] [TopologicalSpace X]
    (U : Set X) (p : X → Mat (Fin (n+1)) K) := ∀ i j, RegK B U (fun x => entry (p x) i j)

theorem embed_derivative (i : (Fin (n+1))) :
    ∃ d, Differential R Set.univ (embed B i) d ∧
      ∀ v, RegMat B Set.univ (fun x => d x v) := by
  obtain ⟨d,hd,hr⟩ := vector_diff (matAxes B n) (U := Set.univ) (f := embed B i)
    (fun l => embed_reg B i l.1 l.2.1 l.2.2)
  exact ⟨d,hd,fun v a b k => hr v (a,b,k)⟩

theorem direct_derivative (i : (Fin (n+1))) :
    ∃ d, Differential R {p | 0 < pivot D i p} (direct B i) d ∧
      ∀ v k, Regular {p | 0 < pivot D i p} (fun x => d x v k) :=
  vector_diff (modelAxes R J n) (f := direct B i) (direct_reg B i)

end AxesModel

theorem model_actions : PathActions R (Model n J R) := by
  let p := fun l (v : Model n J R) => v l
  constructor
  · intro f g hf hg
    exact assemble_cont p (fun l =>
      at_add (at_comp (g := p l) (entry_cont p l (f 0)) hf)
        (at_comp (g := p l) (entry_cont p l (g 0)) hg))
  · intro f g hf hg
    exact assemble_cont p (fun l =>
      at_mul hf (at_comp (g := p l) (entry_cont p l (g 0)) hg))

theorem model_separated : Separated (Model n J R) := by
  let : Separated R := separated
  exact coord_separated (fun l (v : Model n J R) => v l) (fun _ _ h => funext h)

theorem straight {E : Type} [AddCommGroup E] [Module R E] [TopologicalSpace E] (x v : E) :
    Slope (fun t : R => x + t • v) v :=
  ⟨fun _ => v,const_cont,rfl,fun _ => by dsimp only; rw [zero_smul,add_zero]⟩

variable [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]

include D in
theorem tangent_of_curve {p : R → Mat (Fin (n+1)) K} {v : Mat (Fin (n+1)) K} (h : Slope p v)
    (hm : ∀ t, p t ∈ image n K R) : Tangent (p 0) v := by
  let : ClusterZero R := cluster
  have hp (t : R) : Projector (p t) := by
    obtain ⟨x,hx,he⟩ := hm t
    exact he ▸ (coordinates (R := R)).projector hx
  constructor
  · have hh := h.conjugate (matRealStar D.norm.conjugate)
    simp only [(hp _).herm] at hh
    exact hh.unique h
  · have hh := h.product h
    simp only [(hp _).idem] at hh
    exact (add_comm _ _).trans (hh.unique h)

include B in
theorem realize_tangent {p v : Mat (Fin (n+1)) K} (hp : p ∈ image n K R) (hv : Tangent p v) :
    ∃ g : R → Mat (Fin (n+1)) K, g 0 = p ∧ Slope g v ∧ ∀ t, g t ∈ image n K R := by
  let : ClusterZero R := cluster
  let : PathActions R R := scalar_actions
  have he := (Maps.exp_iff D hp hv _).mpr rfl
  obtain ⟨g,d,j,hg,h0,hd,_⟩ := he
  refine ⟨g,h0,?_,?_⟩
  · simpa only [zero_add,hd] using hg.vel 0
  · intro t
    have h := (time_one (frob_laws D) scalar_constancy (matRealStar D.norm.conjugate) hg t _).mpr rfl
    have ht : Tangent (g 0) (t • d 0) := by
      have hu := hg.tan 0
      exact ⟨by rw [matRealStar D.norm.conjugate,hu.herm],
        by rw [mul_smul_comm,smul_mul_assoc,← smul_add,hu.lin]⟩
    have hp' : g 0 ∈ image n K R := h0.symm ▸ hp
    exact ((Maps.exp_iff D hp' ht _).mp h) ▸ Maps.exp_image D hp' ht


section Tangent
variable {B} {i : (Fin (n+1))} {d : Model n J R → Model n J R → Mat (Fin (n+1)) K}
  {r : Mat (Fin (n+1)) K → Mat (Fin (n+1)) K → Model n J R}

theorem pivot_mem {p : Mat (Fin (n+1)) K} (B : Components D J) (i : (Fin (n+1))) (hi : 0 < pivot D i p) :
    {q | 0 < pivot D i q} ∈ 𝓝 p :=
  (show ContinuousAt (pivot D i) p from
    (entry_reg B (U := Set.univ) i i).real.atPoint (Set.mem_univ p)) (lower_mem hi)

theorem embed_line (hd : Differential R Set.univ (embed B i) d) (x v : Model n J R) :
    Slope (fun t : R => embed B i (x+t • v)) (d x v) := by
  let : PathActions R (Model n J R) := model_actions
  have hh := hd.curve (straight (R := R) x v) univ_mem
  simpa only [zero_smul,add_zero] using hh

theorem maps_tangent (hd : Differential R Set.univ (embed B i) d) (x v : Model n J R) :
    Tangent (embed B i x) (d x v) := by
  have hh := tangent_of_curve (D := D) (embed_line hd x v) (fun _ => param_mem D i _)
  simpa only [zero_smul,add_zero] using hh

theorem left_differential (hd : Differential R Set.univ (embed B i) d)
    (hr : Differential R {p | 0 < pivot D i p} (direct B i) r) (x v : Model n J R) :
    r (embed B i x) (d x v) = v := by
  let : Separated (Model n J R) := model_separated
  let : ClusterZero R := cluster
  have hh := hr.curve (embed_line hd x v) (pivot_mem B i (param_pos D i _))
  simp only [direct_embed,zero_smul,add_zero] at hh
  exact hh.unique (straight x v)

theorem right_differential (hd : Differential R Set.univ (embed B i) d)
    (hr : Differential R {p | 0 < pivot D i p} (direct B i) r) (x : Model n J R)
    {V : Mat (Fin (n+1)) K} (hv : Tangent (embed B i x) V) :
    d x (r (embed B i x) V) = V := by
  let : PathActions R (Model n J R) := model_actions
  let : ClusterZero R := cluster
  obtain ⟨g,hg,hv',hm⟩ := realize_tangent B (param_mem D i _) hv
  change g 0 = embed B i x at hg
  have ho := pivot_mem B i (p := g 0) (by rw [hg];exact param_pos D i _)
  have hh := hd.curve (hr.curve hv' ho) univ_mem
  have hx := local_unique hh hv' (hv'.cont ho)
    (fun t ht => embed_direct B i (hm t) ht)
  rwa [hg,direct_embed] at hx

theorem reg_form {X : Type} [AddCommGroup X] [Module R X] [TopologicalSpace X]
    {U : Set X} {f g : X → Mat (Fin (n+1)) K} (hf : RegMat B U f) (hg : RegMat B U g) :
    Regular U (fun x => form D (f x) (g x)) := by
  unfold form Rotation.half tr
  apply Regular.mul (.const _)
  apply reg_sum
  intro a
  have hh : (fun x => D.re (entry (star (f x) * g x) a a)) =
      (fun x => total (fun b => D.re (star (entry (f x) b a) * entry (g x) b a))) := by
    funext x
    rw [entry_mul,re_total]
    rfl
  rw [hh]
  exact reg_sum (fun b => ((hf b a).starred.mul (hg b a)).real)

end Tangent

/-- The actual differential of the parameterization, its inverse on the
embedded tangent space, and the metric in arbitrary real chart directions. -/
structure ChartDerivative (i : (Fin (n+1)))
    (d : Model n J R → Model n J R → Mat (Fin (n+1)) K) (r : Mat (Fin (n+1)) K → Mat (Fin (n+1)) K → Model n J R) : Prop where
  push : Differential R Set.univ (embed B i) d
  pull : Differential R {p | 0 < pivot D i p} (direct B i) r
  regular : ∀ v, RegMat B Set.univ (fun x => d x v)
  inverse_regular : ∀ V k, Regular {p | 0 < pivot D i p} (fun x => r x V k)
  tangent : ∀ x v, Tangent (embed B i x) (d x v)
  left : ∀ x v, r (embed B i x) (d x v) = v
  right : ∀ x V, Tangent (embed B i x) V → d x (r (embed B i x) V) = V
  metric : ∀ u v, Smooth Set.univ (fun x => form D (d x u) (d x v))
  positive : ∀ x v, v ≠ 0 → 0 < form D (d x v) (d x v)

theorem chart_derivative [Collect J] (i : (Fin (n+1))) : ∃ d r, ChartDerivative B i d r := by
  obtain ⟨d,hd,hreg⟩ := embed_derivative B i
  obtain ⟨r,hr,hreg'⟩ := direct_derivative B i
  refine ⟨d,r,hd,hr,hreg,hreg',maps_tangent hd,left_differential hd hr,
    fun x _ hv => right_differential hd hr x hv,
    fun u v => (reg_form (hreg u) (hreg v)).smooth,?_⟩
  intro x v h
  apply frob_positive
  intro hv
  have e := left_differential hd hr x v
  have hz := hr.scale (embed B i x) (param_pos D i _) 0 (0 : Mat (Fin (n+1)) K)
  rw [zero_smul,zero_smul] at hz
  rw [hv,hz] at e
  exact h e.symm

/-- No bundle trivialization is chosen globally. This equivalence is obtained
from any certified chart differential and its inverse. -/
def tangentEquiv {i : (Fin (n+1))} {d : Model n J R → Model n J R → Mat (Fin (n+1)) K}
    {r : Mat (Fin (n+1)) K → Mat (Fin (n+1)) K → Model n J R} (H : ChartDerivative B i d r) (x : Model n J R) :
    Model n J R ≃ {V // Tangent (embed B i x) V} where
  toFun v := ⟨d x v,H.tangent x v⟩
  invFun V := r (embed B i x) V.val
  left_inv := H.left x
  right_inv V := Subtype.ext (H.right x _ V.property)

end CutLocus47.ProjectiveNoChoice.Affine
