module
public import CutLocus47.ProjectiveSmooth
@[expose] public noncomputable section
namespace CutLocus47.ProjectiveNoChoice.Fields
open Calculus Scalar Ambient Affine Filter Topology
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] modelSpace

variable {R K J : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R]
  [IsOrderedRing R] [AddLeftStrictMono R] [AddRightStrictMono R]
  [Reciprocal R] [SupSet R] [Scalar.Complete R] [TopologicalSpace R]
  [IntervalBasis R] [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
  [Collect J] [Listing J] [DecidableEq J]
local notation "M" => Mat (Fin (n+1)) K
local notation "Y₀" => Model n J R

/-- Matrix representatives. Values away from the projective image are immaterial. -/
def IsSection (n : ℕ) (Y : Mat (Fin (n+1)) K → Mat (Fin (n+1)) K) :=
  (∀ p ∈ image n K R, Tangent p (Y p)) ∧
    ∀ i, SmoothMap (matAxes B n) (fun x => Y (embed B i x))

abbrev Section (n : ℕ) := {Y // IsSection B n Y}

theorem mul_smooth {E : Type} [AddCommGroup E] [Module R E] [TopologicalSpace E]
    {f g : E → M} (hf : SmoothMap (matAxes B n) f) (hg : SmoothMap (matAxes B n) g) :
    SmoothMap (matAxes B n) (fun x => f x * g x) := by
  refine smooth_apply (matAxes B n) (matAxes B n) (fun x y => f x * y)
    (fun _ _ _ => mul_add _ _ _) (fun _ _ _ => mul_smul_comm _ _ _) ?_ g hg
  intro v
  exact smooth_apply (matAxes B n) (matAxes B n) (fun _ y => y * v)
    (fun _ _ _ => add_mul _ _ _) (fun _ _ _ => smul_mul_assoc _ _ _)
    (fun _ => smooth_constant _ _) f hf

theorem off_smooth {E : Type} [AddCommGroup E] [Module R E] [TopologicalSpace E]
    {f g : E → M} (hf : SmoothMap (matAxes B n) f) (hg : SmoothMap (matAxes B n) g) :
    SmoothMap (matAxes B n) (fun x => off (f x) (g x)) := by
  have left := mul_smooth B hf hg
  have pivot := mul_smooth B left hf
  exact smooth_plus _ (smooth_minus _ left pivot) (smooth_minus _ (mul_smooth B hg hf) pivot)

theorem smooth_embed (i : Fin (n+1)) : SmoothMap (matAxes B n) (embed B i) :=
  fun l => (embed_reg B i l.1 l.2.1 l.2.2).smooth

theorem projector {p : M} (hp : p ∈ image n K R) : Projector p := by
  obtain ⟨x,hx,rfl⟩ := hp
  exact Symmetry.project hx

/-- Every tangent value extends to a globally smooth field by polynomial projection. -/
theorem extension {p v : M} (hp : p ∈ image n K R) (hv : Tangent p v) :
    ∃ X : Section B n, X.val p = v :=
  ⟨⟨fun z => off z v,fun _ hz => off_tangent (projector hz) hv.herm,
    fun i => off_smooth B (smooth_embed B i) (smooth_constant _ _)⟩,off_fixed (projector hp) hv⟩

def Response (R : Type) [CommRing R] [TopologicalSpace R] [Algebra R K]
    (Y : M → M) (p v w : M) : Prop :=
  ∀ z : R → M, z 0 = p → Slope z v → (∀ t, z t ∈ image n K R) → Slope (fun t => Y (z t)) w

/-- Coordinate suprema of the graph of the derivative. Only the uniquely
determined values on tangent inputs will be used. -/
def velocity (Y : M → M) (p v : M) : M :=
  (matAxes B n).fill (fun l => sSup {a | ∃ w, Response R Y p v w ∧ (matAxes B n).read l w = a})

def cov (X Y : M → M) (p : M) := off p (velocity B Y p (X p))

variable [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]

theorem velocity_spec {p v w : M} {Y : M → M} (hp : p ∈ image n K R) (hv : Tangent p v)
    (hw : Response R Y p v w) : velocity B Y p v = w := by
  let : ClusterZero R := cluster
  obtain ⟨z,hz,hd,hm⟩ := realize_tangent B hp hv
  apply (matAxes B n).separate
  intro l
  let U := {a | ∃ W, Response R Y p v W ∧ (matAxes B n).read l W = a}
  have hx : (matAxes B n).read l w ∈ U := ⟨w,hw,rfl⟩
  have hb : ∀ a ∈ U, a ≤ (matAxes B n).read l w := by
    rintro a ⟨W,hW,rfl⟩
    rw [(hW z hz hd hm).unique (hw z hz hd hm)]
  rw [velocity,(matAxes B n).decode]
  exact le_antisymm (Scalar.Complete.least ⟨_,hx⟩ _ hb) (Scalar.Complete.upper ⟨_,hb⟩ _ hx)

section Chain
variable {i : Fin (n+1)}
  {d : Model n J R → Model n J R → Mat (Fin (n+1)) K}
  {r : Mat (Fin (n+1)) K → Mat (Fin (n+1)) K → Model n J R}
  {Y : Mat (Fin (n+1)) K → Mat (Fin (n+1)) K}
  {e : Model n J R → Model n J R → Mat (Fin (n+1)) K}

theorem chart_response (H : ChartDerivative B i d r)
    (he : Differential R Set.univ (fun x => Y (embed B i x)) e)
    (x : Y₀) (v : M) : Response R Y (embed B i x) v (e x (r (embed B i x) v)) := by
  let : PathActions R Y₀ := model_actions
  let : ClusterZero R := cluster
  intro z hz hd hm
  have ho := pivot_mem B i (p := z 0) (by rw [hz];exact param_pos D i _)
  have hh := he.curve (H.pull.curve hd ho) univ_mem
  rw [hz,direct_embed] at hh
  obtain ⟨q,hc,hq,heq⟩ := hh
  refine local_slope hc hq (hd.cont ho) ?_
  intro t ht
  have ht' := heq t
  dsimp only at ht'
  rw [embed_direct B i (hm t) ht,embed_direct B i (hm 0) (by rw [hz]; exact param_pos D i _)] at ht'
  exact ht'

theorem in_chart (H : ChartDerivative B i d r)
    (he : Differential R Set.univ (fun x => Y (embed B i x)) e)
    (x : Y₀) {v : M} (hv : Tangent (embed B i x) v) :
    velocity B Y (embed B i x) v = e x (r (embed B i x) v) :=
  velocity_spec B (param_mem D i _) hv (chart_response B H he x v)

end Chain

theorem velocity_response {p v : M} (hp : p ∈ image n K R) (hv : Tangent p v)
    (Y : Section B n) : Response R Y.val p v (velocity B Y.val p v) := by
  obtain ⟨i,hi⟩ := cover D hp
  obtain ⟨d,r,H⟩ := chart_derivative B i
  obtain ⟨e,he,_⟩ := SmoothMap.differentiates _ (Y.property.2 i)
  have h := chart_response B H he (direct B i p) v
  rw [embed_direct B i hp hi] at h
  rwa [velocity_spec B hp hv h]

theorem cov_section (X Y : Section B n) : IsSection B n (cov B X.val Y.val) := by
  constructor
  · intro p hp
    apply off_tangent (projector hp)
    have hv := X.property.1 p hp
    obtain ⟨z,hz,hd,hm⟩ := realize_tangent B hp hv
    have hh := velocity_response B hp hv Y z hz hd hm
    let : ClusterZero R := cluster
    have h := hh.conjugate (matRealStar D.norm.conjugate)
    simp only [(Y.property.1 _ (hm _)).herm] at h
    exact h.unique hh
  · intro i
    obtain ⟨d,r,H⟩ := chart_derivative B i
    obtain ⟨e,he,hreg⟩ := SmoothMap.differentiates _ (Y.property.2 i)
    have hr (v : M) : SmoothMap (modelAxes R J n) (fun x => r (embed B i x) v) := by
      intro k
      exact (Regular.comp_reg (matAxes B n) (H.inverse_regular v k) (embed B i)
        (fun l => embed_reg B i l.1 l.2.1 l.2.2) (fun _ _ => param_pos D i _)).smooth
    have ha := smooth_apply (matAxes B n) (modelAxes R J n) (fun x v => r (embed B i x) v)
      (fun _ => H.pull.add _ (param_pos D i _)) (fun _ => H.pull.scale _ (param_pos D i _))
      hr _ (X.property.2 i)
    have hb := smooth_apply (modelAxes R J n) (matAxes B n) e
      (fun x => he.add x trivial) (fun x => he.scale x trivial) hreg _ ha
    have hc := off_smooth B (smooth_embed B i) hb
    have hx (x : Y₀) := in_chart B H he x (X.property.1 _ (param_mem D i _))
    unfold cov
    simp only [hx]
    exact hc

end CutLocus47.ProjectiveNoChoice.Fields
