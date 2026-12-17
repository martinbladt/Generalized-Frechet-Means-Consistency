module
public import CutLocus47.ProjectiveFieldEquation
public import PHI1Paper.ProjectiveLoci
@[expose] public noncomputable section

/- Source CutLocus/ProjectiveJacobiLocus.lean -/
namespace CutLocus47.ProjectiveNoChoice.Curvature
open Calculus Ambient Affine Scalar Reciprocal Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
  [Collect J] [Listing J] [DecidableEq J] [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
local notation "Base" => image n K R
local notation "Sec" => Fields.Section B n
local notation "E₀" => Model n J R

open Fields
variable {p v W U Z H : R → Mat (Fin (n+1)) K}
open Jacobi Rotation
variable {x u h : Fin (n+1) → K} {r : R} {w : Mat (Fin (n+1)) K}

def First (p v : R → M) (t : R) :=
  Conjugate B p v t ∧ ∀ s, 0 < s → s < t → ¬ Conjugate B p v s

def locus (z : M) : Set M := {q | ∃ p v t, UnitRay B p v ∧ p 0 = z ∧ First B p v t ∧ p t = q}

theorem first_unique {s : R} (a : First B p v r) (b : First B p v s) : r = s := by
  rcases trichotomy r s with k|k|k
  · exact False.elim (b.2 r a.1.1 k a.1)
  · exact k
  · exact False.elim (a.2 s b.1.1 k b.1)

theorem first_iff_dexp (g : UnitRay B p v) (t : R) :
    First B p v t ↔ FirstTime D (p 0) (v 0) t := by
  constructor
  · rintro ⟨h,hb⟩
    exact ⟨h.1,(singular_iff B g h.1).mp h,
      fun s hs hl he => hb s hs hl ((singular_iff B g hs).mpr he)⟩
  · rintro ⟨ht,h,hb⟩
    exact ⟨(singular_iff B g ht).mpr h,fun s hs hl he => hb s hs hl ((singular_iff B g hs).mp he)⟩

theorem track_at_quarter (x u : I → K) :
    track x u (L R) = put (P u) := by rw [track,first_zero.2.2,at_quarter,turn_cut]

theorem track_at_pi (x u : I → K) : track x u (pi R) = put (P x) := by
  have hc := (half_turn (0:R)).1
  rw [zero_add,cos_origin] at hc
  rw [track,hc,pi_spec.2.2,turn,zero_smul,add_zero,neg_one_smul]
  apply Ambient.ext
  intro i j
  change star (-x i)*(-x j) = star (x i)*x j
  rw [star_neg,neg_mul_neg]

theorem nonreal_spectrum (hi : Imaginary K) (g : UnitRay B p v) (hr : 0 < r) :
    Conjugate B p v r ↔ Rotation.C r = 0 ∨ S r = 0 := by
  obtain ⟨x,u,f,rfl,rfl⟩ := represent B g
  rw [field_times B f hr]
  exact or_congr (and_iff_left hi) (and_iff_left (imaginary_transverse D f hi))

theorem phase_first (hi : Imaginary K) (g : UnitRay B p v) (t : R) :
    First B p v t ↔ t = L R := by
  have h : First B p v (L R) := by
    refine ⟨(nonreal_spectrum B hi g first_zero.1).mpr (.inl first_zero.2.2),?_⟩
    intro s hs hl he
    rcases (nonreal_spectrum B hi g hs).mp he with e|e
    · exact (first_zero.2.1 s hs.le hl).ne' e
    · exact (pi_spec.2.1 s hs (hl.trans (lt_add_of_pos_right _ first_zero.1))).ne' e
  exact ⟨fun e => first_unique B e h,fun e => e.symm ▸ h⟩

theorem phase_locus (hi : Imaginary K) {z : M} (hz : z ∈ Base) :
    locus B z = {q | CutLC B z q} := by
  apply Set.ext
  intro q
  constructor
  · rintro ⟨p,v,t,g,rfl,ht,rfl⟩
    rw [(phase_first B hi g t).mp ht]
    obtain ⟨x,u,f,rfl,rfl⟩ := represent B g
    rw [track_start,track_at_quarter,Fields.full_cut B f.base]
    exact ⟨u,f.axis,f.perp,rfl⟩
  · obtain ⟨x,hx,rfl⟩ := hz
    change q ∈ {y | CutLC B (put (P x)) y} → q ∈ locus B (put (P x))
    rw [Fields.full_cut B hx]
    rintro ⟨u,hu,hxu,rfl⟩
    have g := track_unit B (show Frame x u from ⟨hx,hu,hxu⟩)
    exact ⟨_,_,_,g,track_start x u,(phase_first B hi g _).mpr rfl,track_at_quarter _ _⟩

section Real
variable [StarRing R] [TrivialStar R] [ContinuousStar R] [Separated R] [PathActions R R] [PathProduct R R]
  {a b : R → Mat (Fin (n+1)) R}
local notation "BR" => realComponents R

theorem real_spectrum (g : UnitRay BR a b) (hr : 0 < r) :
    Conjugate BR a b r ↔ S r = 0 ∧ 2 ≤ n := by
  obtain ⟨x,u,f,rfl,rfl⟩ := represent BR g
  rw [field_times BR f hr,real_transverse f]
  exact or_iff_right (fun h => real_no_phase h.2)

theorem real_first_field (g : UnitRay BR a b) (t : R) :
    First BR a b t ↔ 2 ≤ n ∧ t = pi R := by
  have h (hn : 2 ≤ n) : First BR a b (pi R) :=
    ⟨(real_spectrum g pi_spec.1).mpr ⟨pi_spec.2.2,hn⟩,fun s hs hl he =>
      (pi_spec.2.1 s hs hl).ne' ((real_spectrum g hs).mp he).1⟩
  constructor
  · intro he
    have hn := ((real_spectrum g he.1.1).mp he.1).2
    exact ⟨hn,first_unique BR he (h hn)⟩
  · rintro ⟨hn,rfl⟩
    exact h hn

theorem real_locus_field {z : Mat (Fin (n+1)) R} (hz : z ∈ image n R R) :
    locus BR z = {q | 2 ≤ n ∧ q = z} := by
  apply Set.ext
  intro q
  constructor
  · rintro ⟨p,v,t,g,rfl,ht,rfl⟩
    obtain ⟨hn,rfl⟩ := (real_first_field g t).mp ht
    obtain ⟨x,u,f,rfl,rfl⟩ := represent BR g
    exact ⟨hn,(track_at_pi _ _).trans (track_start x u).symm⟩
  · rintro ⟨hn,rfl⟩
    obtain ⟨x,hx,rfl⟩ := hz
    obtain ⟨u,f⟩ := exists_frame hx (Nat.le_trans (by decide) hn)
    have g := track_unit BR f
    exact ⟨_,_,_,g,track_start x u,(real_first_field g _).mpr ⟨hn,rfl⟩,track_at_pi _ _⟩
end Real

end CutLocus47.ProjectiveNoChoice.Curvature

/- Source CutLocus/ProjectiveParallel.lean -/
namespace CutLocus47.ProjectiveNoChoice.Curvature
open Calculus Ambient Affine Scalar Reciprocal Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
  [Collect J] [Listing J] [DecidableEq J] [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
local notation "Base" => image n K R
local notation "Sec" => Fields.Section B n
local notation "E₀" => Model n J R

open Fields
attribute [local instance 2150] modelSpace
variable {p v W U Z H : R → Mat (Fin (n+1)) K}

open Fields
attribute [local instance 2150] modelSpace
theorem tensor_lie {A : Type} [Ring A] (b x y z : A) :
    comm b (tensor x y z) = tensor (comm b x) y z + tensor x (comm b y) z + tensor x y (comm b z) := by
  unfold tensor
  rw [lie,lie b x y,add_c]

theorem tensor_pair {A T : Type} [Ring A] [StarRing A] [AddCommGroup T]
    (G : Pairing A T) {z : A} (hz : star z = z) (x y w : A) :
    G.g (tensor x y z) w = G.g (comm x y) (comm w z) := by
  rw [tensor,switch _ z,map_neg,AddMonoidHom.neg_apply,ad_pair,hz,switch z w,map_neg,neg_neg]

theorem pair_symmetry {A T : Type} [Ring A] [StarRing A] [AddCommGroup T]
    (G : Pairing A T) {x z : A} (hx : star x = x) (hz : star z = z) (y w : A) :
    G.g (tensor x y z) w = G.g (tensor z w x) y := by
  rw [tensor_pair G hz,tensor_pair G hx,switch w z,switch y x,map_neg,map_neg,G.symm]

theorem comm_smooth {E : Type} [AddCommGroup E] [Module R E] [TopologicalSpace E]
    {f g : E → M} (hf : SmoothMap (matAxes B n) f) (hg : SmoothMap (matAxes B n) g) :
    SmoothMap (matAxes B n) (fun t => comm (f t) (g t)) :=
  smooth_minus _ (mul_smooth B hf hg) (mul_smooth B hg hf)

def curvatureField (X Y Z : Sec) : Sec :=
  ⟨fun p => tensor (X.val p) (Y.val p) (Z.val p),
   fun _ hp => tangent_tensor (X.property.1 _ hp) (Y.property.1 _ hp) (Z.property.1 _ hp),
   fun i => comm_smooth B (comm_smooth B (X.property.2 i) (Y.property.2 i)) (Z.property.2 i)⟩

theorem tensor_derivative (A X Y Z : Sec) (p : Base) :
    ambientD B A (curvatureField B X Y Z) p.val =
      tensor (ambientD B A X p.val) (Y.val p.val) (Z.val p.val) +
      tensor (X.val p.val) (ambientD B A Y p.val) (Z.val p.val) +
      tensor (X.val p.val) (Y.val p.val) (ambientD B A Z p.val) := by
  apply velocity_spec B p.property (A.property.1 _ p.property)
  intro z h0 hz hm
  have h (W : Sec) := velocity_response B p.property (A.property.1 _ p.property) W z h0 hz hm
  have he := slope_comm (slope_comm (h X) (h Y)) (h Z)
  rw [h0,add_c] at he
  exact he

/-- Parallel curvature for arbitrary smooth vector fields, expressed using
the section connection and its actual iterated curvature. -/
theorem parallel (A X Y Z : Sec) (p : Base) :
    connection B A (curvatureField B X Y Z) p =
    curvature B (covField B A X) Y Z p + curvature B X (covField B A Y) Z p +
    curvature B X Y (covField B A Z) p := by
  rw [curvature_formula,curvature_formula,curvature_formula,connection,
    cov_eq B A _ p.property,tensor_derivative]
  change _ - comm (comm (A.val p.val) p.val) (tensor (X.val p.val) (Y.val p.val) (Z.val p.val)) =
    tensor (cov B A.val X.val p.val) (Y.val p.val) (Z.val p.val) +
    tensor (X.val p.val) (cov B A.val Y.val p.val) (Z.val p.val) +
    tensor (X.val p.val) (Y.val p.val) (cov B A.val Z.val p.val)
  rw [cov_eq B A X p.property,cov_eq B A Y p.property,cov_eq B A Z p.property,tensor_lie]
  simp only [tensor,bend,sub_c,c_sub]
  abel

theorem field_curvature (g : Geodesic B p v) (e : Field B p v W U) (t : R) :
    ∃ (X Y : Sec) (z : Base), z.val = p t ∧ X.val (p t) = W t ∧ Y.val (p t) = v t ∧
      Along B p v U t (-(curvature B X Y Y z)) := by
  obtain ⟨X,hx⟩ := extension B (g.1 t) (e.1.1 t)
  obtain ⟨Y,hy⟩ := extension B (g.1 t) (curve_tangent B g t)
  refine ⟨X,Y,⟨_,g.1 t⟩,rfl,hx,hy,?_⟩
  rw [curvature_formula]
  simp only [hx,hy]
  exact e.2.2.2 t

end CutLocus47.ProjectiveNoChoice.Curvature

/- Source CutLocus/ProjectiveJacobiOperator.lean -/
namespace CutLocus47.ProjectiveNoChoice.Curvature
open Calculus Ambient Affine Scalar Reciprocal Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
  [Collect J] [Listing J] [DecidableEq J] [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
local notation "Base" => image n K R
local notation "Sec" => Fields.Section B n
local notation "E₀" => Model n J R
open Jacobi Maps Rotation Fields
variable {x u h k : Fin (n+1) → K} {r : R}

theorem act_mul (a b : M) (x : I → K) :
    action (a*b) x = action b (action a x) := by
  funext j
  simp only [action,row,entry_mul,mul_total,total_mul,mul_assoc]
  exact exchange (fun i k => x i * (entry a i k * entry b k j))

theorem act_phase (a : M) (x : I → K) (b : K) :
    action a (phase b x) = phase b (action a x) := by
  funext j
  simp only [action,row,phase,mul_assoc,mul_total]

theorem act_jet (x u h : I → K) :
    action (put (DP x u)) h = phase (corr x h) u + phase (corr u h) x := row_DP h x u

theorem act_same (hx : corr x x = 1) (hu : corr x u = 0) :
    action (put (DP x u)) x = u := row_horizontal hx hu

theorem act_back (f : Frame x u) : action (put (DP x u)) u = x := by
  rw [act_jet,f.perp,f.axis,phase_zero,zero_add]
  exact funext (fun i => one_mul (x i))

theorem act_cross (f : Frame x u) (hh : corr x h = 0) (he : star (corr u h) = -corr u h) :
    action (tensor (put (DP x h)) (put (DP x u)) (put (DP x u))) x =
      h + (phase (corr u h) u + phase (corr u h) u + phase (corr u h) u) := by
  have k : corr h u = -corr u h := (corr_star _ _).symm.trans he
  have hu : action (put (DP x u)) h = phase (corr u h) x := by rw [act_jet,hh,phase_zero,zero_add]
  have hk : action (put (DP x h)) u = phase (-(corr u h)) x := by rw [act_jet,f.perp,phase_zero,zero_add,k]
  unfold tensor comm
  simp only [act_sub,act_mul,act_same f.base hh,act_same f.base f.perp,act_back f,
    hu,hk,act_phase]
  have sub (a : M) (v w : I → K) : action a (v-w) = action a v - action a w := by
    funext j
    simp only [action,row,Pi.sub_apply,sub_mul,total_sub]
  rw [sub,act_phase,act_phase,act_same f.base f.perp]
  funext j
  simp only [Pi.sub_apply,Pi.add_apply,phase,neg_mul]
  abel

theorem operator_row (f : Frame x u) (hh : corr x h = 0) (he : star (corr u h) = -corr u h) :
    tensor (put (DP x h)) (put (DP x u)) (put (DP x u)) =
    put (DP x (h + (phase (corr u h) u + phase (corr u h) u + phase (corr u h) u))) := by
  have ht := tangent_tensor (jet_tangent f.base hh) (jet_tangent f.base f.perp) (jet_tangent f.base f.perp)
  have ej := (tangent_row f.base ((tangent_iff x _).mp ht)).2
  rw [← act_cross f hh he]
  exact congrArg put ej.symm

theorem eigen_one (f : Frame x u) (hh : corr x h = 0) (hu : corr u h = 0) :
    tensor (put (DP x h)) (put (DP x u)) (put (DP x u)) = put (DP x h) := by
  rw [operator_row f hh (by rw [hu,star_zero,neg_zero]),hu,phase_zero,zero_add,zero_add,add_zero]

theorem eigen_four (D : Parts R K) (f : Frame x u) (b : Skew K) :
    tensor (put (DP x (phase b.val u))) (put (DP x u)) (put (DP x u)) =
      (((1:R)+1)+(1+1)) • put (DP x (phase b.val u)) := by
  have hh : corr x (phase b.val u) = 0 := by rw [corr_phase,f.perp,mul_zero]
  have he : corr u (phase b.val u) = b.val := by rw [corr_phase,f.axis,mul_one]
  rw [operator_row f hh (by rw [he,b.property]),he,← jet_scale D,add_smul,add_smul,one_smul]
  rw [add_assoc (phase b.val u) (phase b.val u)]
  simp only [add_assoc]

theorem eigen_zero (v : M) : tensor v v v = 0 := by rw [tensor,c_self,zero_c]

theorem skew_corr (D : Parts R K) {b : K} (h : D.re b = 0) : star b = -b := by
  have e := D.image b
  rw [h,zero_add,zero_smul] at e
  exact eq_neg_of_add_eq_zero_right e.symm

theorem jacobi_splitting (D : Parts R K) (f : Frame x u) (hh : corr x h = 0) :
    ∃ (a : R) (b : Skew K) (y : I → K),
      corr x y = 0 ∧ corr u y = 0 ∧
      put (DP x h) = a • put (DP x u) + put (DP x (phase b.val u)) + put (DP x y) := by
  let a := D.re (corr u h)
  let k := remainder D u h
  let b : Skew K := ⟨corr u k,remainder_skew D f h⟩
  let y := k - phase b.val u
  refine ⟨a,b,y,?_,?_,?_⟩
  · unfold y
    rw [corr_sub,remainder_perp D f hh,corr_phase,f.perp,mul_zero,sub_zero]
  · unfold y
    rw [corr_sub,corr_phase,f.axis,mul_one]
    exact sub_self _
  · rw [← jet_scale D,← jet_add,← jet_add,add_assoc]
    unfold y
    rw [add_sub_cancel]
    exact congrArg (fun z => put (DP x z)) (add_sub_cancel (a • u) h).symm

end CutLocus47.ProjectiveNoChoice.Curvature

/- Source CutLocus/ProjectiveSectional.lean -/
namespace CutLocus47.ProjectiveNoChoice.Curvature
open Calculus Ambient Affine Scalar Reciprocal Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
  [Collect J] [Listing J] [DecidableEq J] [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
local notation "Base" => image n K R
local notation "Sec" => Fields.Section B n
local notation "E₀" => Model n J R
open Jacobi Maps Rotation Fields
variable {x u h k : Fin (n+1) → K} {r : R}

variable (D)
/-- Sectional curvature evaluated on an orthonormal ordered pair, first
argument the direction of the unit ray. -/
def sectional (D : Parts R K) (U W : M) := form D (tensor W U U) W

theorem section_formula (f : Frame x u) (k : Frame x h) (he : D.re (corr u h) = 0) :
    sectional D (put (DP x u)) (put (DP x h)) =
    1+(D.norm.q (corr u h)+D.norm.q (corr u h)+D.norm.q (corr u h)) := by
  have ht : corr x (phase (corr u h) u) = 0 := by rw [corr_phase,f.perp,mul_zero]
  have hh : form D (put (DP x h)) (put (DP x (phase (corr u h) u))) = D.norm.q (corr u h) := by
    rw [metric_row D f.base k.perp ht,corr_phase,← corr_star u h,D.norm.right,re_scalar]
  rw [sectional,operator_row f k.perp (skew_corr D he),form_symm]
  simp only [jet_add,form_add,hh,(unit_frame D k).2]

theorem section_bounds {p U W : M} (hp : p ∈ Base) (hu : UnitSpeed D p U)
    (hw : UnitSpeed D p W) (he : form D U W = 0) :
    1 ≤ sectional D U W ∧ sectional D U W ≤ (1+1)+(1+1) := by
  obtain ⟨x,hx,rfl⟩ := hp
  obtain ⟨u,f,rfl⟩ := frame_rep D hx hu
  obtain ⟨h,k,rfl⟩ := frame_rep D hx hw
  rw [metric_row D hx f.perp k.perp] at he
  rw [section_formula D f k he]
  have h0 := D.norm.nonneg (corr u h)
  have h1 := Scalar.schwarz D.norm f.axis k.axis
  refine ⟨le_add_of_nonneg_right (add_nonneg (add_nonneg h0 h0) h0),?_⟩
  exact (add_le_add le_rfl (add_le_add (add_le_add h1 h1) h1)).trans_eq (by abel)

theorem section_min (f : Frame x u) (k : Frame x h) (he : D.re (corr u h) = 0) :
    sectional D (put (DP x u)) (put (DP x h)) = 1 ↔ corr u h = 0 := by
  rw [section_formula D f k he]
  constructor
  · intro e
    have e' := add_left_cancel (e.trans (add_zero _).symm)
    have h0 := D.norm.nonneg (corr u h)
    exact D.norm.definite _ (le_antisymm
      ((le_add_of_nonneg_left (add_nonneg h0 h0)).trans_eq e') h0)
  · intro e
    rw [e,norm_zero,zero_add,zero_add,add_zero]

theorem section_max (f : Frame x u) (k : Frame x h) (he : D.re (corr u h) = 0) :
    sectional D (put (DP x u)) (put (DP x h)) = (1+1)+(1+1) ↔
      ∃ b : Skew K, h = phase b.val u := by
  rw [section_formula D f k he]
  constructor
  · intro e
    have h1 := Scalar.schwarz D.norm f.axis k.axis
    have hq : D.norm.q (corr u h) = 1 := by
      apply le_antisymm h1
      apply noGt
      intro h'
      have hc := add_lt_add (add_lt_add h' h') h'
      exact (add_lt_add_right hc (1:R)).ne (e.trans (by abel))
    refine ⟨⟨corr u h,skew_corr D he⟩,?_⟩
    apply sub_eq_zero.mp
    apply row_definite D.norm
    have ha := residual D.norm f.axis k.axis
    dsimp only at ha
    rw [hq,sub_self,zero_smul] at ha
    exact ha
  · rintro ⟨b,rfl⟩
    have e : corr u (phase b.val u) = b.val := by rw [corr_phase,f.axis,mul_one]
    have hh := k.axis
    rw [corr_self_phase f.axis,D.norm.right] at hh
    have hq : D.norm.q b.val = 1 := scalar_faithful (hh.trans (one_smul R (1:K)).symm) D.norm.nonzero
    rw [e,hq];abel

section Real
variable [StarRing R] [TrivialStar R] [ContinuousStar R] [Separated R] [PathActions R R] [PathProduct R R]

theorem constant_one {p U W : Mat (Fin (n+1)) R} (hp : p ∈ image n R R)
    (hu : UnitSpeed realParts p U) (hw : UnitSpeed realParts p W) (he : form realParts U W = 0) :
    sectional realParts U W = 1 := by
  obtain ⟨x,hx,rfl⟩ := hp
  obtain ⟨u,f,rfl⟩ := frame_rep realParts hx hu
  obtain ⟨h,k,rfl⟩ := frame_rep realParts hx hw
  rw [metric_row realParts hx f.perp k.perp] at he
  exact (section_min realParts f k he).mpr he
end Real

end CutLocus47.ProjectiveNoChoice.Curvature

/- Source CutLocus/ProjectiveRowTransport.lean -/
namespace CutLocus47.ProjectiveNoChoice.Curvature
open Calculus Ambient Affine Scalar Reciprocal Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
  [Collect J] [Listing J] [DecidableEq J] [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
local notation "Base" => image n K R
local notation "Sec" => Fields.Section B n
local notation "E₀" => Model n J R
open Jacobi Maps Rotation Fields
variable {x u h k : Fin (n+1) → K} {r : R}

def zeta (x u : I → K) (t : R) := turn x u (C t) (S t)
def eta (x u : I → K) (t : R) := turn x u (-S t) (C t)

theorem stable_perp (_D : Parts R K) (hx : corr x h = 0) (hu : corr u h = 0) (c s : R) :
    corr (turn x u c s) h = 0 := by
  rw [← corr_star,turn,corr_add,corr_scale,corr_scale,← corr_star x h,← corr_star u h,
    hx,hu,star_zero,smul_zero,smul_zero,zero_add,star_zero]

theorem act_p (x h : I → K) : action (put (P x)) h = phase (corr x h) x := row_P h x

theorem spin_base (f : Frame x u) :
    -action (comm (put (DP x u)) (put (P x))) x = u := by
  rw [comm,act_sub,act_mul,act_mul,act_same f.base f.perp,act_p,act_p,f.base,f.perp,
    phase_zero,show phase 1 x = x from funext (fun i => one_mul (x i)),
    act_same f.base f.perp,zero_sub,neg_neg]

theorem spin_axis (f : Frame x u) :
    action (comm (put (DP x u)) (put (P x))) u = x := by
  rw [comm,act_sub,act_mul,act_mul,act_back f,act_p,act_p,f.base,f.perp,phase_zero,
    show phase 1 x = x from funext (fun i => one_mul (x i))]
  have he (a : M) : action a 0 = 0 := by
    funext i
    simp only [action,row,Pi.zero_apply,zero_mul,total_zero]
  rw [he,sub_zero]

theorem spin_perp (hx : corr x h = 0) (hu : corr u h = 0) :
    action (comm (put (DP x u)) (put (P x))) h = 0 := by
  have he (a : M) : action a 0 = 0 := by
    funext i
    simp only [action,row,Pi.zero_apply,zero_mul,total_zero]
  rw [comm,act_sub,act_mul,act_mul,act_jet,act_p x h,hx,hu,phase_zero,phase_zero,
    zero_add,he,he,sub_zero]

theorem jet_comm {b : M} (hb : star b = -b) (x y : I → K) :
    comm b (put (DP x y)) = put (DP (-action b x) y) + put (DP x (-action b y)) := by
  simp only [← outer_jet,outer_star,c_add,outer_comm hb]
  abel

theorem jet_derives (D : Parts R K) {a b : R → I → K} (ha : RowSlope a x) (hb : RowSlope b u) :
    Slope (fun t => put (DP (a t) (b t))) (put (DP x (b 0)) + put (DP (a 0) u)) := by
  apply (coordinates (R := R) (ι := I) (K := K)).slope
    (f := fun t => DP (a t) (b t)) (v := DP x (b 0) + DP (a 0) u)
  intro i j
  have hh := (((ha i).conjugate D.norm.conjugate).product (hb j)).add
    (((hb i).conjugate D.norm.conjugate).product (ha j))
  change Slope (fun t => star (a t i) * b t j + star (b t i) * a t j) _
  refine Eq.mp (congrArg (Slope (fun t => star (a t i)*b t j + star (b t i)*a t j)) ?_) hh
  simp only [DP,Pi.add_apply]
  abel

/-- Transport of a row b*u + y where y is perpendicular over the full
coefficient algebra to the two rows of the geodesic. -/
def carry (x u : I → K) (b : K) (y : I → K) (t : R) :=
  put (DP (zeta x u t) (phase b (eta x u t) + y))

theorem carry_start (x u : I → K) (b : K) (y : I → K) :
    carry x u b y (0:R) = put (DP x (phase b u + y)) := by
  rw [carry,zeta,eta,cos_origin,sin_origin,neg_zero,turn_cut,turn,one_smul,zero_smul,add_zero]

theorem carry_parallel (f : Frame x u) (hx : corr x h = 0) (hu : corr u h = 0) (b : K) :
    Covariant B (track x u) (speed x u) (carry x u b h) (fun _ => 0) := by
  let : PathActions R R := scalar_actions
  have g := track_geodesic B f
  have fr (t : R) : Frame (zeta x u t) (eta x u t) := rotating_frame D f t
  refine (covariant_iff B g).mpr ⟨fun t => jet_tangent (fr t).base ?_,fun t => ?_⟩
  · change corr (zeta x u t) (phase b (eta x u t) + h) = 0
    rw [corr_add,corr_phase,(fr t).perp,mul_zero,zero_add]
    exact stable_perp D hx hu _ _
  · have ha : RowSlope (fun s => zeta x u (t+s)) (eta x u t) :=
      d_ray (angle (oscillator R) D.norm) (trig _ _) x u t
    have hc : RowSlope (fun s => eta x u (t+s)) (-(zeta x u t)) :=
      d_tangentRay (angle (oscillator R) D.norm) (trig _ _) x u t
    have hd : RowSlope (fun s => phase b (eta x u (t+s)) + h) (-(phase b (zeta x u t))) := by
      intro i
      simpa only [zero_mul,zero_add,add_zero,Pi.neg_apply,Pi.add_apply,phase,mul_neg] using
        (((slope_const R b).product (hc i)).add (slope_const R (h i)))
    have he := jet_derives D ha hd
    simp only [add_zero] at he
    let A := spin (track x u) (speed x u) t
    have e1 : -action A (zeta x u t) = eta x u t := spin_base (fr t)
    have e2 : action A (eta x u t) = zeta x u t := spin_axis (fr t)
    have e3 : action A h = 0 := spin_perp (stable_perp D hx hu (C t) (S t))
      (stable_perp D hx hu (-S t) (C t))
    have add (y z : I → K) : action A (y+z) = action A y + action A z := by
      funext j
      simp only [action,row,Pi.add_apply,add_mul,total_add]
    change Slope _ (0 + comm A (put (DP (zeta x u t) (phase b (eta x u t)+h))))
    rw [zero_add,jet_comm (show star A = -A from spin_skew B g t),e1,add,act_phase,e2,e3,add_zero]
    exact he

end CutLocus47.ProjectiveNoChoice.Curvature

/- Source CutLocus/ProjectiveTransport.lean -/
namespace CutLocus47.ProjectiveNoChoice.Curvature
open Calculus Ambient Affine Scalar Reciprocal Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
  [Collect J] [Listing J] [DecidableEq J] [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
local notation "Base" => image n K R
local notation "Sec" => Fields.Section B n
local notation "E₀" => Model n J R

open Fields
variable {p v W U Z H : R → Mat (Fin (n+1)) K}
open Jacobi Rotation
variable {x u h : Fin (n+1) → K} {r : R} {w : Mat (Fin (n+1)) K}

theorem undo_turn (x u : I → K) (t : R) :
    turn (zeta x u t) (eta x u t) (Rotation.C t) (-S t) = x ∧
    turn (zeta x u t) (eta x u t) (S t) (Rotation.C t) = u := by
  have e : S t * S t + Rotation.C t * Rotation.C t = 1 := (add_comm _ _).trans (circle_law t)
  constructor
  · rw [zeta,eta,turn,turn,turn,smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,
      add_add_add_comm,← add_smul,← add_smul,neg_mul_neg,circle_law,neg_mul,mul_comm (S t) (Rotation.C t),
      add_neg_cancel,one_smul,zero_smul,add_zero]
  · rw [zeta,eta,turn,turn,turn,smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,
      add_add_add_comm,← add_smul,← add_smul,e,mul_neg,mul_comm (S t) (Rotation.C t),add_neg_cancel,
      zero_smul,one_smul,zero_add]

theorem carry_through (f : Frame x u) (t : R) (hw : Tangent (track x u t) w) :
    ∃ Y, Covariant B (track x u) (speed x u) Y (fun _ => 0) ∧ Y t = w := by
  let z := zeta x u t
  let a := eta x u t
  have k : Frame z a := rotating_frame D f t
  obtain ⟨h,hh,rfl⟩ := jet_rep k.base hw
  let b := corr a h
  let y := h - phase b a
  have hz : corr z y = 0 := by unfold y; rw [corr_sub,hh,corr_phase,k.perp,mul_zero,sub_zero]
  have ha : corr a y = 0 := by unfold y;rw [corr_sub,corr_phase,k.axis,mul_one];exact sub_self _
  have hx : corr x y = 0 := by rw [← (undo_turn x u t).1];exact stable_perp D hz ha _ _
  have hu : corr u y = 0 := by rw [← (undo_turn x u t).2];exact stable_perp D hz ha _ _
  refine ⟨_,carry_parallel B f hx hu b,?_⟩
  exact congrArg (fun k => put (DP z k)) (add_sub_cancel (phase b a) h)

theorem parallel_metric (g : Geodesic B p v)
    (h : Covariant B p v W (fun _ => 0)) (k : Covariant B p v Z (fun _ => 0)) (s t : R) :
    form D (W t) (Z t) = form D (W s) (Z s) := by
  let : PathActions R R := scalar_actions
  have hv := ((covariant_iff B g).mp h).2
  have hu := ((covariant_iff B g).mp k).2
  have hd : Derives (fun r => form D (W r) (Z r)) (fun _ => 0) := by
    intro r
    have e := ((frob_laws D).derives hv hu) r
    let G := frobenius D (ι := I)
    let a := spin p v r
    change Slope _ (G.g (0 + comm a (W r)) (Z r) + G.g (W r) (0 + comm a (Z r))) at e
    rw [zero_add,zero_add,ad_pair,show star a = -a from spin_skew B g r,neg_c,map_neg,neg_add_cancel] at e
    exact e
  exact (scalar_constancy _ hd t).trans (scalar_constancy _ hd s).symm

theorem parallel_sum (g : Geodesic B p v)
    (h : Covariant B p v W (fun _ => 0)) (k : Covariant B p v Z (fun _ => 0)) (a b : R) :
    Covariant B p v (fun t => a • W t + b • Z t) (fun _ => 0) := by
  obtain ⟨ht,hh⟩ := (covariant_iff B g).mp h
  obtain ⟨kt,kh⟩ := (covariant_iff B g).mp k
  refine (covariant_iff B g).mpr ⟨fun t =>
    tang_add (tang_scale (D := D) (ht t) a) (tang_scale (D := D) (kt t) b), fun t => ?_⟩
  have e := ((motion_scale hh (derivative_const a)) t).add ((motion_scale kh (derivative_const b)) t)
  simpa only [zero_smul,smul_zero,zero_add,c_add] using e

theorem parallel_unique (g : Geodesic B p v)
    (h : Covariant B p v W (fun _ => 0)) (k : Covariant B p v Z (fun _ => 0)) (s : R)
    (he : W s = Z s) : W = Z := by
  have hd : Covariant B p v (fun t => W t-Z t) (fun _ => 0) := by
    simpa only [one_smul,neg_one_smul,sub_eq_add_neg] using parallel_sum B g h k 1 (-1)
  funext t
  have e := parallel_metric B g hd hd s t
  simp only [he,sub_self,g_zero] at e
  exact sub_eq_zero.mp ((frobenius D).separating _ e)

/-- Arbitrary prescribed value, including at a conjugate time. The result
with s and t interchanged gives surjectivity of the transport. -/
theorem parallel_ivp (g : UnitRay B p v) (s : R) (hw : Tangent (p s) w) :
    ∃! Y, Covariant B p v Y (fun _ => 0) ∧ Y s = w := by
  obtain ⟨x,u,f,rfl,rfl⟩ := represent B g
  obtain ⟨Y,hy,he⟩ := carry_through B f s hw
  exact ⟨Y,⟨hy,he⟩,fun _ k => parallel_unique B g.1 k.1 hy s (k.2.trans he.symm)⟩

end CutLocus47.ProjectiveNoChoice.Curvature

/- Source CutLocus/ProjectiveModes.lean -/
namespace CutLocus47.ProjectiveNoChoice.Curvature
open Calculus Ambient Affine Scalar Reciprocal Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
  [Collect J] [Listing J] [DecidableEq J] [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
local notation "Base" => image n K R
local notation "Sec" => Fields.Section B n
local notation "E₀" => Model n J R

open Fields
variable {p v W U Z H : R → Mat (Fin (n+1)) K}
open Jacobi Rotation
variable {x u h : Fin (n+1) → K} {r : R} {w : Mat (Fin (n+1)) K}

theorem phase_turn (b : K) (x y : I → K) (c s : R) :
    phase b (turn x y c s) = c • phase b x + s • phase b y := by
  funext i
  simp only [phase,turn,Pi.smul_apply,Pi.add_apply,mul_add,mul_smul_comm]

theorem phase_component (D : Parts R K) (x u : I → K) (b : Skew K) (t : R) :
    put (DP (zeta x u t) (phase b.val u)) = Rotation.C t • carry x u b.val 0 t := by
  have he := congrArg (phase b.val) (undo_turn x u t).2
  rw [phase_turn] at he
  conv => lhs;rw [← he]
  rw [jet_add,jet_scale D,DP_phase _ b.val b.property,show put (0 : I → I → K) = 0 from rfl,
    smul_zero,zero_add,jet_scale D,carry,add_zero]

theorem mode_formula (D : Parts R K) (f : Frame x u) (hh : corr x h = 0) (b : Skew K)
    (y : I → K) (he : remainder D u h = phase b.val u + y) (t : R) :
    wave D x u h t =
    (t * D.re (corr u h)) • speed x u t +
    ((S t * Rotation.C t) • carry x u b.val 0 t + S t • carry x u 0 y t) := by
  rw [wave_split D f hh,angular_orbit f (remainder_perp D f hh) (remainder_skew D f h),
    he,jet_scale D,jet_add]
  change _ + S t • (put (DP (zeta x u t) (phase b.val u)) + put (DP (zeta x u t) y)) = _
  rw [phase_component D,smul_add,smul_smul,show carry x u 0 y t = put (DP (zeta x u t) y) by rw [carry,phase_zero,zero_add]]

theorem carrying_four (D : Parts R K) (f : Frame x u) (b : Skew K) (t : R) :
    tensor (carry x u b.val 0 t) (speed x u t) (speed x u t) =
      ((1+1:R)+(1+1)) • carry x u b.val 0 t := by
  rw [carry,add_zero]
  exact eigen_four D (rotating_frame D f t) b

theorem carrying_one (D : Parts R K) (f : Frame x u) (hx : corr x h = 0) (hu : corr u h = 0) (t : R) :
    tensor (carry x u 0 h t) (speed x u t) (speed x u t) = carry x u 0 h t := by
  rw [carry,phase_zero,zero_add]
  exact eigen_one (rotating_frame D f t) (stable_perp D hx hu _ _) (stable_perp D hx hu _ _)

/-- Parallel eigendirections and the scalar coefficients of a Jacobi field
with vanishing initial value. Zero components are permitted. -/
def Modal (p v W U : R → M) :=
  ∃ (a : R) (F Y : R → M), Covariant B p v F (fun _ => 0) ∧ Covariant B p v Y (fun _ => 0) ∧
    (∀ t, tensor (F t) (v t) (v t) = ((1+1:R)+(1+1)) • F t) ∧
    (∀ t, tensor (Y t) (v t) (v t) = Y t) ∧
    U 0 = a • v 0 + (F 0 + Y 0) ∧
    ∀ t, W t = (t*a) • v t + ((S t * Rotation.C t) • F t + S t • Y t)

theorem modal (g : UnitRay B p v) (e : Field B p v W U) (h0 : W 0 = 0) :
    Modal B p v W U := by
  obtain ⟨x,u,f,rfl,rfl⟩ := represent B g
  have hw := e.2.1 0
  rw [track_start] at hw
  obtain ⟨h,hh,he⟩ := jet_rep f.base hw
  have hw' := wave_unique B f hh e h0 he.symm
  let k := remainder D u h
  let b : Skew K := ⟨corr u k,remainder_skew D f h⟩
  let y := k - phase b.val u
  have hx : corr x y = 0 := by
    unfold y
    rw [corr_sub,remainder_perp D f hh,corr_phase,f.perp,mul_zero,sub_zero]
  have hu : corr u y = 0 := by
    unfold y
    rw [corr_sub,corr_phase,f.axis,mul_one];exact sub_self _
  have hy : remainder D u h = phase b.val u + y := (add_sub_cancel (phase b.val u) k).symm
  have hz (a : I → K) : corr a 0 = 0 := by simp only [corr,Pi.zero_apply,zero_mul,total_zero]
  refine ⟨D.re (corr u h),_,_,carry_parallel B f (hz x) (hz u) b.val,
    carry_parallel B f hx hu 0,carrying_four D f b,carrying_one D f hx hu,?_,?_⟩
  · rw [← he,speed_start,carry_start,carry_start,phase_zero,zero_add,add_zero,
      ← jet_scale D,← jet_add,← jet_add,← hy,remainder,add_sub_cancel]
  · rw [hw']
    exact mode_formula D f hh b y hy

end CutLocus47.ProjectiveNoChoice.Curvature

/- Source CutLocus/ProjectiveHyperplane.lean -/
namespace CutLocus47.ProjectiveNoChoice.Curvature
open Calculus Ambient Affine Scalar Reciprocal Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]

/-- An explicit linear parametrization of the entire given set. -/
structure CoordinatesOn (R : Type) [CommRing R] {T : Type} [Add T] [SMul R T]
    (P : T → Prop) (V : Type) [Add V] [SMul R V] where
  param : V → T
  inj : Function.Injective param
  plus : ∀ a b, param (a+b) = param a + param b
  scale : ∀ (t : R) a, param (t • a) = t • param a
  range : ∀ w, P w ↔ ∃ a, param a = w

variable {m : ℕ}
theorem nonzero_entry {d : Fin m → R} (hd : d ≠ 0) : ∃ i, d i ≠ 0 := by
  have aux (l : List (Fin m)) : (∀ i ∈ l, d i = 0) ∨ ∃ i, d i ≠ 0 := by
    induction l with
    | nil => exact .inl (fun i hi => False.elim (List.not_mem_nil hi))
    | cons i l ih =>
      rcases EqCases.split (d i) 0 with hi|hi
      · rcases ih with h|h
        · refine .inl ?_
          intro j hj
          rcases List.mem_cons.mp hj with rfl|k
          · exact hi
          · exact h j k
        · exact .inr h
      · exact .inr ⟨i,hi⟩
  exact (aux (List.finRange m)).resolve_left (fun h => hd (funext (fun i => h i (List.mem_finRange i))))

def kill (d : Fin m → R) (L : (Fin m → R) → R) (x : Fin m → R) := x - L x • d

theorem kill_mem {d : Fin m → R} {L : (Fin m → R) → R}
    (ha : ∀ x y, L (x+y) = L x+L y) (hs : ∀ (t : R) x, L (t • x) = t*L x)
    (hu : L d = 1) (x : Fin m → R) : L (kill d L x) = 0 := by
  have h := ha (kill d L x) (L x • d)
  rw [kill,sub_add_cancel,hs,hu,mul_one] at h
  have e := congrArg (· - L x) h.symm
  simpa only [kill,add_sub_cancel_right,sub_self] using e

theorem kill_shift {d : Fin m → R} {L : (Fin m → R) → R}
    (ha : ∀ x y, L (x+y) = L x+L y) (hs : ∀ (t : R) x, L (t • x) = t*L x)
    (hu : L d = 1) (x : Fin m → R) (a : R) : kill d L (x-a • d) = kill d L x := by
  have h := ha (x-a • d) (a • d)
  rw [sub_add_cancel,hs,hu,mul_one] at h
  rw [kill,kill,h,add_smul]
  abel

local instance realStar : StarRing R := starRingOfComm

theorem insert_add (i : Fin (m+1)) (a b : Fin m → R) :
    Affine.insert i 0 (a+b) = Affine.insert i 0 a + Affine.insert i 0 b := by
  funext j
  rcases slots i j with rfl|⟨k,rfl⟩
  · rw [Pi.add_apply,insert_pivot,insert_pivot,insert_pivot,zero_add]
  · rw [Pi.add_apply,insert_slot,insert_slot,insert_slot,Pi.add_apply]

theorem insert_scale (i : Fin (m+1)) (a : Fin m → R) (t : R) :
    Affine.insert i 0 (t • a) = t • Affine.insert i 0 a := by
  funext j
  rcases slots i j with rfl|⟨k,rfl⟩
  · rw [Pi.smul_apply,insert_pivot,insert_pivot,smul_zero]
  · rw [Pi.smul_apply,insert_slot,insert_slot,Pi.smul_apply]

/-- Split a hyperplane using any nonzero coordinate of a supplied vector
with L(d)=1. No basis extension or general finite-rank theorem is needed. -/
theorem hyperplane {d : Fin m → R} {L : (Fin m → R) → R}
    (ha : ∀ x y, L (x+y) = L x+L y) (hs : ∀ (t : R) x, L (t • x) = t*L x)
    (hu : L d = 1) :
    Nonempty (CoordinatesOn R (fun x => L x = 0) (Fin (m-1) → R)) := by
  have hd : d ≠ 0 := by
    intro e
    have h := hs 0 d
    rw [zero_smul,zero_mul] at h
    rw [e,h] at hu
    exact Scalar.one_pos.ne hu
  cases m with
  | zero =>
    obtain ⟨i,_⟩ := nonzero_entry hd
    exact Fin.elim0 i
  | succ k =>
    obtain ⟨i,hi⟩ := nonzero_entry hd
    let u := fun a : Fin k → R => Affine.insert i 0 a
    change Nonempty (CoordinatesOn R (fun x => L x = 0) (Fin k → R))
    refine ⟨⟨fun a => kill d L (u a),?_,?_,?_,?_⟩⟩
    · intro a b he
      have e := congrFun he i
      simp only [kill,u,Pi.sub_apply,insert_pivot,Pi.smul_apply,smul_eq_mul,zero_sub,neg_inj] at e
      have hh : L (u a) = L (u b) := cancel_scale hi (by
        rw [smul_eq_mul,smul_eq_mul,mul_comm (d i),mul_comm (d i)];exact e)
      change u a - L (u a) • d = u b - L (u b) • d at he
      rw [hh] at he
      have h' : u a = u b := by
        have q := congrArg (· + L (u b) • d) he
        simpa only [sub_add_cancel] using q
      funext j
      simpa only [u,insert_slot] using congrFun h' (slot i j)
    · intro a b
      unfold u kill
      rw [insert_add,ha,add_smul]
      abel
    · intro t a
      unfold u kill
      rw [insert_scale,hs,smul_sub,smul_smul]
    · intro x
      constructor
      · intro hx
        let y := x - (x i * recip (d i)) • d
        have hy : y i = 0 := by
          unfold y
          rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,law _ hi,mul_one,sub_self]
        let a := fun j => y (slot i j)
        have he : u a = y := by
          funext j
          unfold u
          rcases slots i j with rfl|⟨j,rfl⟩
          · rw [insert_pivot,hy]
          · exact insert_slot i 0 a j
        refine ⟨a,?_⟩
        rw [he,kill_shift ha hs hu,kill,hx,zero_smul,sub_zero]
      · rintro ⟨a,rfl⟩
        exact kill_mem ha hs hu _

end CutLocus47.ProjectiveNoChoice.Curvature

/- Source CutLocus/ProjectiveDimensions.lean -/
namespace CutLocus47.ProjectiveNoChoice.Curvature
open Calculus Ambient Affine Scalar Reciprocal Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
  [Collect J] [Listing J] [DecidableEq J] [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
local notation "Base" => image n K R
local notation "Sec" => Fields.Section B n
local notation "E₀" => Model n J R

open Fields
variable {p v W U Z H : R → Mat (Fin (n+1)) K}
open Jacobi Rotation
variable {x u h : Fin (n+1) → K} {r : R} {w : Mat (Fin (n+1)) K}

/-- Reindex by disjoint unions, so every finite coordinate operation has a
small explicit inverse. -/
def realOrder (n : ℕ) : Fin n ≃ Fin n × Unit where
  toFun i := (i,())
  invFun p := p.1
  left_inv _ := rfl
  right_inv _ := rfl

def duplicate {A : Type} {m : ℕ} (e : Fin m ≃ A) : Fin (m+m) ≃ A × Bool :=
  finSumFinEquiv.symm.trans
    { toFun := fun p => Sum.elim (fun i => (e i,false)) (fun i => (e i,true)) p
      invFun := fun p => match p.2 with
        | false => Sum.inl (e.symm p.1)
        | true => Sum.inr (e.symm p.1)
      left_inv := by
        intro s
        cases s <;> simp only [Sum.elim_inl,Sum.elim_inr,e.symm_apply_apply]
      right_inv := by
        rintro ⟨a,_|_⟩ <;> simp only [Sum.elim_inl,Sum.elim_inr,e.apply_symm_apply] }

def complexOrder (n : ℕ) : Fin (n+n) ≃ Fin n × Bool := duplicate (Equiv.refl _)
def quaternionOrder (n : ℕ) : Fin ((n+n)+(n+n)) ≃ Fin n × (Bool × Bool) :=
  (duplicate (complexOrder n)).trans (Equiv.prodAssoc _ _ _)

variable {m : ℕ}
attribute [local instance 2150] modelSpace

include B in
theorem tangent_coordinates (e : Fin m ≃ Fin n × J) {q : M} (hq : q ∈ Base) :
    Nonempty (CoordinatesOn R (Tangent q) (Fin m → R)) := by
  obtain ⟨i,hi⟩ := cover D hq
  obtain ⟨d,a,H⟩ := chart_derivative B i
  let x := direct B i q
  have hq' : embed B i x = q := embed_direct B i hq hi
  let b := fun y : Fin m → R => fun j => y (e.symm j)
  refine ⟨⟨fun y => d x (b y),?_,fun _ _ => H.push.add x trivial _ _,
    fun _ _ => H.push.scale x trivial _ _,?_⟩⟩
  · intro y z he
    have h := congrArg (a (embed B i x)) he
    dsimp only at h
    rw [H.left,H.left] at h
    funext j
    simpa only [b,e.symm_apply_apply] using congrFun h (e j)
  · intro w
    constructor
    · intro hw
      have he : Tangent (embed B i x) w := hq'.symm ▸ hw
      refine ⟨fun j => a (embed B i x) w (e j),?_⟩
      simp only [b,e.apply_symm_apply,H.right x w he]
    · rintro ⟨y,rfl⟩
      exact hq' ▸ H.tangent x (b y)

include B in
theorem transverse_coordinates (e : Fin m ≃ Fin n × J) {q : M} (hq : q ∈ Base)
    (hw : UnitSpeed D q w) :
    Nonempty (CoordinatesOn R (fun z => Tangent q z ∧ form D w z = 0) (Fin (m-1) → R)) := by
  obtain ⟨a⟩ := tangent_coordinates B e hq
  obtain ⟨d,hd⟩ := (a.range w).mp hw.1
  let L := fun y => form D w (a.param y)
  have ha (x y) : L (x+y) = L x + L y := by unfold L;rw [a.plus,form_add]
  have hs (t : R) (x) : L (t • x) = t*L x := by unfold L;rw [a.scale,g_scale]
  have hu : L d = 1 := by unfold L;rw [hd,hw.2]
  obtain ⟨b⟩ := hyperplane ha hs hu
  refine ⟨⟨fun x => a.param (b.param x),a.inj.comp b.inj,?_,?_,?_⟩⟩
  · intro x y;rw [b.plus,a.plus]
  · intro t x;rw [b.scale,a.scale]
  · intro z
    constructor
    · rintro ⟨ht,hk⟩
      obtain ⟨y,rfl⟩ := (a.range _).mp ht
      obtain ⟨x,rfl⟩ := (b.range y).mp hk
      exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨(a.range _).mpr ⟨_,rfl⟩,(b.range _).mpr ⟨x,rfl⟩⟩

theorem kernel_sine (g : UnitRay B p v) (hr : 0 < r) (hs : S r = 0) :
    Kernel B p v r w ↔ Tangent (p 0) w ∧ form D (v 0) w = 0 := by
  obtain ⟨x,u,f,rfl,rfl⟩ := represent B g
  rw [track_start,speed_start]
  constructor
  · rintro hw
    obtain ⟨Y,V,hy,hy0,rfl,he⟩ := hw
    have ht := hy.2.1 0
    rw [track_start] at ht
    obtain ⟨h,hh,hk⟩ := jet_rep f.base ht
    rw [← hk,metric_row D f.base f.perp hh]
    exact ⟨jet_tangent f.base hh,(sine_wave D f hh hr hs).mp
      ((wave_kernel B f hh r).mp ⟨Y,V,hy,hy0,hk.symm,he⟩)⟩
  · rintro ⟨ht,he⟩
    obtain ⟨h,hh,rfl⟩ := jet_rep f.base ht
    rw [metric_row D f.base f.perp hh] at he
    exact (wave_kernel B f hh r).mpr ((sine_wave D f hh hr hs).mpr he)

theorem sine_multiplicity (e : Fin m ≃ Fin n × J) (g : UnitRay B p v) (hr : 0 < r) (hs : S r = 0) :
    Nonempty (CoordinatesOn R (Kernel B p v r) (Fin (m-1) → R)) := by
  have he : Kernel B p v r = (fun w => Tangent (p 0) w ∧ form D (v 0) w = 0) :=
    funext (fun _ => propext (kernel_sine B g hr hs))
  rw [he]
  exact transverse_coordinates B e (g.1.1 0) ⟨curve_tangent B g.1 0,g.2⟩

theorem cosine_multiplicity {V : Type} [Add V] [SMul R V] (h : Jacobi.PhaseIndex B n V)
    (g : UnitRay B p v) (hr : 0 < r) (hc : Rotation.C r = 0) :
    Nonempty (CoordinatesOn R (Kernel B p v r) V) := by
  obtain ⟨x,u,f,rfl,rfl⟩ := represent B g
  obtain ⟨k⟩ := h.multiplicity x f.base _ (unit_frame D f) r hr hc
  refine ⟨⟨k.param,k.inj,k.plus,k.scale,?_⟩⟩
  intro w
  rw [kernel_iff B g hr,track_start,speed_start]
  exact k.range w

end CutLocus47.ProjectiveNoChoice.Curvature

/- Source CutLocus/ProjectiveComparison.lean -/
namespace CutLocus47.ProjectiveNoChoice.Curvature
open Calculus Ambient Affine Scalar Reciprocal Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
attribute [local instance 2150] prodSpace
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
  [Collect J] [Listing J] [DecidableEq J] [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
local notation "M" => Mat (Fin (n+1)) K
local notation "I" => Fin (n+1)
local notation "Base" => image n K R
local notation "Sec" => Fields.Section B n
local notation "E₀" => Model n J R

open Fields
variable {p v W U Z H : R → Mat (Fin (n+1)) K}
open Jacobi Rotation
variable {x u h : Fin (n+1) → K} {r : R} {w : Mat (Fin (n+1)) K}

theorem realize_unit {q V : M} (hq : q ∈ Base) (hV : UnitSpeed D q V) :
    ∃ p v : R → M, UnitRay B p v ∧ p 0 = q ∧ v 0 = V := by
  obtain ⟨x,hx,rfl⟩ := hq
  obtain ⟨u,f,rfl⟩ := frame_rep D hx hV
  exact ⟨_,_,track_unit B f,track_start x u,speed_start x u⟩

theorem unit_endpoint (g : UnitRay B p v) (hr : 0 ≤ r) (q : M) :
    ExpLC B (p 0) (r • v 0) q ↔ p r = q := by
  obtain ⟨x,u,f,rfl,rfl⟩ := represent B g
  rw [track_start,speed_start,exp_formula B (show put (P x) ∈ Base from ⟨x,f.base,rfl⟩)
    (radial_tangent D f _),endpoint D f hr]
  rfl

theorem same_locus {q : M} (hq : q ∈ Base) : locus B q = Jacobi.firstLocus B q := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨p,v,t,g,rfl,ht,hq'⟩
    exact ⟨v 0,t,⟨curve_tangent B g.1 0,g.2⟩,(first_iff_dexp B g t).mp ht,
      (unit_endpoint B g ht.1.1.le y).mpr hq'⟩
  · rintro ⟨V,t,hV,ht,he⟩
    obtain ⟨p,v,g,rfl,rfl⟩ := realize_unit B hq hV
    exact ⟨p,v,t,g,rfl,(first_iff_dexp B g t).mpr ht,(unit_endpoint B g ht.1.le y).mp he⟩

/-- The two spectral laws determine the kernel even at times when it is zero. -/
theorem no_kernel (g : UnitRay B p v) (hr : 0 < r) (hc : Rotation.C r ≠ 0) (hs : S r ≠ 0) :
    Kernel B p v r w ↔ w = 0 := by
  obtain ⟨x,u,f,rfl,rfl⟩ := represent B g
  constructor
  · rintro ⟨Y,V,e,h0,rfl,he⟩
    have ht := e.2.1 0
    rw [track_start] at ht
    obtain ⟨h,hh,hk⟩ := jet_rep f.base ht
    have h1 := regular_wave D f hh hr hc hs ((wave_kernel B f hh r).mp ⟨Y,V,e,h0,hk.symm,he⟩)
    exact hk.symm.trans ((jet_zero f.base hh).mpr h1)
  · rintro rfl
    obtain ⟨W,U,hw,h0,hu⟩ := velocity_solution B g (tang_zero _)
    exact ⟨W,U,hw,h0,hu,(field_zero B g.1 hw h0 hu).1 _⟩

end CutLocus47.ProjectiveNoChoice.Curvature

/- Source CutLocus/ProjectiveJacobi.lean -/
namespace CutLocus47.ProjectiveNoChoice
open Calculus Ambient Affine Scalar Reciprocal Filter Topology Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration
namespace Curvature
section General
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
  [TopologicalSpace R] [IntervalBasis R]
variable {K J : Type} [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
  [Collect J] [Listing J] [DecidableEq J] [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]
open Fields

/-- Common statement for projective dimension n and real dimension m. -/
structure Laws (n m : ℕ) : Prop where
  formula : ∀ X Y Z : Fields.Section B n, ∀ q : image n K R, curvature B X Y Z q = tensor (X.val q.val) (Y.val q.val) (Z.val q.val)
  parallel_curvature : ∀ A X Y Z : Fields.Section B n, ∀ q : image n K R,
    connection B A (curvatureField B X Y Z) q =
      curvature B (covField B A X) Y Z q + curvature B X (covField B A Y) Z q +
      curvature B X Y (covField B A Z) q
  pinching : ∀ q ∈ image n K R, ∀ u w, Jacobi.UnitSpeed D q u → Jacobi.UnitSpeed D q w → form D u w = 0 →
    1 ≤ sectional D u w ∧ sectional D u w ≤ (1+1)+(1+1)
  transport : ∀ p v : R → Mat (Fin (n+1)) K, UnitRay B p v → ∀ s w, Tangent (p s) w →
    ∃! Y, Covariant B p v Y (fun _ => 0) ∧ Y s = w
  isometry : ∀ p v : R → Mat (Fin (n+1)) K, Geodesic B p v → ∀ W Z, Covariant B p v W (fun _ => 0) →
    Covariant B p v Z (fun _ => 0) → ∀ s t, form D (W t) (Z t) = form D (W s) (Z s)
  existence : ∀ p v : R → Mat (Fin (n+1)) K, UnitRay B p v → ∀ z w, Tangent (p 0) z → Tangent (p 0) w →
    ∃! pair : (R → Mat (Fin (n+1)) K) × (R → Mat (Fin (n+1)) K), Field B p v pair.1 pair.2 ∧ pair.1 0 = z ∧ pair.2 0 = w
  energy_constant : ∀ p v : R → Mat (Fin (n+1)) K, Geodesic B p v → ∀ W U, Field B p v W U →
    ∀ t, energy D v W U t = energy D v W U 0
  modes : ∀ p v : R → Mat (Fin (n+1)) K, UnitRay B p v → ∀ W U, Field B p v W U → W 0 = 0 → Modal B p v W U
  differential : ∀ p v : R → Mat (Fin (n+1)) K, UnitRay B p v → ∀ W U, Field B p v W U → W 0 = 0 →
    ∀ t, 0 < t → W t = Jacobi.dexp D (p 0) (t • v 0) (t • U 0)
  zeros : ∀ p v : R → Mat (Fin (n+1)) K, Geodesic B p v → ∀ t, Conjugate B p v t ↔ 0 < t ∧
    ∃ W U, Field B p v W U ∧ W 0 = 0 ∧ W t = 0 ∧ ¬ ∀ s, W s = 0
  kernel : ∀ p v : R → Mat (Fin (n+1)) K, UnitRay B p v → ∀ t, 0 < t → ∀ w,
    Kernel B p v t w ↔ Tangent (p 0) w ∧ Jacobi.dexp D (p 0) (t • v 0) w = 0
  transverse : ∀ p v : R → Mat (Fin (n+1)) K, UnitRay B p v → ∀ t, 0 < t → Rotation.S t = 0 →
    Nonempty (CoordinatesOn R (Kernel B p v t) (Fin (m-1) → R))
  first_equivalence : ∀ p v : R → Mat (Fin (n+1)) K, UnitRay B p v → ∀ t, First B p v t ↔ Jacobi.FirstTime D (p 0) (v 0) t
  loci : ∀ q ∈ image n K R, locus B q = Jacobi.firstLocus B q

structure PhaseResult (n : ℕ) (V : Type) [Add V] [SMul R V] : Prop where
  times : ∀ p v : R → Mat (Fin (n+1)) K, UnitRay B p v → ∀ t, 0 < t →
    (Conjugate B p v t ↔ Rotation.C t = 0 ∨ Rotation.S t = 0)
  first : ∀ p v : R → Mat (Fin (n+1)) K, UnitRay B p v → ∀ t, First B p v t ↔ t = Rotation.half (Rotation.pi R)
  endpoints : ∀ q ∈ image n K R, locus B q = {y | CutLC B q y}
  phase : ∀ p v : R → Mat (Fin (n+1)) K, UnitRay B p v → ∀ t, 0 < t → Rotation.C t = 0 →
    Nonempty (CoordinatesOn R (Kernel B p v t) V)

structure RealResult (R : Type) [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
    [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R] [SupSet R] [Scalar.Complete R]
    [TopologicalSpace R] [IntervalBasis R] [StarRing R] [TrivialStar R] (n : ℕ) : Prop where
  times : ∀ p v : R → Mat (Fin (n+1)) R, UnitRay (realComponents R) p v → ∀ t, 0 < t →
    (Conjugate (realComponents R) p v t ↔ Rotation.S t = 0 ∧ 2 ≤ n)
  first : ∀ p v : R → Mat (Fin (n+1)) R, UnitRay (realComponents R) p v → ∀ t,
    First (realComponents R) p v t ↔ 2 ≤ n ∧ t = Rotation.pi R
  endpoints : ∀ q ∈ image n R R, locus (realComponents R) q = {y | 2 ≤ n ∧ y = q}
  constant : ∀ q ∈ image n R R, ∀ u w, Jacobi.UnitSpeed realParts q u → Jacobi.UnitSpeed realParts q w →
    form realParts u w = 0 → sectional realParts u w = 1

theorem laws {m : ℕ} (e : Fin m ≃ Fin n × J) : Laws B n m :=
  ⟨curvature_formula B,parallel B,fun _ hp _ _ hu hw h => section_bounds D hp hu hw h,
    fun _ _ g s _ hw => parallel_ivp B g s hw,
    fun _ _ g _ _ h k => parallel_metric B g h k,
    fun _ _ g _ _ hz hw => initial_problem B g hz hw,
    fun _ _ g _ _ h => conservation B g h,
    fun _ _ g _ _ h => modal B g h,
    fun _ _ g _ _ h h0 _ ht => jacobi_dexp B g h h0 ht,
    fun _ _ g _ => conjugate_iff B g,fun _ _ g _ ht _ => kernel_iff B g ht,
    fun _ _ g _ ht hs => sine_multiplicity B e g ht hs,fun _ _ g => first_iff_dexp B g,
    fun _ hq => same_locus B hq⟩

theorem phase_result {V : Type} [Add V] [SMul R V] (hi : Jacobi.Imaginary K) (h : Jacobi.PhaseIndex B n V) :
    PhaseResult B n V := by
  refine ⟨fun _ _ g _ ht => nonreal_spectrum B hi g ht,?_,fun _ hq => phase_locus B hi hq,
    fun _ _ g _ ht hc => cosine_multiplicity B h g ht hc⟩
  intro p v g t
  rw [Rotation.half_pi];exact phase_first B hi g t

end General
section Families
variable (R : Type) [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R]
  [IsOrderedRing R] [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R]
  [SupSet R] [Scalar.Complete R]



theorem real_rays (n : ℕ) :
    letI := intervalSpace R
    letI := interval_basis R
    letI : StarRing R := starRingOfComm
    letI : TrivialStar R := ⟨fun _ => rfl⟩
    letI := finEnumeration (n+1)
    letI : ContinuousStar R := ⟨⟨fun _ h => h⟩⟩
    letI : Separated R := separated
    letI : PathActions R R := scalar_actions
    letI : PathProduct R R := scalar_product
    Laws (realComponents R) n n ∧ RealResult R n := by
  let := intervalSpace R
  let := interval_basis R
  let : StarRing R := starRingOfComm
  let : TrivialStar R := ⟨fun _ => rfl⟩
  let := finEnumeration (n+1)
  let : ContinuousStar R := ⟨⟨fun _ h => h⟩⟩
  let : Separated R := separated
  let : PathActions R R := scalar_actions
  let : PathProduct R R := scalar_product
  exact ⟨laws (realComponents R) (realOrder n),fun _ _ g _ hr => real_spectrum g hr,
    fun _ _ g => real_first_field g,fun _ => real_locus_field,
    fun _ hp _ _ hu hw h => constant_one hp hu hw h⟩

theorem complex_rays (n : ℕ) :
    letI := intervalSpace R
    letI := interval_basis R
    letI := complexSpace (R := R)
    letI := finEnumeration (n+1)
    letI : ContinuousStar (CPlane R) := complex_star
    letI : Separated (CPlane R) := complex_sep
    letI : PathActions R (CPlane R) := complex_actions
    letI : PathProduct R (CPlane R) := complex_product_cont
    Laws (complexComponents R) n (n+n) ∧ PhaseResult (complexComponents R) n R := by
  let := intervalSpace R
  let := interval_basis R
  let := complexSpace (R := R)
  let := finEnumeration (n+1)
  let : ContinuousStar (CPlane R) := complex_star
  let : Separated (CPlane R) := complex_sep
  let : PathActions R (CPlane R) := complex_actions
  let : PathProduct R (CPlane R) := complex_product_cont
  exact ⟨laws (complexComponents R) (complexOrder n),phase_result (complexComponents R)
    Jacobi.complex_imaginary (Jacobi.phase_index (complexComponents R) n R Jacobi.complex_imaginary
      (fun f hr hc => ⟨Jacobi.complex_coordinates f hr hc⟩))⟩

theorem quaternion_rays (n : ℕ) :
    letI := intervalSpace R
    letI := interval_basis R
    letI := quaternionSpace (R := R)
    letI := finEnumeration (n+1)
    letI : ContinuousStar (Quaternion R) := quaternion_star
    letI : Separated (Quaternion R) := quaternion_sep
    letI : PathActions R (Quaternion R) := quaternion_actions
    letI : PathProduct R (Quaternion R) := quaternion_product_cont
    Laws (quaternionComponents R) n ((n+n)+(n+n)) ∧ PhaseResult (quaternionComponents R) n (R × R × R) := by
  let := intervalSpace R
  let := interval_basis R
  let := quaternionSpace (R := R)
  let := finEnumeration (n+1)
  let : ContinuousStar (Quaternion R) := quaternion_star
  let : Separated (Quaternion R) := quaternion_sep
  let : PathActions R (Quaternion R) := quaternion_actions
  let : PathProduct R (Quaternion R) := quaternion_product_cont
  exact ⟨laws (quaternionComponents R) (quaternionOrder n),phase_result (quaternionComponents R)
    Jacobi.quaternion_imaginary (Jacobi.phase_index (quaternionComponents R) n (R × R × R)
      Jacobi.quaternion_imaginary (fun f hr hc => ⟨Jacobi.quaternion_coordinates f hr hc⟩))⟩

end Families
end Curvature

namespace RealModel
open Curvature
open PhiMeans.ChoiceFree
local notation "C" => CutReal
variable (em : ∀ p : Prop, p ∨ ¬ p)

/-- Parallel curvature, the Jacobi initial-value problem, its parallel modes,
all positive conjugate times and the equivalence of the two first loci. -/
theorem projective_jacobi (n : ℕ) :
    letI := order em
    letI := strict em
    letI := supSet em
    letI := complete em
    letI := left_strict (R := C)
    letI := right_strict (R := C)
    letI := weak_order (R := C)
    letI := inverse RealModel.split
    letI := intervalSpace C
    letI := interval_basis C
    letI := finEnumeration (n+1)
    letI : StarRing C := starRingOfComm
    letI : TrivialStar C := ⟨fun _ => rfl⟩
    letI := complexSpace (R := C)
    letI := quaternionSpace (R := C)
    letI : ContinuousStar C := ⟨⟨fun _ h => h⟩⟩
    letI : Separated C := separated
    letI : PathActions C C := scalar_actions
    letI : PathProduct C C := scalar_product
    letI : ContinuousStar (CPlane C) := complex_star
    letI : Separated (CPlane C) := complex_sep
    letI : PathActions C (CPlane C) := complex_actions
    letI : PathProduct C (CPlane C) := complex_product_cont
    letI : ContinuousStar (Quaternion C) := quaternion_star
    letI : Separated (Quaternion C) := quaternion_sep
    letI : PathActions C (Quaternion C) := quaternion_actions
    letI : PathProduct C (Quaternion C) := quaternion_product_cont
    (Curvature.Laws (realComponents C) n n ∧ RealResult C n) ∧
    (Curvature.Laws (complexComponents C) n (n+n) ∧ PhaseResult (complexComponents C) n C) ∧
    (Curvature.Laws (quaternionComponents C) n ((n+n)+(n+n)) ∧ PhaseResult (quaternionComponents C) n (C × C × C)) := by
  let := order em
  let := strict em
  let := supSet em
  let := complete em
  let := left_strict (R := C)
  let := right_strict (R := C)
  let := weak_order (R := C)
  let := inverse RealModel.split
  exact ⟨real_rays C n,complex_rays C n,quaternion_rays C n⟩

end RealModel
end CutLocus47.ProjectiveNoChoice

/- PHI1 metric comparison -/
namespace PHI1Paper.ProjectiveExchange
open CutLocus47.ProjectiveNoChoice
open Ambient Scalar Reciprocal Symmetry
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000


open Calculus Affine Fields
attribute [local instance] finEnumeration

open PhiMeans.ChoiceFree PhiMeans.ChoiceFree.PHI1 PhiMeans.ChoiceFree.PHI1.Hausdorff
open RealModel Curvature
local notation "C" => CutReal
variable (em : ∀ p : Prop, p ∨ ¬ p)

theorem field_metric_loci (n : ℕ) (u v w : C) :
    letI := order em
    letI := strict em
    letI := supSet em
    letI := complete em
    letI := left_strict (R := C)
    letI := right_strict (R := C)
    letI := weak_order (R := C)
    letI := inverse RealModel.split
    letI := intervalSpace C
    letI := interval_basis C
    letI := finEnumeration (n+1)
    letI : StarRing C := starRingOfComm
    letI : TrivialStar C := ⟨fun _ => rfl⟩
    letI := complexSpace (R := C)
    letI := quaternionSpace (R := C)
    letI : ContinuousStar C := ⟨⟨fun _ h => h⟩⟩
    letI : Separated C := separated
    letI : PathActions C C := scalar_actions
    letI : PathProduct C C := scalar_product
    letI : ContinuousStar (CPlane C) := complex_star
    letI : Separated (CPlane C) := complex_sep
    letI : PathActions C (CPlane C) := complex_actions
    letI : PathProduct C (CPlane C) := complex_product_cont
    letI : ContinuousStar (Quaternion C) := quaternion_star
    letI : Separated (Quaternion C) := quaternion_sep
    letI : PathActions C (Quaternion C) := quaternion_actions
    letI : PathProduct C (Quaternion C) := quaternion_product_cont
    (∀ p q : Space C C (Fin (n+1)), q.val ∈ Curvature.locus (realComponents C) p.val ↔
      2 ≤ n ∧ (metric (realParts (R := C))).dist p q=0) ∧
    (∀ p q : Space C (CPlane C) (Fin (n+1)), q.val ∈ Curvature.locus (complexComponents C) p.val ↔
      (metric (complexParts (R := C))).dist p q=Rotation.half (Rotation.pi C)) ∧
    (∀ p q : Space C (Quaternion C) (Fin (n+1)), q.val ∈ Curvature.locus (quaternionComponents C) p.val ↔
      (metric (quaternionParts (R := C))).dist p q=Rotation.half (Rotation.pi C)) ∧
    (∀ x : Space C C (Fin (n+1)), CenterConclusion (metric (realParts (R := C))) x n u) ∧
    (∀ x : Space C (CPlane C) (Fin (n+1)), CenterConclusion (metric (complexParts (R := C))) x (2*n) v) ∧
    (∀ x : Space C (Quaternion C) (Fin (n+1)), CenterConclusion (metric (quaternionParts (R := C))) x (4*n) w) := by
  letI := order em
  letI := strict em
  letI := supSet em
  letI := complete em
  letI := left_strict (R := C)
  letI := right_strict (R := C)
  letI := weak_order (R := C)
  letI := inverse RealModel.split
  letI := intervalSpace C
  letI := interval_basis C
  letI := finEnumeration (n+1)
  letI : StarRing C := starRingOfComm
  letI : TrivialStar C := ⟨fun _ => rfl⟩
  letI := complexSpace (R := C)
  letI := quaternionSpace (R := C)
  letI : ContinuousStar C := ⟨⟨fun _ h => h⟩⟩
  letI : Separated C := separated
  letI : PathActions C C := scalar_actions
  letI : PathProduct C C := scalar_product
  letI : ContinuousStar (CPlane C) := complex_star
  letI : Separated (CPlane C) := complex_sep
  letI : PathActions C (CPlane C) := complex_actions
  letI : PathProduct C (CPlane C) := complex_product_cont
  letI : ContinuousStar (Quaternion C) := quaternion_star
  letI : Separated (Quaternion C) := quaternion_sep
  letI : PathActions C (Quaternion C) := quaternion_actions
  letI : PathProduct C (Quaternion C) := quaternion_product_cont

  obtain ⟨⟨r,_⟩,⟨b,_⟩,⟨t,_⟩⟩ := RealModel.projective_jacobi em n
  obtain ⟨⟨_,x⟩,⟨_,y⟩,⟨_,z⟩,m⟩ := projective_metric_loci em n u v w
  refine ⟨?_,?_,?_,m⟩
  · intro p q
    rw [r.loci _ p.property]
    exact x p q
  · intro p q
    rw [b.loci _ p.property]
    exact y p q
  intro p q
  rw [t.loci _ p.property]
  exact z p q

end PHI1Paper.ProjectiveExchange
