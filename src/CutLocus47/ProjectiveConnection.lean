module
public import CutLocus47.ProjectiveFields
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

/-- The ordinary smooth scalar functions on the chosen atlas, represented on
the ambient type. The values off the image never enter a chart. -/
def ScalarField (n : ℕ) (a : Mat (Fin (n+1)) K → R) :=
  ∀ i, Smooth Set.univ (fun x => a (embed B i x))

def sum (X Y : S) : S := by
  refine ⟨fun p => X.val p + Y.val p,?_,fun i => smooth_plus _ (X.property.2 i) (Y.property.2 i)⟩
  intro p hp
  have a := X.property.1 p hp
  have b := Y.property.1 p hp
  exact ⟨by rw [star_add,a.herm,b.herm],by rw [mul_add,add_mul,add_add_add_comm,a.lin,b.lin]⟩

def times (X : S) {a : M → R} (ha : ScalarField B n a) : S := by
  refine ⟨fun p => a p • X.val p,?_,?_⟩
  · intro p hp
    have h := X.property.1 p hp
    exact ⟨by rw [matRealStar D.norm.conjugate,h.herm],
      by rw [mul_smul_comm,smul_mul_assoc,← smul_add,h.lin]⟩
  · intro i l
    simp only [(matAxes B n).scale]
    exact (ha i).mul (X.property.2 i l)

variable [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]

/-- Differentiate the actual self-adjointness and tangent identities along a
realizing curve. No jet realizability or differentiation rule is an assumption. -/
def jet (Y : S) (p : Base) : FieldJet p.val where
  val := Y.val p.val
  tan := Y.property.1 _ p.property
  d := velocity B Y.val p.val
  herm v hv := by
    let : ClusterZero R := cluster
    obtain ⟨z,hz,hd,hm⟩ := realize_tangent B p.property hv
    have h := velocity_response B p.property hv Y z hz hd hm
    have hh := h.conjugate (matRealStar D.norm.conjugate)
    simp only [(Y.property.1 _ (hm _)).herm] at hh
    exact hh.unique h
  diff v hv := by
    let : ClusterZero R := cluster
    obtain ⟨z,hz,hd,hm⟩ := realize_tangent B p.property hv
    have h := velocity_response B p.property hv Y z hz hd hm
    have hh := (hd.product h).add (h.product hd)
    simp only [(Y.property.1 _ (hm _)).lin,hz] at hh
    exact Eq.trans (by abel) (hh.unique h)

/-- The bracket computed by differentiating ambient field values. -/
def bracket (X Y : S) (p : M) := velocity B Y.val p (X.val p) - velocity B X.val p (Y.val p)

def connection (X Y : S) (p : Base) := cov B X.val Y.val p.val

theorem torsion (X Y : S) (p : Base) :
    connection B X Y p - connection B Y X p = bracket B X Y p.val :=
  (nabla_lc (frobenius D) (projector p.property)).torsion (jet B X p) (jet B Y p)

theorem bracket_section (X Y : S) : IsSection B n (bracket B X Y) := by
  have he (p : M) (h : p ∈ Base) : bracket B X Y p = cov B X.val Y.val p - cov B Y.val X.val p :=
    (torsion B X Y ⟨p,h⟩).symm
  have a := cov_section B X Y
  have b := cov_section B Y X
  constructor
  · intro p hp
    rw [he _ hp]
    exact (a.1 p hp).sub (b.1 p hp)
  · intro i
    have h (x : Model n J R) := he (embed B i x) (param_mem D i _)
    simp only [h]
    exact smooth_minus _ (a.2 i) (b.2 i)

theorem along (X Y Z : S) (p : Base) (z : R → M) (h0 : z 0 = p.val)
    (hz : Slope z (X.val p.val)) (hm : ∀ t, z t ∈ Base) :
    Slope (fun t => form D (Y.val (z t)) (Z.val (z t)))
      (form D (connection B X Y p) (Z.val p.val) + form D (connection B X Z p) (Y.val p.val)) := by
  let : PathActions R R := scalar_actions
  have hv := X.property.1 _ p.property
  have hh := (frob_laws D).slope (velocity_response B p.property hv Y z h0 hz hm)
    (velocity_response B p.property hv Z z h0 hz hm)
  let G := frobenius D (ι := Fin (n+1))
  change Slope _ (G.g _ _ + G.g _ _) at hh
  rw [h0,G.symm (Y.val p.val)] at hh
  have hl := (nabla_lc G (projector p.property)).metric (jet B X p) (jet B Y p) (jet B Z p)
  exact (show Slope (fun t => form D (Y.val (z t)) (Z.val (z t)))
    (G.g (nabla (jet B X p) (jet B Y p)) (jet B Z p).val +
     G.g (nabla (jet B X p) (jet B Z p)) (jet B Y p).val) by rw [hl]; exact hh)

/-- Pointwise linearity in the first argument, even for coefficients that
come from arbitrary smooth functions. -/
theorem linear_first (X Y Z W : S) (p : Base) (a b : R)
    (hw : W.val p.val = a • X.val p.val + b • Y.val p.val) :
    connection B W Z p = a • connection B X Z p + b • connection B Y Z p := by
  obtain ⟨i,hi⟩ := cover D p.property
  obtain ⟨d,r,H⟩ := chart_derivative B i
  obtain ⟨e,he,_⟩ := SmoothMap.differentiates _ (Z.property.2 i)
  let x := direct B i p.val
  have h (U : S) : velocity B Z.val p.val (U.val p.val) = e x (r p.val (U.val p.val)) := by
    have hr := chart_response B H he x (U.val p.val)
    rw [show embed B i x = p.val from embed_direct B i p.property hi] at hr
    exact velocity_spec B p.property (U.property.1 _ p.property) hr
  let T := Symmetry.blocks R p.val
  change T (velocity B Z.val p.val (W.val p.val)) =
    a • T (velocity B Z.val p.val (X.val p.val)) + b • T (velocity B Z.val p.val (Y.val p.val))
  rw [h W,h X,h Y,hw,H.pull.add _ hi,H.pull.scale _ hi,H.pull.scale _ hi,
      he.add _ trivial,he.scale _ trivial,he.scale _ trivial,map_add,map_smul,map_smul]

theorem additive (X Y Z : S) (p : Base) :
    connection B X (sum B Y Z) p = connection B X Y p + connection B X Z p := by
  let : ClusterZero R := cluster
  have hv := X.property.1 _ p.property
  obtain ⟨z,h0,hz,hm⟩ := realize_tangent B p.property hv
  have h (U : S) := velocity_response B p.property hv U z h0 hz hm
  have t := (h (sum B Y Z)).unique ((h Y).add (h Z))
  exact (congrArg (Symmetry.blocks R p.val) t).trans (map_add _ _ _)

theorem leibniz (X Y : S) (p : Base) {a : M → R} (ha : ScalarField B n a)
    (z : R → M) (h0 : z 0 = p.val) (hz : Slope z (X.val p.val)) (hm : ∀ t, z t ∈ Base) :
    ∃ b : R, Slope (fun t => a (z t)) b ∧
      connection B X (times B Y ha) p = b • Y.val p.val + a p.val • connection B X Y p := by
  let : ClusterZero R := cluster
  let : PathActions R (Model n J R) := model_actions
  have hv := X.property.1 _ p.property
  obtain ⟨i,hi⟩ := cover D p.property
  obtain ⟨d,r,H⟩ := chart_derivative B i
  have ho := pivot_mem B i (p := z 0) (by rw [h0];exact hi)
  obtain ⟨q,hc,hq,hl,_⟩ := (ha i).differentiates
  have hd : Differential R Set.univ (fun x => a (embed B i x)) (fun x v => q (x,v,0)) :=
    ⟨fun x h => (hl x h).1,fun x h => (hl x h).2,q,fun u _ => at_of_cont hc u,fun _ _ _ => rfl,hq⟩
  let b := q (direct B i (z 0),r (z 0) (X.val p.val),0)
  have hb : Slope (fun t => a (z t)) b := by
    obtain ⟨u,hu,he,hh⟩ := hd.curve (H.pull.curve hz ho) univ_mem
    refine local_slope hu he (hz.cont ho) ?_
    intro t ht
    have ht' := hh t
    dsimp only at ht'
    rw [embed_direct B i (hm t) ht,embed_direct B i (hm 0) (by rw [h0]; exact hi)] at ht'
    exact ht'
  refine ⟨b,hb,?_⟩
  have h (U : S) := velocity_response B p.property hv U z h0 hz hm
  have e := (h (times B Y ha)).unique (hb.scale (h Y))
  rw [h0] at e
  let T := Symmetry.blocks R p.val
  have ht : T (Y.val p.val) = Y.val p.val := off_fixed (projector p.property) (Y.property.1 _ p.property)
  change T (velocity B (times B Y ha).val p.val (X.val p.val)) = _ + _ • T _
  rw [e,map_add,map_smul,map_smul,ht]


/-- The operator is evaluated on the image. Smoothness means that its
values there admit a representative smooth in every affine chart. -/
structure IsLeviCivita (n : ℕ)
    (C : Section B n → Section B n → image n K R → Mat (Fin (n+1)) K) : Prop where
  closed : ∀ X Y, ∃ W : Section B n, ∀ p, C X Y p = W.val p.val
  first : ∀ (X Y Z W : Section B n) (p : image n K R) (a b : R), W.val p.val = a • X.val p.val + b • Y.val p.val →
    C W Z p = a • C X Z p + b • C Y Z p
  second : ∀ X Y Z p, C X (sum B Y Z) p = C X Y p + C X Z p
  rule : ∀ (X Y : Section B n) (p : image n K R) (a : Mat (Fin (n+1)) K → R) (ha : ScalarField B n a) (z : R → Mat (Fin (n+1)) K), z 0 = p.val →
    Slope z (X.val p.val) → (∀ t, z t ∈ image n K R) →
    ∃ b, Slope (fun t => a (z t)) b ∧ C X (times B Y ha) p = b • Y.val p.val + a p.val • C X Y p
  torsion : ∀ X Y p, C X Y p - C Y X p = bracket B X Y p.val
  compatible : ∀ (X Y Z : Section B n) (p : image n K R) (z : R → Mat (Fin (n+1)) K), z 0 = p.val →
    Slope z (X.val p.val) → (∀ t, z t ∈ image n K R) →
    Slope (fun t => form D (Y.val (z t)) (Z.val (z t)))
      (form D (C X Y p) (Z.val p.val) + form D (C X Z p) (Y.val p.val))

theorem levi (n : ℕ) : IsLeviCivita B n (connection B) where
  closed X Y := ⟨⟨_,cov_section B X Y⟩,fun _ => rfl⟩
  first := linear_first B
  second := additive B
  rule X Y p _ ha := leibniz B X Y p ha
  torsion := torsion B
  compatible := along B

/-- Uniqueness is tested against genuine smooth sections with prescribed
values. The extension used is the off-diagonal projection of a constant. -/
theorem unique (n : ℕ) : ∃! C, IsLeviCivita B n C := by
  refine ⟨connection B,levi B n,?_⟩
  intro C h
  let : ClusterZero R := cluster
  let : Separated R := separated
  funext X Y p
  let L := fun (U V : Section B n) => C U V p - connection B U V p
  let G := frobenius D (ι := Fin (n+1))
  let T := fun (U V W : Section B n) => G.g (L U V) (W.val p.val)
  have sym (U V W : Section B n) : T U V W = T V U W := by
    have e : L U V = L V U := by
      apply sub_eq_sub_iff_add_eq_add.mpr
      have he := sub_eq_sub_iff_add_eq_add.mp ((h.torsion U V p).trans (torsion B U V p).symm)
      exact he.trans (add_comm _ _)
    unfold T
    rw [e]
  have skew (U V W : Section B n) : T U V W = -T U W V := by
    obtain ⟨z,h0,hz,hm⟩ := realize_tangent B p.property (U.property.1 _ p.property)
    have a := h.compatible U V W p z h0 hz hm
    have b := along B U V W p z h0 hz hm
    have e : G.g (C U V p) (W.val p.val) + G.g (C U W p) (V.val p.val) =
        G.g (connection B U V p) (W.val p.val) + G.g (connection B U W p) (V.val p.val) :=
      a.unique b
    apply eq_neg_of_add_eq_zero_left
    unfold T L
    rw [map_diff,map_diff,AddMonoidHom.sub_apply,AddMonoidHom.sub_apply,sub_add_sub_comm,e,sub_self]
  have vanish (U V W : Section B n) : T U V W = 0 := by
    apply scalar_two
    calc
      T U V W = T V U W := sym _ _ _
      _ = -T V W U := skew _ _ _
      _ = -T W V U := congrArg Neg.neg (sym _ _ _)
      _ = T W U V := by rw [skew W V U,neg_neg]
      _ = T U W V := sym _ _ _
      _ = -T U V W := skew _ _ _
  obtain ⟨Z,hZ⟩ := h.closed X Y
  have ht : Tangent p.val (L X Y) := by
    unfold L
    rw [hZ]
    exact (Z.property.1 _ p.property).sub ((cov_section B X Y).1 _ p.property)
  obtain ⟨W,hw⟩ := extension B p.property ht
  have hz := vanish X Y W
  unfold T at hz
  rw [hw] at hz
  exact sub_eq_zero.mp (G.separating _ hz)

/-- For two matrix representatives agreeing on the projective image, the
output agrees there. This also gives independence of off-image values. -/
theorem respects (X X' Y Y' : Section B n) (p : Base) (hx : X.val p.val = X'.val p.val)
    (hy : ∀ q ∈ Base, Y.val q = Y'.val q) :
    connection B X Y p = connection B X' Y' p := by
  let : ClusterZero R := cluster
  have hv := X'.property.1 _ p.property
  obtain ⟨z,h0,hz,hm⟩ := realize_tangent B p.property hv
  have e := velocity_response B p.property hv Y z h0 hz hm
  have e' := velocity_response B p.property hv Y' z h0 hz hm
  simp only [hy _ (hm _)] at e
  unfold connection cov
  rw [hx,e.unique e']

/-- Along a curve the projected ambient derivative specializes to the
connection whenever the two fields represent the velocity and the field
being differentiated on that curve. -/
theorem along_section (X Y : S) (p : Base) {z : R → M} {W : M}
    (h0 : z 0 = p.val) (hz : Slope z (X.val p.val)) (hm : ∀ t, z t ∈ Base)
    (hy : Slope (fun t => Y.val (z t)) W) :
    connection B X Y p = off p.val W := by
  let : ClusterZero R := cluster
  have e := velocity_response B p.property (X.property.1 _ p.property) Y z h0 hz hm
  unfold connection cov
  rw [e.unique hy]

end CutLocus47.ProjectiveNoChoice.Fields
