module
public import CutLocus47.ProjectiveComponents
@[expose] public noncomputable section

namespace CutLocus47.ProjectiveNoChoice.Affine
open Calculus Scalar Ambient Reciprocal Lee.Topology.ChoiceFree OpenAtlas
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration

variable {R K J : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R]
  [IsOrderedRing R] [AddLeftStrictMono R] [AddRightStrictMono R]
  [Reciprocal R] [SupSet R] [Scalar.Complete R] [TopologicalSpace R]
  [IntervalBasis R] [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}
local notation "I" => Fin (n+1)

abbrev Model (n : ℕ) (J R : Type) := Fin n × J → R

@[reducible] def modelSpace (n : ℕ) (J R : Type) [TopologicalSpace R] :
    TopologicalSpace (Model n J R) := coordSpace (fun j (v : Model n J R) => v j)

attribute [local instance 2150] modelSpace

local instance (priority := 2100) subSpace {X : Type} [TopologicalSpace X] (S : Set X) :
    TopologicalSpace S := subspaceTopology S

def coefficients (v : Model n J R) (k : Fin n) := B.make (fun j => v (k,j))
def flatten (w : Fin n → K) : Model n J R := fun k => B.get k.2 (w k.1)

theorem coeff_flat (w : Fin n → K) : coefficients B (flatten B w) = w :=
  funext fun k => B.make_read (w k)

theorem flat_coeff (v : Model n J R) : flatten B (coefficients B v) = v :=
  funext fun k => B.read_make _ k.2

def embed (i : I) (v : Model n J R) := param D i (coefficients B v)
def direct (i : I) (p : Mat I K) := flatten B (affine D i p)
def change (i j : I) (v : Model n J R) := direct B j (embed B i v)

theorem direct_embed (i : I) (v : Model n J R) : direct B i (embed B i v) = v := by
  rw [direct,embed,affine_param,flat_coeff]

theorem embed_direct (i : I) {p : Mat I K} (hp : p ∈ image n K R) (hi : 0 < pivot D i p) :
    embed B i (direct B i p) = p := by
  rw [embed,direct,coeff_flat,param_affine D i hp hi]

/-- Chart data on the same rank-one matrix image used by the metric cut relation. -/
def atlas (n : ℕ) : ChartData (Fin (n+1)) (image n K R) (fun _ => Model n J R) where
  source i := {p | 0 < pivot D i p.val}
  coordinate i := {
    toFun := fun p => direct B i p.val.val
    invFun := fun v => ⟨⟨embed B i v,param_mem D i _⟩,param_pos D i _⟩
    left_inv := fun p => Subtype.ext (Subtype.ext (embed_direct B i p.val.property p.property))
    right_inv := fun v => direct_embed B i v }

theorem chart_cover (p : image n K R) : ∃ i, p ∈ (atlas B n).source i :=
  cover D p.property

theorem transition_formula (i j : I) (v : (atlas B n).overlap i j) :
    (atlas B n).transition i j v = change B i j v.val := rfl

section Expressions
variable {X : Type} [AddCommGroup X] [Module R X] [TopologicalSpace X] {U : Set X}

def RegK (U : Set X) (f : X → K) := ∀ j, Regular U (fun x => B.get j (f x))

variable {B}
theorem RegK.mul {f g : X → K} (h : RegK B U f) (k : RegK B U g) :
    RegK B U (fun x => f x*g x) := B.prod h k

theorem RegK.starred {f : X → K} (h : RegK B U f) :
    RegK B U (fun x => star (f x)) := B.conj h

theorem RegK.plus {f g : X → K} (h : RegK B U f) (k : RegK B U g) :
    RegK B U (fun x => f x+g x) := by
  intro j
  simp only [B.add]
  exact (h j).add (k j)

theorem RegK.scale {f : X → K} {s : X → R} (h : RegK B U f) (k : Regular U s) :
    RegK B U (fun x => s x • f x) := by
  intro j
  simp only [B.scale]
  exact k.mul (h j)

theorem RegK.real {f : X → K} (h : RegK B U f) : Regular U (fun x => D.re (f x)) := by
  simpa only [B.read_real] using h B.real

theorem RegK.square {f : X → K} (h : RegK B U f) : Regular U (fun x => D.norm.q (f x)) := by
  simpa only [D.norm.left,re_scalar D] using (h.starred.mul h).real

theorem reg_sum {ι : Type} [Enumeration ι] {f : X → ι → R}
    (h : ∀ i, Regular U (fun x => f x i)) : Regular U (fun x => total (f x)) := by
  unfold total
  induction (Enumeration.items (ι := ι)) with
  | nil => exact .const 0
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h a).add ih

theorem weight_reg {z : X → I → K} (h : ∀ i, RegK B U (fun x => z x i)) :
    Regular U (fun x => weight D (z x)) := reg_sum (fun i => (h i).square)

theorem insert_reg {w : X → Fin n → K} (h : ∀ k, RegK B U (fun x => w x k)) (i : I) (a : K)
    (l : I) : RegK B U (fun x => insert i a (w x) l) := by
  rcases slots i l with hh | ⟨k,hh⟩
  · subst l
    simp only [insert_pivot]
    exact fun _ => .const _
  · subst l
    simp only [insert_slot]
    exact h k

theorem param_reg {w : X → Fin n → K} (h : ∀ k, RegK B U (fun x => w x k)) (i a b : I) :
    RegK B U (fun x => entry (param D i (w x)) a b) :=
  ((insert_reg h i 1 a).starred.mul (insert_reg h i 1 b)).scale
    ((weight_reg (insert_reg h i 1)).inv (fun x _ => weight_pos D (insert_pivot i 1 (w x))))

theorem affine_reg {p : X → Mat I K} (h : ∀ a b, RegK B U (fun x => entry (p x) a b))
    (i : I) (hp : ∀ x ∈ U, 0 < pivot D i (p x)) (k : Fin n) :
    RegK B U (fun x => affine D i (p x) k) :=
  (h i (slot i k)).scale ((h i i).real.inv hp)

end Expressions

theorem coeff_reg {U : Set (Model n J R)} (k : Fin n) :
    RegK B U (fun x => coefficients B x k) := by
  intro j
  simp only [coefficients,B.read_make]
  exact .lin _ ⟨entry_open (fun a (v : Model n J R) => v a) (k,j)⟩
    (fun _ _ => rfl) (fun _ _ => rfl)

theorem embed_reg {U : Set (Model n J R)} (i a b : I) :
    RegK B U (fun x => entry (embed B i x) a b) := param_reg (coeff_reg B) i a b

theorem entry_reg {U : Set (Mat I K)} (i j : I) :
    RegK B U (fun p => entry p i j) := by
  intro k
  exact .lin _ ((B.cont k).comp (show Continuous (atIndex (K := K) (i,j)) from
    ⟨entry_open atIndex (i,j)⟩)) (fun p q => B.add k _ _) (fun t p => B.scale k t _)

theorem direct_reg (i : I) (k : Fin n × J) :
    Regular {p | 0 < pivot D i p} (fun p => direct B i p k) :=
  affine_reg (p := id) (entry_reg B) i (fun _ h => h) k.1 k.2

theorem overlap_reg (i j : I) (k : Fin n × J) :
    Regular ((atlas B n).overlap i j) (fun x => change B i j x k) :=
  affine_reg (p := embed B i) (embed_reg B i) j (fun _ h => h) k.1 k.2

theorem overlap_smooth (i j : I) (k : Fin n × J) :
    Smooth ((atlas B n).overlap i j) (fun x => change B i j x k) :=
  (overlap_reg B i j k).smooth


/-- Read the image with the existing matrix subspace topology. -/
theorem embed_cont (i : I) : Continuous (embed B i) := by
  apply of_at
  intro x
  apply assemble_cont atIndex
  intro ab
  exact B.assemble fun k => ((embed_reg B (U := Set.univ) i ab.1 ab.2) k).atPoint (Set.mem_univ x)

theorem param_cont (i : I) : Continuous ((atlas B n).param i) :=
  (subspace_continuous_iff (image n K R) _).mpr (embed_cont B i)

theorem direct_cont (i : I) {p : Mat I K} (hp : 0 < pivot D i p) :
    ContinuousAt (direct B i) p := by
  apply assemble_cont (fun a (v : Model n J R) => v a)
  exact fun k => (direct_reg B i k).atPoint hp

theorem chart_cont (i : I) : Continuous ((atlas B n).coordinate i) := by
  apply of_at
  intro x
  have hc := (subspaceInclusion (image n K R)).continuous.comp
    (subspaceInclusion ((atlas B n).source i)).continuous
  exact at_comp (g := direct B i) (f := fun y : (atlas B n).source i => y.val.val)
    (direct_cont B i x.property) (at_of_cont hc x)

theorem source_open (i : I) : IsOpen ((atlas B n).source i) := by
  have ha : IsOpen {p | 0 < pivot D i p} := by
    apply open_of_mem
    intro p hp
    have he : ContinuousAt (pivot D i) p :=
      (entry_reg B (U := Set.univ) i i).real.atPoint (Set.mem_univ p)
    exact he (lower_mem hp)
  exact (subspaceInclusion (image n K R)).continuous.isOpen_preimage _ ha

theorem param_open (i : I) : IsOpenMap ((atlas B n).param i) := by
  intro U hU
  let A := atlas B n
  have ho := isOpenMap_subspaceInclusion (A.source i) (source_open B i) _
    ((chart_cont B i).isOpen_preimage U hU)
  have he : Subtype.val '' (A.coordinate i ⁻¹' U) = A.param i '' U := by
    apply Set.ext
    intro x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨A.coordinate i p,hp,A.param_coordinate i p⟩
    · rintro ⟨v,hv,rfl⟩
      refine ⟨⟨A.param i v,A.param_mem_source i v⟩,?_,rfl⟩
      change A.coordinate i ⟨A.param i v,A.param_mem_source i v⟩ ∈ U
      rwa [A.coordinate_param]
  exact he ▸ ho

theorem topology_eq (n : ℕ) :
    subspaceTopology (image n K R) = atlasTopology (atlas B n) (fun _ => modelSpace n J R) :=
  atlasTopology_unique _ _ (chart_cover B) _ (param_cont B) (param_open B)

theorem compatible (n : ℕ) : Compatible (atlas B n) (fun _ => modelSpace n J R) := by
  constructor
  · exact fun i j => (param_cont B i).isOpen_preimage _ (source_open B j)
  · intro i j
    let A := atlas B n
    let h : A.overlap i j → A.source j := fun z => ⟨A.param i z.val,z.property⟩
    have hc : Continuous h := (subspace_continuous_iff _ _).mpr
      ((param_cont B i).comp (subspaceInclusion (A.overlap i j)).continuous)
    exact (chart_cont B j).comp hc

/-- The homeomorphism uses the matrix subspace topology on both restrictions. -/
def homeomorphism (i : I) : (atlas B n).source i ≃ₜ Model n J R where
  toEquiv := (atlas B n).coordinate i
  continuous_toFun := chart_cont B i
  continuous_invFun := (subspace_continuous_iff _ _).mpr (param_cont B i)

theorem cocycle (i j k : I) {v : Model n J R} (h : v ∈ (atlas B n).overlap i j) :
    change B j k (change B i j v) = change B i k v := by
  unfold change
  exact congrArg (direct B k) (embed_direct B j (p := embed B i v) (param_mem D i _) h)

/-- The coordinate axis indexing chart i. -/
def axis (K : Type) [Ring K] (i k : I) : K := if k = i then 1 else 0

omit [TopologicalSpace K] in
theorem axis_eval (i : I) (x : I → K) : corr (axis K i) x = x i := by
  have he := single (fun j => x j * star (axis K i j)) i (fun j h => by
    rw [axis,if_neg h,star_zero,mul_zero])
  exact he.trans (by rw [axis,if_pos rfl,star_one,mul_one])

theorem axis_unit (K : Type) [Ring K] [StarRing K] (i : I) : corr (axis K i) (axis K i) = 1 :=
  (axis_eval i _).trans (if_pos rfl)

theorem axis_image (K : Type) [Ring K] [StarRing K] [TopologicalSpace K] (R : Type)
    [CommRing R] [TopologicalSpace R] [Algebra R K] (i : I) :
    put (P (axis K i)) ∈ image n K R := ⟨_,axis_unit K i,rfl⟩

theorem axis_origin (i : I) : direct B i (put (P (axis K i))) = 0 := by
  funext k
  have hs : slot i k.1 ≠ i := by
    intro he
    have hh := congrArg (flip i) he
    rw [slot,flip_twice,flip_pivot] at hh
    exact Fin.succ_ne_zero _ hh
  change B.get k.2 (recip _ • (star (axis K i i)* axis K i (slot i k.1))) = 0
  have hz := B.scale k.2 0 (0:K)
  rw [zero_smul,zero_mul] at hz
  rw [show axis K i (slot i k.1) = 0 from if_neg hs,mul_zero,smul_zero,hz]

variable [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]

/-- The affine chart domain is precisely the complement of the metric cut
at its axis, including the zero-dimensional case. -/
theorem chart_domain (i : I) (p : image n K R) :
    p ∈ (atlas B n).source i ↔ ¬metricCut D (put (P (axis K i))) p.val := by
  rcases p with ⟨p,x,hx,rfl⟩
  change 0 < pivot D i (put (P x)) ↔ ¬metricCut D (put (P (axis K i))) (put (P x))
  rw [pivot_p,((geometry D (ι := I)).criteria _ _ (axis_unit K i) hx).1,axis_eval]
  constructor
  · exact fun h hz => h.ne' (by rw [hz,norm_zero D.norm])
  · exact fun h => lt_of_le_of_ne (D.norm.nonneg _) (fun e => h (D.norm.definite _ e.symm))

end CutLocus47.ProjectiveNoChoice.Affine
