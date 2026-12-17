module
public import CutLocus47.ProjectiveAmbient

@[expose] public noncomputable section

namespace CutLocus47.ProjectiveNoChoice.Symmetry
open Ambient Scalar Lee.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

/-! The two blocks of an arbitrary ambient matrix. Restriction to
self-adjoint matrices gives the tangent and normal subspaces there. -/
section Blocks
variable {A R : Type*} [Ring A] [CommRing R] [Algebra R A]

def blocks (R : Type*) [CommRing R] [Algebra R A] (p : A) : A →ₗ[R] A where
  toFun := off p
  map_add' v w := by simp only [off,mul_add,add_mul];abel
  map_smul' t v := by
    change off p (t • v) = t • off p v
    rw [off,off,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,smul_add,smul_sub,smul_sub]

def mirror (p : A) := p+p-1

def reflect (p a : A) := mirror p * a * mirror p

theorem reflected_blocks (p a : A) : reflect p a = a - (off p a + off p a) := by
  simp only [reflect,mirror,sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one,off]
  abel

theorem reflect_sub (p a b : A) : reflect p (a-b) = reflect p a - reflect p b := by
  rw [reflect,mul_sub,sub_mul]; rfl

variable [StarRing A] {p a : A}

theorem blocks_idem (R : Type*) [CommRing R] [Algebra R A] (hp : Projector p) :
    ∀ a, blocks R p (blocks R p a) = blocks R p a := by
  intro a
  change off p (off p a) = off p a
  have hh : p * off p a * p = 0 := by
    rw [off_left hp,sub_mul,mul_assoc (p*a),hp.idem,sub_self]
  rw [off,hh,sub_zero,sub_zero,off_left hp,off_right hp]
  rfl

def splitting (R : Type*) [CommRing R] [Algebra R A] (hp : Projector p) :
    A ≃ₗ[R] Projection.image (blocks R p) × LinearMap.ker (blocks R p) :=
  Projection.decomposition (blocks R p) (blocks_idem R hp)

theorem tangent_iff_image (R : Type*) [CommRing R] [Algebra R A] (hp : Projector p) :
    Tangent p a ↔ star a = a ∧ a ∈ Projection.image (blocks R p) := by
  rw [Projection.image_iff_fixed _ (blocks_idem R hp)]
  refine ⟨fun h => ⟨h.herm,off_fixed hp h⟩,?_⟩
  rintro ⟨ha,h⟩
  exact (show off p a = a from h) ▸ off_tangent hp ha

theorem normal_iff_kernel (R : Type*) [CommRing R] [Algebra R A] (G : Pairing A R)
    (hp : Projector p) (ha : star a = a) :
    (∀ v, Tangent p v → G.g a v = 0) ↔ a ∈ LinearMap.ker (blocks R p) :=
  G.normal_iff hp ha

theorem mirror_self (hp : Projector p) : star (mirror p) = mirror p := by
  rw [mirror,star_diff,star_add,star_one,hp.herm]

theorem mirror_square (hp : Projector p) : mirror p * mirror p = 1 := by
  simp only [mirror,sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one,hp.idem]
  abel

theorem reflect_twice (hp : Projector p) (a : A) : reflect p (reflect p a) = a := by
  rw [reflect,reflect,← mul_assoc,← mul_assoc,mirror_square hp,one_mul,mul_assoc,mirror_square hp,mul_one]

theorem reflect_mul (hp : Projector p) (a b : A) :
    reflect p (a*b) = reflect p a * reflect p b := by
  simp only [reflect,mul_assoc]
  rw [← mul_assoc (mirror p) (mirror p), mirror_square hp,one_mul]

theorem reflect_star (hp : Projector p) (a : A) : star (reflect p a) = reflect p (star a) := by
  rw [reflect,star_mul,star_mul,mirror_self hp,← mul_assoc]; rfl

theorem reflect_projector (hp : Projector p) (ha : Projector a) :
    Projector (reflect p a) := by
  exact ⟨by rw [reflect_star hp,ha.herm],by rw [← reflect_mul hp,ha.idem]⟩

theorem reflect_fixed (hp : Projector p) (ha : p*a = a*p) : reflect p a = a := by
  rw [reflected_blocks,(off_zero_iff hp a).mpr ha,zero_add,sub_zero]

theorem reflect_neg (hp : Projector p) (ha : Tangent p a) : reflect p a = -a := by
  rw [reflected_blocks,off_fixed hp ha,← sub_sub,sub_self,zero_sub]

theorem reflect_pair (G : Pairing A R) (hp : Projector p) (a b : A) :
    G.g (reflect p a) (reflect p b) = G.g a b := by
  rw [reflect,reflect,G.right,mirror_self hp,mul_assoc (mirror p*b),mirror_square hp,mul_one,
    G.left,mirror_self hp,← mul_assoc,mirror_square hp,one_mul]

variable [TopologicalSpace R] [TopologicalSpace A] [PathActions R A] [PathProduct R A]

theorem reflect_derivative (p : A) {f v : R → A} (h : Derives f v) :
    Derives (fun t => reflect p (f t)) (fun t => reflect p (v t)) := by
  have hh : Derives (fun _ : R => mirror p) (fun _ => 0) := fun _ => slope_const _ _
  simpa only [zero_mul,zero_add,mul_zero,add_zero,reflect] using (hh.prod h).prod hh

theorem reflect_solution (hp : Projector p) {f v j : R → A} (h : Solution f v j) :
    Solution (fun t => reflect p (f t)) (fun t => reflect p (v t)) (fun t => reflect p (j t)) := by
  refine ⟨fun t => reflect_projector hp (h.base t),?_,reflect_derivative _ h.vel,
    reflect_derivative _ h.acc,?_⟩
  · intro t
    refine ⟨by rw [reflect_star hp,(h.tan t).herm],?_⟩
    rw [← reflect_mul hp,← reflect_mul hp,← show reflect p (f t*v t+v t*f t) =
       reflect p (f t*v t) + reflect p (v t*f t) by rw [reflect,mul_add,add_mul];rfl,
       (h.tan t).lin]
  · intro t
    rw [← reflect_mul hp,← reflect_mul hp,h.normal t]

theorem reverse_exp (hp : Projector p) {v q : A} (hv : Tangent p v) (he : Exp R p v q) :
    Exp R p (-v) (reflect p q) := by
  obtain ⟨f,w,j,hs,h0,hv0,h1⟩ := he
  refine ⟨_,_,_,reflect_solution hp hs,?_,?_,?_⟩
  · rw [h0,reflect_fixed hp rfl]
  · rw [hv0,reflect_neg hp hv]
  · rw [h1]

end Blocks
section Model
variable {R K ι : Type*} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R]
  [IsOrderedRing R] [AddLeftStrictMono R] [AddRightStrictMono R]
  [Reciprocal R] [SupSet R] [Scalar.Complete R] [TopologicalSpace R]
  [IntervalBasis R] [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  [Enumeration ι] [DecidableEq ι] (D : Parts R K)

variable {x y : ι → K} {p q : Mat ι K}

/-- The metric connection on field jets for the actual half-trace metric. -/
theorem unique_connection (hp : Projector p) :
    ∃! C, LeviCivita (frobenius D) p C := by
  refine ⟨nabla,nabla_lc _ hp,fun _ h => nabla_unique _ hp ?_ h⟩
  intro t ht
  have hh : t+t = 0 := (congrArg (t + ·) ht).trans (add_neg_cancel _)
  exact twice_injective (hh.trans (zero_add _).symm)

theorem project (hx : corr x x = 1) : Projector (put (P x)) :=
  ⟨Ambient.ext (fun i j => by
    change star (star (x j)*x i) = star (x i)*x j
    rw [star_mul,star_star]),prod_idem hx⟩

theorem form_distance (hx : corr x x = 1) (hy : corr y y = 1) :
    form D (put (P x)-put (P y)) (put (P x)-put (P y)) = 1-D.norm.q (corr x y) := by
  rw [frob_norm]
  change Rotation.half (frobSq D.norm (P x-P y)) = _
  rw [frob_sub D.norm hx hy,Rotation.half_sum,Rotation.half_add]

theorem distance_of_form (hp : OnImage (coordinates (R := R)) p)
    (hq : OnImage (coordinates (R := R)) q) :
    dist D p q = inverseSq (Rotation.oscillator R) (1-form D (p-q) (p-q)) := by
  obtain ⟨a,ha,rfl⟩ := hp
  obtain ⟨b,hb,rfl⟩ := hq
  change dist D (put (P a)) (put (P b)) = inverseSq _ (1-form D (put (P a)-put (P b)) (put (P a)-put (P b)))
  rw [form_distance D ha hb,sub_sub_cancel]
  exact intrinsic_eval _ _ coordinates a b ha hb

variable [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]

theorem tangent_neg {a : Mat ι K} (ha : Tangent p a) : Tangent p (-a) :=
  ⟨by rw [star_neg,ha.herm],by rw [mul_neg,neg_mul,← neg_add,ha.lin]⟩

include D in
theorem maps_image (hx : corr x x = 1) (hq : OnImage (coordinates (R := R)) q) :
    OnImage (coordinates (R := R)) (reflect (put (P x)) q) := by
  obtain ⟨y,hy,rfl⟩ := hq
  obtain ⟨v,hv⟩ := (geometry D (ι := ι)).exists_minimum x y hx hy
  have ht := (tangent_iff x (put v)).mpr hv.1
  have he := reverse_exp (project hx) ht hv.2.1
  have hm := (tangent_iff x (-put v)).mp (tangent_neg ht)
  let o := Rotation.oscillator R
  have hf := (tangent_exp_iff o D.norm coordinates (frob_laws D (ι := ι))
    (matRealStar D.norm.conjugate) hx hm _).mp he
  exact hf ▸ tangent_exp_image o D.norm coordinates hx hm

theorem preserves_distance (hx : corr x x = 1) (hp : OnImage (coordinates (R := R)) p)
    (hq : OnImage (coordinates (R := R)) q) :
    dist D (reflect (put (P x)) p) (reflect (put (P x)) q) = dist D p q := by
  rw [distance_of_form D (maps_image D hx hp) (maps_image D hx hq),
    distance_of_form D hp hq,← reflect_sub]
  have hh : form D (reflect (put (P x)) (p-q)) (reflect (put (P x)) (p-q)) = form D (p-q) (p-q) :=
    reflect_pair (frobenius D) (project hx) _ _
  rw [hh]

theorem negative_log (hx : corr x x = 1) {v : ι → ι → K}
    (h : Minimal D.norm coordinates x y v)
    (he : reflect (put (P x)) (put (P y)) = put (P y)) :
    Minimal D.norm coordinates x y (-v) := by
  have ht := (tangent_iff x (put v)).mpr h.1
  have hr := reverse_exp (project hx) ht h.2.1
  change Exp R (put (P x)) (-put v) (reflect (put (P x)) (put (P y))) at hr
  rw [he] at hr
  refine ⟨(tangent_iff x (-put v)).mp (tangent_neg ht),hr,?_⟩
  have hq : form D (-put v) (-put v) = form D (put v) (put v) := by
    let G := frobenius D (ι := ι)
    change G.g (-put v) (-put v) = G.g (put v) (put v)
    rw [map_neg,G.symm,map_neg,neg_neg]
  rw [frob_norm,frob_norm] at hq
  have hh := congrArg (fun t => t+t) hq
  simp only [Rotation.half_add] at hh
  exact hh.trans h.2.2

/-- The noncentral fixed points of the geodesic symmetry are precisely
the cut points. This includes the empty hyperplane in dimension zero. -/
theorem fixed_iff (hx : corr x x = 1) (hy : corr y y = 1) :
    reflect (put (P x)) (put (P y)) = put (P y) ↔
      put (P y) = put (P x) ∨ metricCut D (put (P x)) (put (P y)) := by
  have g := geometry D (ι := ι)
  have hc := (g.criteria x y hx hy).1
  constructor
  · intro he
    rcases EqCases.split (D.norm.q (corr x y)) 0 with hz|hz
    · exact .inr (hc.mpr (D.norm.definite _ hz))
    have hn : corr x y ≠ 0 := fun h => hz (by rw [h,norm_zero D.norm])
    obtain ⟨v,hv⟩ := g.exists_minimum x y hx hy
    have hh := negative_log D hx hv he
    have hneg : v = -v := ((g.log x y hx hy hn v).mp hv).trans ((g.log x y hx hy hn _).mp hh).symm
    have hzero : (put v : Mat ι K) = 0 := by
      apply cancel_scale (show (1:R)+1 ≠ 0 from Rotation.double_pos.ne')
      rw [add_smul,one_smul,smul_zero]
      exact (congrArg (put v + ·) (show put v = -put v from hneg)).trans (add_neg_cancel _)
    have hE : Exp R (put (P x)) (put v) (put (P y)) := hv.2.1
    rw [hzero] at hE
    exact .inl ((stationary (frob_laws D) (matRealStar D.norm.conjugate) (project hx) _).mp hE).symm
  · rintro (he|he)
    · rw [he];exact reflect_fixed (project hx) rfl
    · apply reflect_fixed (project hx)
      have hh := hc.mp he
      exact (show put (P x)*put (P y) = 0 from product_orthogonal
        (by rw [← corr_star x y,hh,star_zero])).trans
        (show put (P y)*put (P x) = 0 from product_orthogonal hh).symm

theorem noncentral_fixed (hx : corr x x = 1) :
    {q | metricCut D (put (P x)) q} =
      {q | OnImage (coordinates (R := R)) q ∧ q ≠ put (P x) ∧ reflect (put (P x)) q = q} := by
  apply Set.ext
  intro q
  constructor
  · intro hm
    have H := hm
    rw [full_cut_set D hx] at H
    obtain ⟨y,hy,hxy,rfl⟩ := H
    refine ⟨⟨y,hy,rfl⟩,?_,(fixed_iff D hx hy).mpr (.inr hm)⟩
    intro he
    have em : metricCut D (put (P x)) (put (P y)) := hm
    rw [he] at em
    have hh := ((geometry D (ι := ι)).criteria x x hx hx).1.mp em
    exact D.norm.nonzero (hx.symm.trans hh)
  · rintro ⟨⟨y,hy,rfl⟩,hne,he⟩
    exact ((fixed_iff D hx hy).mp he).resolve_left hne

/-- Symmetry results on the actual projector image together with the
embedded Levi-Civita characterization for field jets. -/
structure Laws (D : Parts R K) (n : Type*) [Enumeration n] [DecidableEq n] : Prop where
  connection : ∀ p : Mat n K, Projector p → ∃! C, LeviCivita (frobenius D) p C
  decompose : ∀ p : Mat n K, Projector p → ∀ a : Mat n K,
    ∃! z : Projection.image (blocks R p) × LinearMap.ker (blocks R p),
      (z.1 : Mat n K) + (z.2 : Mat n K) = a
  tangent : ∀ p a : Mat n K, Projector p →
    (Tangent p a ↔ star a = a ∧ a ∈ Projection.image (blocks R p))
  normal : ∀ p a : Mat n K, Projector p → star a = a →
    ((∀ v, Tangent p v → form D a v = 0) ↔ a ∈ LinearMap.ker (blocks R p))
  twice : ∀ p : Mat n K, Projector p → ∀ a, reflect p (reflect p a) = a
  action : ∀ p v : Mat n K, Projector p → Tangent p v → reflect p v = -v
  reversal : ∀ p v q : Mat n K, Projector p → Tangent p v →
    Exp R p v q → Exp R p (-v) (reflect p q)
  stable : ∀ x : n → K, corr x x = 1 → ∀ p : Mat n K, OnImage (coordinates (R := R)) p →
    OnImage (coordinates (R := R)) (reflect (put (P x)) p)
  isometric : ∀ x : n → K, corr x x = 1 → ∀ p q : Mat n K,
    OnImage (coordinates (R := R)) p → OnImage (coordinates (R := R)) q →
    dist D (reflect (put (P x)) p) (reflect (put (P x)) q) = dist D p q
  fixed : ∀ x : n → K, corr x x = 1 → {q | metricCut D (put (P x)) q} =
    {q | OnImage (coordinates (R := R)) q ∧ q ≠ put (P x) ∧ reflect (put (P x)) q = q}

theorem laws : Laws D ι :=
  ⟨fun _ hp => unique_connection D hp,
   fun p hp => Projection.existsUnique_decomposition (blocks R p) (blocks_idem R hp),
   fun _ _ hp => tangent_iff_image R hp,
   fun _ _ hp ha => normal_iff_kernel R (frobenius D) hp ha,
   fun _ hp => reflect_twice hp,fun _ _ hp hv => reflect_neg hp hv,
   fun _ _ _ hp hv he => reverse_exp hp hv he,
   fun _ hx _ hq => maps_image D hx hq,fun _ hx _ _ hp hq => preserves_distance D hx hp hq,
   fun _ hx => noncentral_fixed D hx⟩

end Model

section Families
variable (R : Type*) [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R]
  [IsOrderedRing R] [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R]
  [SupSet R] [Scalar.Complete R]

theorem real_projective (n : ℕ) :
    letI := intervalSpace R
    letI := interval_basis R
    letI : StarRing R := starRingOfComm
    letI : TrivialStar R := ⟨fun _ => rfl⟩
    letI := finEnumeration (n+1)
    Laws (realParts (R := R)) (Fin (n+1)) := by
  let := intervalSpace R
  let := interval_basis R
  let : StarRing R := starRingOfComm
  let : TrivialStar R := ⟨fun _ => rfl⟩
  let := finEnumeration (n+1)
  let : ContinuousStar R := ⟨⟨fun _ h => h⟩⟩
  let : Separated R := separated
  let : PathActions R R := scalar_actions
  let : PathProduct R R := scalar_product
  exact laws (realParts (R := R))

theorem complex_projective (n : ℕ) :
    letI := intervalSpace R
    letI := interval_basis R
    letI := complexSpace (R := R)
    letI := finEnumeration (n+1)
    Laws (complexParts (R := R)) (Fin (n+1)) := by
  let := intervalSpace R
  let := interval_basis R
  let := complexSpace (R := R)
  let := finEnumeration (n+1)
  let : ContinuousStar (CPlane R) := complex_star
  let : Separated (CPlane R) := complex_sep
  let : PathActions R (CPlane R) := complex_actions
  let : PathProduct R (CPlane R) := complex_product_cont
  exact laws (complexParts (R := R))

theorem quaternionic_projective (n : ℕ) :
    letI := intervalSpace R
    letI := interval_basis R
    letI := quaternionSpace (R := R)
    letI := finEnumeration (n+1)
    Laws (quaternionParts (R := R)) (Fin (n+1)) := by
  let := intervalSpace R
  let := interval_basis R
  let := quaternionSpace (R := R)
  let := finEnumeration (n+1)
  let : ContinuousStar (Quaternion R) := quaternion_star
  let : Separated (Quaternion R) := quaternion_sep
  let : PathActions R (Quaternion R) := quaternion_actions
  let : PathProduct R (Quaternion R) := quaternion_product_cont
  exact laws (quaternionParts (R := R))

end Families
end CutLocus47.ProjectiveNoChoice.Symmetry
