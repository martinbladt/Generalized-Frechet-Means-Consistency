module
public import Lee.BundleAtlas
public import Lee.ExteriorTopology
public import Lee.SymmetricPairs
public import Lee.ExteriorAlgebra
public import Lee.LocalCoordinates
public import Lee.Topology
public import CutLocus47.ProjectiveOscillator
@[expose] public noncomputable section
namespace CutLocus47.ProjectiveNoChoice.Ambient
open Filter Topology Scalar Reciprocal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

/-! The coordinate matrix ring. Products use exactly the same finite
enumeration as the row correlation. -/
section MatrixModel
variable {ι J B K R : Type*}

theorem exchange [AddCommMonoid B] [Enumeration ι] [Enumeration J] (f : ι → J → B) :
    total (fun i => total (f i)) = total (fun j => total (fun i => f i j)) := by
  have he (l : List ι) : (l.map (fun i => total (f i))).sum =
      total (fun j => (l.map (fun i => f i j)).sum) := by
    induction l with
    | nil => simp only [List.map_nil,List.sum_nil,total_zero]
    | cons i l ih => simp only [List.map_cons,List.sum_cons,ih,total_add]
  exact he Enumeration.items

theorem single [AddCommMonoid B] [Enumeration ι] (g : ι → B) (i : ι)
    (h : ∀ j, j ≠ i → g j = 0) : total g = g i := by
  have noHit (l : List ι) (hn : i ∉ l) : (l.map g).sum = 0 := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      have hji : j ≠ i := fun e => hn (List.mem_cons.mpr (Or.inl e.symm))
      rw [List.map_cons,List.sum_cons,h _ hji,zero_add]
      exact ih (fun e => hn (List.mem_cons.mpr (Or.inr e)))
  have he (l : List ι) (hd : l.Nodup) (hi : i ∈ l) : (l.map g).sum = g i := by
    induction l with
    | nil => exact False.elim (List.not_mem_nil hi)
    | cons j l ih =>
      obtain ⟨hn,hs⟩ := List.nodup_cons.mp hd
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp hi with rfl|e
      · rw [noHit _ hn,add_zero]
      · have hj : j ≠ i := fun hj => hn (by rw [hj]; exact e)
        rw [h _ hj,zero_add]
        exact ih hs e
  exact he Enumeration.items Enumeration.nodup (Enumeration.covers _)

def Mat (ι K : Type*) := ι → ι → K

variable [Ring K] [Enumeration ι] [DecidableEq ι]

def entry (a : Mat ι K) : ι → ι → K := a

theorem ext {a b : Mat ι K} (h : ∀ i j, entry a i j = entry b i j) : a = b :=
  funext (fun i => funext (h i))

instance matAdd : AddCommGroup (Mat ι K) := inferInstanceAs (AddCommGroup (ι → ι → K))
instance matOne : One (Mat ι K) := ⟨fun i j => if i = j then 1 else 0⟩
instance matMul : Mul (Mat ι K) := ⟨prod⟩

theorem entry_add (a b : Mat ι K) (i j : ι) :
    entry (a+b) i j = entry a i j + entry b i j := rfl
theorem entry_zero (i j : ι) : entry (0 : Mat ι K) i j = 0 := rfl
theorem entry_one (i j : ι) : entry (1 : Mat ι K) i j = if i=j then 1 else 0 := rfl
theorem entry_mul (a b : Mat ι K) (i j : ι) :
    entry (a*b) i j = total (fun k => entry a i k * entry b k j) := rfl

instance matRing : Ring (Mat ι K) where
  mul_assoc a b c := by
    apply ext
    intro i j
    simp only [entry_mul,total_mul,mul_total,mul_assoc]
    exact exchange (fun k l => entry a i l * (entry b l k * entry c k j))
  one_mul a := by
    apply ext
    intro i j
    rw [entry_mul,single _ i]
    · rw [entry_one,if_pos rfl,one_mul]
    · intro k h
      rw [entry_one,if_neg (Ne.symm h),zero_mul]
  mul_one a := by
    apply ext
    intro i j
    rw [entry_mul,single _ j]
    · rw [entry_one,if_pos rfl,mul_one]
    · intro k h
      rw [entry_one,if_neg h,mul_zero]
  left_distrib a b c := by
    apply ext
    intro i j
    simp only [entry_mul,entry_add,mul_add,total_add]
  right_distrib a b c := by
    apply ext
    intro i j
    simp only [entry_mul,entry_add,add_mul,total_add]
  zero_mul a := by
    apply ext
    intro i j
    simp only [entry_mul,entry_zero,zero_mul,total_zero]
  mul_zero a := by
    apply ext
    intro i j
    simp only [entry_mul,entry_zero,mul_zero,total_zero]
  __ := matAdd

instance matStar [StarRing K] : Star (Mat ι K) :=
  ⟨fun a i j => star (entry a j i)⟩

theorem entry_star [StarRing K] (a : Mat ι K) (i j : ι) :
    entry (star a) i j = star (entry a j i) := rfl

instance matStarRing [StarRing K] : StarRing (Mat ι K) where
  star_involutive a := by
    apply ext
    intro i j
    rw [entry_star,entry_star,star_star]
  star_mul a b := by
    apply ext
    intro i j
    simp only [entry_star,entry_mul,star_total,star_mul]
  star_add a b := by
    apply ext
    intro i j
    simp only [entry_star,entry_add,star_add]

variable [CommRing R] [Algebra R K]

instance matAlgebra : Algebra R (Mat ι K) := by
  letI : Module R (Mat ι K) := inferInstanceAs (Module R (ι → ι → K))
  apply Algebra.ofModule
  · intro r a b
    change prod (r • entry a) (entry b) = r • prod (entry a) (entry b)
    funext i j
    simp only [prod,Pi.smul_apply,smul_mul_assoc,smul_total]
  · intro r a b
    change prod (entry a) (r • entry b) = r • prod (entry a) (entry b)
    funext i j
    simp only [prod,Pi.smul_apply,mul_smul_comm,smul_total]

theorem entry_smul (r : R) (a : Mat ι K) (i j : ι) :
    entry (r • a) i j = r • entry a i j := rfl

theorem matRealStar [StarRing K] (st : RealStar R K) : RealStar R (Mat ι K) := by
  intro r a
  apply ext
  intro i j
  rw [entry_star,entry_smul,st,entry_smul,entry_star]

/-! Coordinate topology with direct proofs from the subbasis. -/
section
variable {X Y I E : Type*} [TopologicalSpace E]

def cylinders (p : I → X → E) : Set (Set X) :=
  {s | ∃ (i : I) (U : Set E), IsOpen U ∧ s = p i ⁻¹' U}

@[reducible] def coordSpace (p : I → X → E) :=
  TopologicalSpace.generateFrom (cylinders p)

variable (p : I → X → E)

theorem entry_open (i : I) (U : Set E) (ho : IsOpen U) :
    letI := coordSpace p
    IsOpen (p i ⁻¹' U) :=
  TopologicalSpace.GenerateOpen.basic _ ⟨i,U,ho,rfl⟩

theorem entry_cont (i : I) (x : X) :
    letI := coordSpace p
    ContinuousAt (p i) x := by
  let := coordSpace p
  intro U hU
  obtain ⟨V,hV,ho,hx⟩ := open_basis.mp hU
  exact open_basis.mpr ⟨p i ⁻¹' V,fun _ h => hV h,entry_open p i V ho,hx⟩

theorem assemble_cont [TopologicalSpace Y] {f : Y → X} {y : Y}
    (h : ∀ i, ContinuousAt (fun t => p i (f t)) y) :
    letI := coordSpace p
    ContinuousAt f y := by
  let := coordSpace p
  have he (V : Set X) (ho : TopologicalSpace.GenerateOpen (cylinders p) V) :
      f y ∈ V → f ⁻¹' V ∈ 𝓝 y := by
    induction ho with
    | basic V hV =>
      obtain ⟨i,U,hU,rfl⟩ := hV
      exact fun hy => h i (open_basis.mpr ⟨U,Set.Subset.rfl,hU,hy⟩)
    | univ => exact fun _ => univ_mem
    | inter U V _ _ h1 h2 => exact fun hy => inter_mem (h1 hy.1) (h2 hy.2)
    | sUnion S _ ih =>
      rintro ⟨U,hU,hy⟩
      exact mem_of_superset (ih U hU hy) (fun _ hz => ⟨U,hU,hz⟩)
  intro U hU
  obtain ⟨V,hV,ho,hy⟩ := open_basis.mp hU
  exact mem_of_superset (he _ ho hy) (fun _ hz => hV hz)

theorem assemble_open [TopologicalSpace Y] {f : Y → X}
    (h : ∀ i, Continuous (fun t => p i (f t))) :
    letI := coordSpace p
    Continuous f := by
  let := coordSpace p
  constructor
  intro V ho
  change TopologicalSpace.GenerateOpen (cylinders p) V at ho
  induction ho with
  | basic V hV =>
    obtain ⟨i,U,hU,rfl⟩ := hV
    exact (h i).isOpen_preimage _ hU
  | univ => exact isOpen_univ
  | inter U V _ _ h1 h2 => exact h1.inter h2
  | sUnion S _ ih =>
    let T : Set (Set Y) := {V | ∃ U ∈ S, V = f ⁻¹' U}
    have he : f ⁻¹' ⋃₀ S = ⋃₀ T := by
      apply Set.ext
      intro y
      constructor
      · rintro ⟨U,hU,hy⟩
        exact ⟨f ⁻¹' U,⟨U,hU,rfl⟩,hy⟩
      · rintro ⟨_,⟨U,hU,rfl⟩,hy⟩
        exact ⟨U,hU,hy⟩
    rw [he]
    apply isOpen_sUnion
    rintro _ ⟨U,hU,rfl⟩
    exact ih U hU

theorem coord_separated [Separated E] (hx : ∀ a b, (∀ i, p i a = p i b) → a = b) :
    letI := coordSpace p
    Separated X := by
  let := coordSpace p
  constructor
  intro a b h
  apply hx
  intro i
  apply Separated.eq
  intro U hU V hV
  obtain ⟨z,hz,hz'⟩ := h _ (entry_cont p i a hU) _ (entry_cont p i b hV)
  exact ⟨p i z,hz,hz'⟩
end

variable [TopologicalSpace K] [TopologicalSpace R]

def atIndex (ij : ι × ι) (V : Mat ι K) := entry V ij.1 ij.2

instance matTopology : TopologicalSpace (Mat ι K) := coordSpace atIndex

theorem coordinatewise {f : R → Mat ι K} :
    ContinuousAt f 0 ↔ ∀ i j, ContinuousAt (fun t => entry (f t) i j) 0 :=
  ⟨fun h i j => (entry_cont atIndex (i,j) (f 0)).comp h,
    fun h => assemble_cont atIndex (fun ij => h ij.1 ij.2)⟩

instance matSeparated [Separated K] : Separated (Mat ι K) :=
  coord_separated atIndex (fun _ _ h => ext (fun i j => h (i,j)))

theorem total_cont [PathActions R K] {f : R → ι → K}
    (h : ∀ i, ContinuousAt (fun t => f t i) 0) : ContinuousAt (fun t => total (f t)) 0 := by
  unfold total
  induction (Enumeration.items (ι := ι)) with
  | nil => exact const_cont
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact PathActions.plus (h i) ih

instance matActions [PathActions R K] : PathActions R (Mat ι K) where
  plus h g := coordinatewise.mpr (fun i j =>
    PathActions.plus (coordinatewise.mp h i j) (coordinatewise.mp g i j))
  scale h g := coordinatewise.mpr (fun i j =>
    PathActions.scale h (coordinatewise.mp g i j))

instance matProduct [PathActions R K] [PathProduct R K] : PathProduct R (Mat ι K) where
  times {d e} h g := by
    apply coordinatewise.mpr
    intro i j
    apply total_cont (f := fun t k => entry (d t) i k * entry (e t) k j)
    exact fun k => PathProduct.times (coordinatewise.mp h i k) (coordinatewise.mp g k j)

variable [StarRing K]

def put (V : ι → ι → K) : Mat ι K := V

variable [ScalarOrder R] [Reciprocal R]
theorem assembleFinite {B : Type*} (P : ι → B → Prop) (h : ∀ i, ∃ b, P i b) :
    ∃ f : ι → B, ∀ i, P i (f i) := by
  let l := Enumeration.items (ι := ι)
  obtain ⟨f,hf⟩ := Lee.Constructive.ChoiceBoundary.exists_fin_witnesses
    (n := l.length) (fun _ => B) (fun j => P (l.get j)) (fun j => h (l.get j))
  have assemble (u : List ι) (g : Fin u.length → B) (t : ∀ j, P (u.get j) (g j)) :
      ∃ k : ∀ i, i ∈ u → B, ∀ i e, P i (k i e) := by
    induction u with
    | nil => exact ⟨fun _ h => (List.not_mem_nil h).elim,fun _ h => (List.not_mem_nil h).elim⟩
    | cons a u ih =>
      obtain ⟨k,hk⟩ := ih (fun j => g j.succ) (fun j => t j.succ)
      refine ⟨fun i e => if d : i=a then g 0 else k i ((List.mem_cons.mp e).resolve_left d),?_⟩
      intro i e
      dsimp only
      by_cases d : i=a
      · rw [dif_pos d,d]
        exact t 0
      rw [dif_neg d]
      exact hk i _
  obtain ⟨k,hk⟩ := assemble l f hf
  exact ⟨fun i => k i (Enumeration.covers i),fun i => hk i _⟩

def coordinates : Coordinates R K ι (Mat ι K) where
  put := put
  inj := fun _ _ h => h
  mult _ _ := rfl
  herm V h := ext (fun i j => h i j)
  slope {f v} h := by
    let P := fun i j (a : R → K) =>
      ContinuousAt a 0 ∧ a 0 = v i j ∧ ∀ t, f t i j = f 0 i j + t • a t
    obtain ⟨d,hd⟩ := assembleFinite (fun i (g : ι → R → K) => ∀ j, P i j (g j))
      (fun i => assembleFinite (P i) (h i))
    exact ⟨fun t => put (fun i j => d i j t),coordinatewise.mpr (fun i j => (hd i j).1),
      ext (fun i j => (hd i j).2.1),fun t => ext (fun i j => (hd i j).2.2 t)⟩

instance matContinuousStar [ContinuousStar K] : ContinuousStar (Mat ι K) where
  continuous_star := by
    apply assemble_open atIndex
    intro ij
    have h : Continuous (atIndex (K := K) (ij.2,ij.1)) :=
      ⟨entry_open atIndex (ij.2,ij.1)⟩
    exact ContinuousStar.continuous_star.comp h

/-! The half real Frobenius pairing. -/
variable [IsStrictOrderedRing R] [IsOrderedRing R] [AddLeftStrictMono R]
  [AddRightStrictMono R] [SupSet R] [Scalar.Complete R] [IntervalBasis R]

structure Parts (R K : Type*) [CommRing R] [ScalarOrder R] [Ring K] [StarRing K] [Algebra R K]
    [TopologicalSpace R] [TopologicalSpace K] where
  norm : SquareNorm R K
  re : K → R
  image : ∀ a, (re a + re a) • (1:K) = a + star a
  cont : ∀ {f : R → K}, ContinuousAt f 0 → ContinuousAt (fun t => re (f t)) 0

variable (D : Parts R K)

theorem twice_injective {a b : R} (h : a+a=b+b) : a=b := by
  rcases trichotomy a b with hl|he|hg
  · exact False.elim ((add_lt_add hl hl).ne h)
  · exact he
  · exact False.elim ((add_lt_add hg hg).ne h.symm)

theorem re_add (a b : K) : D.re (a+b) = D.re a+D.re b := by
  apply twice_injective
  apply scalar_faithful _ D.norm.nonzero
  rw [D.image,star_add,add_add_add_comm (D.re a),add_smul,D.image,D.image]
  abel

theorem re_scale (r : R) (a : K) : D.re (r • a) = r*D.re a := by
  apply twice_injective
  apply scalar_faithful _ D.norm.nonzero
  rw [D.image,D.norm.conjugate,← smul_add,← mul_add,← smul_smul,D.image]

theorem re_scalar (r : R) : D.re (r • (1:K)) = r := by
  apply twice_injective
  apply scalar_faithful _ D.norm.nonzero
  rw [D.image,D.norm.conjugate,star_one,add_smul]

theorem re_star (a : K) : D.re (star a) = D.re a := by
  apply twice_injective
  apply scalar_faithful _ D.norm.nonzero
  rw [D.image,D.image,star_star,add_comm]

theorem re_rotate (a b : K) : D.re (a*b) = D.re (b*a) := by
  apply twice_injective
  apply scalar_faithful _ D.norm.nonzero
  rw [D.image,D.image]
  exact cyclic D.norm _ _

theorem re_zero : D.re 0 = 0 := by
  simpa only [zero_smul] using re_scalar D 0

theorem re_total (f : ι → K) : D.re (total f) = total (fun i => D.re (f i)) := by
  unfold total
  induction (Enumeration.items (ι := ι)) with
  | nil => exact re_zero D
  | cons i l ih => simp only [List.map_cons,List.sum_cons,re_add,ih]

def tr (a : Mat ι K) : R := total (fun i => D.re (entry a i i))

theorem tr_add (a b : Mat ι K) : tr D (a+b) = tr D a + tr D b := by
  simp only [tr,entry_add,re_add,total_add]

theorem tr_scale (r : R) (a : Mat ι K) : tr D (r • a) = r*tr D a := by
  simp only [tr,entry_smul,re_scale,mul_total]

theorem tr_rotate (a b : Mat ι K) : tr D (a*b) = tr D (b*a) := by
  simp only [tr,entry_mul,re_total]
  rw [exchange (fun i j => D.re (entry a i j * entry b j i))]
  apply congrArg total
  funext j
  apply congrArg total
  funext i
  exact re_rotate D _ _

theorem tr_star (a : Mat ι K) : tr D (star a) = tr D a := by
  simp only [tr,entry_star,re_star]

theorem trace_norm (a : Mat ι K) : tr D (star a*a) = frobSq D.norm (entry a) := by
  simp only [tr,entry_mul,re_total,entry_star,D.norm.left,re_scalar]
  exact exchange (fun i j => D.norm.q (entry a j i))

theorem trace_separates (a : Mat ι K) (h : tr D (star a*a) = 0) : a = 0 := by
  rw [trace_norm] at h
  let g := fun i j => D.norm.q (entry a i j)
  have he (i : ι) := sum_bounds (g i) (fun _ => D.norm.nonneg _) Enumeration.items
  have ht := sum_bounds (fun i => total (g i)) (fun i => (he i).1) Enumeration.items
  apply ext
  intro i j
  apply D.norm.definite
  apply le_antisymm _ (D.norm.nonneg _)
  have h₁ : g i j ≤ total (g i) := (he i).2 j (Enumeration.covers j)
  exact (h₁.trans (ht.2 i (Enumeration.covers i))).trans_eq h

def form (a b : Mat ι K) := Rotation.half (tr D (star a*b))

theorem form_symm (a b : Mat ι K) : form D a b = form D b a := by
  unfold form
  rw [← tr_star D (star a*b),star_mul,star_star]

theorem form_add (a b c : Mat ι K) : form D a (b+c) = form D a b + form D a c := by
  rw [form,form,form,mul_add,tr_add,Rotation.half_sum]

def formHom : Mat ι K →+ Mat ι K →+ R :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (form D a) (form_add D a)) (by
    intro a b
    apply AddMonoidHom.ext
    intro c
    change form D (a+b) c = form D a c + form D b c
    rw [form_symm,form_add,form_symm D c a,form_symm D c b])

def frobenius : Pairing (Mat ι K) R where
  g := formHom D
  symm := form_symm D
  separating a h := by
    change Rotation.half (tr D (star a*a)) = 0 at h
    apply trace_separates D
    exact (Rotation.half_add _).symm.trans (by rw [h,zero_add])
  left a b c := by
    change form D (a*b) c = form D b (star a*c)
    rw [form,form,star_mul,mul_assoc]
  right a b c := by
    change form D (a*b) c = form D a (c*star b)
    rw [form,form,star_mul,mul_assoc,tr_rotate D (star b),mul_assoc]

theorem tr_cont {f : R → Mat ι K} (h : ContinuousAt f 0) :
    ContinuousAt (fun t => tr D (f t)) 0 := by
  let : PathActions R R := scalar_actions
  apply total_cont (f := fun t i => D.re (entry (f t) i i))
  exact fun i => D.cont (coordinatewise.mp h i i)

theorem frob_norm (a : Mat ι K) : form D a a = Rotation.half (frobSq D.norm (entry a)) :=
  congrArg Rotation.half (trace_norm D a)

theorem frob_positive (a : Mat ι K) (h : a ≠ 0) : 0 < form D a a := by
  have hn (i : ι) : 0 ≤ total (fun j => D.norm.q (entry a i j)) :=
    (sum_bounds _ (fun j => D.norm.nonneg (entry a i j)) Enumeration.items).1
  have hh : 0 ≤ frobSq D.norm (entry a) := (sum_bounds _ hn Enumeration.items).1
  have hl := Rotation.half_nonneg hh
  rw [← frob_norm D a] at hl
  exact lt_of_le_of_ne hl (fun he => h ((frobenius D).separating a he.symm))

theorem tangent_norm {x : ι → K} {V : ι → ι → K} (hx : corr x x = 1)
    (hv : MatrixTangent x V) :
    form D (put V) (put V) = radius D.norm (row x V) * radius D.norm (row x V) := by
  rw [frob_norm]
  change Rotation.half (frobSq D.norm V) = _
  rw [radius_length D.norm hx hv,Rotation.half_sum,Rotation.half_add]

theorem tangent_unit {x : ι → K} {V : ι → ι → K} (hx : corr x x = 1)
    (hv : MatrixTangent x V) :
    form D (put V) (put V) = 1 ↔ corr (row x V) (row x V) = 1 := by
  rw [tangent_norm D hx hv, radius_corr D.norm]
  constructor
  · intro h
    rw [h,one_smul]
  · intro h
    apply scalar_faithful _ D.norm.nonzero
    rw [h,one_smul]

variable [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]

theorem frob_laws : PairLaws (frobenius D (ι := ι)) := by
  constructor
  · intro r a b
    change form D (r • a) b = r * form D a b
    rw [form,form,matRealStar D.norm.conjugate,smul_mul_assoc,tr_scale,Rotation.half,
      Rotation.half]
    ring
  · intro d e hd he
    have hh := PathProduct.times (star_cont hd) he
    exact cont_mul const_cont (tr_cont D hh)

def dist (p q : Mat ι K) := intrinsic D.norm coordinates p q

def metricCut (p q : Mat ι K) : Prop :=
  ∃ (V : Mat ι K) (γ : R → Mat ι K) (T : R), Tangent p V ∧ form D V V = 1 ∧
    (∀ t, Exp R p (t • V) (γ t)) ∧ LastUnit (dist D) γ T ∧ γ T = q

theorem tangent_iff (x : ι → K) (V : Mat ι K) :
    Tangent (put (P x)) V ↔ MatrixTangent x (entry V) := by
  constructor
  · intro h
    exact ⟨fun i j => congrArg (fun a => entry a i j) h.herm,h.lin⟩
  · rintro ⟨hh,he⟩
    exact ⟨ext hh,he⟩

theorem metric_cut_iff {x : ι → K} (hx : corr x x = 1) (q : Mat ι K) :
    metricCut D (put (P x)) q ↔ TangentCut coordinates (dist D) x q := by
  constructor
  · rintro ⟨V,γ,T,hv,hu,he,ht,hq⟩
    have h := (tangent_iff x V).mp hv
    exact ⟨entry V,γ,T,h,(tangent_unit D hx h).mp hu,he,ht,hq⟩
  · rintro ⟨V,γ,T,hv,hu,he,ht,hq⟩
    exact ⟨put V,γ,T,(tangent_iff x (put V)).mpr hv,(tangent_unit D hx hv).mpr hu,he,ht,hq⟩

theorem geodesic_equation {p v j : R → Mat ι K} :
    Solution p v j ↔ (∀ t, Projector (p t)) ∧ Derives p v ∧ Derives v j ∧
    ∀ t w, Tangent (p t) w → form D (j t) w = 0 := by
  let : ClusterZero R := cluster
  exact solution_metric_iff (frobenius D) (matRealStar D.norm.conjugate)

theorem full_cut_set {x : ι → K} (hx : corr x x = 1) :
    {q | metricCut D (put (P x)) q} =
      {q | ∃ y : ι → K, corr y y = 1 ∧ corr x y = 0 ∧ put (P y) = q} := by
  have he := Rotation.cut_locus D.norm coordinates (frob_laws D (ι := ι))
    (matRealStar D.norm.conjugate) hx
  apply Set.ext
  intro q
  exact (metric_cut_iff D hx q).trans (Set.ext_iff.mp he q)

theorem exponential {x : ι → K} {V : Mat ι K} (hx : corr x x = 1)
    (hv : Tangent (put (P x)) V) (q : Mat ι K) :
    let v := row x (entry V)
    let r := radius D.norm v
    Exp R (put (P x)) V q ↔
      put (P (turn x (recip r • v) (Rotation.C r) (Rotation.S r))) = q :=
  Rotation.exponential D.norm coordinates (frob_laws D) (matRealStar D.norm.conjugate)
    hx ((tangent_iff x V).mp hv) q

theorem propagate {a T : R} {F : R → Prop} (ht : a ≤ T)
    (start : F a) (stable : ∀ t, (¬ ¬ F t) → F t)
    (step : ∀ s, a ≤ s → s ≤ T → ∃ d : R, 0 < d ∧
      (∀ r, a ≤ r → s-d < r → r ≤ s → F r → F s) ∧
      (∀ t, s ≤ t → t < s+d → t ≤ T → F s → F t)) : F T := by
  let U : Set R := {t | a ≤ t ∧ t ≤ T ∧ F t}
  have ha : (a:R) ∈ U := ⟨le_rfl,ht,start⟩
  have hb : ∀ t ∈ U, t ≤ T := fun _ h => h.2.1
  let s := sSup U
  have lo : a ≤ s := Complete.upper ⟨T,hb⟩ a ha
  have hi : s ≤ T := Complete.least ⟨a,ha⟩ T hb
  obtain ⟨d,hd,hl,hr⟩ := step s lo hi
  have hs : F s := by
    apply stable
    intro hn
    have hu : s ≤ s-d := by
      refine Complete.least ⟨a,ha⟩ _ ?_
      intro r h
      exact noGt (fun h' => hn (hl r h.1 h' (Complete.upper ⟨T,hb⟩ r h) h.2.2))
    exact (sub_lt_self s hd).not_ge hu
  have h : T ≤ s := by
    apply noGt
    intro hn
    obtain ⟨t,ht',hu⟩ := between (ltMeet hn (lt_add_of_pos_right s hd))
    have htT := (hu.trans_le (lowerLeft _ _)).le
    have hm : t ∈ U := ⟨lo.trans ht'.le,htT,hr _ ht'.le (hu.trans_le (lowerRight _ _)) htT hs⟩
    exact ht'.not_ge (Complete.upper ⟨T,hb⟩ t hm)
  exact (le_antisymm hi h) ▸ hs

/-! Darboux integration. Lower rectangles use any lower bound valid on
the entire closed subinterval. Upper sums are negatives for the negative
integrand. The two suprema below will be proved to agree up to sign. -/
inductive Lower (s : R → R) : R → R → Prop
  | start : Lower s 0 0
  | step {a b k z : R} : Lower s a z → a ≤ b →
      (∀ u, a ≤ u → u ≤ b → k ≤ s u) → Lower s b (z + k*(b-a))

def integral (s : R → R) (t : R) := sSup {z | Lower s t z}

def Reg (s : R → R) (T : R) : Prop :=
  ∀ x, 0 ≤ x → x ≤ T → ∀ e : R, 0 < e → ∃ d : R, 0 < d ∧
  ∀ y, 0 ≤ y → y ≤ T → x-d < y → y < x+d → s x-e ≤ s y ∧ s y ≤ s x+e

variable {s : R → R} {T a b k : R}

theorem bounded_reg (hs : Reg s T) (ht : 0 ≤ T) :
    ¬ ¬ ∃ m : R, ∀ t, 0 ≤ t → t ≤ T → -m ≤ s t ∧ s t ≤ m := by
  let F := fun r => ¬ ¬ ∃ m : R, ∀ t, 0 ≤ t → t ≤ r → -m ≤ s t ∧ s t ≤ m
  apply continue_interval (F := F) ht
  · intro hn
    exact hn ⟨|s 0|,fun t hl hu => by rw [le_antisymm hu hl]; exact absPair.mp le_rfl⟩
  · exact fun _ hh hn => hh (fun h => h hn)
  · intro x hx hT
    obtain ⟨d,hd,h⟩ := hs x hx hT 1 Scalar.one_pos
    have grow (u v : R) (hu : x-d < u) (hv : v < x+d) (hV : v ≤ T) (hf : F u) : F v := by
      intro hn
      apply hf
      rintro ⟨m,hm⟩
      let M := m ⊔ (|s x| + 1)
      have h1 : m ≤ M := upperLeft _ _
      have h2 : |s x|+1 ≤ M := upperRight _ _
      apply hn
      refine ⟨M,?_⟩
      intro t ht' htv
      rcases totalLE t u with htu|htu
      · exact ⟨(neg_le_neg_iff.mpr h1).trans (hm t ht' htu).1,(hm t ht' htu).2.trans h1⟩
      obtain ⟨hl,hr⟩ := h t ht' (htv.trans hV) (hu.trans_le htu) (htv.trans_lt hv)
      refine ⟨(neg_le_neg_iff.mpr h2).trans (le_trans ?_ hl),
        hr.trans ((add_le_add (le_abs_self _) le_rfl).trans h2)⟩
      rw [neg_add,← sub_eq_add_neg]
      exact sub_le_sub_right (negAbs _) _
    exact ⟨d,hd,fun u _ hu _ => grow u x hu (lt_add_of_pos_right _ hd) hT,
      fun v _ hv hV => grow x v (sub_lt_self _ hd) hv hV⟩

theorem lower_nonneg {z : R} (h : Lower s a z) : 0 ≤ a := by
  induction h with
  | start => exact le_rfl
  | step _ hab _ ih => exact ih.trans hab

theorem whole_bound {z : R} (h : Lower s a z) (hu : ∀ t, 0 ≤ t → t ≤ a → s t ≤ k) :
    z ≤ k*a := by
  induction h with
  | start => rw [mul_zero]
  | @step u v c w hw huv hc ih =>
    have hh := (hc v huv le_rfl).trans (hu v ((lower_nonneg hw).trans huv) le_rfl)
    exact (add_le_add (ih (fun t ht ht' => hu t ht (ht'.trans huv)))
      (mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr huv))).trans_eq (by
        rw [← mul_add,add_sub_cancel])

structure Bounds (s : R → R) (T : R) (m : R) : Prop where
  low : ∀ t, 0 ≤ t → t ≤ T → -m ≤ s t
  high : ∀ t, 0 ≤ t → t ≤ T → s t ≤ m

variable {m : R}
theorem sum_le (h : Bounds s T m) (ha : a ≤ T) {z : R} (hz : Lower s a z) :
    z ≤ integral s a :=
  Scalar.Complete.upper ⟨m*a,fun _ hu => whole_bound hu
    (fun t ht ht' => h.high t ht (ht'.trans ha))⟩ _ hz

theorem nonempty_lower (h : Bounds s T m) (ha : 0 ≤ a) (ht : a ≤ T) :
    ∃ z, z ∈ {z | Lower s a z} :=
  ⟨_,Lower.step (s := s) Lower.start ha (fun t ht' hta => h.low t ht' (hta.trans ht))⟩

theorem integral_zero (h : Bounds s T m) (ht : 0 ≤ T) : integral s 0 = 0 := by
  refine le_antisymm (Scalar.Complete.least (nonempty_lower h le_rfl ht) 0 ?_)
    (sum_le h ht .start)
  intro z hz
  have hh := whole_bound hz (fun t ht' hta => h.high t ht' (hta.trans ht))
  rwa [mul_zero] at hh

theorem lower_inc (h : Bounds s T m) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hl : ∀ u, a ≤ u → u ≤ b → k ≤ s u) :
    k*(b-a) ≤ integral s b - integral s a := by
  rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
  exact Scalar.Complete.least (nonempty_lower h ha (hab.trans hb)) _
    (fun _ hz => le_sub_iff_add_le.mpr (sum_le h hb (.step hz hab hl)))

theorem upper_inc (h : Bounds s T m) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hu : ∀ u, a ≤ u → u ≤ b → s u ≤ k) :
    integral s b - integral s a ≤ k*(b-a) := by
  rw [sub_le_iff_le_add,add_comm]
  apply Scalar.Complete.least (nonempty_lower h (ha.trans hab) hb)
  intro z hz
  change Lower s b z at hz
  induction hz with
  | start =>
    rw [← le_antisymm ha hab,sub_self,mul_zero,add_zero]
    exact sum_le h hb .start
  | @step u v c w hw huv hc ih =>
    have hck := (hc v huv le_rfl).trans (hu v hab le_rfl)
    rcases totalLE a u with hau|hua
    · have h' := ih hau (huv.trans hb) (fun t ht ht' => hu t ht (ht'.trans huv))
      exact (add_le_add h' (mul_le_mul_of_nonneg_right hck (sub_nonneg.mpr huv))).trans_eq
        (by rw [add_assoc,← mul_add];congr 2;ring)
    · have h' := sum_le h (hab.trans hb) (Lower.step hw hua
        (k := c) (fun t ht ht' => hc t ht (ht'.trans hab)))
      exact (show w+c*(v-u) = w+c*(a-u)+c*(v-a) by ring).trans_le
        (add_le_add h' (mul_le_mul_of_nonneg_right hck (sub_nonneg.mpr hab)))

/-- Two-sided comparison at an endpoint, sufficient even at 0 and T. -/
def LocalBound (T x c : R) (F : R → R) : Prop :=
  ∃ d : R, 0 < d ∧ ∀ u v, 0 ≤ u → v ≤ T → x-d < u → v < x+d → u ≤ v →
    u = x ∨ v = x → c*(v-u) ≤ F v - F u

def Growth (T : R) (F s : R → R) : Prop :=
  ∀ x, 0 ≤ x → x ≤ T → ∀ c, c < s x → LocalBound T x c F

theorem inc_growth (h : Bounds s T m) (hs : Reg s T) : Growth T (integral s) s := by
  intro x hx ht c hc
  obtain ⟨d,hd,hh⟩ := hs x hx ht _ (sub_pos.mpr hc)
  refine ⟨d,hd,?_⟩
  intro u v hu hv hl hr huv _
  apply lower_inc h hu huv hv
  intro t ht' htv
  have he := (hh t (hu.trans ht') (htv.trans hv) (hl.trans_le ht') (htv.trans_lt hr)).1
  rwa [sub_sub_cancel] at he

theorem dec_growth (h : Bounds s T m) (hs : Reg s T) :
    Growth T (fun t => -integral s t) (fun t => -s t) := by
  intro x hx ht c hc
  have hc' := neg_lt_neg_iff.mpr hc
  rw [neg_neg] at hc'
  obtain ⟨d,hd,hh⟩ := hs x hx ht _ (sub_pos.mpr hc')
  refine ⟨d,hd,?_⟩
  intro u v hu hv hl hr huv _
  rw [neg_sub_neg,← neg_le_neg_iff,neg_sub,← neg_mul]
  apply upper_inc h hu huv hv
  intro t ht' htv
  have he := (hh t (hu.trans ht') (htv.trans hv) (hl.trans_le ht') (htv.trans_lt hr)).2
  rwa [add_sub_cancel] at he

theorem grow_compare {F G p q : R → R} (hf : Growth T F p) (hg : Growth T (fun t => -G t) q)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hr : ∀ x, a ≤ x → x ≤ b → -q x ≤ p x) : G b - G a ≤ F b - F a := by
  apply noGt
  intro hn
  obtain ⟨e,he,he'⟩ := factor_small (sub_pos.mpr hn)
    (add_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hab))
  let H := fun t => G t - G a ≤ F t - F a + (e+e)*(t-a)
  have heq : H b := by
    refine propagate (F := H) hab (by simp only [H,sub_self,mul_zero,add_zero,le_refl]) ?_ ?_
    · exact fun _ hh => noGt (fun hl => hh (fun h => hl.not_ge h))
    intro x hx ht
    obtain ⟨d,hd,h⟩ := hf x (ha.trans hx) (ht.trans hb) _ (sub_lt_self _ he)
    obtain ⟨l,hl,g⟩ := hg x (ha.trans hx) (ht.trans hb) _ (sub_lt_self _ he)
    let w := d ⊓ l
    have hw : 0 < w := ltMeet hd hl
    have step (u v : R) (hu : a ≤ u) (hv : v ≤ b) (h1 : x-w < u) (h2 : v < x+w)
        (huv : u ≤ v) (hx' : u = x ∨ v = x) (hi : H u) : H v := by
      have hh := h u v (ha.trans hu) (hv.trans hb)
        ((sub_le_sub_left (lowerLeft d l) x).trans_lt h1)
        (h2.trans_le (add_le_add le_rfl (lowerLeft d l))) huv hx'
      have gg := g u v (ha.trans hu) (hv.trans hb)
        ((sub_le_sub_left (lowerRight d l) x).trans_lt h1)
        (h2.trans_le (add_le_add le_rfl (lowerRight d l))) huv hx'
      have hm := mul_le_mul_of_nonneg_right (hr x hx ht) (sub_nonneg.mpr huv)
      have hd' : G v - G u ≤ F v - F u + (e+e)*(v-u) := by
        rw [neg_sub_neg,← neg_le_neg_iff,neg_sub] at gg
        refine gg.trans (le_trans ?_ (add_le_add hh le_rfl))
        rw [neg_mul] at hm
        exact (show -((q x-e)*(v-u)) = -(q x*(v-u))+e*(v-u) by ring).trans_le
          ((add_le_add hm le_rfl).trans_eq (by ring))
      unfold H at hi ⊢
      exact (show G v-G a = (G v-G u)+(G u-G a) by ring).trans_le
        ((add_le_add hd' hi).trans_eq (by ring))
    exact ⟨w,hw,fun u hu h1 huv => step u x hu ht h1 (lt_add_of_pos_right _ hw) huv (.inr rfl),
      fun v huv h2 hv => step x v hx hv (sub_lt_self _ hw) h2 huv (.inl rfl)⟩
  rw [mul_add,← add_mul] at he'
  exact (lt_sub_iff_add_lt.mp he').not_ge (by rw [add_comm]; exact heq)

theorem darboux_eq (hs : Reg s T) (ht : 0 ≤ T) :
    integral s T = -integral (fun t => -s t) T := by
  have hn : Reg (fun t => -s t) T := by
    intro x hx ht' e he
    obtain ⟨d,hd,h⟩ := hs x hx ht' e he
    refine ⟨d,hd,?_⟩
    intro y hy ht'' hl hr
    obtain ⟨h1,h2⟩ := h y hy ht'' hl hr
    change -s x - e ≤ -s y ∧ -s y ≤ -s x + e
    rw [sub_eq_add_neg,← neg_add,show -s x + e = -(s x - e) by ring]
    exact ⟨neg_le_neg_iff.mpr h2,neg_le_neg_iff.mpr h1⟩
  have main (m : R) (h : Bounds s T m) : integral s T = -integral (fun t => -s t) T := by
    have hh : Bounds (fun t => -s t) T m :=
      ⟨fun t ht' hT => neg_le_neg_iff.mpr (h.high t ht' hT), fun t ht' hT =>
        (neg_le_neg_iff.mpr (h.low t ht' hT)).trans_eq (neg_neg _)⟩
    have h1 := grow_compare (G := fun t => -integral (fun u => -s u) t)
      (inc_growth h hs) (by simp only [neg_neg];exact inc_growth hh hn)
      le_rfl ht le_rfl (q := fun t => -s t) (fun _ _ _ => (neg_neg _).le)
    have h2 := grow_compare (F := fun t => -integral (fun u => -s u) t)
      (dec_growth hh hn) (dec_growth h hs) le_rfl ht le_rfl (fun _ _ _ => le_rfl)
    rw [integral_zero h ht,integral_zero hh ht,neg_zero,sub_zero,sub_zero] at h1 h2
    exact le_antisymm h2 h1
  apply le_antisymm <;> apply noGt <;> intro he <;> apply bounded_reg hs ht <;>
    rintro ⟨m,hm⟩ <;> have heq := main m ⟨fun t a b => (hm t a b).1,fun t a b => (hm t a b).2⟩
  · exact he.not_ge heq.le
  · exact he.not_ge heq.ge

theorem derivative_growth {f p : R → R} (h : Derives f p) : Growth T f p := by
  intro x _ _ c hc
  obtain ⟨d,hd,hl,hr⟩ := local_sign (tilt h (-c)) (x := x)
    (by rw [← sub_eq_add_neg]; exact sub_pos.mpr hc)
  refine ⟨d,hd,?_⟩
  intro u v _ _ h1 h2 huv he
  have hh : f u + -c*u ≤ f v + -c*v := by
    rcases ltGe u v with hlt|hvu
    · rcases he with rfl|rfl
      · exact (hr _ hlt h2).le
      · exact (hl _ h1 hlt).le
    · rw [le_antisymm huv hvu]
  rw [neg_mul,neg_mul,← sub_eq_add_neg,← sub_eq_add_neg] at hh
  rw [mul_sub,le_sub_iff_add_le]
  exact (show c*v-c*u + f u = f u-c*u + c*v by ring).trans_le (le_sub_iff_add_le.mp hh)

theorem form_nn (A : Mat ι K) : 0 ≤ form D A A := by
  rw [frob_norm]
  exact Rotation.half_nonneg (sum_bounds _ (fun i =>
    (sum_bounds _ (fun j => D.norm.nonneg (entry A i j)) Enumeration.items).1)
    Enumeration.items).1

theorem support {w : Mat ι K} (hw : form D w w = 1) (v : Mat ι K)
    {r : R} (hr : 0 ≤ r) (hv : form D v v = r*r) : form D w v ≤ r := by
  let G := frobenius D (ι := ι)
  have H := frob_laws D (ι := ι)
  let c := G.g w v
  have hh : 0 ≤ G.g (v-c • w) (v-c • w) := form_nn D _
  change G.g w w = 1 at hw
  change G.g v v = r*r at hv
  have diff (a b d : Mat ι K) : G.g a (b-d) = G.g a b - G.g a d := by
    rw [eq_sub_iff_add_eq,← map_add,sub_add_cancel]
  rw [diff,G.symm _ v,G.symm (v-c • w) (c • w),H.scale,
    diff,diff,hv,G.symm v,H.scale,G.symm w (c • w),H.scale,hw,mul_one] at hh
  change 0 ≤ r*r - c*c - c*(c-c) at hh
  rw [sub_self,mul_zero,sub_zero] at hh
  exact noGt (fun hl => (square_strict hr hl).not_ge (sub_nonneg.mp hh))

theorem normalise {w : Mat ι K} {r : R} (hr : 0 < r) (hw : form D w w = r*r) :
    form D (recip r • w) (recip r • w) = 1 ∧ form D (recip r • w) w = r := by
  let G := frobenius D (ι := ι)
  have H := frob_laws D (ι := ι)
  change G.g w w = r*r at hw
  have hi : G.g (recip r • w) w = r := by
    rw [H.scale,hw,← mul_assoc,Reciprocal.law _ hr.ne',one_mul]
  change G.g _ _ = 1 ∧ _
  exact ⟨by rw [H.scale,G.symm,hi,Reciprocal.law _ hr.ne'],hi⟩

theorem chord_form {p q : Mat ι K} {r : R} (h : Chord D.norm coordinates p q r) :
    form D (q-p) (q-p) = r*r := by
  obtain ⟨_,x,y,hx,hy,rfl,rfl,he⟩ := h
  have hh : form D (put (P x) - put (P y)) (put (P x) - put (P y)) = r*r := by
    rw [frob_norm]
    change Rotation.half (frobSq D.norm (P x - P y)) = _
    rw [he,Rotation.half_sum,Rotation.half_add]
  let G := frobenius D (ι := ι)
  have heq (a b : Mat ι K) : G.g (b-a) (b-a) = G.g (a-b) (a-b) := by
    rw [← neg_sub a b,map_neg,G.symm, map_neg,neg_neg]
  exact (heq _ _).trans hh

variable {γ V : R → Mat ι K}

theorem projected (h : Derives γ V) (w : Mat ι K) :
    Derives (fun t => form D w (γ t)) (fun t => form D w (V t)) := by
  let : PathActions R R := scalar_actions
  have hw : Derives (fun _ : R => w) (fun _ => 0) := fun _ => slope_const _ _
  have hh := (frob_laws D).derives hw h
  simp only [map_zero,AddMonoidHom.zero_apply,zero_add] at hh
  exact hh

theorem proj_diff (w p q : Mat ι K) :
    form D w (q-p) = form D w q - form D w p :=
  by rw [eq_sub_iff_add_eq,← form_add,sub_add_cancel]

structure Speed (D : Parts R K) (γ : R → Mat ι K) (V : R → Mat ι K) (s : R → R) (T : R) : Prop where
  path : PathOn D.norm coordinates γ T
  vel : Derives γ V
  nonneg : ∀ t, 0 ≤ t → t ≤ T → 0 ≤ s t
  square : ∀ t, 0 ≤ t → t ≤ T → form D (V t) (V t) = s t * s t
  regular : Reg s T

variable {D}
theorem chord_integral (h : Speed D γ V s T) (hm : Bounds s T m)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    {r : R} (hr : Chord D.norm coordinates (γ a) (γ b) r) :
    r ≤ integral s b - integral s a := by
  rcases ltGe 0 r with hp|hp
  · obtain ⟨hw,he⟩ := normalise D hp (chord_form D hr)
    let w := recip r • (γ b - γ a)
    have hq : ∀ x, a ≤ x → x ≤ b → -(-form D w (V x)) ≤ s x := by
      intro x hx ht
      rw [neg_neg]
      exact support D hw _ (h.nonneg x (ha.trans hx) (ht.trans hb))
        (h.square x (ha.trans hx) (ht.trans hb))
    have hh := grow_compare (G := fun t => form D w (γ t)) (inc_growth hm h.regular)
      (derivative_growth (neg_derives (projected D h.vel w))) ha hab hb hq
    rw [← proj_diff,he] at hh
    exact hh
  · have hh := lower_inc hm ha hab hb (k := 0)
      (fun t ht ht' => h.nonneg t (ha.trans ht) (ht'.trans hb))
    rw [zero_mul] at hh
    exact hp.trans hh

theorem polygon_integral (h : Speed D γ V s T) (hm : Bounds s T m)
    {z : R} (hz : Polygon D.norm coordinates γ a z) (ha : a ≤ T) : z ≤ integral s a := by
  induction hz with
  | start => exact (integral_zero hm ha).ge
  | step h' hab hr ih =>
    exact (add_le_add (ih (hab.trans ha))
      (chord_integral h hm (polygon_nonneg _ _ h') hab ha hr)).trans_eq (add_sub_cancel _ _)

def variation (D : Parts R K) (γ : R → Mat ι K) (t : R) :=
  sSup {z | Polygon D.norm coordinates γ t z}

theorem variation_upper (h : Speed D γ V s T) (hm : Bounds s T m)
    (ha : 0 ≤ a) (ht : a ≤ T) : variation D γ a ≤ integral s a := by
  obtain ⟨_,im,_⟩ := h.path
  have hc := (chord_iff (Rotation.oscillator R) D.norm coordinates
    (im 0 le_rfl (ha.trans ht)) (im a ha ht) _).mpr rfl
  exact Scalar.Complete.least ⟨_,Polygon.step .start ha hc⟩ _
    (fun _ hz => polygon_integral h hm hz ht)

theorem chord_variation (h : Speed D γ V s T) (hm : Bounds s T m)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    {r : R} (hr : Chord D.norm coordinates (γ a) (γ b) r) :
    r ≤ variation D γ b - variation D γ a := by
  obtain ⟨_,im,_⟩ := h.path
  have hc := (chord_iff (Rotation.oscillator R) D.norm coordinates
    (im 0 le_rfl (ha.trans (hab.trans hb))) (im a ha (hab.trans hb)) _).mpr rfl
  rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
  apply Scalar.Complete.least ⟨_,Polygon.step .start ha hc⟩
  intro z hz
  rw [le_sub_iff_add_le]
  exact Scalar.Complete.upper ⟨integral s b,fun _ hu => polygon_integral h hm hu hb⟩ _
    (Polygon.step hz hab hr)

theorem variation_growth (h : Speed D γ V s T) (hm : Bounds s T m) :
    Growth T (variation D γ) s := by
  intro x hx hT c hc
  have im := h.path.2.1
  have chord (u v : R) (hu : 0 ≤ u) (hv : v ≤ T) (huv : u ≤ v) :
      ∃ r, Chord D.norm coordinates (γ u) (γ v) r :=
    ⟨_,(chord_iff (Rotation.oscillator R) D.norm coordinates
      (im u hu (huv.trans hv)) (im v (hu.trans huv) hv) _).mpr rfl⟩
  rcases ltGe 0 (s x) with hp|hp
  · obtain ⟨hw,he⟩ := normalise D hp (h.square x hx hT)
    let w := recip (s x) • V x
    obtain ⟨d,hd,hh⟩ := derivative_growth (projected D h.vel w) x hx hT c (hc.trans_eq he.symm)
    refine ⟨d,hd,?_⟩
    intro u v hu hv hl hr huv hx'
    obtain ⟨r,hc'⟩ := chord u v hu hv huv
    have hg := hh u v hu hv hl hr huv hx'
    rw [← proj_diff] at hg
    exact (hg.trans (support D hw _ hc'.1 (chord_form D hc'))).trans
      (chord_variation h hm hu huv hv hc')
  · refine ⟨1,Scalar.one_pos,?_⟩
    intro u v hu hv _ _ huv _
    obtain ⟨r,hc'⟩ := chord u v hu hv huv
    have hl := mul_le_mul_of_nonneg_right (hc.le.trans hp) (sub_nonneg.mpr huv)
    rw [zero_mul] at hl
    exact (hl.trans hc'.1).trans (chord_variation h hm hu huv hv hc')

theorem length_eq_integral (h : Speed D γ V s T) :
    variation D γ T = integral s T ∧ integral s T = -integral (fun t => -s t) T := by
  have ht := h.path.1
  refine ⟨?_,darboux_eq h.regular ht⟩
  have main (m : R) (hm : Bounds s T m) : variation D γ T = integral s T := by
    refine le_antisymm (variation_upper h hm ht le_rfl) ?_
    have hi := grow_compare (variation_growth h hm) (dec_growth hm h.regular)
      le_rfl ht le_rfl (fun _ _ _ => (neg_neg _).le)
    have hz : (0:R) ≤ variation D γ 0 := Scalar.Complete.upper
      ⟨integral s 0,fun _ hu => polygon_integral h hm hu ht⟩ _ (Polygon.start)
    rw [integral_zero hm ht,sub_zero] at hi
    exact hi.trans (sub_le_self _ hz)
  apply le_antisymm <;> apply noGt <;> intro he <;> apply bounded_reg h.regular ht <;>
    rintro ⟨m,hm⟩ <;> have heq := main m ⟨fun t a b => (hm t a b).1,fun t a b => (hm t a b).2⟩
  · exact he.not_ge heq.le
  · exact he.not_ge heq.ge

theorem integral_const (ht : 0 ≤ T) : integral (fun _ => (1:R)) T = T := by
  have hm : Bounds (fun _ => (1:R)) T 1 := ⟨fun _ _ _ =>
    (neg_nonpos.mpr Scalar.one_pos.le).trans Scalar.one_pos.le, fun _ _ _ => le_rfl⟩
  have hl := lower_inc hm le_rfl ht le_rfl (k := 1) (fun _ _ _ => le_rfl)
  have hu := upper_inc hm le_rfl ht le_rfl (k := 1) (fun _ _ _ => le_rfl)
  rw [integral_zero hm ht,sub_zero,sub_zero,one_mul] at hl hu
  exact le_antisymm hu hl

/-- Finite concatenations of C¹ arcs with continuous scalar speed.
Each arc uses its own time origin and an ambient differentiable extension. -/
inductive Travel (D : Parts R K) : Mat ι K → Mat ι K → R → Prop
  | stationary {p} : OnImage (coordinates (R := R)) p → Travel D p p 0
  | arc {p : Mat ι K} {γ V : R → Mat ι K} {s : R → R} {T z : R} : Travel D p (γ 0) z → Speed D γ V s T →
      (∀ t, 0 ≤ t → t ≤ T → ContinuousAt (fun h => V (t+h)) 0) →
      Travel D p (γ T) (z + integral s T)

theorem speed_bound (h : Speed D γ V s T) (z : R)
    (hz : Polygon D.norm coordinates γ T z) : z ≤ integral s T := by
  apply noGt
  intro hn
  apply bounded_reg h.regular h.path.1
  rintro ⟨m,hm⟩
  exact hn.not_ge (polygon_integral h (m := m)
    ⟨fun t a b => (hm t a b).1,fun t a b => (hm t a b).2⟩ hz le_rfl)

theorem travel_bound {p q : Mat ι K} {z : R} (h : Travel D p q z) :
    OnImage (coordinates (R := R)) p ∧ OnImage (coordinates (R := R)) q ∧ dist D p q ≤ z := by
  let o := Rotation.oscillator R
  induction h with
  | @stationary hp =>
    refine ⟨hp,hp,?_⟩
    rw [dist,intrinsic_eq o]
    exact ((angular_metric o D.norm coordinates hp hp hp).2.2.1.mpr rfl).le
  | @arc γ V s T z _ h _ ih =>
    obtain ⟨hp,h0,hi⟩ := ih
    have hq := h.path.2.1 T h.path.1 le_rfl
    have hh := budget_lower o D.norm coordinates
      (p := γ 0) (q := γ T) (B := integral s T) ⟨T,γ,h.path,rfl,rfl,speed_bound h⟩
    refine ⟨hp,hq,?_⟩
    rw [dist,intrinsic_eq o] at hi ⊢
    exact (angular_metric o D.norm coordinates hp h0 hq).2.2.2.2.trans (add_le_add hi hh)

variable (D)
theorem unit_arc {x u : ι → K} (f : Frame x u) (ht : 0 ≤ T)
    (hu : T ≤ quarter (Rotation.oscillator R)) :
    Travel D (put (P x)) (put (P (ray (angle (Rotation.oscillator R) D.norm) x u T))) T := by
  let : ClusterZero R := cluster
  let : PathActions R R := scalar_actions
  let o := Rotation.oscillator R
  let g := angle o D.norm
  let γ : R → Mat ι K := line coordinates g x u
  let V : R → Mat ι K := speedVec coordinates g x u
  have sol := line_solution (A := Mat ι K) coordinates g (trig o D.norm) D.norm.conjugate f
  have im (t : R) : OnImage (coordinates (R := R)) (γ t) :=
    ⟨_,ray_unit g f D.norm.conjugate t,rfl⟩
  have path : PathOn D.norm coordinates γ T :=
    isometry_path o D.norm coordinates ht im ((angular_segment o D.norm coordinates f ht).mpr hu)
  have hs : Speed D γ V (fun _ => 1) T := by
    refine ⟨path,sol.vel,fun _ _ _ => Scalar.one_pos.le,?_,?_⟩
    · intro t _ _
      have hx := ray_unit g f D.norm.conjugate t
      have hy : corr (ray g x u t) (tangentRay g x u t) = 0 := by
        rw [ray,tangentRay,f.dot D.norm.conjugate,neg_mul,mul_comm (g.S t),neg_add_cancel,zero_smul]
      have hv : corr (tangentRay g x u t) (tangentRay g x u t) = 1 := by
        apply f.unit D.norm.conjugate
        rw [neg_mul_neg,add_comm]
        exact g.unit t
      have h := (tangent_unit D hx (horizontal_tangent hx hy)).mpr
        (by rw [row_horizontal hx hy];exact hv)
      rw [one_mul]
      exact h
    · intro t _ _ e he
      exact ⟨e,he,fun _ _ _ _ _ => ⟨sub_le_self _ he.le,le_add_of_nonneg_right he.le⟩⟩
  have h := Travel.arc (.stationary (im 0)) hs (fun t _ _ => (sol.acc t).cont)
  rw [zero_add,integral_const ht] at h
  have hh : γ 0 = put (P x) := by unfold γ line; rw [ray_start]; rfl
  rw [hh] at h
  exact h

theorem travel_minimum {x y : ι → K} (hx : corr x x = 1) (hy : corr y y = 1) :
    Travel D (put (P x)) (put (P y)) (dist D (put (P x)) (put (P y))) := by
  let o := Rotation.oscillator R
  let g := angle o D.norm
  rw [dist,intrinsic_eq o,show angular o D.norm coordinates (put (P x)) (put (P y)) = delta o D.norm x y from angular_eval o D.norm coordinates x y hx hy]
  have hu := (delta_range o D.norm x y).2
  rcases ltGe 0 (delta o D.norm x y) with ht|ht
  · have hh : ∃ v, Frame x v ∧ P (ray g x v (delta o D.norm x y)) = P y := by
      rcases ltGe (delta o D.norm x y) (quarter o) with h|h
      · exact delta_ray o D.norm hx hy ht h
      · have he : delta o D.norm x y = g.L := le_antisymm hu h
        have hc : corr x y = 0 := (g.zero _).mp he
        exact ⟨y,⟨hx,hy,hc⟩,by rw [he,ray_limit]⟩
    obtain ⟨v,f,he⟩ := hh
    have h := unit_arc D f ht.le hu
    rw [he] at h
    exact h
  · have he := le_antisymm ht (delta_range o D.norm x y).1
    have e := (delta_zero o D.norm hx hy).mp he
    rw [he,← e]
    exact .stationary ⟨_,hx,rfl⟩

/-- The nonnegative square root in the actual matrix metric. -/
def magnitude (A : Mat ι K) :=
  sSup {r : R | 0 ≤ r ∧ r*r = form D A A}

theorem magnitude_spec (A : Mat ι K) :
    0 ≤ magnitude D A ∧ magnitude D A * magnitude D A = form D A A := by
  let U := {r : R | 0 ≤ r ∧ r*r = form D A A}
  have hh : ∃ t, t ∈ U := by
    rcases ltGe 0 (form D A A) with h|h
    · obtain ⟨t,ht,he⟩ := sqrt_exists h
      exact ⟨t,ht.le,he⟩
    · exact ⟨0,le_rfl,(zero_mul _).trans (le_antisymm (form_nn D A) h)⟩
  obtain ⟨t,ht⟩ := hh
  have hb : ∀ r ∈ U, r ≤ t :=
    fun r hr => (square_unique hr.1 ht.1 (hr.2.trans ht.2.symm)).le
  have he : magnitude D A = t :=
    le_antisymm (Scalar.Complete.least ⟨_,ht⟩ _ hb) (Scalar.Complete.upper ⟨_,hb⟩ _ ht)
  rw [he]
  exact ht

theorem root_estimate {u v e : R} (hu : 0 ≤ u) (he : 0 < e)
    (h : v*v-u*u < e*e) : v ≤ u+e := by
  apply noGt
  intro hn
  have hh := square_strict (add_nonneg hu he.le) hn
  have hl : e*e+u*u ≤ (u+e)*(u+e) := by
    rw [add_mul,mul_add,mul_add,add_comm (e*e)]
    exact add_le_add (le_add_of_nonneg_right (mul_nonneg hu he.le))
      (le_add_of_nonneg_left (mul_nonneg he.le hu))
  exact (hl.trans_lt hh).not_ge (sub_lt_iff_lt_add.mp h).le

theorem magnitude_reg (hv : ∀ t, 0 ≤ t → t ≤ T → ContinuousAt (fun h => V (t+h)) 0) :
    Reg (fun t => magnitude D (V t)) T := by
  intro x hx hT e he
  have hc : ContinuousAt (fun z => form D (V (x+z)) (V (x+z))) 0 :=
    (frob_laws D).cont (hv x hx hT) (hv x hx hT)
  obtain ⟨d,hd,hh⟩ := near (small_input hc (mul_pos he he))
  refine ⟨d,hd,?_⟩
  intro y _ _ hl hr
  have hl' : -d < y-x := by
    rw [lt_sub_iff_add_lt,add_comm,← sub_eq_add_neg]
    exact hl
  have hr' : y-x < d := sub_lt_iff_lt_add.mpr (by rw [add_comm]; exact hr)
  have he' : |form D (V (x+(y-x))) (V (x+(y-x))) - form D (V (x+0)) (V (x+0))| < e*e :=
    hh (y-x) hl' hr'
  rw [add_sub_cancel,add_zero,← (magnitude_spec D (V y)).2,← (magnitude_spec D (V x)).2] at he'
  obtain ⟨h1,h2⟩ := absOpen.mp he'
  have h3 := neg_lt_neg_iff.mpr h1
  rw [neg_sub,neg_neg] at h3
  exact ⟨sub_le_iff_le_add.mpr (root_estimate (magnitude_spec D (V y)).1 he h3),
    root_estimate (magnitude_spec D (V x)).1 he h2⟩

theorem differentiable_path (ht : 0 ≤ T)
    (im : ∀ t, 0 ≤ t → t ≤ T → OnImage (coordinates (R := R)) (γ t))
    (h : Derives γ V) : PathOn D.norm coordinates γ T := by
  refine ⟨ht,im,?_⟩
  intro x hx hT e he
  let W := fun z => γ (x+z)-γ x
  have hc : ContinuousAt W 0 := by
    unfold W
    simp only [sub_eq_add_neg]
    exact PathActions.plus (h x).cont const_cont
  have hf : ContinuousAt (fun z => form D (W z) (W z)) 0 := (frob_laws D).cont hc hc
  have hz : form D (W 0) (W 0) < e*e := by
    have hh : W 0 = 0 := by unfold W;rw [add_zero,sub_self]
    rw [hh]
    have h0 : form D (0 : Mat ι K) 0 = 0 := map_zero ((frobenius D).g 0)
    rw [h0]
    exact mul_pos he he
  obtain ⟨d,hd,hh⟩ := near (hf (upper_mem hz))
  refine ⟨d,hd,?_⟩
  intro y _ _ hl hr r hch
  have hl' : -d < y-x := by
    rw [lt_sub_iff_add_lt,add_comm,← sub_eq_add_neg]
    exact hl
  have hr' : y-x < d := sub_lt_iff_lt_add.mpr (by rw [add_comm]; exact hr)
  have he' : form D (W (y-x)) (W (y-x)) < e*e := hh (y-x) hl' hr'
  unfold W at he'
  rw [add_sub_cancel,chord_form D hch] at he'
  exact noGe (fun hn => he'.not_ge
    ((mul_le_mul_of_nonneg_right hn he.le).trans (mul_le_mul_of_nonneg_left hn hch.1)))

theorem c1_speed (ht : 0 ≤ T)
    (im : ∀ t, 0 ≤ t → t ≤ T → OnImage (coordinates (R := R)) (γ t))
    (h : Derives γ V) (hv : ∀ t, 0 ≤ t → t ≤ T → ContinuousAt (fun z => V (t+z)) 0) :
    Speed D γ V (fun t => magnitude D (V t)) T :=
  ⟨differentiable_path D ht im h,h,fun t _ _ => (magnitude_spec D (V t)).1,
    fun t _ _ => (magnitude_spec D (V t)).2.symm,magnitude_reg D hv⟩

theorem c1_length (ht : 0 ≤ T)
    (im : ∀ t, 0 ≤ t → t ≤ T → OnImage (coordinates (R := R)) (γ t))
    (h : Derives γ V) (hv : ∀ t, 0 ≤ t → t ≤ T → ContinuousAt (fun z => V (t+z)) 0) :
    let speed := fun t => magnitude D (V t)
    variation D γ T = integral speed T ∧ integral speed T = -integral (fun t => -speed t) T ∧
    Travel D (γ 0) (γ T) (integral speed T) := by
  have hs := c1_speed D ht im h hv
  obtain ⟨h1,h2⟩ := length_eq_integral hs
  have hh := Travel.arc (.stationary (im 0 le_rfl ht)) hs hv
  rw [zero_add] at hh
  exact ⟨h1,h2,hh⟩

/-- Statements about the actual metric on the matrix representation.
Only algebraic data and the topologies appear in this proposition. -/
structure Geometry (D : Parts R K) (n : Type*) [Enumeration n] [DecidableEq n] : Prop where
  positive : ∀ a : Mat n K, a ≠ 0 → 0 < form D a a
  equation : ∀ p v j : R → Mat n K, Solution p v j ↔
    (∀ t, Projector (p t)) ∧ Derives p v ∧ Derives v j ∧
    ∀ t w, Tangent (p t) w → form D (j t) w = 0
  tangent : ∀ x : n → K, corr x x = 1 → ∀ V : Mat n K, Tangent (put (P x)) V →
    form D V V = radius D.norm (row x (entry V)) * radius D.norm (row x (entry V))
  endpoint : ∀ x : n → K, corr x x = 1 → ∀ V : Mat n K, Tangent (put (P x)) V →
    ∀ q : Mat n K, let v := row x (entry V)
                    let r := radius D.norm v
                    Exp R (put (P x)) V q ↔
                      put (P (turn x (recip r • v) (Rotation.C r) (Rotation.S r))) = q
  distance : ∀ x y : n → K, corr x x = 1 → corr y y = 1 →
    let d := dist D (put (P x)) (put (P y))
    0 ≤ d ∧ d ≤ Rotation.half (Rotation.pi R) ∧ Rotation.C d * Rotation.C d = D.norm.q (corr x y)
  lengths : ∀ x y : n → K, corr x x = 1 → corr y y = 1 → ∀ B,
    Budget D.norm coordinates (put (P x)) (put (P y)) B ↔ dist D (put (P x)) (put (P y)) ≤ B
  arclength : ∀ (γ V : R → Mat n K) (T : R), 0 ≤ T →
    (∀ t, 0 ≤ t → t ≤ T → OnImage (coordinates (R := R)) (γ t)) →
    Derives γ V → (∀ t, 0 ≤ t → t ≤ T → ContinuousAt (fun z => V (t+z)) 0) →
    let speed := fun t => magnitude D (V t)
    variation D γ T = integral speed T ∧ integral speed T = -integral (fun t => -speed t) T ∧
    Travel D (γ 0) (γ T) (integral speed T)
  piecewise : ∀ x y : n → K, corr x x = 1 → corr y y = 1 →
    let p := put (P x)
    let q := put (P y)
    Travel D p q (dist D p q) ∧ ∀ z, Travel D p q z → dist D p q ≤ z
  first : ∀ x u : n → K, Frame x u → ∀ T,
    LastUnit (dist D) (fun t => put (P (turn x u (Rotation.C t) (Rotation.S t)))) T ↔
      T = Rotation.half (Rotation.pi R)
  cut : ∀ x : n → K, corr x x = 1 → {q | metricCut D (put (P x)) q} =
      {q | ∃ y : n → K, corr y y = 1 ∧ corr x y = 0 ∧ put (P y) = q}
  criteria : ∀ x y : n → K, corr x x = 1 → corr y y = 1 →
    let c := metricCut D (put (P x)) (put (P y))
    (c ↔ corr x y = 0) ∧ (c ↔ (put (P x) * put (P y) : Mat n K) = 0) ∧
    (c ↔ dist D (put (P x)) (put (P y)) = Rotation.half (Rotation.pi R)) ∧
    (c ↔ ∃ V W, Minimal D.norm coordinates x y V ∧ Minimal D.norm coordinates x y W ∧ V ≠ W)
  ball : ∀ x y : n → K, corr x x = 1 → corr y y = 1 →
    ((∃! V, MatrixTangent x V ∧ radius D.norm (row x V) < Rotation.half (Rotation.pi R) ∧
      Exp R (put (P x)) (put V) (put (P y))) ↔ corr x y ≠ 0)
  exists_minimum : ∀ x y : n → K, corr x x = 1 → corr y y = 1 →
    ∃ V, Minimal D.norm coordinates x y V
  shortest : ∀ x y : n → K, corr x x = 1 → corr y y = 1 → ∀ V, MatrixTangent x V →
    Exp R (put (P x)) (put V) (put (P y)) →
      (Minimal D.norm coordinates x y V ↔ radius D.norm (row x V) ≤ Rotation.half (Rotation.pi R))
  log : ∀ x y : n → K, corr x x = 1 → corr y y = 1 → corr x y ≠ 0 → ∀ V,
    Minimal D.norm coordinates x y V ↔ V = DP x (logRow (angle (Rotation.oscillator R) D.norm) x y)

theorem geometry : Geometry D ι := by
  let st : RealStar R (Mat ι K) := matRealStar D.norm.conjugate
  have H := frob_laws D (ι := ι)
  refine ⟨frob_positive D,fun _ _ _ => geodesic_equation D,
    fun x hx V hv => tangent_norm D hx ((tangent_iff x V).mp hv),
    fun _ hx _ hv q => exponential D hx hv q,
    fun _ _ hx hy => Rotation.distance_law D.norm coordinates hx hy,?_,
    fun _ _ _ ht hi h hv => c1_length D ht hi h hv,
    fun _ _ hx hy => ⟨travel_minimum D hx hy, fun _ h => (travel_bound h).2.2⟩,
    fun _ _ h T => Rotation.first_cut_time D.norm coordinates h T,
    fun _ hx => full_cut_set D hx,?_,
    fun _ _ hx hy => Rotation.ball_inverse D.norm coordinates H st hx hy,
    fun _ _ hx hy => minimal_exists (Rotation.oscillator R) D.norm coordinates H st hx hy,
    ?_,fun _ _ hx hy hn _ => minimal_log_iff (Rotation.oscillator R) D.norm coordinates H st hx hy hn⟩
  · intro x y hx hy B
    unfold dist
    rw [intrinsic_eq (Rotation.oscillator R)]
    exact least_budget (Rotation.oscillator R) D.norm coordinates
      (p := put (P x)) (q := put (P y)) ⟨_,hx,rfl⟩ ⟨_,hy,rfl⟩ B
  · intro x y hx hy
    dsimp only
    rw [metric_cut_iff D hx]
    exact Rotation.cut_criteria D.norm coordinates H st hx hy
  · intro x y hx hy V hv he
    rw [Rotation.half_pi]
    exact minimal_radius_iff (Rotation.oscillator R) D.norm coordinates H st hx hy hv he

end MatrixModel

/-! No topology is required as an input to the final three theorems.
We build it on the scalar line, then use finite coordinate projections. -/
section Models
variable {R : Type*} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R]
  [IsOrderedRing R] [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R]
  [SupSet R] [Scalar.Complete R]

section Coefficients
variable [TopologicalSpace R] [IntervalBasis R]

theorem neg_open : Continuous (fun x : R => -x) := by
  constructor
  intro U hU
  let V := (fun x : R => -x) ⁻¹' U
  let T : Set (Set R) := {s | IsOpen s ∧ s ⊆ V}
  have he : V = ⋃₀ T := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      have hh : U ∈ 𝓝 (-x) := open_basis.mpr ⟨U,Set.Subset.rfl,hU,hx⟩
      obtain ⟨e,he,hb⟩ := (IntervalBasis.mem _ _).mp hh
      have hV : V ∈ 𝓝 x := by
        refine (IntervalBasis.mem _ _).mpr ⟨e,he,?_⟩
        intro z hz
        exact hb (-z) (by rwa [neg_sub_neg,abs_sub_comm])
      obtain ⟨W,hw,ho,hx'⟩ := open_basis.mp hV
      exact ⟨W,⟨ho,hw⟩,hx'⟩
    · rintro ⟨W,⟨_,hW⟩,hx⟩
      exact hW hx
  change IsOpen V
  rw [he]
  exact isOpen_sUnion (fun _ h => h.1)

theorem cont_sub {f g : R → R} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) :
    ContinuousAt (fun t => f t-g t) 0 := by
  have hh := cont_mul (const_cont (y := (-1:R))) hg
  simpa only [neg_one_mul,sub_eq_add_neg] using cont_add hf hh

def realParts [StarRing R] [TrivialStar R] : Parts R R where
  norm := realNorm R
  re := id
  image a := by rw [star_trivial,smul_eq_mul,mul_one]; rfl
  cont h := h

def cp : Bool → CPlane R → R
  | false => fun z => z.re
  | true => fun z => z.im

section ComplexModel
@[reducible] def complexSpace : TopologicalSpace (CPlane R) := coordSpace cp
attribute [local instance] complexSpace

theorem complex_sep : Separated (CPlane R) := by
  let : Separated R := separated
  exact coord_separated cp (fun _ _ h => QuadraticAlgebra.ext (h false) (h true))

theorem complex_star : ContinuousStar (CPlane R) := by
  constructor
  apply assemble_open cp
  have hr : Continuous (cp (R := R) false) := ⟨entry_open cp false⟩
  have hi : Continuous (cp (R := R) true) := ⟨entry_open cp true⟩
  intro i
  cases i
  · simp only [cp,QuadraticAlgebra.re_star,zero_mul,add_zero]
    exact hr
  · exact neg_open.comp hi

theorem complex_cont {f : R → CPlane R} : ContinuousAt f 0 ↔
    ContinuousAt (fun t => (f t).re) 0 ∧ ContinuousAt (fun t => (f t).im) 0 := by
  constructor
  · intro h
    exact ⟨(entry_cont cp false _).comp h,(entry_cont cp true _).comp h⟩
  · rintro ⟨hr,hi⟩
    apply assemble_cont cp
    intro i
    cases i
    · exact hr
    · exact hi

theorem complex_actions : PathActions R (CPlane R) := by
  constructor
  · intro d e hd he
    obtain ⟨hr,hi⟩ := complex_cont.mp hd
    obtain ⟨kr,ki⟩ := complex_cont.mp he
    exact complex_cont.mpr ⟨cont_add hr kr,cont_add hi ki⟩
  · intro d e hd he
    obtain ⟨kr,ki⟩ := complex_cont.mp he
    exact complex_cont.mpr ⟨cont_mul hd kr,cont_mul hd ki⟩

theorem complex_product_cont : PathProduct R (CPlane R) := by
  constructor
  intro d e hd he
  obtain ⟨hr,hi⟩ := complex_cont.mp hd
  obtain ⟨kr,ki⟩ := complex_cont.mp he
  apply complex_cont.mpr
  simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,zero_mul,add_zero]
  exact ⟨cont_add (cont_mul hr kr) (cont_mul (cont_mul const_cont hi) ki),
    cont_add (cont_mul hr ki) (cont_mul hi kr)⟩

def complexParts : Parts R (CPlane R) where
  norm := complexNorm R
  re := fun z => z.re
  image z := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_smul,QuadraticAlgebra.im_smul,QuadraticAlgebra.re_one,
        QuadraticAlgebra.im_one,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_star,QuadraticAlgebra.im_star,smul_eq_mul,mul_one,mul_zero,
        add_neg_cancel,zero_mul,add_zero]
  cont h := (complex_cont.mp h).1

end ComplexModel

def qp : Bool × Bool → Quaternion R → R
  | (false,false) => fun z => z.re
  | (false,true) => fun z => z.imI
  | (true,false) => fun z => z.imJ
  | (true,true) => fun z => z.imK

section QuaternionModel
@[reducible] def quaternionSpace : TopologicalSpace (Quaternion R) := coordSpace qp
attribute [local instance] quaternionSpace

theorem quaternion_sep : Separated (Quaternion R) := by
  let : Separated R := separated
  exact coord_separated qp (fun _ _ h => Quaternion.ext _ _ (h (false,false)) (h (false,true))
    (h (true,false)) (h (true,true)))

theorem quaternion_star : ContinuousStar (Quaternion R) := by
  constructor
  apply assemble_open qp
  have hh (i : Bool × Bool) : Continuous (qp (R := R) i) := ⟨entry_open qp i⟩
  rintro ⟨i,j⟩
  cases i <;> cases j
  · simp only [qp,Quaternion.re_star]
    exact hh (false,false)
  · exact neg_open.comp (hh (false,true))
  · exact neg_open.comp (hh (true,false))
  · exact neg_open.comp (hh (true,true))

theorem quaternion_cont {f : R → Quaternion R} : ContinuousAt f 0 ↔
    ContinuousAt (fun t => (f t).re) 0 ∧ ContinuousAt (fun t => (f t).imI) 0 ∧
    ContinuousAt (fun t => (f t).imJ) 0 ∧ ContinuousAt (fun t => (f t).imK) 0 := by
  constructor
  · intro h
    exact ⟨(entry_cont qp (false,false) _).comp h,(entry_cont qp (false,true) _).comp h,
      (entry_cont qp (true,false) _).comp h,(entry_cont qp (true,true) _).comp h⟩
  · rintro ⟨hr,hi,hj,hk⟩
    apply assemble_cont qp
    rintro ⟨i,j⟩
    cases i <;> cases j
    · exact hr
    · exact hi
    · exact hj
    · exact hk

theorem quaternion_actions : PathActions R (Quaternion R) := by
  constructor
  · intro d e hd he
    obtain ⟨a,b,c,h⟩ := quaternion_cont.mp hd
    obtain ⟨r,i,j,k⟩ := quaternion_cont.mp he
    exact quaternion_cont.mpr ⟨cont_add a r,cont_add b i,cont_add c j,cont_add h k⟩
  · intro d e hd he
    obtain ⟨r,i,j,k⟩ := quaternion_cont.mp he
    exact quaternion_cont.mpr ⟨cont_mul hd r,cont_mul hd i,cont_mul hd j,cont_mul hd k⟩

theorem quaternion_product_cont : PathProduct R (Quaternion R) := by
  constructor
  intro d e hd he
  obtain ⟨a,b,c,h⟩ := quaternion_cont.mp hd
  obtain ⟨r,i,j,k⟩ := quaternion_cont.mp he
  apply quaternion_cont.mpr
  simp only [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]
  exact ⟨cont_sub (cont_sub (cont_sub (cont_mul a r) (cont_mul b i)) (cont_mul c j)) (cont_mul h k),
    cont_sub (cont_add (cont_add (cont_mul a i) (cont_mul b r)) (cont_mul c k)) (cont_mul h j),
    cont_add (cont_add (cont_sub (cont_mul a j) (cont_mul b k)) (cont_mul c r)) (cont_mul h i),
    cont_add (cont_sub (cont_add (cont_mul a k) (cont_mul b j)) (cont_mul c i)) (cont_mul h r)⟩

def quaternionParts : Parts R (Quaternion R) where
  norm := quaternionNorm R
  re := fun z => z.re
  image z := by
    apply Quaternion.ext <;>
      simp only [Quaternion.re_smul,Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul,
        Quaternion.re_one,Quaternion.imI_one,Quaternion.imJ_one,Quaternion.imK_one,
        Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add,
        Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star,
        smul_eq_mul,mul_one,mul_zero,add_neg_cancel]
  cont h := (quaternion_cont.mp h).1

end QuaternionModel
end Coefficients

/-! Each final statement is over a scalar line with supremum and reciprocal.
The index type is Fin (n+1), giving projective dimension n, including zero. -/
variable (R)

theorem real_projective (n : ℕ) :
    letI := intervalSpace R
    letI := interval_basis R
    letI : StarRing R := starRingOfComm
    letI : TrivialStar R := ⟨fun _ => rfl⟩
    letI := finEnumeration (n+1)
    Geometry (realParts (R := R)) (Fin (n+1)) := by
  let := intervalSpace R
  let := interval_basis R
  let : StarRing R := starRingOfComm
  let : TrivialStar R := ⟨fun _ => rfl⟩
  let := finEnumeration (n+1)
  let : ContinuousStar R := ⟨⟨fun _ h => h⟩⟩
  let : Separated R := separated
  let : PathActions R R := scalar_actions
  let : PathProduct R R := scalar_product
  exact geometry (realParts (R := R))

theorem complex_projective (n : ℕ) :
    letI := intervalSpace R
    letI := interval_basis R
    letI := complexSpace (R := R)
    letI := finEnumeration (n+1)
    Geometry (complexParts (R := R)) (Fin (n+1)) := by
  let := intervalSpace R
  let := interval_basis R
  let := complexSpace (R := R)
  let := finEnumeration (n+1)
  let : ContinuousStar (CPlane R) := complex_star
  let : Separated (CPlane R) := complex_sep
  let : PathActions R (CPlane R) := complex_actions
  let : PathProduct R (CPlane R) := complex_product_cont
  exact geometry (complexParts (R := R))

theorem quaternionic_projective (n : ℕ) :
    letI := intervalSpace R
    letI := interval_basis R
    letI := quaternionSpace (R := R)
    letI := finEnumeration (n+1)
    Geometry (quaternionParts (R := R)) (Fin (n+1)) := by
  let := intervalSpace R
  let := interval_basis R
  let := quaternionSpace (R := R)
  let := finEnumeration (n+1)
  let : ContinuousStar (Quaternion R) := quaternion_star
  let : Separated (Quaternion R) := quaternion_sep
  let : PathActions R (Quaternion R) := quaternion_actions
  let : PathProduct R (Quaternion R) := quaternion_product_cont
  exact geometry (quaternionParts (R := R))

end Models

/-! Derive all ancillary order instances and construct reciprocals using
just order completeness and a point strictly between zero and one. -/
variable {R : Type*} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R]

theorem left_strict : AddLeftStrictMono R := by
  constructor
  intro a b c h
  apply noGe
  intro he
  exact h.not_ge (IsOrderedCancelAddMonoid.le_of_add_le_add_left a c b he)

theorem right_strict : AddRightStrictMono R := by
  constructor
  intro a b c h
  apply noGe
  intro he
  exact h.not_ge (IsOrderedCancelAddMonoid.le_of_add_le_add_right a c b he)

theorem weak_order : IsOrderedRing R := by
  have hh {a b c : R} (ha : 0 ≤ a) (h : b ≤ c) : a*b ≤ a*c := by
    rcases ltGe 0 a with hp|hp
    · rcases ltGe b c with hl|hl
      · exact (mul_lt_mul_of_pos_left hl hp).le
      · rw [le_antisymm h hl]
    · rw [le_antisymm hp ha,zero_mul,zero_mul]
  exact { toIsOrderedAddMonoid :=
            (IsStrictOrderedRing.toIsOrderedCancelAddMonoid (R := R)).toIsOrderedAddMonoid
          toZeroLEOneClass := IsStrictOrderedRing.toZeroLEOneClass
          mul_le_mul_of_nonneg_left := fun _ h _ _ e => hh h e
          mul_le_mul_of_nonneg_right := fun c h a b e => by rw [mul_comm a c, mul_comm b c]; exact hh h e }

attribute [local instance] left_strict right_strict weak_order

variable [SupSet R] [Scalar.Complete R]

/-- If every multiple of a positive element were bounded by one,
translation by that element would contradict the least upper bound. -/
theorem unbounded_multiples {a : R} (ha : 0 < a) : ¬ ¬ ∃ b, 1 ≤ b*a := by
  intro hn
  let U : Set R := {t | ∃ b, t = b*a}
  have hm (b : R) : b*a ∈ U := ⟨b,rfl⟩
  have hb : ∀ t ∈ U, t ≤ 1 := by
    rintro _ ⟨b,rfl⟩
    exact (noGe (fun h => hn ⟨b,h⟩)).le
  have he : sSup U ≤ sSup U-a := by
    refine Scalar.Complete.least ⟨_,hm 0⟩ _ ?_
    rintro _ ⟨b,rfl⟩
    have hh := Scalar.Complete.upper ⟨_,hb⟩ _ (hm (b+1))
    rw [add_mul,one_mul] at hh
    exact le_sub_iff_add_le.mpr hh
  exact (sub_lt_self _ ha).not_ge he

theorem small_multiples (split : ∃ c : R, 0 < c ∧ c < 1) (a : R) {e : R} (he : 0 < e) :
    ¬ ¬ ∃ d : R, 0 < d ∧ d*a < e := by
  intro hn
  obtain ⟨c,hc,hc'⟩ := split
  let U : Set R := {t | ∃ d, 0 < d ∧ t = -(d*a)}
  have hm (d : R) (hd : 0 < d) : -(d*a) ∈ U := ⟨d,hd,rfl⟩
  have hb : ∀ t ∈ U, t ≤ -e := by
    rintro _ ⟨d,hd,rfl⟩
    exact neg_le_neg_iff.mpr (noGt (fun h => hn ⟨d,hd,h⟩))
  let s := sSup U
  have hh : s ≤ -e := Scalar.Complete.least ⟨_,hm 1 Scalar.one_pos⟩ _ hb
  have ho : s < 0 := hh.trans_lt (neg_neg_of_pos he)
  have ht : s ≤ s+(1-c)*s := by
    refine Scalar.Complete.least ⟨_,hm 1 Scalar.one_pos⟩ _ ?_
    rintro _ ⟨d,hd,rfl⟩
    have hu := Scalar.Complete.upper ⟨_,hb⟩ _ (hm (c*d) (mul_pos hc hd))
    rw [mul_assoc,← mul_neg] at hu
    have hr := Scalar.Complete.upper ⟨_,hb⟩ _ (hm d hd)
    have hw := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hc'.le)
    have hsum := add_le_add hu hw
    rw [sub_mul,one_mul,add_sub_cancel] at hsum
    exact hsum
  have hk := mul_pos (sub_pos.mpr hc') (neg_pos.mpr ho)
  rw [mul_neg,neg_pos] at hk
  exact (add_lt_of_neg_right s hk).not_ge ht

def positiveInv (a : R) := sSup {b | b*a ≤ 1}

theorem inv_law (split : ∃ c : R, 0 < c ∧ c < 1) {a : R} (ha : 0 < a) :
    positiveInv a * a = 1 := by
  let U : Set R := {b | b*a ≤ 1}
  let s := sSup U
  have hz : (0:R) ∈ U := by change 0*a ≤ 1; rw [zero_mul]; exact Scalar.one_pos.le
  apply le_antisymm
  · apply noGt
    intro h
    apply small_multiples split a (sub_pos.mpr h)
    rintro ⟨d,hd,hd'⟩
    have h' : s ≤ s-d := by
      refine Scalar.Complete.least ⟨_,hz⟩ _ ?_
      intro t ht
      apply noGt
      intro hk
      have hh := mul_lt_mul_of_pos_right hk ha
      rw [sub_mul] at hh
      have hu := lt_sub_iff_add_lt.mp hd'
      rw [add_comm,← lt_sub_iff_add_lt] at hu
      exact (hu.trans hh).not_ge ht
    exact (sub_lt_self s hd).not_ge h'
  · apply noGt
    intro h
    apply unbounded_multiples ha
    rintro ⟨b,hb⟩
    have hb' : ∀ t ∈ U, t ≤ b :=
      fun t ht => noGt (fun he => (mul_lt_mul_of_pos_right he ha).not_ge
        (le_trans (show t*a ≤ 1 from ht) hb))
    apply small_multiples split a (sub_pos.mpr h)
    rintro ⟨d,hd,hd'⟩
    have hm : d+s ∈ U := by
      change (d+s)*a ≤ 1
      rw [add_mul]
      exact (lt_sub_iff_add_lt.mp hd').le
    exact (lt_add_of_pos_left s hd).not_ge (Scalar.Complete.upper ⟨b,hb'⟩ _ hm)

@[reducible] def inverse (split : ∃ c : R, 0 < c ∧ c < 1) : Reciprocal R where
  recip a := scalarBranch (0 < a) (positiveInv a) (-positiveInv (-a))
  law a h := by
    rcases ltGe 0 a with ha|ha
    · rw [branch_left ha];exact inv_law split ha
    · rw [branch_right ha.not_gt]
      have hn := lt_of_le_of_ne ha h
      rw [neg_mul,← mul_neg]
      exact inv_law split (neg_pos.mpr hn)

/-- For every projective dimension, a single scalar hypothesis package
suffices for all three concrete families. -/
theorem projective_spaces (split : ∃ c : R, 0 < c ∧ c < 1) (n : ℕ) :
    letI := inverse split
    letI := intervalSpace R
    letI := interval_basis R
    letI := finEnumeration (n+1)
    letI : StarRing R := starRingOfComm
    letI : TrivialStar R := ⟨fun _ => rfl⟩
    letI := complexSpace (R := R)
    letI := quaternionSpace (R := R)
    Geometry (realParts (R := R)) (Fin (n+1)) ∧
    Geometry (complexParts (R := R)) (Fin (n+1)) ∧
    Geometry (quaternionParts (R := R)) (Fin (n+1)) := by
  let := inverse split
  exact ⟨real_projective R n,complex_projective R n,quaternionic_projective R n⟩

end CutLocus47.ProjectiveNoChoice.Ambient
