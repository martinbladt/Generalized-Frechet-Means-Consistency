module
public import CutLocus47.ProjectiveSymmetry

@[expose] public noncomputable section

namespace CutLocus47.ProjectiveNoChoice.Maps
open Ambient Scalar Reciprocal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

/-! No representative is an argument to the exponential or logarithm below.
The row formulas enter only in proofs. The order of multiplication matters
over the quaternions. -/
section Model
variable {R K ι : Type*} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R]
  [IsOrderedRing R] [AddLeftStrictMono R] [AddRightStrictMono R]
  [Reciprocal R] [SupSet R] [Scalar.Complete R] [TopologicalSpace R]
  [IntervalBasis R] [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  [Enumeration ι] [DecidableEq ι] (D : Parts R K)

variable {x y : ι → K} {p q V : Mat ι K}

def outer (x y : ι → K) : Mat ι K := put (fun i j => star (x i) * y j)

theorem outer_add (x y z : ι → K) : outer x (y+z) = outer x y + outer x z :=
  Ambient.ext (fun i j => mul_add (star (x i)) (y j) (z j))

theorem outer_sub (x y z : ι → K) : outer x (y-z) = outer x y - outer x z :=
  Ambient.ext (fun i j => mul_sub (star (x i)) (y j) (z j))

theorem outer_scale (x y : ι → K) (r : R) : outer x (r • y) = r • outer x y :=
  Ambient.ext (fun i j => mul_smul_comm r (star (x i)) (y j))

theorem outer_mul (x : ι → K) (a : Mat ι K) :
    outer x (row x (entry a)) = put (P x) * a := by
  apply Ambient.ext
  intro i j
  change star (x i) * total (fun k => x k * entry a k j) =
    total (fun k => star (x i) * x k * entry a k j)
  simp only [mul_total,mul_assoc]

theorem outer_square (hx : corr x x = 1) (z : ι → K) :
    star (outer x z) * outer x z = put (P z) := by
  apply Ambient.ext
  intro i j
  change total (fun k => star (star (x k)*z i) * (star (x k)*z j)) = star (z i)*z j
  calc
    _ = star (z i) * corr x x * z j := by
      simp only [star_mul,star_star,corr,mul_total,total_mul,mul_assoc]
    _ = _ := by rw [hx,mul_one]

theorem outer_jet (x z : ι → K) :
    outer x z + star (outer x z) = put (DP x z) := by
  apply Ambient.ext
  intro i j
  change star (x i)*z j + star (star (x j)*z i) = star (x i)*z j + star (z i)*x j
  rw [star_mul,star_star]

/-- At every tangent argument, including zero, this is the time-one endpoint. -/
def exponential (p V : Mat ι K) : Mat ι K :=
  let r := magnitude D V
  let a := Rotation.C r • p + Rotation.S r • (recip r • (p * V))
  star a * a

/-- Only its restriction to the complement of the cut locus is used. -/
def logarithm (p q : Mat ι K) : Mat ι K :=
  let t := dist D p q
  let c := Rotation.C t
  let a := t • (recip (Rotation.S t) • (recip c • (p*q) - c • p))
  a + star a

variable [PathActions R K] [PathProduct R K] [ContinuousStar K] [Separated K]

theorem mag_eq (hx : corr x x = 1) (hv : Tangent (put (P x)) V) :
    magnitude D V = radius D.norm (row x (entry V)) :=
  square_unique (magnitude_spec D V).1 (radius_spec D.norm _).1
    ((magnitude_spec D V).2.trans (tangent_norm D hx ((tangent_iff x V).mp hv)))


theorem exp_iff (hp : OnImage (coordinates (R := R)) p) (hv : Tangent p V) (q : Mat ι K) :
    Exp R p V q ↔ exponential D p V = q := by
  obtain ⟨x,hx,rfl⟩ := hp
  change Tangent (put (P x)) V at hv
  change Exp R (put (P x)) V q ↔ exponential D (put (P x)) V = q
  refine (Ambient.exponential D hx hv q).trans ?_
  rw [exponential,mag_eq D hx hv]
  rw [← outer_square hx,turn,outer_add,outer_scale,outer_scale,outer_scale,outer_mul]
  rfl

theorem log_lift (hx : corr x x = 1) (hy : corr y y = 1) :
    logarithm D (put (P x)) (put (P y)) =
    put (DP x (logRow (angle (Rotation.oscillator R) D.norm) x y)) := by
  have he : dist D (put (P x)) (put (P y)) =
      (angle (Rotation.oscillator R) D.norm).read (corr x y) :=
    intrinsic_eval (Rotation.oscillator R) D.norm coordinates x y hx hy
  rw [logarithm,he,← outer_jet,logRow,logAt]
  rw [outer_scale,outer_scale,outer_sub,outer_scale,outer_scale]
  rw [show outer x (row x (P y)) = put (P x)*put (P y) from outer_mul x (put (P y))]
  rfl

theorem exp_image (hp : OnImage (coordinates (R := R)) p) (hv : Tangent p V) :
    OnImage (coordinates (R := R)) (exponential D p V) := by
  have he := (exp_iff D hp hv _).mpr rfl
  obtain ⟨x,hx,rfl⟩ := hp
  have ht := (tangent_iff x V).mp hv
  have h := (tangent_exp_iff (Rotation.oscillator R) D.norm coordinates (frob_laws D (ι := ι))
    (matRealStar D.norm.conjugate) hx ht _).mp he
  exact h ▸ tangent_exp_image (Rotation.oscillator R) D.norm coordinates hx ht

theorem radial (hp : OnImage (coordinates (R := R)) p) (hv : Tangent p V)
    (he : exponential D p V = q) :
    dist D p q ≤ magnitude D V ∧
    (dist D p q = magnitude D V ↔ magnitude D V ≤ Rotation.half (Rotation.pi R)) := by
  have hh := (exp_iff D hp hv q).mpr he
  have hq : OnImage (coordinates (R := R)) q := he ▸ exp_image D hp hv
  obtain ⟨x,hx,rfl⟩ := hp
  obtain ⟨y,hy,rfl⟩ := hq
  rw [mag_eq D hx hv,Rotation.half_pi]
  exact exp_radius (Rotation.oscillator R) D.norm coordinates (frob_laws D (ι := ι))
    (matRealStar D.norm.conjugate) hx hy ((tangent_iff x V).mp hv) hh

theorem cut_iff (hp : OnImage (coordinates (R := R)) p)
    (hq : OnImage (coordinates (R := R)) q) :
    metricCut D p q ↔ dist D p q = Rotation.half (Rotation.pi R) := by
  obtain ⟨x,hx,rfl⟩ := hp
  obtain ⟨y,hy,rfl⟩ := hq
  exact ((geometry D (ι := ι)).criteria x y hx hy).2.2.1

theorem lift_minimum (hp : OnImage (coordinates (R := R)) p)
    (hq : OnImage (coordinates (R := R)) q) :
    ∃ V, Tangent p V ∧ exponential D p V = q ∧
      dist D p q = magnitude D V ∧ magnitude D V ≤ Rotation.half (Rotation.pi R) ∧
      (¬metricCut D p q → logarithm D p q = V) := by
  have hp' := hp
  obtain ⟨x,hx,rfl⟩ := hp
  obtain ⟨y,hy,rfl⟩ := hq
  have g := geometry D (ι := ι)
  obtain ⟨v,hv⟩ := g.exists_minimum x y hx hy
  have ht := (tangent_iff x (put v)).mpr hv.1
  have he := (exp_iff D hp' ht _).mp hv.2.1
  have hr := (g.shortest x y hx hy v hv.1 hv.2.1).mp hv
  have hb := (mag_eq D hx ht).trans_le hr
  refine ⟨put v,ht,he,(radial D hp' ht he).2.mpr hb,hb,?_⟩
  intro hn
  have hxy : corr x y ≠ 0 := fun h => hn ((g.criteria x y hx hy).1.mpr h)
  exact (log_lift D hx hy).trans (congrArg put ((g.log x y hx hy hxy v).mp hv).symm)

def Ball (D : Parts R K) (p V : Mat ι K) : Prop :=
  Tangent p V ∧ magnitude D V < Rotation.half (Rotation.pi R)

def Domain (D : Parts R K) (p q : Mat ι K) : Prop :=
  OnImage (coordinates (R := R)) q ∧ ¬metricCut D p q

theorem exp_log (hp : OnImage (coordinates (R := R)) p) (hq : Domain D p q) :
    Ball D p (logarithm D p q) ∧ exponential D p (logarithm D p q) = q ∧
      magnitude D (logarithm D p q) = dist D p q := by
  obtain ⟨v,hv,he,hd,hl,hh⟩ := lift_minimum D hp hq.1
  rw [hh hq.2]
  exact ⟨⟨hv,lt_of_le_of_ne hl (fun e => hq.2 ((cut_iff D hp hq.1).mpr (hd.trans e)))⟩,he,hd.symm⟩

theorem log_exp (hp : OnImage (coordinates (R := R)) p) (hv : Ball D p V) :
    Domain D p (exponential D p V) ∧ logarithm D p (exponential D p V) = V := by
  have he := (exp_iff D hp hv.1 _).mpr rfl
  have hq := exp_image D hp hv.1
  have hd := (radial D hp hv.1 rfl).2.mpr hv.2.le
  have hn : ¬metricCut D p (exponential D p V) :=
    fun h => (hd.trans_lt hv.2).ne ((cut_iff D hp hq).mp h)
  refine ⟨⟨hq,hn⟩,?_⟩
  generalize exponential D p V = a at he hq hn ⊢
  obtain ⟨x,hx,rfl⟩ := hp
  obtain ⟨y,hy,rfl⟩ := hq
  have g := geometry D (ι := ι)
  have ht := (tangent_iff x V).mp hv.1
  have hh := (mag_eq D hx hv.1).symm.trans_le hv.2.le
  have hm := (g.shortest x y hx hy (entry V) ht he).mpr hh
  have hxy : corr x y ≠ 0 := fun h => hn ((g.criteria x y hx hy).1.mpr h)
  exact (log_lift D hx hy).trans (congrArg put ((g.log x y hx hy hxy _).mp hm).symm)

theorem cut_sphere (hp : OnImage (coordinates (R := R)) p) :
    {q | metricCut D p q} =
    exponential D p '' {V | Tangent p V ∧ magnitude D V = Rotation.half (Rotation.pi R)} := by
  apply Set.ext
  intro q
  constructor
  · intro h
    have hq : OnImage (coordinates (R := R)) q := by
      obtain ⟨x,hx,rfl⟩ := hp
      have hh : q ∈ {q | metricCut D (put (P x)) q} := h
      rw [Symmetry.noncentral_fixed D hx] at hh
      exact hh.1
    obtain ⟨v,hv,he,hd,_⟩ := lift_minimum D hp hq
    exact ⟨v,⟨hv,hd.symm.trans ((cut_iff D hp hq).mp h)⟩,he⟩
  · rintro ⟨v,⟨hv,hl⟩,rfl⟩
    exact (cut_iff D hp (exp_image D hp hv)).mpr
      (((radial D hp hv rfl).2.mpr hl.le).trans hl)

theorem antipodes (hp : OnImage (coordinates (R := R)) p) (hv : Tangent p V)
    (hl : magnitude D V = Rotation.half (Rotation.pi R)) :
    exponential D p (-V) = exponential D p V ∧ -V ≠ V := by
  have hc : exponential D p V ∈ {q | metricCut D p q} := by
    rw [cut_sphere D hp]
    exact ⟨V,⟨hv,hl⟩,rfl⟩
  have hh := (exp_iff D hp hv _).mpr rfl
  have hn := exp_iff D hp (Symmetry.tangent_neg hv) (exponential D p V)
  obtain ⟨x,hx,rfl⟩ := hp
  change exponential D (put (P x)) V ∈ {q | metricCut D (put (P x)) q} at hc
  rw [Symmetry.noncentral_fixed D hx] at hc
  refine ⟨hn.mp ?_,?_⟩
  · exact hc.2.2 ▸ Symmetry.reverse_exp (Symmetry.project hx) hv hh
  · intro he
    have hz : V = 0 := by
      apply cancel_scale (show (1:R)+1 ≠ 0 from Rotation.double_pos.ne')
      rw [add_smul,one_smul,smul_zero]
      exact (congrArg (V + ·) he.symm).trans (add_neg_cancel _)
    rw [hz] at hh hc
    exact hc.2.1 ((stationary (frob_laws D) (matRealStar D.norm.conjugate)
      (Symmetry.project hx) _).mp hh).symm

/-- The boundary fibre over a cut pair of projectors. -/
def Boundary (D : Parts R K) (p q V : Mat ι K) : Prop :=
  Tangent p V ∧ magnitude D V = Rotation.half (Rotation.pi R) ∧ exponential D p V = q

def pack (R : Type*) [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R]
    [IsOrderedRing R] [AddLeftStrictMono R] [AddRightStrictMono R]
    [Reciprocal R] [SupSet R] [Scalar.Complete R] [TopologicalSpace R]
    [IntervalBasis R] [Algebra R K] (x y : ι → K) (b : K) : Mat ι K :=
  put (DP x (Rotation.L R • phase b y))

def readPhase (R : Type*) [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R]
    [IsOrderedRing R] [AddLeftStrictMono R] [AddRightStrictMono R]
    [Reciprocal R] [SupSet R] [Scalar.Complete R] [TopologicalSpace R]
    [IntervalBasis R] [Algebra R K] (x y : ι → K) (V : Mat ι K) : K :=
  corr y (recip (Rotation.L R) • row x (entry V))

theorem pack_spec (f : Frame x y) {b : K} (hb : star b * b = 1) :
    Boundary D (put (P x)) (put (P y)) (pack R x y b) ∧
    readPhase R x y (pack R x y b) = b := by
  let z := phase b y
  have g : Frame x z := by
    refine ⟨f.base,?_,?_⟩
    · rw [show z = phase b y from rfl,corr_self_phase f.axis,D.norm.right,← D.norm.left,hb]
    · rw [show z = phase b y from rfl,corr_phase,f.perp,mul_zero]
  have h0 := (Rotation.first_zero (R := R)).1
  have h1 : corr x (Rotation.L R • z) = 0 := by rw [corr_scale,g.perp,smul_zero]
  have ht : Tangent (put (P x)) (pack R x y b) :=
    (tangent_iff x _).mpr (horizontal_tangent f.base h1)
  have hr : row x (entry (pack R x y b)) = Rotation.L R • z := row_horizontal f.base h1
  have hu : recip (Rotation.L R) • row x (entry (pack R x y b)) = z := by
    rw [hr,smul_smul,law _ h0.ne',one_smul]
  refine ⟨⟨ht,?_,?_⟩,?_⟩
  · rw [mag_eq D f.base ht,hr,radius_frame D.norm g h0.le,Rotation.half_pi]
  · have hp : OnImage (coordinates (R := R)) (put (P x)) := ⟨x,f.base,rfl⟩
    apply (exp_iff D hp ht _).mp
    apply (Ambient.exponential D f.base ht _).mpr
    have he := radius_frame D.norm g h0.le
    rw [← hr] at he
    rw [he,hu,(Rotation.first_zero (R := R)).2.2,Rotation.at_quarter (R := R),turn_cut]
    exact congrArg put (P_phase y b hb)
  · rw [readPhase,hu,show z = phase b y from rfl,corr_phase,f.axis,mul_one]

theorem read_spec (f : Frame x y) (h : Boundary D (put (P x)) (put (P y)) V) :
    star (readPhase R x y V) * readPhase R x y V = 1 ∧
      pack R x y (readPhase R x y V) = V := by
  have hp : OnImage (coordinates (R := R)) (put (P x)) := ⟨x,f.base,rfl⟩
  have he := (Ambient.exponential D f.base h.1 _).mp ((exp_iff D hp h.1 _).mpr h.2.2)
  have hr := ((mag_eq D f.base h.1).symm.trans h.2.1).trans (Rotation.half_pi (R := R))
  obtain ⟨hv,hd⟩ := tangent_row f.base ((tangent_iff x V).mp h.1)
  have h0 := (Rotation.first_zero (R := R)).1.ne'
  have g := normalize_frame D.norm f.base hv (fun hh => h0 (hr.symm.trans hh))
  rw [hr] at g
  let z := recip (Rotation.L R) • row x (entry V)
  have hh : P y = P z := by
    rw [hr,(Rotation.first_zero (R := R)).2.2,Rotation.at_quarter (R := R),turn_cut] at he
    exact congrArg entry he.symm
  have hb := boundary_fibre (R := R) f g
  rw [turn_cut,turn_cut] at hb
  obtain ⟨b,hb,hz⟩ := hb.mp hh
  have ha : readPhase R x y V = b := by rw [readPhase,hz,corr_phase,f.axis,mul_one]
  rw [ha]
  refine ⟨hb,?_⟩
  rw [pack,← hz,smul_smul,mul_comm,law _ h0,one_smul,hd]
  rfl

/-- Exactly the shortest tangent logarithms occur in this boundary fibre. -/
theorem boundary_minimal (f : Frame x y) (V : Mat ι K) :
    Boundary D (put (P x)) (put (P y)) V ↔
      Minimal D.norm coordinates x y (entry V) := by
  have g := geometry D (ι := ι)
  have hp : OnImage (coordinates (R := R)) (put (P x)) := ⟨x,f.base,rfl⟩
  constructor
  · intro h
    have ht := (tangent_iff x V).mp h.1
    have he := (exp_iff D hp h.1 _).mpr h.2.2
    exact (g.shortest x y f.base f.axis (entry V) ht he).mpr
      (((mag_eq D f.base h.1).symm.trans h.2.1).le)
  · intro h
    have ht := (tangent_iff x V).mpr h.1
    have he := (exp_iff D hp ht _).mp h.2.1
    have hd := (g.shortest x y f.base f.axis (entry V) h.1 h.2.1).mp h
    have hr := (radial D hp ht he).2.mpr ((mag_eq D f.base ht).trans_le hd)
    have hc := g.criteria x y f.base f.axis
    exact ⟨ht,hr.symm.trans (hc.2.2.1.mp (hc.1.mpr f.perp)),he⟩

structure Laws (D : Parts R K) (n : Type*) [Enumeration n] [DecidableEq n] : Prop where
  graph : ∀ p V q : Mat n K, OnImage (coordinates (R := R)) p → Tangent p V →
    (Exp R p V q ↔ exponential D p V = q)
  image : ∀ p V : Mat n K, OnImage (coordinates (R := R)) p → Tangent p V →
    OnImage (coordinates (R := R)) (exponential D p V)
  length : ∀ p V : Mat n K, OnImage (coordinates (R := R)) p → Tangent p V →
    dist D p (exponential D p V) ≤ magnitude D V ∧
    (dist D p (exponential D p V) = magnitude D V ↔ magnitude D V ≤ Rotation.half (Rotation.pi R))
  forward : ∀ p V : Mat n K, OnImage (coordinates (R := R)) p → Ball D p V →
    Domain D p (exponential D p V) ∧ logarithm D p (exponential D p V) = V
  backward : ∀ p q : Mat n K, OnImage (coordinates (R := R)) p → Domain D p q →
    Ball D p (logarithm D p q) ∧ exponential D p (logarithm D p q) = q ∧
      magnitude D (logarithm D p q) = dist D p q
  sphere : ∀ p : Mat n K, OnImage (coordinates (R := R)) p → {q | metricCut D p q} =
    exponential D p '' {V | Tangent p V ∧ magnitude D V = Rotation.half (Rotation.pi R)}
  opposite : ∀ p V : Mat n K, OnImage (coordinates (R := R)) p → Tangent p V →
    magnitude D V = Rotation.half (Rotation.pi R) →
    exponential D p (-V) = exponential D p V ∧ -V ≠ V
  shortest : ∀ x y : n → K, Frame x y → ∀ V : Mat n K, Boundary D (put (P x)) (put (P y)) V ↔
    Minimal D.norm coordinates x y (entry V)
  encode : ∀ x y : n → K, Frame x y → ∀ b : K, star b * b = 1 →
    Boundary D (put (P x)) (put (P y)) (pack R x y b) ∧ readPhase R x y (pack R x y b) = b
  decode : ∀ x y : n → K, Frame x y → ∀ V : Mat n K, Boundary D (put (P x)) (put (P y)) V →
    star (readPhase R x y V) * readPhase R x y V = 1 ∧ pack R x y (readPhase R x y V) = V

theorem laws : Laws D ι :=
  ⟨fun _ _ q hp hv => exp_iff D hp hv q,
   fun _ _ hp hv => exp_image D hp hv,
   fun _ _ hp hv => radial D hp hv rfl,
   fun _ _ hp hv => log_exp D hp hv,
   fun _ _ hp hq => exp_log D hp hq,
   fun _ hp => cut_sphere D hp,
   fun _ _ hp hv hr => antipodes D hp hv hr,
   fun _ _ f V => boundary_minimal D f V,
   fun _ _ f _ hb => pack_spec D f hb,
   fun _ _ f _ h => read_spec D f h⟩

/-- An actual equivalence of types. Smoothness is a separate assertion. -/
def normalEquiv (H : Laws D ι) (hp : OnImage (coordinates (R := R)) p) :
    {V // Ball D p V} ≃ {q // Domain D p q} where
  toFun v := ⟨exponential D p v.val,(H.forward p _ hp v.property).1⟩
  invFun q := ⟨logarithm D p q.val,(H.backward p _ hp q.property).1⟩
  left_inv v := Subtype.ext (H.forward p _ hp v.property).2
  right_inv q := Subtype.ext (H.backward p _ hp q.property).2.1

/-- Unit phases parametrize the complete boundary fibre over an orthogonal pair. -/
def phaseEquiv (H : Laws D ι) (f : Frame x y) :
    {b : K // star b * b = 1} ≃ {V // Boundary D (put (P x)) (put (P y)) V} where
  toFun b := ⟨pack R x y b.val,(H.encode x y f _ b.property).1⟩
  invFun v := ⟨readPhase R x y v.val,(H.decode x y f _ v.property).1⟩
  left_inv b := Subtype.ext (H.encode x y f _ b.property).2
  right_inv v := Subtype.ext (H.decode x y f _ v.property).2

/-- A choice-free parametrization for every pair of orthogonal unit lifts. -/
def minimumEquiv (H : Laws D ι) (f : Frame x y) :
    {b : K // star b * b = 1} ≃ {V : Mat ι K // Minimal D.norm coordinates x y (entry V)} :=
  (phaseEquiv D H f).trans {
    toFun := fun v => ⟨v.val,(H.shortest x y f v.val).mp v.property⟩
    invFun := fun v => ⟨v.val,(H.shortest x y f v.val).mpr v.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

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
end CutLocus47.ProjectiveNoChoice.Maps
