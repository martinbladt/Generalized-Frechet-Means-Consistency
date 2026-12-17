module
public import PHI1Paper.AtlasIsometry
public import Lee.BundleAtlas
@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1.Hausdorff
open Set BracketedReal ExtendedCutIntegral
open PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational

private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2500) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2500) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2500) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2500) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H
open PHI1ACFree PHI1Paper.Specialize
set_option maxHeartbeats 1300000
variable (em : ∀ P : Prop, P ∨ ¬P)
variable {X : Type} {d : DistanceData C X} {a b x y z w : X}




namespace CoordinateAtlas
open Energy CutEuclidean Track LocalFlow LengthConverse
set_option maxHeartbeats 4900000
set_option maxRecDepth 8200
variable {n : ℕ} {p q : X} {r s t u h l k δ σ τ ε : C}
local notation "E" => Tangent n

open Lee.Topology.ChoiceFree Lee.Topology.ChoiceFree.OpenAtlas
variable {ι : Type u}

/-- The topology of the Euclidean space over the native real line. -/
@[implicit_reducible] def model (n : ℕ) : TopologicalSpace (Tangent n) where
  IsOpen := IsCutOpenIn (euclid n) univ
  isOpen_univ := by
    intro x _ _
    exact ⟨1,ConstructiveRational.zero_lt_fraction_one,fun _ _ _ => trivial⟩
  isOpen_inter := by
    intro U V h k x i j
    obtain ⟨r,p,l⟩ := h x i j.1
    obtain ⟨s,q,m⟩ := k x i j.2
    refine ⟨min r s,lt_min p q,?_⟩
    intro y hy e
    exact ⟨l y hy (e.trans (ofBase_le_iff.mpr (min_le_left _ _))),
      m y hy (e.trans (ofBase_le_iff.mpr (min_le_right _ _)))⟩
  isOpen_sUnion := by
    rintro S h x i ⟨U,j,k⟩
    obtain ⟨r,p,l⟩ := h _ j x i k
    exact ⟨r,p,fun _ a b => ⟨U,j,l _ a b⟩⟩

/-- Local metric regularity on the closed unit coordinate ball.
No path, speed bound, normal neighbourhood or coordinate Lipschitz
constant is supplied. -/
structure TwiceRegular (G : E → E → E → C)
    (D : E → E → E → E → C) (H : E → E → E → C) : Prop where
  opposite : ∀ x a v, norm x≤1 → D x (-a) v v= -D x a v v
  first : ∀ x a v b, norm x≤1 → norm (x+a)≤1 →
    StrictJet (fun t => G (x+t • a) v b) (fun t => D (x+t • a) a v b)
  second : ∀ x a v, norm x≤1 → norm (x+a)≤1 →
    StrictJet (fun t => D (x+t • a) a v v) (fun t => H (x+t • a) a v)
  d_cont : ContinuousFamily 1 (fun t : E × E × E => norm t.1*norm t.2.1*norm t.2.2)
    (fun x t => D x t.1 t.2.1 t.2.2)
  h_cont : ContinuousFamily 1 (fun t : E × E => normSq t.1*normSq t.2)
    (fun x t => H x t.1 t.2)

/-- A Riemannian metric in Lee charts with coordinate image the full
model space. Only the coordinates needed to cover the points as
orthonormal centres will enter the construction of the distance. -/
structure Presentation (ι : Type u) (X : Type) (n : ℕ) where
  atlas : ChartData ι X (fun _ => Tangent n)
  form : ι → Tangent n → Tangent n → Tangent n → C
  compatible : Compatible atlas (fun _ => model n)
  add : ∀ i x v b w, form i x (v+b) w=form i x v w+form i x b w
  hom : ∀ i x (c : C) v b, form i x (c • v) b=c*form i x v b
  symm : ∀ i x v b, form i x v b=form i x b v
  nonneg : ∀ i x v, 0≤form i x v v
  positive : ∀ i x v, v≠0 → 0<form i x v v
  derivatives : ∀ i, ∃ D H, TwiceRegular (form i) D H
  centres : ∀ p, ∃ i, atlas.param i 0=p ∧ ∀ v, form i 0 v v=normSq v

variable (M : Presentation ι X n)

@[implicit_reducible] def Presentation.topology := atlasTopology M.atlas (fun _ => model n)
def Presentation.opens (U : Set X) := @IsOpen X M.topology U

def Presentation.Separated :=
  ∀ x y, x≠y → ∃ U V, M.opens U ∧ M.opens V ∧ x∈U ∧ y∈V ∧ ∀ z, z∈U → z∈V → False

def Presentation.Ortho (i : ι) := ∀ v, M.form i 0 v v=normSq v

/-- Relative Fréchet derivative of the expression for S in genuine
overlap coordinates. The quadratic forms agree under its derivative. -/
def Presentation.Preserving (S : X → X) :=
  ∀ i j x (h : S (M.atlas.param i x) ∈ M.atlas.source j),
    let y := M.atlas.coordinate j ⟨S (M.atlas.param i x),h⟩
    ∃ L : Tangent n →ₗ[C] Tangent n, (∀ v, M.form j y (L v) (L v)=M.form i x v v) ∧
    ∀ ε : C, 0<ε → ∃ δ : C, 0<δ ∧
      ∀ z (hz : S (M.atlas.param i z) ∈ M.atlas.source j), norm (z-x)≤δ →
      norm (M.atlas.coordinate j ⟨S (M.atlas.param i z),hz⟩-y-L (z-x))≤ε*norm (z-x)

def Presentation.Reads (i : ι) (g : X → Tangent n) :=
  ∀ x (h : x∈M.atlas.source i), g x=M.atlas.coordinate i ⟨x,h⟩

def Presentation.frame (i : ι) (g : X → Tangent n) : Frame X n :=
  ⟨M.atlas.param i,g,1,fun x v => cutSqrt _ (M.nonneg i x v)⟩

def Presentation.frames : Set (Frame X n) :=
  {f | ∃ i g, M.Ortho i ∧ M.Reads i g ∧ M.frame i g=f}

include em in
theorem Presentation.readout (i : ι) : ∃ g, M.Reads i g := by
  obtain ⟨value,k⟩ := coordinate_descriptions (Fin n)
  let P (x : X) (v : E) := (∀ h : x∈M.atlas.source i, v=M.atlas.coordinate i ⟨x,h⟩) ∧
    (x∉M.atlas.source i → v=0)
  have w (x : X) : ∃! v, P x v := by
    rcases em (x∈M.atlas.source i) with h|h
    · exact ⟨M.atlas.coordinate i ⟨x,h⟩,⟨fun _ => rfl,fun e => (e h).elim⟩,fun _ j => j.1 h⟩
    exact ⟨0,⟨fun e => (h e).elim,fun _ => rfl⟩,fun _ j => j.2 h⟩
  exact ⟨fun x => value (P x) (w x),fun x h => (k (P x) (w x)).1 h⟩

theorem Presentation.inverse (i : ι) {g : X → E} (k : M.Reads i g) (v : E) :
    g (M.atlas.param i v)=v := (k _ (M.atlas.param_mem_source i v)).trans
      (M.atlas.coordinate_param i v)

theorem Presentation.field (i : ι) (g : X → E) (u : M.Ortho i) :
    ∃ G D H, Field (M.frame i g) G D H := by
  obtain ⟨D,H,h⟩ := M.derivatives i
  exact ⟨M.form i,D,H,u,M.add i,M.hom i,M.symm i,
    fun x v _ => cutSqrt_mul_self (M.nonneg i x v),fun x v _ => M.positive i x v,
    fun x v _ => cutSqrt_nonnegative (M.nonneg i x v),
    h.opposite,h.first,h.second,h.d_cont,h.h_cont⟩

include em in
theorem Presentation.patch (i : ι) {g : X → E} (k : M.Reads i g) :
    PatchData M.opens (M.frame i g) := by
  refine ⟨CutAtomCompletion.one_positive,fun x _ => M.inverse i k x,?_,?_⟩
  · intro U h x _ hx
    have l : IsCutOpenIn (euclid n) univ (M.atlas.param i ⁻¹' U) := h i
    obtain ⟨r,p,w⟩ := l x trivial hx
    exact ⟨r,p,fun y _ => w y trivial⟩
  intro x px ε pe
  have q : norm x<1 := px
  obtain ⟨δ,d,h,b,_⟩ := smaller em (sub_pos.mpr q) pe pe
  obtain ⟨r,pr,w⟩ := CutScalars.positive_lower_of_pos em d
  let V := cutRationalOpenBall (euclid n) x r
  have o : M.opens (M.atlas.param i '' V) :=
    isOpenMap_param M.atlas (fun _ => model n) M.compatible i V
      (isCutOpenIn_cutRationalOpenBall _ _ _ _)
  refine ⟨_,o,⟨x,⟨0,pr,(((euclid n).eq_zero_iff _ _).mpr rfl).le⟩,rfl⟩,?_⟩
  rintro _ ⟨y,⟨s,t,j⟩,rfl⟩
  have a : norm (y-x)≤δ := ((euclid n).symmetric y x).trans_le
    (j.trans ((ofBase_le_iff.mpr t.le).trans (ofBase_le_of_lower w)))
  have i₀ := (norm_add_le (y-x) x).trans (join (a.trans h) le_rfl)
  rw [sub_add_cancel,sub_add_cancel] at i₀
  exact ⟨y,i₀,a.trans b,rfl⟩

include em in
theorem Presentation.change {S : X → X} (h : M.Preserving S)
    (cont : ∀ U, M.opens U → M.opens (S ⁻¹' U))
    (i j : ι) (a : X → E) {b : X → E} (q : M.Reads j b) :
    Transition (push S (M.frame i a)) (M.frame j b) := by
  intro x y _ _ e
  have eq : S (M.atlas.param i x)=M.atlas.param j y := e
  have hx : S (M.atlas.param i x)∈M.atlas.source j := eq.symm ▸ M.atlas.param_mem_source j y
  have ex : M.atlas.coordinate j ⟨S (M.atlas.param i x),hx⟩=y :=
    (q _ hx).symm.trans ((congrArg b eq).trans (M.inverse j q y))
  have d := h i j x hx
  dsimp only at d
  rw [ex] at d
  obtain ⟨L,lk,dL⟩ := d
  refine ⟨L,?_,?_⟩
  · intro v
    apply sqrt_unique (cutSqrt_nonnegative (M.nonneg j y (L v))) (cutSqrt_nonnegative (M.nonneg i x v))
    rw [cutSqrt_mul_self,cutSqrt_mul_self,lk]
  intro ε pe
  obtain ⟨δ,pδ,k⟩ := dL ε pe
  have o := cont _ (isOpen_source M.atlas (fun _ => model n) M.compatible j)
  have w : IsCutOpenIn (euclid n) univ (M.atlas.param i ⁻¹' (S ⁻¹' M.atlas.source j)) := o i
  obtain ⟨r,p,l⟩ := w x trivial hx
  obtain ⟨z,pz,zd,zr,_⟩ := smaller em pδ (positive_gap p) pδ
  refine ⟨z,pz,?_⟩
  intro v _ h₀
  have u := l v trivial (((euclid n).symmetric x v).trans_le (h₀.trans zr))
  change norm (b (S (M.atlas.param i v))-y-L (v-x))≤ε*norm (v-x)
  rw [q _ u]
  exact k v u (h₀.trans zd)

include em in
theorem Presentation.build (sep : M.Separated) (d : M.Preserving id) :
    MetricCharts M.frames M.opens := by
  refine ⟨sep,?_,?_,?_,?_⟩
  · intro p
    obtain ⟨i,e,t⟩ := M.centres p
    obtain ⟨g,j⟩ := M.readout em i
    exact ⟨_,⟨i,g,t,j,rfl⟩,e⟩
  · rintro _ ⟨i,g,_,k,rfl⟩
    exact M.patch em i k
  · rintro _ ⟨i,g,h,_,rfl⟩
    exact M.field i g h
  rintro _ ⟨i,g,_,_,rfl⟩ _ ⟨j,a,_,q,rfl⟩
  exact M.change em d (fun _ h => h) i j g q

end CoordinateAtlas
end PhiMeans.ChoiceFree.PHI1.Hausdorff
