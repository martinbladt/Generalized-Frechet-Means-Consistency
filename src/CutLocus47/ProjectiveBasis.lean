module
public import CutLocus47.ProjectiveTangent
public import CutLocus47.ProjectiveReal
@[expose] public noncomputable section
namespace CutLocus47.ProjectiveNoChoice.Basis
open Calculus Scalar Ambient Affine Lee.Topology.ChoiceFree
open Lee.Constructive.CountableCoding
open PhiMeans.ChoiceFree Filter Topology
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

def fracCode : Fraction ↪ ℕ where
  toFun f := pair (pair f.num.toNat (-f.num).toNat) f.den.toNat
  inj' := by
    rintro ⟨a,b,hb⟩ ⟨c,d,hd⟩ he
    obtain ⟨h1,h2⟩ := pair_eq_pair.mp he
    obtain ⟨h3,h4⟩ := pair_eq_pair.mp h1
    have hn : a = c := by
      change a.toNat = c.toNat at h3
      change (-a).toNat = (-c).toNat at h4
      exact (Int.toNat_sub_toNat_neg a).symm.trans
        ((congrArg₂ (fun m n : ℕ => (m : ℤ) - (n : ℤ)) h3 h4).trans (Int.toNat_sub_toNat_neg c))
    have he' : b = d := (Int.toNat_of_nonneg hb.le).symm.trans
      ((congrArg (fun m : ℕ => (m : ℤ)) h2).trans (Int.toNat_of_nonneg hd.le))
    subst c d
    rfl

def endpoint (a : Fraction) : CutReal := BracketedReal.ofBase (ConstructiveRational.mk a)

theorem dense (em : ∀ p : Prop, p ∨ ¬p) {x y : CutReal} (h : x < y) :
    ∃ a : Fraction, x < endpoint a ∧ endpoint a < y := by
  have hex : ∃ q, y.lower q ∧ ¬x.lower q := by
    rcases em (∃ q, y.lower q ∧ ¬x.lower q) with a|a
    · exact a
    exfalso
    apply h.not_ge
    intro q hq
    exact (em (x.lower q)).resolve_right (fun hn => a ⟨q,hq,hn⟩)
  obtain ⟨q,hq,hn⟩ := hex
  obtain ⟨r,hr,hry⟩ := y.rounded hq
  obtain ⟨s,hs,hsy⟩ := y.rounded hry
  have mid : ∃ r : ConstructiveRational, x < BracketedReal.ofBase r ∧
      BracketedReal.ofBase r < y :=
    ⟨r,lt_of_le_of_lt (BracketedReal.le_ofBase_of_not_lower hn) (RealModel.embed_strict hr),
      lt_of_lt_of_le (RealModel.embed_strict hs) (BracketedReal.ofBase_le_of_lower hsy)⟩
  obtain ⟨t,ht⟩ := mid
  have lift : ∀ u : ConstructiveRational, ∃ a : Fraction, ConstructiveRational.mk a = u :=
    fun u => Quotient.inductionOn u (fun a => ⟨a,rfl⟩)
  obtain ⟨a,rfl⟩ := lift t
  exact ⟨a,ht⟩

section ScalarBasis
variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R]
  [TopologicalSpace R] [IntervalBasis R]

def intervals (a : Fraction → R) (h : ∀ x y : R, x < y → ∃ q, x < a q ∧ a q < y) :
    IndexedBasis (Fraction × Fraction) R where
  sets ij := {x | a ij.1 < x ∧ x < a ij.2}
  isOpen _ := open_of_mem (fun _ hx => inter_mem (lower_mem hx.1) (upper_mem hx.2))
  exists_subset U hU x hx := by
    obtain ⟨e,he,hu⟩ := (IntervalBasis.mem x U).mp (open_basis.mpr ⟨_,Set.Subset.rfl,hU,hx⟩)
    obtain ⟨l,h1,h2⟩ := h _ _ (sub_lt_self x he)
    obtain ⟨r,h3,h4⟩ := h _ _ (lt_add_of_pos_right x he)
    refine ⟨(l,r),⟨h2,h3⟩,fun z hz => hu z (absOpen.mpr ⟨?_,?_⟩)⟩
    · apply lt_sub_iff_add_lt.mpr
      rw [add_comm,← sub_eq_add_neg]
      exact h1.trans hz.1
    · apply sub_lt_iff_lt_add.mpr
      rw [add_comm]
      exact hz.2.trans h4

end ScalarBasis

/-- No representative of a rational is selected. Repeated intervals are allowed. -/
def cutBasis (em : ∀ p : Prop, p ∨ ¬p) :
    letI := RealModel.order em
    letI := RealModel.strict em
    letI := left_strict (R := CutReal)
    letI := right_strict (R := CutReal)
    letI := weak_order (R := CutReal)
    letI := intervalSpace CutReal
    EnumeratedBasis CutReal := by
  let := RealModel.order em
  let := RealModel.strict em
  let := RealModel.supSet em
  let := RealModel.complete em
  let := left_strict (R := CutReal)
  let := right_strict (R := CutReal)
  let := weak_order (R := CutReal)
  let := inverse RealModel.split
  let := intervalSpace CutReal
  let := interval_basis CutReal
  exact (intervals endpoint (fun _ _ => dense em)).enumeratedOfEmbedding
    (productEmbedding fracCode fracCode)


section Products
variable {R L : Type} [TopologicalSpace R] (b : EnumeratedBasis R)

def rectangle (l : List (L × ℕ)) : Set (L → R) :=
  {v | ∀ k ∈ l, v k.1 ∈ b.sets k.2}

local instance (priority := 2200) rows {A E : Type} [TopologicalSpace E] :
    TopologicalSpace (A → E) := coordSpace (fun j (v : A → E) => v j)

theorem rectangle_open (l : List (L × ℕ)) : IsOpen (rectangle b l) := by
  induction l with
  | nil =>
    have he : rectangle b ([] : List (L × ℕ)) = Set.univ :=
      Set.ext (fun _ => ⟨fun _ => trivial,fun _ _ h => False.elim (List.not_mem_nil h)⟩)
    rw [he]
    exact isOpen_univ
  | cons k l ih =>
    have he : rectangle b (k::l) = (fun v : L → R => v k.1) ⁻¹' b.sets k.2 ∩ rectangle b l := by
      apply Set.ext
      intro v
      constructor
      · exact fun h => ⟨h k List.mem_cons_self,fun _ hj => h _ (List.mem_cons_of_mem k hj)⟩
      · rintro ⟨h,hh⟩ j hj
        rcases List.mem_cons.mp hj with e|e
        · subst j;exact h
        · exact hh j e
    rw [he]
    exact (entry_open (fun j (v : L → R) => v j) k.1 _ (b.isOpen _)).inter ih

def boxes (L : Type) : IndexedBasis (List (L × ℕ)) (L → R) where
  sets := rectangle b
  isOpen := rectangle_open b
  exists_subset U hU := by
    change TopologicalSpace.GenerateOpen (cylinders (fun j (v : L → R) => v j)) U at hU
    induction hU with
    | basic _ h =>
      obtain ⟨i,V,hv,rfl⟩ := h
      intro x hx
      obtain ⟨m,hm,hs⟩ := b.exists_subset V hv (x i) hx
      refine ⟨[(i,m)],?_,fun y hy => hs (hy (i,m) List.mem_cons_self)⟩
      intro j hj
      rw [List.mem_singleton.mp hj]
      exact hm
    | univ =>
      exact fun _ _ => ⟨[],fun _ h => False.elim (List.not_mem_nil h),Set.subset_univ _⟩
    | inter U V _ _ a c =>
      rintro x ⟨hx,hy⟩
      obtain ⟨l,hl,hu⟩ := a x hx
      obtain ⟨k,hk,hv⟩ := c x hy
      exact ⟨l++k,fun j hj => (List.mem_append.mp hj).elim (hl j) (hk j),
        fun _ h => ⟨hu (fun _ he => h _ (List.mem_append.mpr (.inl he))),
          hv (fun _ he => h _ (List.mem_append.mpr (.inr he)))⟩⟩
    | sUnion S _ ih =>
      rintro x ⟨V,hv,hx⟩
      obtain ⟨l,hl,hs⟩ := ih V hv x hx
      exact ⟨l,hl,fun _ h => ⟨V,hv,hs h⟩⟩
end Products

def codeFin (n : ℕ) : Fin n ↪ ℕ := ⟨Fin.val,fun _ _ h => Fin.ext h⟩
def codeUnit : Unit ↪ ℕ := ⟨fun _ => 0, fun _ _ _ => rfl⟩
def codeBool : Bool ↪ ℕ where
  toFun b := if b then 1 else 0
  inj' := by intro a b;cases a <;> cases b <;> decide

attribute [local instance] finEnumeration
attribute [local instance 2150] modelSpace
local instance (priority := 2100) subSpace {X : Type} [TopologicalSpace X] (S : Set X) :
    TopologicalSpace S := subspaceTopology S

variable {R K J : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R]
  [IsOrderedRing R] [AddLeftStrictMono R] [AddRightStrictMono R]
  [Reciprocal R] [SupSet R] [Scalar.Complete R] [TopologicalSpace R]
  [IntervalBasis R] [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K} (B : Components D J) {n : ℕ}

def modelBasis (e : J ↪ ℕ) (b : EnumeratedBasis R) (n : ℕ) :
    EnumeratedBasis (Model n J R) :=
  (boxes b (Fin n × J)).enumeratedOfEmbedding
    (listEmbedding (productEmbedding (productEmbedding (codeFin n) e) (Function.Embedding.refl ℕ)))

def chartBasis (b : EnumeratedBasis (Model n J R)) :
    IndexedBasis (Fin (n+1) × ℕ) (image n K R) where
  sets p := (atlas B n).param p.1 '' b.sets p.2
  isOpen p := param_open B p.1 _ (b.isOpen p.2)
  exists_subset U hU x hx := by
    obtain ⟨i,hi⟩ := chart_cover B x
    let A := atlas B n
    let z := A.coordinate i ⟨x,hi⟩
    have he : A.param i z = x := A.param_coordinate i ⟨x,hi⟩
    have hz : z ∈ A.param i ⁻¹' U := by change A.param i z ∈ U; rwa [he]
    obtain ⟨l,hl,hs⟩ := b.exists_subset _ ((param_cont B i).isOpen_preimage _ hU) z hz
    refine ⟨(i,l),⟨z,hl,he⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hs hy

def projectiveBasis (e : J ↪ ℕ) (b : EnumeratedBasis R) (n : ℕ) :
    EnumeratedBasis (image n K R) :=
  (chartBasis B (modelBasis e b n)).enumeratedOfEmbedding
    (productEmbedding (codeFin (n+1)) (Function.Embedding.refl ℕ))

/-- The usual point-set condition, written with elementwise disjointness to
avoid the complete Boolean algebra instance behind the native constructor. -/
def Hausdorff (X : Type) [TopologicalSpace X] : Prop :=
  ∀ x y : X, x ≠ y → ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧
    ∀ z, z ∈ U → z ∈ V → False

theorem hausdorff [Separated K] (em : ∀ p : Prop, p ∨ ¬p) (n : ℕ) : Hausdorff (image n K R) := by
  intro x y h
  rcases em (∃ U V : Set (image n K R), IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ ∀ z, z ∈ U → z ∈ V → False)
    with a|a
  · exact a
  exfalso
  apply h
  apply Subtype.ext
  apply Separated.eq
  intro U hU V hV
  obtain ⟨U',hs,ho,hx⟩ := open_basis.mp hU
  obtain ⟨V',ht,hp,hy⟩ := open_basis.mp hV
  rcases em (∃ z : image n K R, z.val ∈ U' ∧ z.val ∈ V') with he|he
  · obtain ⟨z,hu,hv⟩ := he
    exact ⟨z.val,hs hu,ht hv⟩
  · exact False.elim (a ⟨Subtype.val ⁻¹' U',Subtype.val ⁻¹' V',
      (subspaceInclusion _).continuous.isOpen_preimage U' ho,
      (subspaceInclusion _).continuous.isOpen_preimage V' hp,hx,hy,
      fun z hu hv => he ⟨z,hu,hv⟩⟩)

end CutLocus47.ProjectiveNoChoice.Basis
