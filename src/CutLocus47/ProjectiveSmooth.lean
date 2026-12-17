module
public import CutLocus47.ProjectiveBasis
@[expose] public noncomputable section
namespace CutLocus47.ProjectiveNoChoice.Calculus
open Filter Topology Scalar Reciprocal Lee.Topology.ChoiceFree
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance 2150] prodSpace

variable {R : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R] [IsOrderedRing R]
  [AddLeftStrictMono R] [AddRightStrictMono R] [Reciprocal R]
  [TopologicalSpace R] [IntervalBasis R]
  {E F : Type} [AddCommGroup E] [Module R E] [TopologicalSpace E]
  [AddCommGroup F] [Module R F] [TopologicalSpace F]
  {f g : E → R} {k : ℕ}

theorem steps_all : steps R (Set.univ : Set E) = Set.univ :=
  Set.ext fun _ => ⟨fun _ => trivial,fun _ => ⟨trivial,trivial⟩⟩

theorem unpack (h : C (k+1) Set.univ f) :
    Continuous f ∧ ∃ q, Extends Set.univ f q ∧ LinearAtZero Set.univ q ∧ C k Set.univ q := by
  obtain ⟨hc,q,he,hl,hq⟩ := h
  rw [steps_all] at hq
  exact ⟨of_at fun x => hc x trivial,q,he,hl,hq⟩

theorem extend_order (hc : Continuous f) {q : E × E × R → R} (he : Extends Set.univ f q)
    (hl : LinearAtZero Set.univ q) (hq : C k Set.univ q) : C (k+1) Set.univ f := by
  refine ⟨fun x _ => at_of_cont hc x,q,he,hl,?_⟩
  rwa [steps_all]

theorem reduce_order (h : C (k+1) Set.univ f) : C k Set.univ f := by
  induction k generalizing E with
  | zero => exact h.1
  | succ k ih =>
    obtain ⟨hc,q,he,hl,hq⟩ := unpack h
    exact extend_order hc he hl (ih hq)

theorem pull_order {A L : F → E} (h : C k Set.univ f)
    (hc : Continuous A) (hd : Continuous L)
    (ha : ∀ x y, A (x+y) = A x+L y)
    (hl : ∀ x y, L (x+y) = L x+L y)
    (hs : ∀ (t : R) x, L (t • x) = t • L x) :
    C k Set.univ (fun x => f (A x)) := by
  induction k generalizing E F with
  | zero => exact fun x _ => at_comp (h _ trivial) (at_of_cont hc x)
  | succ k ih =>
    obtain ⟨hf,q,he,hq,hr⟩ := unpack h
    let lift (B : F → E) (z : F × F × R) := (B z.1,L z.2.1,z.2.2)
    have ct {B : F → E} (hb : Continuous B) : Continuous (lift B) :=
      continuous_product_pair _ _ (hb.comp continuous_product_fst)
        (continuous_product_pair _ _ (hd.comp (continuous_product_fst.comp continuous_product_snd))
          (continuous_product_snd.comp continuous_product_snd))
    have h1 : ∀ x y, lift A (x+y) = lift A x + lift L y := by
      intro x y
      exact Prod.ext (ha _ _) (Prod.ext (hl _ _) rfl)
    have h2 : ∀ x y, lift L (x+y) = lift L x + lift L y := by
      intro x y
      exact Prod.ext (hl _ _) (Prod.ext (hl _ _) rfl)
    have h3 : ∀ (t : R) x, lift L (t • x) = t • lift L x := by
      intro t x
      exact Prod.ext (hs _ _) (Prod.ext (hs _ _) rfl)
    refine extend_order (f := fun x => f (A x)) (hf.comp hc) ?_ ?_
      (ih hr (ct hc) (ct hd) h1 h2 h3)
    · intro x y t _
      dsimp only [lift]
      rw [ha,hs]
      exact he _ _ _ ⟨trivial,trivial⟩
    · intro x _
      constructor
      · intro v w
        dsimp only [lift]
        rw [hl]
        exact (hq _ trivial).1 _ _
      · intro t v
        dsimp only [lift]
        rw [hs]
        exact (hq _ trivial).2 _ _

theorem order_base (h : C k Set.univ f) :
    C k Set.univ (fun z : E × E × R => f z.1) :=
  pull_order (L := Prod.fst) h continuous_product_fst continuous_product_fst
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem add_order (a : C k Set.univ f) (b : C k Set.univ g) :
    C k Set.univ (fun x => f x + g x) := by
  induction k generalizing E with
  | zero => exact fun x h => at_add (a x h) (b x h)
  | succ k ih =>
    obtain ⟨hf,q,he,hq,hr⟩ := unpack a
    obtain ⟨hg,p,hd,hp,hs⟩ := unpack b
    refine extend_order (of_at (fun x => at_add (at_of_cont hf x) (at_of_cont hg x))) ?_ ?_ (ih hr hs)
    · intro x v t h
      dsimp only
      rw [he _ _ _ h,hd _ _ _ h]; ring
    · intro x hx
      constructor
      · intro v w
        dsimp only
        rw [(hq x hx).1,(hp x hx).1];ring
      · intro r v
        dsimp only
        rw [(hq x hx).2,(hp x hx).2];ring

theorem mul_order (a : C k Set.univ f) (b : C k Set.univ g) :
    C k Set.univ (fun x => f x * g x) := by
  induction k generalizing E with
  | zero => exact fun x h => at_mul (a x h) (b x h)
  | succ k ih =>
    obtain ⟨hf,q,he,hq,hr⟩ := unpack a
    obtain ⟨hg,p,hd,hp,hs⟩ := unpack b
    have ht : C k Set.univ (fun z : E × E × R => z.2.2) :=
      (Regular.lin _ (continuous_product_snd.comp continuous_product_snd)
        (fun _ _ => rfl) (fun _ _ => rfl)).smooth k
    refine extend_order (of_at (fun x => at_mul (at_of_cont hf x) (at_of_cont hg x))) ?_ ?_
      (add_order (ih hr (order_base (reduce_order b)))
        (ih (add_order (order_base (reduce_order a)) (ih ht hr)) hs))
    · intro x v t h
      dsimp only
      rw [he _ _ _ h,hd _ _ _ h];ring
    · intro x hx
      constructor
      · intro v w
        dsimp only
        rw [(hq x hx).1,(hp x hx).1];ring
      · intro r v
        dsimp only
        rw [(hq x hx).2,(hp x hx).2];ring

theorem Smooth.add (a : Smooth Set.univ f) (b : Smooth Set.univ g) :
    Smooth Set.univ (fun x => f x + g x) := fun k => add_order (a k) (b k)
theorem Smooth.mul (a : Smooth Set.univ f) (b : Smooth Set.univ g) :
    Smooth Set.univ (fun x => f x * g x) := fun k => mul_order (a k) (b k)
theorem Smooth.neg (a : Smooth Set.univ f) : Smooth Set.univ (fun x => -f x) := by
  simpa only [neg_one_mul] using (Regular.const (-1:R)).smooth.mul a
theorem Smooth.sub (a : Smooth Set.univ f) (b : Smooth Set.univ g) :
    Smooth Set.univ (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using a.add b.neg


theorem slice_order {q : E × E × R → R} (h : C k Set.univ q) (v : E) :
    C k Set.univ (fun x => q (x,v,0)) := by
  have ct (w : E) : Continuous (fun x : E => (x,w,(0:R))) :=
    continuous_product_pair _ _ (show Continuous (id : E → E) from ⟨fun _ h => h⟩)
      (continuous_constant _)
  exact pull_order h (ct v) (ct 0)
    (fun _ _ => Prod.ext rfl (Prod.ext (add_zero v).symm (add_zero _).symm))
    (fun _ _ => Prod.ext rfl (Prod.ext (add_zero _).symm (add_zero _).symm))
    (fun t _ => Prod.ext rfl (Prod.ext (smul_zero t).symm (smul_zero t).symm))

theorem pull_slope {q : E × E × R → R} (hc : Continuous q) (he : Extends Set.univ f q)
    (v x : E) : Slope (fun t : R => f (x+t • v)) (q (x,v,0)) := by
  have ht : Continuous (fun t : R => (x,v,t)) :=
    continuous_product_pair _ _ (continuous_constant _)
      (continuous_product_pair _ _ (continuous_constant _) (show Continuous (id : R → R) from
        ⟨fun _ h => h⟩))
  refine ⟨fun t => q (x,v,t),at_of_cont (hc.comp ht) 0,rfl,?_⟩
  intro t
  simpa only [zero_smul,add_zero,smul_eq_mul] using he x v t ⟨trivial,trivial⟩

theorem Smooth.differentiates (hf : Smooth Set.univ f) :
    ∃ q, Continuous q ∧ Extends Set.univ f q ∧ LinearAtZero Set.univ q ∧
      ∀ v, Smooth Set.univ (fun x => q (x,v,0)) := by
  let : ClusterZero R := cluster
  let : Separated R := separated
  obtain ⟨_,q,he,hl,hc⟩ := unpack (hf 1)
  have hq : Continuous q := of_at (fun x => hc x trivial)
  refine ⟨q,hq,he,hl,fun v n => ?_⟩
  obtain ⟨_,p,hh,_,hp⟩ := unpack (hf (n+1+1))
  have h0 := (unpack hp).1
  have eq : (fun x => q (x,v,0)) = fun x => p (x,v,0) :=
    funext fun x => (pull_slope hq he v x).unique (pull_slope h0 hh v x)
  rw [eq]
  exact slice_order (reduce_order hp) v

variable {L : Type} (A : Axes R F L)
def SmoothMap (f : E → F) : Prop := ∀ l, Smooth Set.univ (fun x => A.read l (f x))

theorem SmoothMap.differentiates {f : E → F} (hf : SmoothMap A f) :
    ∃ d, Differential R Set.univ f d ∧ ∀ v, SmoothMap A (fun x => d x v) := by
  obtain ⟨q,hq⟩ := A.collect (fun l (q : E × E × R → R) =>
    Continuous q ∧ Extends Set.univ (fun x => A.read l (f x)) q ∧ LinearAtZero Set.univ q ∧
    ∀ v, Smooth Set.univ (fun x => q (x,v,0))) (fun l => (hf l).differentiates)
  let b := fun z => A.fill (fun l => q l z)
  have read (z : E × E × R) (l : L) : A.read l (b z) = q l z := A.decode _ l
  refine ⟨fun x v => b (x,v,0),⟨?_,?_,b,?_,fun _ _ _ => rfl,?_⟩,?_⟩
  · intro x hx u v
    apply A.separate
    intro l
    rw [A.plus,read,read,read]
    exact ((hq l).2.2.1 x hx).1 u v
  · intro x hx r v
    apply A.separate
    intro l
    rw [A.scale,read,read]
    exact ((hq l).2.2.1 x hx).2 r v
  · intro z hz
    apply A.cont
    intro l
    simp only [read]
    exact at_of_cont (hq l).1 _
  · intro x v t h
    apply A.separate
    intro l
    rw [A.plus,A.scale,read]
    exact (hq l).2.1 x v t h
  · intro v l
    simp only [read]
    exact (hq l).2.2.2 v

/-- An explicit list of coordinates. Duplicates in the list are harmless. -/
class Listing (I : Type) where
  seq : List I
  hits : ∀ i, i ∈ seq

instance : Listing Bool := ⟨[false,true],by intro i;cases i;exact List.mem_cons_self; exact List.mem_cons_of_mem _ List.mem_cons_self⟩
instance : Listing Unit := ⟨[()],fun _ => List.mem_cons_self⟩
instance {m : ℕ} : Listing (Fin m) := ⟨List.finRange m,List.mem_finRange⟩
instance {I J : Type} [Listing I] [Listing J] : Listing (I × J) where
  seq := (Listing.seq (I := I)).flatMap (fun i => Listing.seq.map (fun j : J => (i,j)))
  hits a := List.mem_flatMap.mpr ⟨a.1,Listing.hits _,List.mem_map.mpr ⟨a.2,Listing.hits _,rfl⟩⟩

theorem Axes.zero (l : L) : A.read l 0 = 0 := by
  simpa only [zero_smul,zero_mul] using A.scale l 0 0

theorem Axes.sub (l : L) (y z : F) : A.read l (y-z) = A.read l y - A.read l z := by
  apply eq_sub_iff_add_eq.mpr
  rw [← A.plus,sub_add_cancel]

/-- Linear evaluation with varying coefficients. The induction eliminates a
coordinate at each step, so no basis or right inverse has to be chosen. -/
theorem linear_eval [Listing L] [DecidableEq L] (P : (E → R) → Prop)
    (cst : ∀ r, P (fun _ => r)) (add : ∀ {g h}, P g → P h → P (fun x => g x + h x))
    (sub : ∀ {g h}, P g → P h → P (fun x => g x - h x))
    (mul : ∀ {g h}, P g → P h → P (fun x => g x * h x))
    (d : E → F → R) (ha : ∀ x y z, d x (y+z) = d x y+d x z)
    (hs : ∀ x (r : R) v, d x (r • v) = r*d x v)
    (hd : ∀ v, P (fun x => d x v)) (u : E → F)
    (hu : ∀ i, P (fun x => A.read i (u x))) : P (fun x => d x (u x)) := by
  have support : ∀ x i, i ∉ Listing.seq → A.read i (u x) = 0 :=
    fun _ i hi => False.elim (hi (Listing.hits i))
  generalize Listing.seq (I := L) = l at support
  induction l generalizing u with
  | nil =>
    have h : u = fun _ => 0 := by
      funext x
      exact A.separate _ _ (fun i => (support x i List.not_mem_nil).trans (A.zero i).symm)
    rw [h]
    exact hd 0
  | cons i l ih =>
    let e := A.fill (fun j => if j = i then 1 else 0)
    let z := fun x => u x - (A.read i (u x)) • e
    have hz : ∀ j, P (fun x => A.read j (z x)) := by
      intro j
      simp only [z,A.sub,A.scale]
      exact sub (hu j) (mul (hu i) (cst _))
    have he : ∀ x j, j ∉ l → A.read j (z x) = 0 := by
      intro x j hj
      rw [show z x = _ from rfl,A.sub,A.scale]
      unfold e
      rw [A.decode]
      by_cases h : j = i
      · subst j
        rw [if_pos rfl,mul_one,sub_self]
      · rw [if_neg h,mul_zero,sub_zero]
        exact support x j (fun hm => (List.mem_cons.mp hm).elim h hj)
    have hh : (fun x => d x (u x)) =
        (fun x => d x (z x) + A.read i (u x) * d x e) := by
      funext x
      rw [← hs,← ha,show z x = u x - A.read i (u x) • e from rfl,sub_add_cancel]
    rw [hh]
    exact add (ih z hz he) (mul (hu i) (hd e))


variable [Listing L] [DecidableEq L]

theorem Regular.comp_reg {U : Set E} {V : Set F} {p : F → R} (hp : Regular V p) (u : E → F)
    (hu : ∀ i, Regular U (fun x => A.read i (u x))) (hm : ∀ x ∈ U, u x ∈ V) :
    Regular U (fun x => p (u x)) := by
  induction hp with
  | const => exact .const _
  | lin g _ a s =>
    exact linear_eval A (Regular U) Regular.const Regular.add Regular.sub Regular.mul
      (fun _ => g) (fun _ => a) (fun _ => s) (fun _ => .const _) u hu
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | inv _ h ih => exact ih.inv (fun x hx => h _ (hm x hx))

theorem smooth_eval (d : E → F → R) (a : ∀ x y z, d x (y+z) = d x y+d x z)
    (s : ∀ x (r : R) v, d x (r • v) = r*d x v) (h : ∀ v, Smooth Set.univ (fun x => d x v))
    (u : E → F) (hu : SmoothMap A u) : Smooth Set.univ (fun x => d x (u x)) :=
  linear_eval A (Smooth Set.univ) (fun _ => (Regular.const _).smooth)
    Smooth.add Smooth.sub Smooth.mul d a s h u hu

variable {B : Type} [AddCommGroup B] [Module R B] [TopologicalSpace B]
    {M : Type} (H : Axes R B M)

theorem smooth_apply (d : E → F → B) (a : ∀ x y z, d x (y+z) = d x y+d x z)
    (s : ∀ x (r : R) v, d x (r • v) = r • d x v) (h : ∀ v, SmoothMap H (fun x => d x v))
    (u : E → F) (hu : SmoothMap A u) : SmoothMap H (fun x => d x (u x)) := by
  intro l
  exact smooth_eval A (fun x v => H.read l (d x v))
    (fun x y z => by rw [a,H.plus]) (fun x t v => by rw [s,H.scale])
    (fun v => h v l) u hu

theorem smooth_constant (v : F) : SmoothMap A (fun _ : E => v) :=
  fun _ => (Regular.const _).smooth

theorem smooth_minus {u v : E → F} (hu : SmoothMap A u) (hv : SmoothMap A v) :
    SmoothMap A (fun x => u x - v x) := by
  intro l
  simp only [A.sub]
  exact (hu l).sub (hv l)

theorem smooth_plus {u v : E → F} (hu : SmoothMap A u) (hv : SmoothMap A v) :
    SmoothMap A (fun x => u x + v x) := by
  intro l
  simp only [A.plus]
  exact (hu l).add (hv l)

end CutLocus47.ProjectiveNoChoice.Calculus
