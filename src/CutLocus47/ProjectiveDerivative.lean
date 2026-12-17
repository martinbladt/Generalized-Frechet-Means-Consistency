module
public import CutLocus47.ProjectiveAtlas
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

theorem center {A : Type} [TopologicalSpace A] {U : Set A} {z : A} (h : U ∈ 𝓝 z) : z ∈ U := by
  obtain ⟨_,hs,_,hz⟩ := open_basis.mp h
  exact hs hz

/-- A simultaneous linear differential with a jointly continuous first divided
difference on the full domain of admissible triples. -/
structure Differential (R : Type) [CommRing R] [TopologicalSpace R]
    [Module R E] [Module R F] (U : Set E) (f : E → F) (d : E → E → F) : Prop where
  add : ∀ x ∈ U, ∀ u v, d x (u+v) = d x u + d x v
  scale : ∀ x ∈ U, ∀ (a : R) v, d x (a • v) = a • d x v
  extension : ∃ q : E × E × R → F, (∀ z ∈ steps R U, ContinuousAt q z) ∧
    (∀ x ∈ U, ∀ v, q (x,v,0) = d x v) ∧
    ∀ x v t, (x,v,t) ∈ steps R U → f (x+t • v) = f x + t • q (x,v,t)

/-- A quotient identity near zero suffices for the global witness in Slope.
Outside the neighborhood the algebraic correction supplies the missing values. -/
theorem local_slope {f q : R → F} {v : F} (hc : ContinuousAt q 0) (hv : q 0 = v)
    {S : Set R} (hs : S ∈ 𝓝 (0:R)) (he : ∀ t ∈ S, f t = f 0 + t • q t) : Slope f v := by
  let z := fun t => q t + recip t • (f t - (f 0 + t • q t))
  have hz : ∀ t ∈ S, z t = q t := by
    intro t ht
    unfold z
    rw [he t ht,sub_self,smul_zero,add_zero]
  have h0 := hz 0 (center hs)
  refine ⟨z,?_,h0.trans hv,?_⟩
  · intro U hu
    rw [h0] at hu
    apply mem_of_superset (inter_mem hs (hc hu))
    rintro t ⟨ht,hu'⟩
    change z t ∈ U
    rwa [hz t ht]
  · intro t
    rcases EqCases.split t 0 with h|h
    · rw [h,zero_smul,add_zero]
    unfold z
    rw [smul_add,smul_smul,mul_comm t,law _ h,one_smul,← add_assoc,add_sub_cancel]

theorem local_unique [Separated F] [ClusterZero R] {f g : R → F} {v w : F}
    (hf : Slope f v) (hg : Slope g w) {S : Set R} (hs : S ∈ 𝓝 (0:R))
    (he : ∀ t ∈ S, f t = g t) : v = w := by
  obtain ⟨q,hc,hq,hh⟩ := hf
  refine Slope.unique (local_slope hc hq hs ?_) hg
  intro t ht
  rw [← he t ht,← he 0 (center hs),hh t]

theorem Differential.curve [PathActions R E] {f : E → F} {d : E → E → F} {U : Set E}
    (h : Differential R U f d) {z : R → E} {w : E} (hz : Slope z w) (hu : U ∈ 𝓝 (z 0)) :
    Slope (fun t => f (z t)) (d (z 0) w) := by
  obtain ⟨q,hc,hq,hh⟩ := h.extension
  have hs : z ⁻¹' U ∈ 𝓝 (0:R) := hz.cont hu
  have h0 := center hu
  obtain ⟨b,hb,rfl,he⟩ := hz
  let a := fun t => (z 0,b t,t)
  have ha : ContinuousAt a 0 := by
    have aux {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
        {u : R → A} {v : R → B} (hu : ContinuousAt u 0) (hv : ContinuousAt v 0) :
        ContinuousAt (fun t => (u t,v t)) 0 := by
      intro S hS
      obtain ⟨W,hW,ho,hw⟩ := open_basis.mp hS
      obtain ⟨M,N,hm,hn,hm',hn',hsub⟩ := ho _ hw
      have h1 : u ⁻¹' M ∈ 𝓝 (0:R) := hu (open_basis.mpr ⟨M,Set.Subset.rfl,hm,hm'⟩)
      have h2 : v ⁻¹' N ∈ 𝓝 (0:R) := hv (open_basis.mpr ⟨N,Set.Subset.rfl,hn,hn'⟩)
      change (fun t => (u t,v t)) ⁻¹' S ∈ 𝓝 (0:R)
      exact mem_of_superset (inter_mem h1 h2) (fun t h => hW (hsub (show (u t,v t) ∈ Set.prod M N from ⟨h.1,h.2⟩)))
    exact aux const_cont (aux hb self_cont)
  have hh0 : a 0 ∈ steps R U := ⟨h0,by simpa only [a,zero_smul,add_zero] using h0⟩
  refine local_slope (at_comp (g := q) (f := a) (hc _ hh0) ha) (hq _ h0 _) hs ?_
  intro t ht
  have hm : (z 0,b t,t) ∈ steps R U := ⟨h0,(he t) ▸ (show z t ∈ U from ht)⟩
  exact (congrArg f (he t)).trans (hh _ _ _ hm)

/-- A finite coordinate presentation, used only to assemble first differences. -/
structure Axes (R : Type) [CommRing R] [TopologicalSpace R] (F L : Type)
    [AddCommGroup F] [Module R F] [TopologicalSpace F] where
  read : L → F → R
  fill : (L → R) → F
  decode : ∀ a l, read l (fill a) = a l
  separate : ∀ y z, (∀ l, read l y = read l z) → y = z
  plus : ∀ l y z, read l (y+z) = read l y + read l z
  scale : ∀ l (t : R) y, read l (t • y) = t * read l y
  cont : ∀ {X : Type} [TopologicalSpace X] {g : X → F} {x : X},
    (∀ l, ContinuousAt (fun u => read l (g u)) x) → ContinuousAt g x
  collect : ∀ {Y : Type} (P : L → Y → Prop), (∀ l, ∃ y, P l y) → ∃ a : L → Y, ∀ l, P l (a l)


theorem section_reg {U : Set E} {q : E × E × R → R} (h : Regular (steps R U) q) (v : E) :
    Regular U (fun x => q (x,v,0)) := by
  generalize he : steps R U = V at h
  have hm : ∀ x ∈ U, (x,v,(0:R)) ∈ V := by
    rw [← he]
    exact fun x hx => ⟨hx,by simpa only [zero_smul,add_zero] using hx⟩
  clear he
  induction h with
  | const => exact .const _
  | lin f hc ha hs =>
    have hl : Regular U (fun x => f (x,0,0)) :=
      .lin _ (hc.comp (continuous_product_pair _ _ (show Continuous (id : E → E) from
        ⟨fun _ h => h⟩) (continuous_constant ((0:E),(0:R)))))
        (fun x y => by simpa only [Prod.mk_add_mk,zero_add] using ha (x,0,0) (y,0,0))
        (fun r x => by simpa only [Prod.smul_mk,smul_zero] using hs r (x,0,0))
    have hh : (fun x => f (x,v,0)) = (fun x => f (x,0,0) + f (0,v,0)) := by
      funext x
      rw [← ha]
      simp only [Prod.mk_add_mk,add_zero,zero_add]
    rw [hh]
    exact hl.add (.const _)
  | add _ _ a b => exact .add a b
  | mul _ _ a b => exact .mul a b
  | inv _ hp ih => exact .inv ih (fun x hx => hp _ (hm x hx))

theorem vector_diff {L : Type} (A : Axes R F L) {U : Set E} {f : E → F}
    (hf : ∀ l, Regular U (fun x => A.read l (f x))) :
    ∃ d, Differential R U f d ∧ ∀ v l, Regular U (fun x => A.read l (d x v)) := by
  obtain ⟨q,hq⟩ := A.collect (fun l (q : E × E × R → R) =>
    Regular (steps R U) q ∧ Extends U (fun x => A.read l (f x)) q ∧ LinearAtZero U q)
    (fun l => (hf l).difference)
  let b := fun z => A.fill (fun l => q l z)
  have read (z : E × E × R) (l : L) : A.read l (b z) = q l z := A.decode _ l
  refine ⟨fun x v => b (x,v,0),⟨?_,?_,b,?_,fun _ _ _ => rfl,?_⟩,?_⟩
  · intro x hx u v
    apply A.separate
    intro l
    rw [A.plus,read,read,read]
    exact ((hq l).2.2 x hx).1 u v
  · intro x hx r v
    apply A.separate
    intro l
    rw [A.scale,read,read]
    exact ((hq l).2.2 x hx).2 r v
  · intro z hz
    apply A.cont
    intro l
    simp only [read]
    exact (hq l).1.atPoint hz
  · intro x v t h
    apply A.separate
    intro l
    rw [A.plus,A.scale,read]
    exact (hq l).2.1 x v t h
  · intro v l
    simp only [read]
    exact section_reg (hq l).1 v

end CutLocus47.ProjectiveNoChoice.Calculus
