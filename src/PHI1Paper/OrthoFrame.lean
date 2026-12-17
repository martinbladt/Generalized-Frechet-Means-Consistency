module
public import PHI1Paper.AtlasArticle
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




namespace AtlasConstruction
open CoordinateAtlas Energy CutEuclidean Track LocalFlow LengthConverse
set_option maxHeartbeats 4900000
set_option maxRecDepth 8200
variable {n : ℕ} {p q : X} {r s t u h l k δ σ τ ε : C}
local notation "E" => Tangent n

variable {m : ℕ} {O : Set X → Prop}

/-- The inner product at a point of an arbitrary input chart. -/
structure Positive (G : E → E → C) : Prop where
  add : ∀ x y z, G (x+y) z=G x z+G y z
  hom : ∀ c : C, ∀ x y, G (c • x) y=c*G x y
  sym : ∀ x y, G x y=G y x
  definite : ∀ x, x≠0 → 0<G x x

def insertZero (n : ℕ) : Tangent n →ₗ[C] Tangent (n+1) where
  toFun x := Fin.cons 0 x
  map_add' x y := by
    funext i
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero,Pi.add_apply,_root_.zero_add]
    | succ i => simp only [Fin.cons_succ,Pi.add_apply]
  map_smul' c x := by
    funext i
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero,Pi.smul_apply,smul_eq_mul,mul_zero,RingHom.id_apply]
    | succ i => simp only [Fin.cons_succ,Pi.smul_apply,RingHom.id_apply]

def axis (n : ℕ) : Tangent (n+1) := Fin.cons 1 (0 : Tangent n)

theorem decompose (x : Tangent (n+1)) : x=x 0 • axis n+insertZero n (Fin.tail x) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    change x 0=x 0 * (1:C) + 0
    rw [mul_one,_root_.add_zero]
  | succ i =>
    change x i.succ=x 0 * (0:C) + x i.succ
    rw [mul_zero,_root_.zero_add]

theorem split_sq (x : Tangent (n+1)) :
    normSq x=x 0*x 0+normSq (Fin.tail x : Tangent n) := by
  simp only [normSq,dot,List.finRange_succ,List.map_cons,List.map_map,List.sum_cons,
    Function.comp_def,Fin.tail]

theorem tail_bd (x : Tangent (n+1)) : norm (Fin.tail x : Tangent n)≤norm x := by
  apply le_of_cutMul_self_le_cutMul_self (norm_nonnegative _)
  rw [norm_mul_self,norm_mul_self,split_sq x]
  exact le_add_of_nonneg_left (cutMul_self_nonneg _)

theorem head_bd (x : Tangent (n+1)) : cutAbs (x 0)≤norm x := by
  apply (cutAbs_le_iff (norm_nonnegative _)).mpr
  have h : x 0*x 0≤norm x*norm x := by
    rw [norm_mul_self,split_sq]
    exact le_add_of_nonneg_right (normSq_nonnegative _)
  exact ⟨le_of_cutMul_self_le_cutMul_self (norm_nonnegative _) h,
    le_of_cutMul_self_le_cutMul_self (norm_nonnegative _) (by rw [neg_mul_neg];exact h)⟩

theorem linear_bound (T : Tangent n →ₗ[C] Tangent m) :
    ∃ K : C, 0<K ∧ ∀ x, norm (T x)≤K*norm x := by
  induction n with
  | zero =>
    refine ⟨1,CutAtomCompletion.one_positive,?_⟩
    intro x
    have e : x=0 := by funext i;exact Fin.elim0 i
    rw [e,map_zero,(norm_eq_zero_iff _).mpr rfl,(norm_eq_zero_iff _).mpr rfl,mul_zero]
  | succ n ih =>
    obtain ⟨K,p,b⟩ := ih (T.comp (insertZero n))
    refine ⟨_,add_pos_of_pos_of_nonneg p (norm_nonnegative (T (axis n))),?_⟩
    intro x
    have e := congrArg T (decompose x)
    rw [map_add,map_smul] at e
    have l := norm_add_le (x 0 • T (axis n)) (T (insertZero n (Fin.tail x)))
    rw [←e,norm_smul] at l
    have k := (b (Fin.tail x)).trans (mul_le_mul_of_nonneg_left (tail_bd x) p.le)
    exact l.trans ((join (mul_le_mul_of_nonneg_right (head_bd x) (norm_nonnegative _)) k).trans_eq
      (by ring))

variable {G : Tangent n → Tangent n → C}
theorem Positive.sub (h : Positive G) (x y z : E) : G (x-y) z=G x z-G y z := by
  rw [sub_eq_add_neg,←neg_one_smul C y,h.add,h.hom];ring

theorem Positive.zero (h : Positive G) (z : E) : G 0 z=0 := by
  have a := h.hom 0 0 z
  rwa [zeroScale,zero_mul] at a

theorem Positive.pull {T : Tangent m →ₗ[C] Tangent n} (h : Positive G)
    (i : ∀ x, T x=0 → x=0) : Positive (fun x y => G (T x) (T y)) := by
  refine ⟨?_,?_,fun _ _ => h.sym _ _,fun _ u => h.definite _ (fun e => u (i _ e))⟩
  · intro x y z;rw [map_add,h.add]
  intro c x y;rw [map_smul,h.hom]

include em in
theorem pivot {G : Tangent (n+1) → Tangent (n+1) → C} (h : Positive G) :
    ∃ u : Tangent (n+1), G u u=1 ∧ (∃ a : C, u=a • axis n) ∧
      ∃ b : C, axis n=b • u := by
  have e : axis n≠0 := by
    intro z
    have k : (1:C)=0 := (Fin.cons_zero ..).symm.trans (congrFun z 0)
    exact CutAtomCompletion.one_positive.ne' k
  have p := h.definite _ e
  let b := cutSqrt _ p.le
  have sq : b*b=G (axis n) (axis n) := cutSqrt_mul_self p.le
  have pb : 0<b := lt_of_le_of_ne (cutSqrt_nonnegative p.le) (by
    intro u;rw [←u,zero_mul] at sq;exact p.ne' sq.symm)
  obtain ⟨a,_,k⟩ := divide_pos em pb CutAtomCompletion.one_positive
  refine ⟨a • axis n,?_,⟨a,rfl⟩,b,?_⟩
  · rw [h.hom,h.sym,h.hom,←sq,show a*(a*(b*b))=(b*a)*(b*a) by ring,k,one_mul]
  rw [smul_smul,k,one_smul]

theorem orthogonal_tail {G : Tangent (n+1) → Tangent (n+1) → C}
    (h : Positive G) {u : Tangent (n+1)} (hu : G u u=1)
    (l : ∃ a : C, u=a • axis n) (r : ∃ b : C, axis n=b • u) :
    ∃ A : Tangent n →ₗ[C] Tangent (n+1), (∀ x, A x=0 → x=0) ∧ (∀ x, G (A x) u=0) ∧
      ∀ z, ∃ c : C, ∃ x, z=c • u+A x := by
  let f := insertZero n
  let A : Tangent n →ₗ[C] Tangent (n+1) :=
    { toFun := fun x => f x-G (f x) u • u
      map_add' := by
        intro x y
        rw [map_add,h.add,add_smul]
        module
      map_smul' := by
        intro c x
        rw [map_smul,h.hom,RingHom.id_apply,smul_sub,smul_smul] }
  refine ⟨A,?_,?_,?_⟩
  · intro x e
    obtain ⟨a,rfl⟩ := l
    have eq := sub_eq_zero.mp (show f x- G (f x) (a • axis n) • (a • axis n)=0 from e)
    funext i
    have k := congrFun eq i.succ
    change x i=_ at k
    rw [Pi.smul_apply,Pi.smul_apply,axis,Fin.cons_succ,Pi.zero_apply,smul_zero,smul_zero] at k
    exact k
  · intro x
    change G (f x-G (f x) u • u) u=0
    rw [h.sub,h.hom,hu,mul_one,sub_self]
  intro z
  obtain ⟨b,l⟩ := r
  refine ⟨z 0*b+G (f (Fin.tail z)) u,Fin.tail z,?_⟩
  have i := decompose z
  rw [l,smul_smul] at i
  change z=(_+_) • u+(f _-G (f _) u • u)
  rw [add_smul]
  exact i.trans (by unfold f;module)

end AtlasConstruction
end PhiMeans.ChoiceFree.PHI1.Hausdorff
