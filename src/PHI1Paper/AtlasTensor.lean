module
public import PHI1Paper.AtlasCalculus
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

variable {J : Set (Frame X n)} {O : Set X → Prop}
  {f g : Frame X n} {γ η : C → X}

variable {G : Tangent n → Tangent n → Tangent n → C}
  {D : Tangent n → Tangent n → Tangent n → Tangent n → C}
  {H : Tangent n → Tangent n → Tangent n → C}

theorem Field.pair_add (a : Field f G D H) (x v b : E) :
    G x (v+b) (v+b)=G x v v+2*G x v b+G x b b := by
  rw [a.add,a.symm x v (v+b),a.symm x b (v+b),a.add,a.add,a.symm x b v]
  ring

theorem Field.pair_scale (a : Field f G D H) (x v b : E) (c d : C) :
    G x (c • v) (d • b)=c*d*G x v b := by
  rw [a.hom,a.symm x v,a.hom,a.symm x b]
  ring

theorem Field.pair_sub (a : Field f G D H) (x v b : E) :
    G x (v-b) (v-b)=G x v v-2*G x v b+G x b b := by
  rw [sub_eq_add_neg,←neg_one_smul C b,a.pair_add,a.pair_scale,a.symm x v ((-1:C) • b),
    a.hom,a.symm x b v]
  ring

theorem sqrt_unique {a b : C} (p : 0≤a) (q : 0≤b) (e : a*a=b*b) : a=b :=
  BracketedReal.le_antisymm (le_of_cutMul_self_le_cutMul_self q e.le)
    (le_of_cutMul_self_le_cutMul_self p e.ge)

include em in
theorem Field.laws (a : Field f G D H) : NormLaws f := by
  refine ⟨a.nonnegative,?_,?_,?_⟩
  · intro x v i z
    rcases em (v=0) with e|e
    · exact e
    have h := a.positive x v i e
    rw [←a.square _ _ i,z,zero_mul] at h
    exact (not_le_of_gt h le_rfl).elim
  · intro x v i c pc
    apply sqrt_unique (a.nonnegative _ _ i) (mul_nonneg pc (a.nonnegative _ _ i))
    rw [a.square _ _ i,a.pair_scale,←a.square _ _ i]
    ring
  intro x v i
  apply sqrt_unique (a.nonnegative _ _ i) (a.nonnegative _ _ i)
  rw [a.square _ _ i,a.square _ _ i,←neg_one_smul C v,a.pair_scale]
  ring

include em in
theorem Field.triangle (a : Field f G D H) (x v w : E) (i : norm x≤f.radius) :
    f.speed x (v+w)≤f.speed x v+f.speed x w := by
  have m := a.laws em
  have hv := a.nonnegative x v i
  have hw := a.nonnegative x w i
  rcases em (f.speed x v=0) with b|b
  · rw [b,m.definite x v i b,_root_.zero_add,_root_.zero_add]
  rcases em (f.speed x w=0) with c|c
  · rw [c,m.definite x w i c,_root_.add_zero,_root_.add_zero]
  have pv := lt_of_le_of_ne hv (Ne.symm b)
  have pw := lt_of_le_of_ne hw (Ne.symm c)
  have h := CutScalars.product_positive em _ _ pv pw
  have l : G x v w≤f.speed x v*f.speed x w := by
    have z := cutMul_self_nonneg (f.speed x (f.speed x w • v-f.speed x v • w))
    rw [a.square _ _ i,a.pair_sub,a.pair_scale,a.pair_scale,a.pair_scale,←a.square _ v i,←a.square _ w i] at z
    apply le_of_cut_mul_le_mul_right (CutScalars.positive_lower_of_pos em
      (CutScalars.product_positive em _ _ (pos (by decide : 0<2)) h))
    exact calc_le z (by ring)
  apply le_of_cutMul_self_le_cutMul_self (BracketedReal.add_nonneg hv hw)
  rw [a.square _ _ i,a.pair_add,←a.square _ v i,←a.square _ w i]
  exact calc_le (scale 2 l) (by ring)

include em in
theorem Field.metric (a : Field f G D H) : MetricNorm G f.speed f.radius :=
  ⟨a.nonnegative,a.square,(a.laws em).hom,a.triangle em⟩

include em in
theorem Field.regular (a : Field f G D H) (p : 0<f.radius) : ∃ K, Regular G D f.radius K := by
  obtain ⟨L,pl,l⟩ := a.d_cont.cap em p (fun _ =>
    mul_nonneg (mul_nonneg (norm_nonnegative _) (norm_nonnegative _)) (norm_nonnegative _))
  obtain ⟨M,pm,m⟩ := a.h_cont.cap em p (fun _ =>
    mul_nonneg (normSq_nonnegative _) (normSq_nonnegative _))
  refine ⟨L+M,p,add_pos_of_pos_of_nonneg pl pm.le,a.centre,
    fun x v b => ⟨a.pair_add x v b,a.pair_sub x v b⟩,a.opposite,?_,
    fun x u v b i j => (a.first x u v b i j).uniform em,?_⟩
  · intro x u v b i
    have w : 0≤norm u*norm v*norm b :=
      mul_nonneg (mul_nonneg (norm_nonnegative _) (norm_nonnegative _)) (norm_nonnegative _)
    have h : cutAbs (D x u v b)≤L*(norm u*norm v*norm b) := l x i (u,v,b)
    exact ((le_cutAbs _).trans h).trans (calc_le (mul_nonneg pm.le w) (by ring))
  intro x u v i j
  refine ⟨_,(a.second _ _ _ i j).uniform em,?_⟩
  intro t pt t1
  have h : norm (x+t • u)≤f.radius := by
    rw [show x+t • u=blend x (x+u) t by unfold blend;module]
    exact norm_blend i j pt t1
  have w := mul_nonneg (normSq_nonnegative u) (normSq_nonnegative v)
  have k : cutAbs (H (x+t • u) u v)≤M*(normSq u*normSq v) := m _ h (u,v)
  have g : cutAbs (H (x+t • u) u v)≤(L+M)*normSq u*normSq v :=
    k.trans (calc_le (mul_nonneg pl.le w) (by ring))
  exact ⟨(le_cutAbs _).trans g,(le_cutAbs _).trans ((cutAbs_neg _).trans_le g)⟩

end CoordinateAtlas
end PhiMeans.ChoiceFree.PHI1.Hausdorff
