module
public import PHI1Paper.OrthoFrame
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

variable {G : Tangent n → Tangent n → C}

theorem Positive.pythagoras (h : Positive G) {e v : E}
    (p : G e e=1) (q : G v e=0) (c : C) : G (c • e+v) (c • e+v)=c*c+G v v := by
  have m : G v (c • e)=0 := by rw [h.sym,h.hom,h.sym e v,q,mul_zero]
  have b : G (c • e) (c • e)=c*c := by rw [h.hom,h.sym,h.hom,p,mul_one]
  rw [h.add,h.sym (c • e) (c • e+v),h.sym v (c • e+v),h.add,h.add,b,m,h.sym (c • e) v,m]
  ring

include em in
/-- Orthogonalize one direction at a time. The induction constructs
a surjective map, so it gives a change of coordinates in the same dimension. -/
theorem orthogonalize (h : Positive G) :
    ∃ T : Tangent n →ₗ[C] Tangent n, Function.Surjective T ∧ ∀ v, G (T v) (T v)=normSq v := by
  induction n with
  | zero =>
    refine ⟨LinearMap.id,fun x => ⟨x,rfl⟩,?_⟩
    intro x
    have e : x=0 := by funext i;exact Fin.elim0 i
    rw [e,map_zero,h.zero,(normSq_eq_zero_iff _).mpr rfl]
  | succ n ih =>
    obtain ⟨u,p,l,r⟩ := pivot em h
    obtain ⟨A,i,k,a⟩ := orthogonal_tail h p l r
    obtain ⟨M,q,e⟩ := ih (h.pull (T:=A) i)
    let T : Tangent (n+1) →ₗ[C] Tangent (n+1) :=
      { toFun := fun x => x 0 • u + A (M (Fin.tail x))
        map_add' := by
          intro x y
          have z : (Fin.tail (x+y) : Tangent n)=Fin.tail x+Fin.tail y := rfl
          rw [z,map_add,map_add,Pi.add_apply,add_smul]
          module
        map_smul' := by
          intro c x
          have z : (Fin.tail (c • x) : Tangent n)=c • Fin.tail x := rfl
          rw [z,map_smul,map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
            smul_add,smul_smul] }
    refine ⟨T,?_,?_⟩
    · intro z
      obtain ⟨c,x,g⟩ := a z
      obtain ⟨y,t⟩ := q x
      refine ⟨Fin.cons c y,?_⟩
      change c • u+A (M y)=z
      rw [t,←g]
    intro x
    change G (x 0 • u+A (M (Fin.tail x))) (x 0 • u+A (M (Fin.tail x)))=_
    rw [h.pythagoras p (k _),e,split_sq x]

include em in
theorem orthonormal (h : Positive G) :
    ∃ T : Tangent n ≃ₗ[C] Tangent n, ∀ v, G (T v) (T v)=normSq v := by
  obtain ⟨T,q,e⟩ := orthogonalize em h
  have inj : Function.Injective T := by
    intro x y i
    have z := e (x-y)
    have d : T (x-y)=T x-T y := by
      rw [sub_eq_add_neg,←neg_one_smul C y,map_add,map_smul,neg_one_smul,sub_eq_add_neg]
    rw [d,i,sub_self,h.zero] at z
    exact sub_eq_zero.mp ((normSq_eq_zero_iff _).mp z.symm)
  obtain ⟨get,law⟩ := coordinate_descriptions (Fin n)
  have a (x : E) : ∃! v, T v=x := by
    obtain ⟨v,k⟩ := q x
    exact ⟨v,k,fun _ z => inj (z.trans k.symm)⟩
  let N := fun x => get (fun v => T v=x) (a x)
  have ri (x : E) : T (N x)=x := law _ (a x)
  let U : Tangent n ≃ₗ[C] Tangent n :=
    { T with
      invFun := N
      left_inv := fun x => inj (ri (T x))
      right_inv := ri }
  exact ⟨U,e⟩

end AtlasConstruction
end PhiMeans.ChoiceFree.PHI1.Hausdorff
