module
public import PHI1Paper.RawChange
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

variable {F B : LocalChart X n} {O : Set X → Prop}
  {S : X → X} {x₀ y₀ : Tangent n} {T U : Tangent n ≃ₗ[C] Tangent n} {R r₁ : C}

variable {J : Set (LocalChart X n)} {v z : Tangent n}

/-- The negative identity differential in any one chart at the fixed
point. The chart can be nonorthogonal and its origin is arbitrary. -/
def Reversing (F : LocalChart X n) (S : X → X) (x : E) :=
  ∀ ε : C, 0<ε → ∃ δ : C, 0<δ ∧ ∀ z∈F.region, norm (z-x)≤δ →
    ∀ w∈F.region, S (F.put z)=F.put w → norm (w-x+(z-x))≤ε*norm (z-x)

def Reflections (J : Set (LocalChart X n)) (O : Set X → Prop) :=
  ∀ p, ∃ S : X → X, S p=p ∧ (∀ x, S (S x)=x) ∧ ContinuousIn O S ∧
    (∀ F∈J, ∀ B∈J, Preserves S F B) ∧
    ∃ F∈J, ∃ x∈F.region, F.put x=p ∧ Reversing F S x

include em in
theorem Reflections.transport (h : Reflections J O) (a : Atlas J O) :
    CoordinateAtlas.Symmetries (orthogonalCharts J) O := by
  intro p
  obtain ⟨S,e,b,c,t,F,j,x,v,m,w⟩ := h p
  refine ⟨S,e,⟨b,c,?_⟩,?_⟩
  · rintro _ ⟨A,i,_,_,_,u,rfl⟩ _ ⟨B,k,_,_,_,l,rfl⟩
    exact (t A i B k).transition em (a.patch A i) (a.patch B k) c u l
  have o := a.patch _ j
  obtain ⟨T,R,u⟩ := adapt em o v
  refine ⟨_,⟨F,j,x,T,R,u,rfl⟩,?_,?_⟩
  · change F.put (shift x T 0)=p
    rw [shift_zero,m]
  have g : S (F.put x)=F.put x := by rw [m,e]
  obtain ⟨d,q,r⟩ := near o o c v v g
  intro ε pe
  obtain ⟨η,s,z⟩ := sandwich em T T pe
  obtain ⟨δ,pd,k⟩ := w η s
  obtain ⟨l,i,f,y,_⟩ := smaller em q pd pd
  obtain ⟨β,pβ,g₀⟩ := little em T i
  refine ⟨β,pβ,?_⟩
  intro b ib hb
  have u₀ := u.inside b ib
  have e₀ : norm (shift x T b-x)≤l := by rw [shift,add_sub_cancel_left];exact g₀ b hb
  obtain ⟨a,t,e⟩ := r _ u₀ (e₀.trans f)
  have m := k _ u₀ (e₀.trans y) _ t e
  rw [shift,add_sub_cancel_left] at m
  have h := z _ _ m
  rw [map_add,T.symm_apply_apply] at h
  change norm (unshift x T (F.get (S (F.put (shift x T b))))+b)≤_
  rw [e,o.inverse _ t]
  exact h

end AtlasConstruction
end PhiMeans.ChoiceFree.PHI1.Hausdorff
