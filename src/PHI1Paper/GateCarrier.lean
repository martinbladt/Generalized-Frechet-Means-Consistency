module
public import PHI1Paper.SetPopulation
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

/-- A small covering family is enough. No representative of a given
quotient has to be chosen by a global operation. -/
theorem indices (S : ZFSet.{u}) :
    ∃ I : Type u, ∃ j : I → ZFSet.{u}, ∀ x ∈ S, ∃ i, j i = x :=
  Quotient.inductionOn S fun a => by
    refine ⟨a.Type,fun i => ZFSet.mk (a.Func i),?_⟩
    intro y
    induction y using Quotient.inductionOn
    rintro ⟨i,h⟩
    exact ⟨i,Quotient.sound h.symm⟩

/-- Each element is coded by its full fibre, including every copy in
the presenting family. The inverse is obtained by bounded separation. -/
theorem small_carrier (S : ZFSet.{u}) :
    ∃ I : Type u, ∃ Z : Set (Set I), Nonempty (SetTarget.El S ≃ ↥Z) := by
  obtain ⟨I,j,s⟩ := indices S
  let f (x : SetTarget.El S) : Set I := {i | j i=x.val}
  have inj : Function.Injective f := by
    intro x y h
    obtain ⟨i,r⟩ := s x.val x.property
    have t : i∈f y := h ▸ (show i∈f x from r)
    exact Subtype.ext (r.symm.trans t)
  let Z := Set.range f
  have u (y : ↥Z) : ∃! x, f x=y.val := by
    obtain ⟨x,p⟩ := y.property
    exact ⟨x,p,fun z h => inj (h.trans p.symm)⟩
  let g (y : ↥Z) := SetTarget.extract S (fun x => f x=y.val) (u y)
  have e (y : ↥Z) : f (g y)=y.val :=
    SetTarget.extract_spec S (fun x => f x=y.val) (u y)
  exact ⟨I,Z,⟨⟨fun x => ⟨f x,x,rfl⟩,g,fun x => inj (e ⟨f x,x,rfl⟩),
    fun y => Subtype.ext (e y)⟩⟩⟩

end AtlasConstruction
end PhiMeans.ChoiceFree.PHI1.Hausdorff
