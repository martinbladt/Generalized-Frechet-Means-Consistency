module
public import PHI1Paper.LocalAnnuli
@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1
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

namespace Annuli
open Spread
open PHI1Paper.CutUniqueValue
open PHI1ACFree
set_option maxHeartbeats 2000000
variable (em : ∀ P : Prop, P ∨ ¬P)
variable {X : Type} {d : DistanceData C X}
open Hausdorff PHI1Paper.Specialize

open LengthConverse
variable {p : X} {T : Set X}


variable {a : ℕ → C} {φ : C → C}

def Flag (P : Prop) (x : C) := (P ∧ x=0) ∨ (¬P ∧ x=1)
include em in
theorem unique_flag (P : Prop) : ∃! x, Flag P x := by
  rcases em P with t|t
  · refine ⟨0,Or.inl ⟨t,rfl⟩,fun y u => ?_⟩
    exact u.elim (fun h => h.2) (fun h => (h.1 t).elim)
  refine ⟨1,Or.inr ⟨t,rfl⟩,fun y u => ?_⟩
  exact u.elim (fun h => (t h.1).elim) (fun h => h.2)

def flag (P : Prop) : C := ofUnique (Flag P) (unique_flag em P)
theorem flag_yes {P : Prop} (u : P) : flag em P=0 :=
  ofUnique_eq _ _ _ (Or.inl ⟨u,rfl⟩)
theorem flag_no {P : Prop} (u : ¬P) : flag em P=1 :=
  ofUnique_eq _ _ _ (Or.inr ⟨u,rfl⟩)

include em in
theorem propagate (length : Intrinsic d) (P : X → Prop)
    (openBoth : ∀ x, ∃ r : Q, 0<r ∧ ∀ y, d.dist x y≤ofBase r → (P x ↔ P y))
    {x : X} (px : P x) (y : X) : P y := by
  rcases em (P y) with sy|sy
  · exact sy
  apply False.elim
  obtain ⟨γ,h0,h1,cont,_⟩ := length x y 1 ConstructiveRational.zero_lt_fraction_one
  let f (t : C) := flag em (P (γ t))
  have a : f 0=0 := by unfold f;rw [h0,flag_yes em px]
  have b : f 1=1 := by unfold f;rw [h1,flag_no em sy]
  obtain ⟨s,t,u⟩ := UniformSimpleApproximation.exists_rational_half ConstructiveRational.zero_lt_fraction_one
  have v : (ofBase s:C)+(ofBase s:C)=1 := by rw [←ofBase_add,u];rfl
  have g : (0:C)<ofBase s := positive_gap t
  have k : (ofBase s:C)<1 := (lt_add_of_pos_right _ g).trans_eq v
  obtain ⟨r,_,_,e⟩ := cutScalar_intermediateValue_of_localModulus em f 0 1 (ofBase s) one
    (a.trans_le g.le) (k.le.trans_eq b.symm) (by
      intro r pr lr ε pe
      obtain ⟨δ,pδ,j⟩ := openBoth (γ r)
      obtain ⟨η,pη,l⟩ := cont r pr lr δ pδ
      refine ⟨η,pη,fun z pz lz d₁ => ?_⟩
      have eq : f r=f z := congrArg (flag em) (propext (j _ (l z pz lz d₁)))
      rw [eq,(cutDistanceData.eq_zero_iff _ _).mpr rfl]
      exact ofBase_le_iff.mpr pe.le)
  rcases em (P (γ r)) with i|i
  · exact g.ne ((flag_yes em i).symm.trans e)
  exact k.ne (e.symm.trans (flag_no em i))

theorem counterloss (length : Intrinsic d) (loc : ∀ x, CompactAt d x)
    (h : Spaced a) (no : ¬LocalHits d a) : Transfer d (ramp em h) := by
  letI : MeasurableSpace X := cutBorelSpace d
  rintro μ _ ⟨x,hx⟩
  refine propagate em length (FiniteAt μ d (ramp em h)) ?_ hx
  intro p
  obtain ⟨r,s,pr,ps,b,j⟩ := room_near (loc p)
  refine ⟨r,pr,fun y e => ?_⟩
  have k := (BracketedReal.add_le_add e e).trans b
  have l : d.dist y p+d.dist y p≤ofBase s := by rw [d.symmetric y p];exact k
  exact ⟨nearby em h no ps (j y e) p l μ,
    nearby em h no ps (j p (((d.eq_zero_iff p p).mpr rfl).trans_le (ofBase_le_iff.mpr pr.le))) y k μ⟩

include em in
theorem local_necessary (length : Intrinsic d) (loc : ∀ x, CompactAt d x)
    (c : Converse d) : LocalTest d := by
  intro a h
  rcases em (LocalHits d a) with ok|no
  · exact ok
  exact (unbounded em h (c _ (admissible em h) (counterloss em length loc h no))).elim

end Annuli

end PhiMeans.ChoiceFree.PHI1
