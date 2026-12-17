module
public import PHI1Paper.EightIdentification

@[expose] public section
namespace PHI1Paper.CyclicEight
open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Choice.FiniteGram PSDGram SourceCentering NormalizedCompletion
open ProperTreeCoordinates TreeRayPoints GeneralTreeGram ProjectiveGramClassification
open FourLink Shape MaskAlgebra ClusterHeights
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
private local instance : IsOrderedRing CutReal := CutScalars.orderedRing
local notation "C" => CutReal
local notation "F" => (Fin 3 → CutReal)
local notation "four" => (by decide : 2≤4)
local notation "V" => Fin 10
local notation "M" => Fin 11
attribute [local instance 4000] smallAll smallSome
variable (em : ∀ P : Prop, P ∨ ¬P)

def apartNum (a b : K) := Quartic.pos 3 (minus a b) || Quartic.pos 3 (minus b a)
def apartPoint (u v : Triple) := apartNum u.1 v.1 ||
  apartNum u.2.1 v.2.1 || apartNum u.2.2 v.2.2

include em in
theorem pos {a : K} (h : Quartic.pos 3 a=true) : 0<ev a :=
  Quartic.pos_ok em (x:=three) (root_positive pos3)
    ((pow_two _).symm.trans (sq3.trans (by rw [Int.cast_ofNat]))) a h

include em in
theorem separates {u v : Triple} (a : apartPoint u v=true) : unpack u≠unpack v := by
  have neq {x y : K} (l : apartNum x y=true) (e : ev x=ev y) : False := by
    rw [apartNum,Bool.or_eq_true] at l
    rcases l with b|b <;> have f := pos em b <;> rw [ev_sub,e,sub_self] at f <;> exact (lt_irrefl _ f)
  intro h
  rw [apartPoint,Bool.or_eq_true,Bool.or_eq_true] at a
  rcases a with (l|l)|l
  · exact neq l (congrFun h 0)
  · exact neq l (congrFun h 1)
  exact neq l (congrFun h 2)

theorem rows_distinct : ∀ i j, i≠j →
    (apartPoint (table i 3) (table j 3) || apartPoint (table i 8) (table j 8))=true :=
  by decide +kernel

include em in
theorem distinct : Function.Injective model := by
  intro i j h
  by_cases u : i=j
  · exact u
  exfalso
  have t := rows_distinct i j u
  rw [Bool.or_eq_true] at t
  have a (k : M) : point i k=point j k := by rw [←at_mark em,←at_mark em,h]
  exact t.elim (fun l => separates em l (a 3)) (fun l => separates em l (a 8))

/-- The precise finite classification on the full projective source. -/
theorem eight (f : ProjectiveTree 4 → F) :
    CyclicData em f ∧ PreservesFullCells f ↔ ∃! i, f=model i := by
  constructor
  · rintro ⟨h,p⟩
    obtain ⟨i,e⟩ := exhaustive em h p
    exact ⟨i,e,fun j g => distinct em (g.symm.trans e)⟩
  rintro ⟨i,rfl,_⟩
  exact ⟨normalized em i,cells em i⟩

def good (i : Case) := i=0 ∨ i=1 ∨ i=4 ∨ i=5
instance (i : Case) : Decidable (good i) := by unfold good;infer_instance

theorem landmark_scan : ∀ i, ∀ j k, table i j=table i k ∨
    apartPoint (table i j) (table i k)=true := by decide +kernel

set_option synthInstance.maxSize 8192 in
theorem pattern : ∀ i, (good i ↔ ∀ j k, table i j=table i k → j=k) ∧
    ((i=2 ∨ i=7) → table i 3=table i 1 ∧ table i 5=table i 4 ∧ table i 6=table i 2) ∧
    ((i=3 ∨ i=6) → table i 3=table i 2 ∧ table i 5=table i 1 ∧ table i 6=table i 4) ∧
    ((i=6 ∨ i=7) ↔ table i 8=table i 7 ∧ table i 9=table i 7 ∧ table i 10=table i 7) :=
  by decide +kernel

theorem coincide (i : Case) (j k : M) :
    model i (mark em j)=model i (mark em k) ↔ table i j=table i k := by
  have e : model i (mark em j)=model i (mark em k) ↔ point i j=point i k := by
    rw [←at_mark em,←at_mark em,grow_inj.eq_iff]
  rw [e]
  refine ⟨?_,fun a => congrArg unpack a⟩
  intro h
  exact (landmark_scan i j k).elim id (fun a => (separates em a h).elim)

theorem landmarks (i : Case) :
    Function.Injective (fun j => model i (mark em j)) ↔ i=0 ∨ i=1 ∨ i=4 ∨ i=5 := by
  exact ⟨fun h => (pattern i).1.mpr (fun j k p => h ((coincide em i j k).mpr p)),
    fun h j k g => (pattern i).1.mp h j k ((coincide em i j k).mp g)⟩

end PHI1Paper.CyclicEight
