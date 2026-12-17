module
public import PHI1Paper.VaryScalar
public import PHI1Paper.PolynomialSlices

@[expose] public section
namespace PHI1Paper.Specialize
open PhiMeans.ChoiceFree PHI1ACFree CompactAnalysis
open AlgebraicSelection
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (BracketedReal.ofBase : Q → C)
private local instance : IsOrderedRing C := CutScalars.orderedRing
private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
variable (em : ∀ P : Prop, P ∨ ¬P)
variable {I : Type} {s : I → Prop}

open BracketedReal
variable {X : Type} {U : Nearby X} {u : I → C} {a : C}

theorem Poly.varies {p} (h : Poly s p) {v : X → I → C}
    (hv : ∀ i, Varies U (fun t => v t i) (u i)) : Varies U (fun t => p (v t)) (p u) := by
  induction h with
  | lit z => exact fixed U _
  | var i _ => exact hv i
  | add _ _ h k => exact h.add k
  | sub _ _ h k => exact h.sub k
  | mul _ _ h k => exact h.mul k

theorem Poly.cont {p} (h : Poly s p) (u : I → C) : Varies (atVec u) p (p u) :=
  h.varies (v:=fun v => v) (component u)

theorem Deg.left {n} {f : Slice I} (h : Deg s n f) (u : I → C) (x : C) :
    Varies (atVec u) (fun v => f v x) (f u x) := by
  induction h with
  | nil => exact fixed _ _
  | step _ a ih => exact ih.add ((a.cont u).mul (fixed _ _))

theorem Deg.right {n} {f : Slice I} (h : Deg s n f) (u : I → C) (x : C) :
    Varies (scalarAt x) (f u) (f u x) := by
  induction h with
  | nil => exact fixed _ _
  | @step n f a hf ha ih => exact ih.add ((fixed _ (a u)).mul ((scalar x).pow n))

theorem nz_split {x : C} (h : x≠0) (t : 0≤x ∨ x≤0) : 0<x ∨ 0< -x := by
  rcases t with p|p
  · exact .inl (lt_of_le_of_ne p h.symm)
  exact .inr (neg_pos.mpr (lt_of_le_of_ne p h))

include em in
theorem Varies.pos {f : X → C} (h : Varies U f a) (l : 0<a) :
    U.holds (fun v => 0<f v) := by
  obtain ⟨ε,p,r⟩ := CutScalars.positive_lower_of_pos em l
  refine U.imp (h ε p) ?_
  intro v t
  rcases em (f v≤0) with z|z
  · have b := ((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr p.le)).mp t).1.trans
      (BracketedReal.add_le_add z (_root_.le_refl _))
    rw [_root_.zero_add] at b
    exact (lt_irrefl ε (b ε r)).elim
  exact lt_of_le_of_ne (CutScalars.le_of_not_reverse_le z) (fun b => z b.ge)

include em in
theorem Varies.nz {f : X → C} (h : Varies U f a) (l : a≠0) :
    U.holds (fun v => f v≠0) := by
  rcases nz_split l (cut_le_total_of_em em _ _) with t|t
  · exact U.imp (h.pos em t) (fun _ z => z.ne')
  exact U.imp (h.neg.pos em t) (fun _ z => (neg_pos.mp z).ne)

include em in
theorem intermediate {f : C → C} (cont : ∀ x, Varies (scalarAt x) f (f x))
    {a b : C} (h : a≤b) (l : f a≤0) (r : 0≤f b) :
    ∃ x, a≤x ∧ x≤b ∧ f x=0 := by
  apply cutScalar_intermediateValue_of_localModulus em f _ _ _ h l r
  intro t _ _ ε p
  obtain ⟨δ,d,g⟩ := cont t ε p
  exact ⟨δ,d,fun y _ _ w => g y w⟩

theorem positive_gap {δ : Q} (p : 0<δ) : 0<q δ :=
  lt_of_le_of_ne (ofBase_le_iff.mpr p.le)
    (fun h => (not_le_of_gt p) (ofBase_le_iff.mp h.ge))

theorem bracket (r : C) {δ : Q} (p : 0<δ) {x : C} :
    gap r x≤q δ ↔ r-q δ ≤ x ∧ x ≤ r+q δ := by
  rw [gap,cutDistanceData_dist_le_iff (positive_gap p).le]
  exact and_congr_left' sub_le_iff_le_add.symm

end PHI1Paper.Specialize

