module
public import PHI1Paper.TreeBottleneck
@[expose] public section

namespace PHI1Paper.Tripod
open PhiMeans.ChoiceFree PHI1ACFree MaskAlgebra ClusterHeights
open ProperTreeCoordinates TreeRayPoints TreeRayCoordinateBridge NormalizedCompletion SourceCentering
open TreeSourceCompactness SourceMetric SourceConeMetric SourceEuclidean FiniteCutContinuity FiniteCoordinateCompactness
open PHI1ACFree.CompactAnalysis
open BracketedReal (cutDistanceData)
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 2300000
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
private local instance : IsOrderedRing C := CutScalars.orderedRing
private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
variable (em : ∀ P : Prop, P ∨ ¬P)
variable {n : ℕ} {S : Set (Matrix C n)} {x y z : Matrix C n} {l m : C}

def attach (H : C) (x : Matrix C n) : Matrix C (n+1) :=
  Fin.cases (Fin.cases 0 (fun _ => H)) (fun i => Fin.cases H (x i))

def tailM (x : Matrix C (n+1)) : Matrix C n := fun i j => x i.succ j.succ

def box (H : C) (x : Matrix C n) := Ultra x ∧ ∀ i j, x i j≤H

theorem attach_box {H : C} (p : 0≤H) (d : box H x) : box H (attach H x) := by
  obtain ⟨⟨diag,sym,pos,h⟩,b⟩ := d
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro i; cases i using Fin.cases with
    | zero => rfl
    | succ i => exact diag i
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> first | rfl | exact sym _ _
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> first | exact le_rfl | exact p | exact pos _ _
  · intro i j k
    cases i using Fin.cases <;> cases j using Fin.cases <;> cases k using Fin.cases <;>
      first | exact .inl le_rfl | exact .inr le_rfl | exact .inl p | exact .inl (b _ _) | exact h _ _ _
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> first | exact le_rfl | exact p | exact b _ _

theorem fsconst (k : ℕ) (H : C) : finSum (fun _ : Fin k => H)=(k:C)*H := by
  induction k with
  | zero => rw [Nat.cast_zero,zero_mul];rfl
  | succ k ih =>
    change H+finSum (fun _ : Fin k => H)=_
    rw [ih,Nat.cast_succ];ring

theorem attach_sum (H : C) (x : Matrix C n) :
    matSum (attach H x)=matSum x+2*(n:C)*H := by
  change 0+finSum (fun _ : Fin n => H)+finSum (fun i : Fin n => H+finSum (x i))=_
  rw [MaskAlgebra.finSum_add,fsconst]
  unfold matSum;ring

theorem tail_reduces (a b : Matrix C (n+1)) :
    squaredDistance (tailM a) (tailM b)≤squaredDistance a b := by
  let u := fun i j => (a i j-b i j)*(a i j-b i j)
  have p (i j) : 0≤u i j := BracketedReal.cutMul_self_nonneg _
  apply mul_le_mul_of_nonneg_left _ (natInverse_positive (by decide : 0<2)).le
  change finSum (fun i : Fin n => finSum (fun j : Fin n => u i.succ j.succ)) ≤
    finSum (u 0)+finSum (fun i : Fin n => u i.succ 0+finSum (fun j : Fin n => u i.succ j.succ))
  rw [MaskAlgebra.finSum_add]
  exact (le_add_of_nonneg_left (finSum_nonnegative _ (fun i => p i.succ 0))).trans
    (le_add_of_nonneg_left (finSum_nonnegative _ (p 0)))

theorem attach_chord (H : C) (x y : Matrix C n) :
    squaredDistance (attach H x) (attach H y)=squaredDistance x y := by
  have q : (fun i j => (attach H x i j-attach H y i j)*(attach H x i j-attach H y i j))=
      attach 0 (fun i j => (x i j-y i j)*(x i j-y i j)) := by
    funext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      first | rfl | exact (show (H-H)*(H-H)=0 by ring) | exact (show ((0:C)-0)*(0-0)=0 by ring)
  unfold squaredDistance matDot
  rw [q,attach_sum,mul_zero,add_zero]

theorem attach_mix (H : C) (x y : Matrix C n) (t : C) :
    mix (attach H x) (attach H y) t=attach H (mix x y t) := by
  funext i j
  have f (a : C) : a+(a-a)*t=a := by ring
  cases i using Fin.cases <;> cases j using Fin.cases <;> first | rfl | exact f 0 | exact f H

def pad (H : C) (x : Matrix C 3) : (k : ℕ) → Matrix C (3+k)
  | 0 => x
  | k+1 => attach H (pad H x k)
def leaf (i : Fin 3) : (k : ℕ) → Fin (3+k)
  | 0 => i
  | k+1 => (leaf i k).succ
def trim {k : ℕ} (d : Matrix C (3+k)) : Matrix C 3 :=
  fun i j => d (leaf i k) (leaf j k)
def extra : ℕ → ℕ
  | 0 => 0
  | k+1 => extra k+(3+k)

variable {H : C} {a b : Matrix C 3}
theorem trim_pad (H : C) (a : Matrix C 3) (k : ℕ) : trim (pad H a k)=a := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem trim_ultra {k : ℕ} {d : Matrix C (3+k)} (h : Ultra d) : Ultra (trim d) :=
  ⟨fun _ => h.1 _,fun _ _ => h.2.1 _ _,fun _ _ => h.2.2.1 _ _,fun _ _ _ => h.2.2.2 _ _ _⟩

theorem trim_bound {k : ℕ} (d e : Matrix C (3+k)) :
    squaredDistance (trim d) (trim e) ≤ squaredDistance d e := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (ih (tailM d) (tailM e)).trans (tail_reduces d e)

theorem pad_box (p : 0≤H) (h : box H a) (k : ℕ) : box H (pad H a k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact attach_box p ih

theorem pad_sum (H : C) (a : Matrix C 3) (k : ℕ) :
    matSum (pad H a k)=matSum a+2*(extra k:C)*H := by
  induction k with
  | zero => rw [pad,extra,Nat.cast_zero];ring
  | succ k ih => rw [pad,attach_sum,ih,extra,Nat.cast_add,show Nat.add 3 k=3+k from rfl];ring

theorem pad_chord (H : C) (a b : Matrix C 3) (k : ℕ) :
    squaredDistance (pad H a k) (pad H b k)=squaredDistance a b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pad,pad,attach_chord,ih]

theorem pad_mix (H : C) (a b : Matrix C 3) (k : ℕ) (t : C) :
    mix (pad H a k) (pad H b k) t=pad H (mix a b t) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pad,pad,pad,attach_mix,ih]

end PHI1Paper.Tripod
