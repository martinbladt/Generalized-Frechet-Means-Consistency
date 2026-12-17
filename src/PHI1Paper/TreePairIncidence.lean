module

public import PHI1ACFree.SourceEuclidean
public import PHI1Paper.PositiveDefiniteFullRank
public import Mathlib.Data.List.Nodup

@[expose] public section

/-! # Explicit complete-graph incidence, with no pair-enumeration choice -/

namespace PHI1Paper.TreePairIncidence
open PhiMeans.ChoiceFree PHI1ACFree
open MaskAlgebra SourceEuclidean PHI1Choice.FiniteGram
open PHI1Equivariance.PermutationRepresentation PSDGram
local instance : IsOrderedRing CutReal := CutScalars.orderedRing

abbrev PairIndex (n : ℕ) := Fin (upperPairs n).length

def pairAt {n : ℕ} (i : PairIndex n) : Fin n × Fin n := (upperPairs n).get i

def incidence {n : ℕ} (i : PairIndex n) : Fin n → CutReal :=
  unitCoefficient (pairAt i).1+unitCoefficient (pairAt i).2

theorem upperPairs_lt {n : ℕ} (p : Fin n × Fin n) (hp : p∈upperPairs n) : p.1<p.2 := by
  induction n with
  | zero => exact Fin.elim0 p.1
  | succ n ih =>
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
      exact j.succ_pos
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact Fin.succ_lt_succ_iff.mpr (ih q hq)

theorem finRange_nodup (n : ℕ) : (List.finRange n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [List.finRange_succ,List.nodup_cons]
    constructor
    · intro h
      obtain ⟨j,_,hj⟩ := List.mem_map.mp h
      exact (Fin.succ_ne_zero j) hj
    · exact List.Nodup.map (Fin.succ_injective n) ih

theorem upperPairs_nodup (n : ℕ) : (upperPairs n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    apply List.nodup_append'.mpr
    refine ⟨List.Nodup.map (fun a b h => Fin.succ_injective n (congrArg Prod.snd h))
      (finRange_nodup n),List.Nodup.map ?_ ih,?_⟩
    · intro a b h
      exact Prod.ext (Fin.succ_injective n (congrArg Prod.fst h))
        (Fin.succ_injective n (congrArg Prod.snd h))
    · intro p hp hq
      obtain ⟨j,_,hj⟩ := List.mem_map.mp hp
      obtain ⟨q,_,he⟩ := List.mem_map.mp hq
      have h := congrArg Prod.fst (hj.trans he.symm)
      exact (Fin.succ_ne_zero q.1) h.symm

theorem pairAt_lt {n : ℕ} (i : PairIndex n) : (pairAt i).1<(pairAt i).2 :=
  upperPairs_lt _ (List.get_mem _ _)

theorem pairAt_injective {n : ℕ} : Function.Injective (@pairAt n) :=
  List.nodup_iff_injective_get.mp (upperPairs_nodup n)

theorem incidence_dot_four_deltas {n : ℕ} (i j : PairIndex n) :
    dot (incidence i) (incidence j)=
      (if (pairAt i).1=(pairAt j).1 then (1 : CutReal) else 0)+
      (if (pairAt i).1=(pairAt j).2 then (1 : CutReal) else 0)+
      (if (pairAt i).2=(pairAt j).1 then (1 : CutReal) else 0)+
      (if (pairAt i).2=(pairAt j).2 then (1 : CutReal) else 0) := by
  simp only [incidence,dot_add_left,dot_unit_left,Pi.add_apply,unitCoefficient]
  ring

theorem finSum_one (n : ℕ) : finSum (fun _ : Fin n => (1 : CutReal))=(n : CutReal) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 1+finSum (fun _ : Fin n => (1 : CutReal))=(n+1 : ℕ)
    rw [ih,Nat.cast_succ,add_comm]

theorem finSum_unit {n : ℕ} (i : Fin n) : finSum (unitCoefficient i : Fin n → CutReal)=1 := by
  have h := dot_unit_left (fun _ : Fin n => (1 : CutReal)) i
  rw [IndexedCompletion.dot_eq_finSum] at h
  simpa only [mul_one] using h

theorem incidence_coordinate_sum {n : ℕ} (i : PairIndex n) :
    finSum (incidence i)=(2 : CutReal) := by
  rw [incidence,show (unitCoefficient (pairAt i).1+unitCoefficient (pairAt i).2 : Fin n → CutReal)=
    (fun j => unitCoefficient (pairAt i).1 j+unitCoefficient (pairAt i).2 j) from rfl,
    finSum_add,finSum_unit,finSum_unit]
  ring

theorem list_zero_sum {X : Type*} (L : List X) :
    (L.map (fun _ => (0 : CutReal))).sum=0 := by
  induction L with
  | nil => rfl
  | cons x L ih => change 0+(L.map (fun _ => (0 : CutReal))).sum=0; rw [ih,zero_add]

theorem upperPairs_degree {n : ℕ} (a : Fin n) :
    ((upperPairs n).map (fun p =>
      (if a=p.1 then (1 : CutReal) else 0)+(if a=p.2 then (1 : CutReal) else 0))).sum=
      (n-1 : ℕ) := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    refine Fin.cases ?_ (fun a => ?_) a
    · have hzero (j : Fin n) : (0 : Fin (n+1))≠j.succ := Ne.symm (Fin.succ_ne_zero j)
      simp only [upperPairs,List.map_append,List.map_map,List.sum_append,Function.comp_def,
        ite_true,hzero,↓reduceIte,add_zero,zero_add]
      rw [list_finRange_sum,finSum_one,list_zero_sum,add_zero]
      simp only [Nat.add_sub_cancel]
    · have first : ((List.finRange n).map (fun j =>
          (if a.succ=(0 : Fin (n+1)) then (1 : CutReal) else 0)+
          (if a.succ=j.succ then (1 : CutReal) else 0))).sum=1 := by
        simp only [Fin.succ_ne_zero,↓reduceIte,zero_add,Fin.succ_inj]
        rw [list_finRange_sum]
        have he : (fun j : Fin n => if a=j then (1 : CutReal) else 0)=unitCoefficient a := by
          funext j
          exact if_congr eq_comm rfl rfl
        rw [he,finSum_unit]
      have rest : ((upperPairs n).map (fun p =>
          (if a.succ=p.1.succ then (1 : CutReal) else 0)+
          (if a.succ=p.2.succ then (1 : CutReal) else 0))).sum=(n-1 : ℕ) := by
        simpa only [Fin.succ_inj] using ih a
      simp only [upperPairs,List.map_append,List.map_map,List.sum_append,Function.comp_def]
      rw [first,rest]
      have hn : 0<n := Nat.zero_lt_of_lt a.isLt
      have hnat : n-1+1=n := Nat.sub_add_cancel (by omega)
      rw [add_comm,← Nat.cast_succ,Nat.succ_eq_add_one,hnat]
      simp only [Nat.add_sub_cancel]

theorem finSum_list_get {X : Type*} (L : List X) (f : X → CutReal) :
    finSum (fun i : Fin L.length => f (L.get i))=(L.map f).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    change f x+finSum (fun i : Fin L.length => f (L.get i))=f x+(L.map f).sum
    rw [ih]

theorem all_incidence_sum {n : ℕ} :
    combine (@incidence n) (fun _ => 1)=(fun _ => ((n-1 : ℕ) : CutReal)) := by
  funext a
  rw [combine_apply,IndexedCompletion.dot_eq_finSum]
  simp only [one_mul,incidence,Pi.add_apply,unitCoefficient,pairAt]
  exact (finSum_list_get (upperPairs n) (fun p =>
    (if a=p.1 then (1 : CutReal) else 0)+(if a=p.2 then (1 : CutReal) else 0))).trans
      (upperPairs_degree a)

theorem ones_dot_ones (n : ℕ) :
    dot (fun _ : PairIndex n => (1 : CutReal)) (fun _ => 1)=(n.choose 2 : CutReal) := by
  rw [IndexedCompletion.dot_eq_finSum]
  simp only [one_mul]
  rw [finSum_one,upperPairs_length]

end PHI1Paper.TreePairIncidence
