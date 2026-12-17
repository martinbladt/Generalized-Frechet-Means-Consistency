module
public import PHI1Paper.CrossingProfiles
@[expose] public section

namespace PHI1Paper.Crossing
open PHI1ACFree MaskAlgebra MaskPermutations ClusterHeights
open PHI1Paper.FinitePartialPermutation Lee.ChoiceFree.Exterior
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {n : ℕ} {A B C D : Mask n}


theorem mapped {α β : Type} {L : List α} {f : α → β} (i : Function.Injective f)
    (h : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2⟩
    intro k
    obtain ⟨b,j,e⟩ := List.mem_map.mp k
    exact h.1 (i e ▸ j)

def down : ℕ → List ℕ
  | 0 => []
  | k+1 => k :: down k

theorem down_mem {k i : ℕ} : i∈down k ↔ i<k := by
  induction k with
  | zero => exact ⟨fun h => (List.not_mem_nil h).elim,fun h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    rw [down,List.mem_cons,ih]
    constructor
    · rintro (e|l) <;> omega
    intro l
    exact (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l))

theorem down_unique {k : ℕ} : (down k).Nodup := by
  induction k with
  | zero => exact List.nodup_nil
  | succ k ih =>
    rw [down,List.nodup_cons]
    exact ⟨fun h => Nat.lt_irrefl _ (down_mem.mp h),ih⟩

def incPair (a : ℕ × ℕ) := (a.1+1,a.2)
def firstRow (k : ℕ) := (0,k)
def rows : ℕ → List (ℕ × ℕ)
  | 0 => [(0,0)]
  | k+1 => (down (k+2)).map firstRow ++ (rows k).map incPair

theorem rows_mem (k : ℕ) (u : ℕ × ℕ) : u∈rows k ↔ u.1+u.2≤k := by
  induction k generalizing u with
  | zero =>
    obtain ⟨i,j⟩ := u
    rw [rows,List.mem_singleton]
    exact ⟨fun h => by rw [h];exact Nat.le_refl _,fun h => by
      change i+j≤0 at h
      rw [show i=0 by omega,show j=0 by omega]⟩
  | succ k ih =>
    rw [rows,List.mem_append]
    constructor
    · rintro (a|a)
      · obtain ⟨i,j,rfl⟩ := List.mem_map.mp a
        have h := down_mem.mp j
        change 0+i≤k+1
        omega
      obtain ⟨⟨i,j⟩,e,rfl⟩ := List.mem_map.mp a
      have g : i+j≤k := (ih _).mp e
      change i+1+j≤k+1
      omega
    obtain ⟨i,j⟩ := u
    change i+j≤k+1 → _
    intro h
    cases i with
    | zero => exact Or.inl (List.mem_map.mpr ⟨j,down_mem.mpr (by omega),rfl⟩)
    | succ i =>
      exact Or.inr (List.mem_map.mpr ⟨(i,j),(ih _).mpr (show i+j≤k from by omega),rfl⟩)

theorem rows_unique (k : ℕ) : (rows k).Nodup := by
  induction k with
  | zero => exact List.nodup_singleton _
  | succ k ih =>
    rw [rows,List.nodup_append]
    refine ⟨mapped (fun _ _ h => congrArg Prod.snd h) down_unique,mapped ?_ ih,?_⟩
    · intro u v e
      have g := congrArg Prod.snd e
      exact Prod.ext (Nat.succ.inj (congrArg Prod.fst e)) g
    intro a i b j e
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp i
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp j
    exact Nat.succ_ne_zero y.1 (congrArg Prod.fst e.symm)

def edge (a : ℕ × ℕ) : Triple := (1,a.1+1,a.2+1)
def raisePair (a : Triple) : Triple := (a.1+1,a.2.1+1,a.2.2)
def codes : ℕ → List Triple
  | 0 => []
  | 1 => []
  | 2 => []
  | k+3 => (rows k).map edge ++ (codes (k+1)).map raisePair

theorem empty_codes {k : ℕ} (h : k<3) (a : Triple) : a∈([] : List Triple) ↔ valid k a := by
  constructor
  · intro l
    exact (List.not_mem_nil l).elim
  rintro ⟨i,j,t,b⟩
  omega

theorem codes_mem : ∀ k (a : Triple), a∈codes k ↔ valid k a
  | 0, a => empty_codes (by decide) a
  | 1, a => empty_codes (by decide) a
  | 2, a => empty_codes (by decide) a
  | k+3, a => by
    rw [codes,List.mem_append]
    constructor
    · rintro (i|i)
      · obtain ⟨⟨x,y⟩,j,rfl⟩ := List.mem_map.mp i
        have h : x+y≤k := (rows_mem k _).mp j
        unfold valid edge
        dsimp only
        refine ⟨?_,?_,?_,?_⟩ <;> omega
      obtain ⟨⟨x,y,z⟩,j,rfl⟩ := List.mem_map.mp i
      have h := (codes_mem (k+1) _).mp j
      change 0<x ∧ x≤y ∧ 0<z ∧ x+y+z≤k+1 at h
      obtain ⟨p,q,r,t⟩ := h
      unfold valid raisePair
      dsimp only
      refine ⟨?_,?_,?_,?_⟩ <;> omega
    obtain ⟨x,y,z⟩ := a
    unfold valid
    dsimp only
    rintro ⟨p,q,r,t⟩
    rcases Nat.eq_or_lt_of_le p with e|e
    · refine Or.inl (List.mem_map.mpr ⟨(y-1,z-1),(rows_mem _ _).mpr ?_,?_⟩)
      · change y-1+(z-1)≤k
        omega
      unfold edge
      dsimp only
      rw [←e,Nat.sub_add_cancel (by omega : 1≤y),Nat.sub_add_cancel r]
    refine Or.inr (List.mem_map.mpr ⟨(x-1,y-1,z),(codes_mem (k+1) _).mpr ?_,?_⟩)
    · unfold valid
      dsimp only
      refine ⟨?_,?_,?_,?_⟩ <;> omega
    unfold raisePair
    dsimp only
    rw [Nat.sub_add_cancel p,Nat.sub_add_cancel (by omega : 1≤y)]

theorem codes_unique : ∀ k, (codes k).Nodup
  | 0 => List.nodup_nil
  | 1 => List.nodup_nil
  | 2 => List.nodup_nil
  | k+3 => by
    rw [codes,List.nodup_append]
    refine ⟨mapped ?_ (rows_unique k),mapped ?_ (codes_unique (k+1)),?_⟩
    · intro u v e
      exact Prod.ext (Nat.succ.inj (congrArg (fun t => t.2.1) e))
        (Nat.succ.inj (congrArg (fun t => t.2.2) e))
    · intro u v e
      exact Prod.ext (Nat.succ.inj (congrArg Prod.fst e)) (Prod.ext
        (Nat.succ.inj (congrArg (fun t => t.2.1) e)) (congrArg (fun t => t.2.2) e))
    intro a i b j e
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp i
    obtain ⟨y,t,rfl⟩ := List.mem_map.mp j
    have pos := ((codes_mem _ _).mp t).1
    have l : 1=y.1+1 := congrArg Prod.fst e
    omega

def parameters (n : ℕ) : List Triple := (codes n).map paperCode

theorem parameter_unique (n : ℕ) : (parameters n).Nodup := mapped code_injective (codes_unique n)

theorem parameter_iff (n : ℕ) (u : Triple) : u∈parameters n ↔ paperValid n u := by
  rw [parameters,List.mem_map,paper_range]
  exact ⟨fun ⟨t,a,b⟩ => ⟨t,(codes_mem n t).mp a,b⟩,fun ⟨t,a,b⟩ => ⟨t,(codes_mem n t).mpr a,b⟩⟩

theorem parameter_realized (u : Triple) : u∈parameters n ↔
    ∃ A B : Mask n, Proper A ∧ Proper B ∧ ¬Compat A B ∧ paperCode (profile A B)=u := by
  rw [parameters,List.mem_map]
  constructor
  · rintro ⟨t,a,rfl⟩
    obtain ⟨A,B,i,j,k,l⟩ := realize ((codes_mem _ _).mp a)
    exact ⟨A,B,i,j,k,congrArg paperCode l⟩
  rintro ⟨A,B,_,_,k,e⟩
  exact ⟨_,(codes_mem _ _).mpr (cross_valid k).2.2,e⟩

theorem parameter_orbit (A B C D : Mask n) : Orbit A B C D ↔
    paperCode (profile A B)=paperCode (profile C D) := by
  rw [orbit_iff]
  exact ⟨congrArg paperCode,fun h => code_injective h⟩


end PHI1Paper.Crossing
