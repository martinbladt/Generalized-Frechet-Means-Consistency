module
public import PHI1Paper.CrossingList
public import PHI1ACFree.CompatibleGram
@[expose] public section

namespace PHI1Paper.Crossing
open PHI1ACFree MaskAlgebra MaskPermutations ClusterHeights
open PHI1Paper.FinitePartialPermutation Lee.ChoiceFree.Exterior
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {n : ℕ} {A B C D : Mask n}


theorem down_length (n : ℕ) : (down n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [down,List.length_cons,ih]

theorem rows_length (n : ℕ) : (rows n).length=(n+2).choose 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rows,List.length_append,List.length_map,List.length_map,down_length,ih]
    rw [Nat.choose_succ_succ (n+2) 1,Nat.choose_one_right]

def count (n : ℕ) := (parameters n).length

theorem count_step (n : ℕ) : count (n+2)=(n+1).choose 2+count n := by
  cases n with
  | zero => rfl
  | succ k =>
    unfold count parameters
    rw [List.length_map,List.length_map,codes,List.length_append,
      List.length_map,List.length_map,rows_length]

def terms (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => f 0+terms (fun i => f (i+1)) n

theorem count_series : ∀ n : ℕ, count n =
    terms (fun j => (n-1-2*j).choose 2) ((n-1)/2)
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n+3 => by
    have e : (n+3-1)/2=(n+1-1)/2+1 := by omega
    rw [e,terms,count_step (n+1),count_series (n+1)]
    have g : (fun i : ℕ => (n+3-1-2*(i+1)).choose 2) =
        (fun i : ℕ => (n+1-1-2*i).choose 2) := by
      funext i
      rw [show n+3-1-2*(i+1)=n+1-1-2*i by omega]
    rw [g]
    rfl

theorem count_sum (n : ℕ) (h : 3≤n) :
    count n=terms (fun j => (n-1-2*j).choose 2) ((n-3)/2+1) := by
  rw [count_series,show (n-1)/2=(n-3)/2+1 by omega]

theorem six_step (n : ℕ) :
    6*count (n+2)=3*((n+1)*n)+6*count n := by
  have e := TreeAtoms.two_choose_two (n+1)
  rw [Nat.add_sub_cancel] at e
  rw [count_step,e]
  ring

theorem even_aux (m : ℕ) :
    6*count (2*m)+m*(4*m+1)=m*m*(4*m+1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1)=2*m+2 by ring,six_step]
    calc
      _ = (6*count (2*m)+m*(4*m+1)) + (12*m*m+14*m+5) := by ring
      _ = _ := by rw [ih];ring

theorem odd_aux (m : ℕ) :
    6*count (2*m+1)+m*(m+1)=m*(m+1)*(4*m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1)+1=(2*m+1)+2 by ring,six_step]
    calc
      _ = (6*count (2*m+1)+m*(m+1)) + (12*m*m+20*m+8) := by ring
      _ = _ := by rw [ih];ring

theorem count_even (m : ℕ) : count (2*m)=m*(m-1)*(4*m+1)/6 := by
  have p := even_aux m
  rw [Nat.mul_sub,Nat.sub_mul,Nat.mul_one]
  omega

theorem count_odd (m : ℕ) : count (2*m+1)=m*(m+1)*(4*m-1)/6 := by
  have p := odd_aux m
  rw [Nat.mul_sub,Nat.mul_one]
  omega

theorem four_leaf_count : count 4=3 := (count_even 2).trans rfl

end PHI1Paper.Crossing
