module

public import PHI1ACFree.PSDGram

@[expose] public section

/-! # Finite coordinate elimination without a basis selector

A family in d coordinates has a spanning subfamily of at most d of its
own members. The induction eliminates one coordinate, using only an
individual inverse witness. Every witness remains inside an existential
proposition; no function chooses a basis for arbitrary spaces.
-/

namespace PHI1Paper.FiniteCoordinateSpan

open PHI1Choice.FiniteGram
open PHI1ACFree.PSDGram

variable {K : Type*} [CommRing K]

theorem dot_sub_right {r : ℕ} (a b c : Fin r → K) :
    dot a (fun i => b i-c i)=dot a b-dot a c := by
  induction r with
  | zero => simp only [dot, sub_self]
  | succ r ih =>
    change a 0*(b 0-c 0) + dot (fun i : Fin r => a i.succ)
      (fun i => b i.succ-c i.succ) = _
    rw [ih]
    change _ = (a 0*b 0+dot (fun i : Fin r => a i.succ) (fun i => b i.succ))-
      (a 0*c 0+dot (fun i : Fin r => a i.succ) (fun i => c i.succ))
    ring

theorem dot_mul_right_const {r : ℕ} (a b : Fin r → K) (c : K) :
    dot a (fun i => b i*c)=dot a b*c := by
  induction r with
  | zero => simp only [dot, zero_mul]
  | succ r ih =>
    change a 0*(b 0*c)+dot (fun i : Fin r => a i.succ)
      (fun i => b i.succ*c) = _
    rw [ih]
    change _ = (a 0*b 0+dot (fun i : Fin r => a i.succ) (fun i => b i.succ))*c
    ring

/-- A standard finite row-rank bound, expressed by generators among the
given family itself. No inner product or factorization occurs in this
predicate. -/
def SpannedByAtMost {m d : ℕ} (v : Fin m → Fin d → K) (bound : ℕ) : Prop :=
  ∃ r : ℕ, r ≤ bound ∧ ∃ p : Fin r → Fin m, ∃ c : Fin m → Fin r → K,
    ∀ i, combine (fun j => v (p j)) (c i)=v i

/-- Coordinate elimination proves the finite-dimensional spanning bound
over a ring with individual nonzero inverse witnesses. -/
theorem exists_spanning_subfamily
    (em : ∀ P : Prop, P ∨ ¬P)
    (inverse_witness : ∀ a : K, a ≠ 0 → ∃ t : K, t*a=1)
    {m d : ℕ} (v : Fin m → Fin d → K) : SpannedByAtMost v d := by
  induction d with
  | zero =>
    refine ⟨0, Nat.le_refl 0, (fun i => Fin.elim0 i),
      (fun _ i => Fin.elim0 i), ?_⟩
    intro i
    funext j
    exact Fin.elim0 j
  | succ d ih =>
    rcases em (∃ i : Fin m, v i 0 ≠ 0) with hp | hp
    · obtain ⟨i₀, hi₀⟩ := hp
      obtain ⟨u, hu⟩ := inverse_witness (v i₀ 0) hi₀
      let a : Fin m → K := fun i => u*v i 0
      let w : Fin m → Fin d → K := fun i j => v i j.succ-a i*v i₀ j.succ
      obtain ⟨r, hr, p, c, hc⟩ := ih w
      let b : Fin m → K := fun i => a i-dot (c i) (fun j => a (p j))
      refine ⟨r+1, Nat.succ_le_succ hr, Fin.cases i₀ p,
        (fun i => Fin.cases (b i) (c i)), ?_⟩
      have ha (i : Fin m) : a i*v i₀ 0=v i 0 := by
        change (u*v i 0)*v i₀ 0=v i 0
        calc
          _ = (u*v i₀ 0)*v i 0 := by ring
          _ = _ := by rw [hu, one_mul]
      intro i
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · change b i*v i₀ 0+combine (fun t => v (p t)) (c i) 0=v i 0
        rw [combine_apply]
        have hsum : dot (c i) (fun t => a (p t))*v i₀ 0=
            dot (c i) (fun t => v (p t) 0) := by
          rw [← dot_mul_right_const]
          apply congrArg (dot (c i))
          funext t
          exact ha (p t)
        change (a i-dot (c i) (fun t => a (p t)))*v i₀ 0+
          dot (c i) (fun t => v (p t) 0)=v i 0
        calc
          _ = a i*v i₀ 0-dot (c i) (fun t => a (p t))*v i₀ 0+
            dot (c i) (fun t => v (p t) 0) := by ring
          _ = _ := by rw [ha, hsum]; ring
      · change b i*v i₀ j.succ+combine (fun t => v (p t)) (c i) j.succ=v i j.succ
        rw [combine_apply]
        have h := congrFun (hc i) j
        rw [combine_apply] at h
        change dot (c i) (fun t => v (p t) j.succ-a (p t)*v i₀ j.succ)=
          v i j.succ-a i*v i₀ j.succ at h
        rw [dot_sub_right, dot_mul_right_const] at h
        change (a i-dot (c i) (fun t => a (p t)))*v i₀ j.succ+
          dot (c i) (fun t => v (p t) j.succ)=v i j.succ
        calc
          _ = (dot (c i) (fun t => v (p t) j.succ)-
            dot (c i) (fun t => a (p t))*v i₀ j.succ)+a i*v i₀ j.succ := by ring
          _ = (v i j.succ-a i*v i₀ j.succ)+a i*v i₀ j.succ := by rw [h]
          _ = _ := by ring
    · have hz (i : Fin m) : v i 0=0 := by
        rcases em (v i 0=0) with h | h
        · exact h
        · exact False.elim (hp ⟨i,h⟩)
      let w : Fin m → Fin d → K := fun i j => v i j.succ
      obtain ⟨r,hr,p,c,hc⟩ := ih w
      refine ⟨r, Nat.le_trans hr (Nat.le_succ d), p, c, ?_⟩
      intro i
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [combine_apply]
        have hzero : (fun t => v (p t) 0)=(0 : Fin r → K) := by
          funext t
          exact hz (p t)
        rw [hzero, dot_comm, dot_zero_left, hz]
      · have h := congrFun (hc i) j
        rw [combine_apply] at h
        rw [combine_apply]
        exact h

/-- Adding explicit zero coordinates preserves the actual recursive pairing. -/
def zeroPad {r : ℕ} : (k : ℕ) → (Fin r → K) → Fin (r+k) → K
  | 0, v => v
  | k+1, v => Fin.cases 0 (zeroPad k v)

theorem dot_zeroPad {r : ℕ} (k : ℕ) (u v : Fin r → K) :
    dot (zeroPad k u) (zeroPad k v)=dot u v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (0:K)*0+dot (zeroPad k u) (zeroPad k v)=dot u v
    rw [zero_mul, zero_add, ih]

end PHI1Paper.FiniteCoordinateSpan
