module
public import PHI1Paper.CensusGroups
public import PHI1Paper.RayConverse

@[expose] public section
namespace PHI1Paper.Census
open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Paper TreeEquivariantExistence
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
attribute [local instance 3500] PHI1Paper.SupportedClosure.leafGroup

variable {G : Type} [Group G] {M : Model G}


variable {D : Data} {H : Subgroup G} {s : ℕ}

def Held (M : Model G) (H : Subgroup G) (s : ℕ) :=
  ∀ i, s.testBit i=true → i<M.size ∧ M.elt i∈H

def put (s i : ℕ) := 2^i ||| s

theorem Held.put_bit (h : Held M H s) {i : ℕ} (a : i<M.size) (b : M.elt i∈H) :
    Held M H (put s i) := by
  intro j hj
  rw [put,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_iff] at hj
  rcases hj with rfl|e
  · exact ⟨a,b⟩
  exact h _ e

/-- Two bytes give the operands. Invalid commands can only discard information. -/
def derive (M : Model G) (s r : ℕ) :=
  let a := r &&& 255
  let b := (r >>> 8) &&& 255
  if s.testBit a && s.testBit b then put s (M.diff a b) else 0

def run (M : Model G) : ℕ → ℕ → ℕ → ℕ
  | 0, s, _ => s
  | k+1, s, r => run M k (derive M s r) (r >>> 16)

theorem Held.step (h : Held M H s) (r : ℕ) : Held M H (derive M s r) := by
  unfold derive
  dsimp only
  split
  next v =>
    obtain ⟨i,u⟩ := h _ (Bool.and_eq_true_iff.mp v).1
    obtain ⟨j,w⟩ := h _ (Bool.and_eq_true_iff.mp v).2
    exact h.put_bit (M.bound _ _ i j) ((M.rule _ _ i j).symm ▸ H.mul_mem u (H.inv_mem w))
  exact fun _ e => by simp at e

theorem Held.run (h : Held M H s) (k r : ℕ) : Held M H (Census.run M k s r) := by
  induction k generalizing s r with
  | zero => exact h
  | succ k ih => exact ih (h.step r) _

/-- Either a strictly earlier outsider is forced, or a later row is contained. -/
def stepTest (M : Model G) (D : Data) (i j r : ℕ) :=
  let u := run M (r &&& 255) (put (D.masks i) j) (r >>> 24)
  let a := byte r 1
  let k := byte r 2
  (decide (a<j) && !(D.masks i).testBit a && u.testBit a) ||
    (decide (i<k) && decide (k<D.count) && ((D.masks k &&& u) == D.masks k))

def testExtensions (M : Model G) (D : Data) (codes : ℕ → ℕ → ℕ) (i : ℕ) :=
  check M.size (fun j => (D.masks i).testBit j || stepTest M D i j (codes i j))

def MaximalIndex (M : Model G) (H : Subgroup G) (D : Data) (i : ℕ) :=
  i<D.count ∧ Held M H (D.masks i) ∧ ∀ k, k<D.count → Held M H (D.masks k) → k ≤ i

theorem maximal (em : ∀ P : Prop, P ∨ ¬P) (C : Catalog M D) (H : Subgroup G) :
    ∃ i, MaximalIndex M H D i := by
  have h0 : Held M H (D.masks 0) := by
    rw [C.start]
    intro i e
    have a := Nat.testBit_one_eq_true_iff_self_eq_zero.mp e
    subst i
    exact ⟨M.pos,M.zero.symm ▸ H.one_mem⟩
  let P (n : ℕ) := ∃ i, i<D.count ∧ Held M H (D.masks i) ∧ n=D.count-i
  obtain ⟨n,⟨⟨i,a,b,rfl⟩,l⟩,_⟩ := PhiMeans.ChoiceFree.PHI1.existsUnique_leastHit em P
    ⟨_,0,C.positive,h0,rfl⟩
  exact ⟨i,a,b,fun k u v => Nat.le_of_not_gt (fun e => l (D.count-k) (by omega) ⟨k,u,v,rfl⟩)⟩

theorem contradiction_step {i j r : ℕ} (h : MaximalIndex M H D i)
    (a : j<M.size) (b : M.elt j∈H)
    (first : ∀ m<j, ¬(m<M.size ∧ M.elt m∈H ∧ (D.masks i).testBit m≠true))
    (p : stepTest M D i j r=true) : False := by
  let u := run M (r &&& 255) (put (D.masks i) j) (r >>> 24)
  have f : Held M H u := (h.2.1.put_bit a b).run _ _
  unfold stepTest at p
  dsimp only at p
  simp only [Bool.or_eq_true,Bool.and_eq_true_iff,Bool.not_eq_true',decide_eq_true_iff,
    beq_iff_eq] at p
  rcases p with ⟨⟨t,g⟩,l⟩|⟨⟨e,k⟩,v⟩
  · obtain ⟨w,z⟩ := f _ l
    exact first _ t ⟨w,z,by simp [g]⟩
  apply (Nat.not_le_of_gt e)
  apply h.2.2 _ k
  intro i hi
  apply f
  have q := congrArg (fun m : ℕ => m.testBit i) v
  change (D.masks (byte r 2) &&& u).testBit i = _ at q
  exact (Bool.and_eq_true_iff.mp ((Nat.testBit_and _ _ _).symm.trans (q.trans hi))).2

theorem Catalog.exhaustive (em : ∀ P : Prop, P ∨ ¬P) (C : Catalog M D)
    {codes : ℕ → ℕ → ℕ} (h : check D.count (testExtensions M D codes)=true) :
    Function.Surjective C.group := by
  intro H
  obtain ⟨i,u⟩ := maximal em C H
  refine ⟨⟨i,u.1⟩,Subgroup.ext (fun x => ?_)⟩
  constructor
  · rintro ⟨j,a,rfl⟩
    exact (u.2.1 _ a).2
  intro hx
  obtain ⟨j,m,e⟩ := M.onto x
  subst x
  rcases em ((D.masks i).testBit j=true) with w|w
  · exact ⟨j,w,rfl⟩
  exfalso
  obtain ⟨k,⟨⟨a,b,c⟩,l⟩,_⟩ :=
    PhiMeans.ChoiceFree.PHI1.existsUnique_leastHit em
      (fun z => z<M.size ∧ M.elt z∈H ∧ (D.masks i).testBit z≠true) ⟨j,m,hx,w⟩
  have g := checked h u.1
  unfold testExtensions at g
  have v := checked g a
  rw [Bool.or_eq_true] at v
  exact contradiction_step u a b l (v.resolve_left c)

end PHI1Paper.Census
