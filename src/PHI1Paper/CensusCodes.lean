module
public import PHI1Paper.SmallLeafExact
public import PHI1Paper.PermutationCount

@[expose] public section
namespace PHI1Paper.Census
open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Paper TreeEquivariantExistence
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
attribute [local instance 3500] PHI1Paper.SupportedClosure.leafGroup

/-- Bounded Boolean universal quantification with explicit offset. -/
def scan (f : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => f (a+n) && scan f a n

theorem at_scan {f : ℕ → Bool} {a n : ℕ} (h : scan f a n=true) (i : ℕ)
    (lo : a ≤ i) (hi : i<a+n) : f i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.eq_or_lt_of_le (show i≤a+n by omega) with e|e
    · exact e.symm ▸ p
    exact ih q e

def check (n : ℕ) (f : ℕ → Bool) := scan f 0 n

theorem checked {f : ℕ → Bool} {n i : ℕ} (h : check n f=true) (b : i<n) : f i=true :=
  at_scan h i (Nat.zero_le _) (by omega)

def byte (row i : ℕ) : ℕ := (row >>> (8*i)) &&& 255

def tab (rows : ℕ → ℕ) (i j : ℕ) := byte (rows i) j

def perm (n i : ℕ) : Equiv.Perm (Fin n) :=
  if h : i<Nat.factorial n then FourLink.enumerate n ⟨i,h⟩ else 1

theorem perm_at {n i : ℕ} (h : i<Nat.factorial n) :
    perm n i=FourLink.enumerate n ⟨i,h⟩ := dif_pos h

abbrev Leaf (n : ℕ) := Equiv.Perm (Fin n)

structure Model (G : Type) [Group G] where
  size : ℕ
  elt : ℕ → G
  diff : ℕ → ℕ → ℕ
  pos : 0<size
  zero : elt 0=1
  inj : ∀ i j, i<size → j<size → elt i=elt j → i=j
  onto : ∀ x, ∃ i, i<size ∧ elt i=x
  bound : ∀ i j, i<size → j<size → diff i j<size
  rule : ∀ i j, i<size → j<size → elt (diff i j)=elt i * (elt j)⁻¹

def images (n : ℕ) (cols : ℕ → ℕ) :=
  check (Nat.factorial n) fun i => check n fun k =>
    if h : k<n then tab cols k i == (perm n i ⟨k,h⟩).val else false

def verifyRow (n : ℕ) (cols rows : ℕ → ℕ) (i : ℕ) :=
  check (Nat.factorial n) fun j =>
    decide (tab rows i j < Nat.factorial n) &&
      check n (fun k => tab cols (tab cols k j) (tab rows i j) == tab cols k i)

theorem at_images {n : ℕ} {cols : ℕ → ℕ} (h : images n cols=true)
    {i : ℕ} (p : i<Nat.factorial n) (k : Fin n) : tab cols k.val i=(perm n i k).val := by
  unfold images at h
  have w := checked h p
  have t := checked w k.isLt
  simp only [dif_pos k.isLt,beq_iff_eq] at t
  exact t

def leafModel (n : ℕ) (cols rows : ℕ → ℕ) (h : images n cols=true)
    (v : check (Nat.factorial n) (verifyRow n cols rows)=true)
    (z : perm n 0=1) : Model (Leaf n) where
  size := Nat.factorial n
  elt := perm n
  diff := tab rows
  pos := Nat.factorial_pos n
  zero := z
  inj := by
    intro i j a b e
    rw [perm_at a,perm_at b] at e
    exact congrArg Fin.val ((FourLink.enumerate n).injective e)
  onto := by
    intro x
    obtain ⟨i,rfl⟩ := (FourLink.enumerate n).surjective x
    exact ⟨i.val,i.isLt,perm_at i.isLt⟩
  bound := by
    intro i j a b
    have w := checked v a
    unfold verifyRow at w
    have e := checked w b
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp e).1
  rule := by
    intro i j a b
    have w := checked v a
    unfold verifyRow at w
    have h1 := checked w b
    have r := Bool.and_eq_true_iff.mp h1
    have p : tab rows i j < Nat.factorial n := of_decide_eq_true r.1
    apply Equiv.ext
    intro u
    let k := (perm n j).symm u
    have h2 := checked r.2 k.isLt
    have e := eq_of_beq h2
    change tab cols (tab cols k.val j) (tab rows i j)=tab cols k.val i at e
    rw [at_images h b k,at_images h p (perm n j k),at_images h a k] at e
    have d : perm n j k=u := (perm n j).apply_symm_apply _
    rw [d] at e
    exact Fin.ext e

end PHI1Paper.Census
