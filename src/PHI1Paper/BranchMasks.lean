module
public import PHI1Paper.BranchCollision

@[expose] public section

namespace PHI1Paper.BranchRestriction
open PhiMeans.ChoiceFree PHI1ACFree MaskAlgebra MaskPermutations ClusterHeights
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open ProperTreeCoordinates ProperTreeSymmetry GeneralTreeGram TreeEquivariantExistence
open CanonicalAmbientAction FiniteOrthogonalCongruence NormalizedCompletion SharpGramFactor
open ProjectiveGramClassification TreeFreePairClosure
set_option autoImplicit false
local instance : IsOrderedRing CutReal := CutScalars.orderedRing
attribute [local instance 3000] branchGroup
local notation "C" => CutReal
variable {k n q : ℕ}


abbrev P (n : ℕ) := Equiv.Perm (Fin n)
def up (A : Mask n) : Mask (n+1) := (false,A)

theorem card_up (A : Mask n) : card (up A) = card A := by simp [up,card]
theorem proper_up {A : Mask n} (h : 2 ≤ card A) : Proper (up A) := by
  rw [Proper, card_up]
  exact ⟨h,Nat.lt_succ_of_le (card_le A)⟩

theorem compat_up {A B : Mask n} (h : Compat A B) : Compat (up A) (up B) := by
  rcases h with h|h|h
  · left
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro hi; exact Bool.noConfusion (show false=true from hi)
    · exact h j
  · exact .inr (.inl ⟨fun hf => hf,h⟩)
  · exact .inr (.inr ⟨fun hf => hf,h⟩)

def idx (ρ : P (n+1)) (A : Mask n) (ha : 2 ≤ card A) : Idx (n+1) :=
  indexPermutation ρ (clusterIndex (up A) (proper_up ha))

theorem cluster_idx (ρ : P (n+1)) (A : Mask n) (ha : 2 ≤ card A) :
    cluster (idx ρ A ha) = relabel ρ (up A) := by
  rw [idx,cluster_indexPermutation,cluster_clusterIndex]

theorem idx_inj {ρ : P (n+1)} {A B : Mask n} {ha : 2 ≤ card A} {hb : 2 ≤ card B}
    (he : idx ρ A ha = idx ρ B hb) : A = B := by
  have h := congrArg cluster he
  rw [cluster_idx,cluster_idx] at h
  have e := congrArg (relabel ρ.symm) h
  rw [relabel_inverse,relabel_inverse] at e
  exact congrArg (@Prod.snd Bool (Mask n)) e

theorem hfull (hn : 2 ≤ n) : 2 ≤ card (full n) := by rw [card_full]; exact hn

def fan (hn : 2 ≤ n) (ρ : P (n+1)) : Subfan n (n+1) where
  f i := idx ρ (cluster i) (cluster_proper i).1
  r := idx ρ (full n) (hfull hn)
  inj := fun _ _ e => cluster_injective (idx_inj e)
  avoid i e := by
    have h := (cluster_proper i).2
    rw [idx_inj e,card_full] at h
    exact Nat.lt_irrefl _ h
  compat i j h := by
    rw [cluster_idx,cluster_idx]
    exact CanonicalTreeSymmetry.compat_relabel _ (compat_up h)
  below i := by
    rw [cluster_idx,cluster_idx]
    exact (below_relabel_iff _ _ _).mpr ⟨fun e => e,below_full _⟩

def s (A : Mask n) : C := ((card A).choose 2 : C)
def p (n : ℕ) := natInverse (n.choose 2)
def D (A : Mask n) : C := (denominator A : C)
theorem sfull (n : ℕ) : s (full n) = (n.choose 2 : C) := by rw [s,card_full]
theorem sup_eq (A : Mask n) : s (up A) = s A := by rw [s,card_up]; rfl

theorem nested_raw (hn : 2 ≤ n) {A B : Mask n} (ha : Proper A) (hb : Proper B)
    (h : Below A B) :
    D A * D B * completion A B = s A - s A * s B * p n := by
  apply nat_left_cancel (Nat.choose_pos hn)
  calc
    _ = (n.choose 2 : C) * D A * D B * completion A B := by ring
    _ = (n.choose 2 : C) * s A - s A*s B := nested_entry_cleared hn ha hb h
    _ = (n.choose 2 : C) * s A - s A*s B*((n.choose 2 : C)*p n) := by
      rw [p,natInverse_cancel (Nat.choose_pos hn),mul_one]
    _ = _ := by ring

theorem separate_raw (hn : 2 ≤ n) {A B : Mask n} (ha : Proper A) (hb : Proper B)
    (h : ClusterHeights.Disjoint A B) :
    D A * D B * completion A B = -(s A * s B * p n) := by
  apply nat_left_cancel (Nat.choose_pos hn)
  calc
    _ = (n.choose 2 : C) * D A * D B * completion A B := by ring
    _ = -s A*s B := disjoint_entry_cleared hn ha hb (fun i e => h i e.1 e.2)
    _ = -s A*s B*((n.choose 2 : C)*p n) := by
      rw [p,natInverse_cancel (Nat.choose_pos hn),mul_one]
    _ = _ := by ring

theorem nested_shift (hn : 2 ≤ n) {A B : Mask n} (ha : Proper A) (hb : Proper B)
    (h : Below A B) :
    D (up A)*D (up B)*completion (up A) (up B) - (s A*s B*p n - s A*s B*p (n+1)) =
      D A*D B*completion A B := by
  rw [nested_raw (n:=n+1) (by omega) (proper_up ha.1) (proper_up hb.1) ⟨fun e => e,h⟩,
    nested_raw hn ha hb h,sup_eq,sup_eq]
  ring

theorem compatible_shift (hn : 2 ≤ n) {A B : Mask n} (ha : Proper A) (hb : Proper B)
    (h : Compat A B) :
    D (up A)*D (up B)*completion (up A) (up B) - (s A*s B*p n - s A*s B*p (n+1)) =
      D A*D B*completion A B := by
  rcases h with h|h|h
  · have he : ClusterHeights.Disjoint (up A) (up B) := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · intro hi; exact Bool.noConfusion (show false=true from hi)
      · exact h j
    rw [separate_raw (n:=n+1) (by omega) (proper_up ha.1) (proper_up hb.1) he,
      separate_raw hn ha hb h,sup_eq,sup_eq]
    ring
  · exact nested_shift hn ha hb h
  · rw [completion_symmetric,completion_symmetric A B,mul_comm (D (up A)),
      mul_comm (D A),mul_comm (s A)]
    exact nested_shift hn hb ha h

end PHI1Paper.BranchRestriction
