module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Action.Defs

@[expose] public section

/-! # Exact Gram symmetry without choices of target coordinates

The index action is supplied. The Gram-preserving elements form a subgroup,
independent of a factorization. Relabelling conjugates that subgroup. A
subgroup with full unordered-pair orbit coverage already forces every
symmetric Gram matrix to have the full index-group symmetry.
-/

namespace PHI1Paper.FiniteGramStabilizer

variable {G I K E : Type*} [Group G] [MulAction G I]

def Preserves (M : I → I → K) (g : G) : Prop :=
  ∀ i j, M (g • i) (g • j) = M i j

def stabilizer (M : I → I → K) : Subgroup G where
  carrier := {g | Preserves M g}
  one_mem' := by
    intro i j
    simp only [one_smul]
  mul_mem' := by
    intro g h hg hh i j
    rw [mul_smul, mul_smul, hg, hh]
  inv_mem' := by
    intro g hg i j
    have h := hg (g⁻¹ • i) (g⁻¹ • j)
    simpa only [smul_inv_smul] using h.symm

/-- The whole group, defined directly rather than through a complete-lattice
instance whose construction can carry unrelated choice dependencies. -/
def fullSubgroup : Subgroup G where
  carrier := fun _ => True
  one_mem' := True.intro
  mul_mem' := fun _ _ => True.intro
  inv_mem' := fun _ => True.intro

theorem mem_stabilizer_iff (M : I → I → K) (g : G) :
    g ∈ stabilizer M ↔ ∀ i j, M (g • i) (g • j) = M i j := Iff.rfl

theorem subgroup_le_stabilizer_iff (M : I → I → K) (H : Subgroup G) :
    H ≤ stabilizer M ↔ ∀ g ∈ H, ∀ i j, M (g • i) (g • j) = M i j := Iff.rfl

def relabel (M : I → I → K) (h : G) : I → I → K :=
  fun i j => M (h⁻¹ • i) (h⁻¹ • j)

theorem relabel_one (M : I → I → K) : relabel M (1 : G) = M := by
  funext i j
  simp only [relabel, inv_one, one_smul]

theorem relabel_mul (M : I → I → K) (h k : G) :
    relabel (relabel M k) h = relabel M (h*k) := by
  funext i j
  simp only [relabel, mul_inv_rev, mul_smul]

/-- This is conjugacy of exact leaf symmetries under a source relabelling. -/
theorem relabel_preserves_iff (M : I → I → K) (h g : G) :
    Preserves (relabel M h) g ↔ Preserves M (h⁻¹*g*h) := by
  constructor
  · intro hg i j
    have he := hg (h • i) (h • j)
    simpa only [relabel, mul_smul, inv_smul_smul] using he
  · intro hg i j
    have he := hg (h⁻¹ • i) (h⁻¹ • j)
    simpa only [relabel, mul_smul, smul_inv_smul] using he

theorem mem_relabel_stabilizer_iff (M : I → I → K) (h g : G) :
    g ∈ stabilizer (relabel M h) ↔ h⁻¹*g*h ∈ stabilizer M :=
  relabel_preserves_iff M h g

/-- Equal Gram data, including data obtained from different target dimensions,
have exactly the same available index symmetries. -/
theorem stabilizer_eq_of_entrywise_eq (M N : I → I → K)
    (h : ∀ i j, M i j = N i j) : stabilizer (G := G) M = stabilizer (G := G) N := by
  have he : M = N := funext (fun i => funext (h i))
  rw [he]

theorem preserves_of_equivariance (v : I → E) (pairing : E → E → K)
    (T : G → E → E) (g : G)
    (hv : ∀ i, v (g • i) = T g (v i))
    (hT : ∀ x y, pairing (T g x) (T g y) = pairing x y) :
    Preserves (fun i j => pairing (v i) (v j)) g := by
  intro i j
  change pairing (v (g • i)) (v (g • j)) = pairing (v i) (v j)
  rw [hv, hv, hT]

/-- Every unordered index pair can be moved as by the full group using H.
The witness is used only in Prop; no family of witnesses is selected. -/
def PairOrbitCover (H : Subgroup G) : Prop :=
  ∀ g : G, ∀ i j : I, ∃ h : G, h ∈ H ∧
    ((h • i = g • i ∧ h • j = g • j) ∨
     (h • i = g • j ∧ h • j = g • i))

theorem preserves_of_pairOrbitCover (M : I → I → K) (H : Subgroup G)
    (hM : ∀ i j, M i j = M j i) (hH : H ≤ stabilizer M)
    (hcover : PairOrbitCover (I := I) H) (g : G) : Preserves M g := by
  intro i j
  obtain ⟨h, hh, himage⟩ := hcover g i j
  have he := hH hh i j
  rcases himage with ⟨hi,hj⟩ | ⟨hi,hj⟩
  · simpa only [hi,hj] using he
  · calc
      M (g • i) (g • j) = M (g • j) (g • i) := hM _ _
      _ = M i j := by simpa only [hi,hj] using he

theorem stabilizer_eq_full_of_pairOrbitCover (M : I → I → K) (H : Subgroup G)
    (hM : ∀ i j, M i j = M j i) (hH : H ≤ stabilizer M)
    (hcover : PairOrbitCover (I := I) H) :
    stabilizer (G := G) M = fullSubgroup (G := G) := by
  apply Subgroup.ext
  intro g
  constructor
  · intro _
    exact True.intro
  · intro _
    exact preserves_of_pairOrbitCover M H hM hH hcover g

end PHI1Paper.FiniteGramStabilizer
