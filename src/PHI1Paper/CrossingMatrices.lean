module
public import PHI1Paper.CrossingCount
public import PHI1Paper.ProperTreeSymmetry
public import PHI1Paper.CutUniqueValue
public import PHI1ACFree.AtomSymmetry
@[expose] public section

namespace PHI1Paper.Crossing
open PHI1ACFree MaskAlgebra MaskPermutations ClusterHeights
open PHI1Paper.FinitePartialPermutation Lee.ChoiceFree.Exterior
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {n : ℕ} {A B C D : Mask n}


open PhiMeans.ChoiceFree NormalizedCompletion
open PHI1Paper.ProperTreeCoordinates PHI1Paper.ProperTreeSymmetry PHI1Paper.GeneralTreeGram

/-- Symmetry and prescribed entries, before imposing positive semidefiniteness,
rank, or separation of images of different cells. -/
def Family (n : ℕ) := {M : ProperMatrix n // CompatibleEntries M ∧ (∀ i j, M i j=M j i) ∧
  ∀ σ : Equiv.Perm (Fin n), PSDPermutations.Invariant M (indexPermutation σ)}

abbrev Slot (n : ℕ) := {t : Triple // t∈parameters n}
abbrev Index (n : ℕ) := Fin (ProperClusterIndex.size n)

def code (i j : Index n) := paperCode (profile (cluster i) (cluster j))

theorem code_symm (i j : Index n) : code j i=code i j := congrArg paperCode (profile_symm _ _)

theorem code_invariant (σ : Equiv.Perm (Fin n)) (i j : Index n) :
    code (indexPermutation σ i) (indexPermutation σ j)=code i j := by
  unfold code
  rw [cluster_indexPermutation,cluster_indexPermutation,profile_relabel]

theorem code_mem (i j : Index n) : code i j∈parameters n ↔ ¬Compat (cluster i) (cluster j) := by
  constructor
  · intro h
    obtain ⟨t,a,e⟩ := List.mem_map.mp h
    have q := (codes_mem _ _).mp a
    rw [code_injective e] at q
    unfold valid profile sorted at q
    dsimp only at q
    obtain ⟨p,_,r,_⟩ := q
    exact (crossing_iff _ _).mpr ⟨by omega,by omega,r⟩
  intro h
  exact List.mem_map.mpr ⟨_,(codes_mem _ _).mpr (cross_valid h).2.2,rfl⟩

theorem code_surjective (u : Slot n) : ∃ i j : Index n, code i j=u.val := by
  obtain ⟨A,B,a,b,_,g⟩ := (parameter_realized _).mp u.property
  refine ⟨clusterIndex A a,clusterIndex B b,?_⟩
  rw [code,cluster_clusterIndex,cluster_clusterIndex,g]

theorem Family.constant (M : Family n) {i j k l : Index n} (e : code i j=code k l) :
    M.val i j=M.val k l := by
  obtain ⟨σ,eq⟩ := (parameter_orbit _ _ _ _).mpr e
  have act {a b : Index n} (h : relabel σ (cluster a)=cluster b) :
      indexPermutation σ a=b := cluster_injective ((cluster_indexPermutation σ a).trans h)
  have f := (M.property.2.2 σ i j).symm
  rcases eq with ⟨a,b⟩|⟨a,b⟩
  · rw [act a,act b] at f
    exact f
  rw [act a,act b] at f
  exact f.trans (M.property.2.1 _ _)

def Reads (M : Family n) (u : Slot n) (v : CutReal) :=
  ∃ i j : Index n, code i j=u.val ∧ M.val i j=v

theorem read_unique (M : Family n) (u : Slot n) : ∃! v, Reads M u v := by
  obtain ⟨i,j,a⟩ := code_surjective u
  refine ⟨M.val i j,⟨i,j,a,rfl⟩,?_⟩
  rintro v ⟨k,l,g,rfl⟩
  exact M.constant (g.trans a.symm)

def values (M : Family n) (u : Slot n) : CutReal :=
  PHI1Paper.CutUniqueValue.ofUnique _ (read_unique M u)

theorem values_apply (M : Family n) (i j : Index n) (h : code i j∈parameters n) :
    values M ⟨code i j,h⟩=M.val i j :=
  PHI1Paper.CutUniqueValue.ofUnique_eq _ _ _ ⟨i,j,rfl,rfl⟩

def fill (a : Slot n → CutReal) (i j : Index n) :=
  if h : code i j∈parameters n then a ⟨code i j,h⟩ else completion (cluster i) (cluster j)

def assemble (a : Slot n → CutReal) : Family n := by
  refine ⟨fill a,?_,?_,?_⟩
  · intro i j k
    exact dif_neg (fun t => (code_mem i j).mp t k)
  · intro i j
    unfold fill
    rw [code_symm i j,completion_symmetric (cluster i)]
  intro σ i j
  unfold fill
  rw [code_invariant,cluster_indexPermutation,cluster_indexPermutation,AtomSymmetry.completion_relabel]

theorem values_assemble (a : Slot n → CutReal) : values (assemble a)=a := by
  funext u
  obtain ⟨i,j,e⟩ := code_surjective u
  have h : code i j∈parameters n := e.symm ▸ u.property
  have eq : u=⟨code i j,h⟩ := Subtype.ext e.symm
  rw [eq,values_apply]
  exact dif_pos h

theorem assemble_values (M : Family n) : assemble (values M)=M := by
  apply Subtype.ext
  funext i j
  change fill _ i j=M.val i j
  unfold fill
  split
  · exact values_apply M i j _
  next h =>
    have cc : ¬¬Compat (cluster i) (cluster j) := fun c => h ((code_mem _ _).mpr c)
    symm
    apply M.property.1
    by_cases b : Below (cluster i) (cluster j)
    · exact .inr (.inl b)
    by_cases c : Below (cluster j) (cluster i)
    · exact .inr (.inr c)
    exact .inl (fun x u v => cc (fun t => t.elim (fun a => a x u v) (fun d => d.elim b c)))

def matrix_parameters (n : ℕ) : Family n ≃ (Slot n → CutReal) where
  toFun := values
  invFun := assemble
  left_inv := assemble_values
  right_inv := values_assemble

end PHI1Paper.Crossing
