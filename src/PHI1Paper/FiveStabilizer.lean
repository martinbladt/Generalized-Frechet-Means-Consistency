module
public import PHI1Paper.FiveEntries
public import PHI1Paper.SmallLeafExact

@[expose] public section
namespace PHI1Paper.DyadicFive
open PhiMeans.ChoiceFree PHI1ACFree CompactAnalysis
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open ProperTreeCoordinates GeneralTreeGram SharpGramFactor FiniteOrthogonalCongruence
open MaskAlgebra ClusterHeights NormalizedCompletion ProperTreeSymmetry
open TreeEquivariantExistence TreeExactGroupRealization TreeGramStabilizers
open MaskPermutations SupportedClosure
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 5500000
private local instance : IsOrderedRing CutReal := CutScalars.orderedRing
local notation "C" => CutReal
variable (em : ∀ P : Prop, P ∨ ¬P)
attribute [local instance 3500] PHI1Paper.SupportedClosure.leafGroup
attribute [local instance 4000] Quartic.allDec Quartic.exDec

open WordParity FiniteEvenPermutations
def target (σ : Perm 5) : Bool :=
  decide (σ 4=4) && (orientation σ == orientation (Equiv.refl (Fin 5)))

theorem target_iff (σ : Perm 5) : target σ=true ↔ σ∈A4fixingFifth := by
  rw [target,Bool.and_eq_true_iff,decide_eq_true_iff,beq_iff_eq]
  constructor
  · rintro ⟨f,e⟩
    constructor
    · intro k u
      change ¬(k=0 ∨ k=1 ∨ k=2 ∨ k=3) at u
      rw [show k=4 by omega];exact f
    obtain ⟨L,h,rfl⟩ := exists_word σ
    rw [word L h] at e
    by_cases q : L.length%2=0
    · exact ⟨L,h,q,rfl⟩
    rw [if_neg q] at e
    cases t : orientation (Equiv.refl (Fin 5)) <;> rw [t] at e <;> contradiction
  rintro ⟨h,e⟩
  exact ⟨h 4 (by change ¬ ((4 : Fin 5)=0 ∨ 4=1 ∨ 4=2 ∨ 4=3);decide),even_preserves e⟩

def act (σ : Perm 5) (i : I) := row (indexPermutation σ (index i))
def test (σ : Perm 5) : Prop :=
  (∀ i j, gramNum (act σ i) (act σ j) = gramNum i j) ↔ target σ=true
instance (σ : Perm 5) : Decidable (test σ) := by unfold test;infer_instance

theorem verify : ∀ i : Fin 120, test (FourLink.enumerate 5 i) := by decide +kernel

theorem cast_eq {a b : Int} (e : (a:C)=(b:C)) : a=b := by
  have f {x y : Int} (h : x<y) (eq : (x:C)=(y:C)) : False := by
    have r := Quartic.castPos (show 0<y-x by omega)
    rw [Int.cast_sub,eq,sub_self] at r
    exact (lt_irrefl _ r)
  rcases lt_trichotomy a b with l|l|l
  · exact (f l e).elim
  · exact l
  exact (f l e.symm).elim

theorem exact_group : stabilizer matrix=A4fixingFifth := by
  apply Subgroup.ext
  intro σ
  have c : test σ := by
    obtain ⟨i,rfl⟩ := (FourLink.enumerate 5).surjective σ
    exact verify i
  rw [←target_iff,←show (∀ i j, gramNum (act σ i) (act σ j)=gramNum i j) ↔ target σ=true from c]
  constructor
  · intro h i j
    apply cast_eq
    rw [←scale,←scale,act,act,index_row,index_row]
    exact congrArg (fun x : C => (gden:C)*x) (h (index i) (index j))
  intro g a b
  have e := g (row a) (row b)
  rw [act,act,index_row,index_row] at e
  change matrix (indexPermutation σ a) (indexPermutation σ b)=matrix a b
  rw [matrix,matrix,e]

end PHI1Paper.DyadicFive
