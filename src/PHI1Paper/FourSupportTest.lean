module
public import PHI1Paper.RadicalCheck

@[expose] public section
namespace PHI1Paper.Quartic
open PhiMeans.ChoiceFree PHI1ACFree CompactAnalysis
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open ProperTreeCoordinates GeneralTreeGram SharpGramFactor FiniteOrthogonalCongruence
open MaskAlgebra ClusterHeights BranchRestriction LinkParity NormalizedCompletion
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000
local instance : IsOrderedRing CutReal := CutScalars.orderedRing
local notation "C" => CutReal
variable (em : ∀ P : Prop, P ∨ ¬P)

abbrev I := Fin 10
abbrev Idx := Fin (ProperClusterIndex.size 4)
def ix (i : I) : Idx := ⟨i.val,by rw [show ProperClusterIndex.size 4=10 by decide];exact i.isLt⟩
def atI (i : Idx) : I := ⟨i.val,by simpa only [show ProperClusterIndex.size 4=10 by decide] using i.isLt⟩
local instance (priority := 4000) allDec {m : ℕ} (R : Fin m → Prop) [DecidablePred R] :
    Decidable (∀ i, R i) := ClusterHeights.finiteAll R (fun _ => inferInstance)
local instance (priority := 4000) exDec {m : ℕ} (R : Fin m → Prop) [DecidablePred R] :
    Decidable (∃ i, R i) := ClusterHeights.finiteAny R (fun _ => inferInstance)

/-- The 10 singletons and 15 edges of the four-leaf complex. -/
def face (i : Fin 25) : I × I := match i.val with
  | 0 => (0,0)
  | 1 => (0,3)
  | 2 => (0,6)
  | 3 => (0,7)
  | 4 => (1,1)
  | 5 => (1,3)
  | 6 => (1,5)
  | 7 => (1,8)
  | 8 => (2,2)
  | 9 => (2,3)
  | 10 => (2,4)
  | 11 => (2,9)
  | 12 => (3,3)
  | 13 => (4,4)
  | 14 => (4,6)
  | 15 => (4,8)
  | 16 => (5,5)
  | 17 => (5,6)
  | 18 => (5,9)
  | 19 => (6,6)
  | 20 => (7,7)
  | 21 => (7,8)
  | 22 => (7,9)
  | 23 => (8,8)
  | _ => (9,9)

abbrev F := Fin 25
def InF (i : I) (f : F) : Prop := i=(face f).1 ∨ i=(face f).2
def Apart (f g : F) : Prop := ¬InF (face f).1 g ∧ ¬InF (face f).2 g
instance (i : I) (f : F) : Decidable (InF i f) := by unfold InF;infer_instance
instance (f g : F) : Decidable (Apart f g) := by unfold Apart;infer_instance
def Rel (i j : I) := Compat (cluster (ix i)) (cluster (ix j))
theorem edge_index : ∀ i j, Rel i j ↔ ∃ f, InF i f ∧ InF j f := by
  unfold Rel Compat ClusterHeights.Disjoint Below Member
  decide
theorem triangle : ∀ i j k, (∃ f, InF i f ∧ InF j f) → i≠j →
    (∃ f, InF i f ∧ InF k f) → (∃ f, InF j f ∧ InF k f) → k=i ∨ k=j := by
  decide
theorem extra : ∀ f, ∃ g, Apart f g := by decide

def Fits (P : I → Prop) (f : F) :=
  (∀ i, P i → InF i f) ∧ P (face f).1 ∧ P (face f).2
include em in
theorem fit (P : I → Prop) (h : ∀ i j, P i → P j → Rel i j) (ex : ∃ i, P i) :
    ∃ f, Fits P f := by
  obtain ⟨i,hi⟩ := ex
  rcases em (∃ j, P j ∧ i≠j) with ⟨j,hj,n⟩|no
  · have a := (edge_index i j).mp (h i j hi hj)
    obtain ⟨f,u,v⟩ := a
    refine ⟨f,?_,?_⟩
    · intro k hk
      rcases triangle i j k ⟨f,u,v⟩ n ((edge_index _ _).mp (h _ _ hi hk))
        ((edge_index _ _).mp (h _ _ hj hk)) with rfl|rfl
      · exact u
      · exact v
    · rcases u with rfl|rfl <;> rcases v with rfl|rfl
      · exact (n rfl).elim
      · exact ⟨hi,hj⟩
      · exact ⟨hj,hi⟩
      · exact (n rfl).elim
  · obtain ⟨f,hf⟩ := (by decide : ∀ i : I, ∃ f, face f=(i,i)) i
    refine ⟨f,?_,by rw [hf];exact hi,by rw [hf];exact hi⟩
    intro j hj
    rcases em (i=j) with rfl|n
    · exact .inl (congrArg Prod.fst hf).symm
    exact (no ⟨j,hj,n⟩).elim

def Covers {k : ℕ} (b : Fin k → I → Bool) :=
  ∀ f g, Apart f g → ∃ r, b r (face f).1 = b r (face f).2 ∧
    b r (face g).1 = b r (face g).2 ∧ b r (face f).1 ≠ b r (face g).1

def Signs {k : ℕ} (v : Family 4 4) (b : Fin k → I → Bool) :=
  ∀ r, ∃ u : Coordinates 4, ∀ i, if b r i then 0<dot (v (ix i)) u else dot (v (ix i)) u<0

include em in
theorem separate {k : ℕ} (b : Fin k → I → Bool) (v : Family 4 4)
    (h : Covers b) (s : Signs v b) (f g : F) (fg : Apart f g) :
    ∃ u : Coordinates 4, (∀ i, InF i f → 0<dot (v (ix i)) u) ∧
      ∀ i, InF i g → dot (v (ix i)) u<0 := by
  obtain ⟨r,l,a,e⟩ := h f g fg
  obtain ⟨u,hu⟩ := s r
  have p (i) (w : InF i f) : b r i = b r (face f).1 := by
    rcases w with rfl|rfl
    · rfl
    · exact l.symm
  have q (i) (w : InF i g) : b r i = b r (face g).1 := by
    rcases w with rfl|rfl
    · rfl
    · exact a.symm
  cases ef : b r (face f).1 <;> cases eg : b r (face g).1
  · exact (e (ef.trans eg.symm)).elim
  · refine ⟨(-1:C) • u,?_,?_⟩
    · intro i w
      rw [dot_smul_right,show (-1:C)*dot (v (ix i)) u= -dot (v (ix i)) u by ring,neg_pos]
      simpa only [p _ w,ef,Bool.false_eq_true,if_false] using hu i
    · intro i w
      rw [dot_smul_right,show (-1:C)*dot (v (ix i)) u= -dot (v (ix i)) u by ring,neg_lt_zero]
      simpa only [q _ w,eg,if_true] using hu i
  · exact ⟨u,fun i w => by simpa only [p _ w,ef,if_true] using hu i,
      fun i w => by simpa only [q _ w,eg,Bool.false_eq_true,if_false] using hu i⟩
  exact (e (ef.trans eg.symm)).elim
end PHI1Paper.Quartic
