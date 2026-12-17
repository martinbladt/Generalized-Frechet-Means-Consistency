module
public import PHI1Paper.FourTestData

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

def Tests {k : ℕ} (a : Data) (b : Fin k → I → Bool) (p : Fin k → Fin 4 → Int) :=
  ∀ r i, positive a.t (if b r i then test a i (p r) else minus (num 0) (test a i (p r)))=true

def Realizes (a : Data) (z : Roots a.t) (v : Family 4 4) :=
  ∀ i j, (a.D:C)*gram v (ix i) (ix j)=ev z (a.g i j)
def Validated (a : Data) :=
  ∃ z : Roots a.t, ∃ v : Family 4 4, Realizes a z v ∧
    CompatibleEntries (gram v) ∧ NoCompatibleCollisions (gram v)

theorem dot4 (v w : Coordinates 4) : dot v w =
    v 0*w 0+(v 1*w 1+(v 2*w 2+v 3*w 3)) := by
  change v 0*w 0+(v 1*w 1+(v 2*w 2+(v 3*w 3+0)))=_
  rw [add_zero]

include em in
theorem validate (a : Data) (h : Checked a) {k : ℕ} (b : Fin k → I → Bool)
    (p : Fin k → Fin 4 → Int) (cov : Covers b) (tests : Tests a b p) : Validated a := by
  obtain ⟨z⟩ := roots em a.t h.rad h.second
  have aux (j : Fin 4) : ∃ u : C × C, (a.D:C)*(u.1*u.1)=ev z (a.w j) ∧ u.1*u.2=1 := by
    have m := positive_ok em z _ (h.weights j)
    have m' := CutScalars.product_positive em _ _ (natInverse_positive h.scale) m
    obtain ⟨s,r,hs,sr⟩ := CutRoots.positive_square_root_inverse em _ m'
    refine ⟨(s,r),?_,(mul_comm s r).trans sr⟩
    change (a.D:C)*(s*s)=_
    rw [hs,←mul_assoc,natInverse_cancel h.scale,one_mul]
  obtain ⟨u,hu⟩ := finite_choices _ aux
  let v : Family 4 4 := fun i j => (u j).1*ev z (a.v (atI i) j)
  have prod (i j : I) (w : Fin 4) : (a.D:C)*(v (ix i) w * v (ix j) w) =
      ev z (times a.t (a.w w) (times a.t (a.v i w) (a.v j w))) := by
    rw [et,et,←(hu w).1]
    change (a.D:C)*((u w).1*ev z (a.v i w)*((u w).1*ev z (a.v j w)))=_
    ring
  have real : Realizes a z v := by
    intro i j
    rw [gram,dot4,←h.gram i j,products,total,ep,ep,ep,←prod,←prod,←prod,←prod]
    ring
  refine ⟨z,v,real,match_ok a z h.scale h.compat v real,separated em cov ?_⟩
  intro r
  let dir : Coordinates 4 := fun j => (u j).2*(p r j:C)
  have term (i : I) (w : Fin 4) : v (ix i) w * dir w =
      ev z (times a.t (a.v i w) (num (p r w))) := by
    rw [et,en]
    calc
      _ = (u w).1*(u w).2*(ev z (a.v i w)*(p r w:C)) := by
        change (u w).1*ev z (a.v i w)*((u w).2*(p r w:C))=_
        ring
      _ = _ := by rw [(hu w).2,one_mul]
  refine ⟨dir,?_⟩
  intro i
  have e : dot (v (ix i)) dir=ev z (test a i (p r)) := by
    rw [dot4,term,term,term,term,test,total,ep,ep,ep]
  rw [e]
  have gt := positive_ok em z _ (tests r i)
  cases hri : b r i
  · simp only [hri,Bool.false_eq_true,if_false,es,en,Int.cast_zero,zero_sub,neg_pos] at gt
    exact gt
  · simp only [hri,if_true] at gt
    exact gt
end PHI1Paper.Quartic
