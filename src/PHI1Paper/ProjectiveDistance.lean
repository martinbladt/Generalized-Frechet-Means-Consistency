module
public import PHI1Paper.ProjectiveMirror

@[expose] public noncomputable section
namespace PHI1Paper.ProjectiveExchange
open CutLocus47.ProjectiveNoChoice
open Ambient Scalar Reciprocal Symmetry
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000
variable {R K ι : Type*} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R]
  [IsOrderedRing R] [AddLeftStrictMono R] [AddRightStrictMono R]
  [Reciprocal R] [SupSet R] [Scalar.Complete R] [TopologicalSpace R]
  [IntervalBasis R] [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  [Enumeration ι] [DecidableEq ι] (D : Parts R K)

variable {x y : ι → K} {p q V : Mat ι K}


open PhiMeans.ChoiceFree

abbrev Space (R K ι : Type*) [CommRing R] [Ring K] [StarRing K] [Algebra R K]
    [TopologicalSpace R] [TopologicalSpace K] [Enumeration ι] [DecidableEq ι] :=
  {p : Mat ι K // OnImage (coordinates (R := R)) p}

local notation "X" => Space R K ι

theorem laws (b c e : X) :
    0 ≤ Ambient.dist D b.val c.val ∧ Ambient.dist D b.val c.val ≤ quarter (Rotation.oscillator R) ∧
    (Ambient.dist D b.val c.val = 0 ↔ b.val=c.val) ∧
    Ambient.dist D b.val c.val = Ambient.dist D c.val b.val ∧
    Ambient.dist D b.val e.val ≤ Ambient.dist D b.val c.val + Ambient.dist D c.val e.val := by
  unfold Ambient.dist
  rw [intrinsic_eq (Rotation.oscillator R)]
  exact angular_metric _ _ _ b.property c.property e.property

def metric : DistanceData R X where
  dist b c := Ambient.dist D b.val c.val
  nonnegative b c := (laws D b c c).1
  eq_zero_iff b c := (laws D b c c).2.2.1.trans
    ⟨fun h => Subtype.ext h,fun h => congrArg (fun z : X => z.val) h⟩
  symmetric b c := (laws D b c c).2.2.2.1
  triangle b c e := (laws D b c e).2.2.2.2

theorem swaps (s : Symmetry.Laws D ι) (b c : X) :
    ∃ T : X ≃ X, (∀ v w, (metric D).dist (T v) (T w)=(metric D).dist v w) ∧
      T b=c ∧ T c=b := by
  obtain ⟨x,hx,t⟩ := b.property
  obtain ⟨y,hy,r⟩ := c.property
  obtain ⟨a,ha,e⟩ := midpoint_mirror D hx hy
  let f (z : X) : X := ⟨_,s.stable a ha _ z.property⟩
  have inv (z) : f (f z)=z := Subtype.ext (s.twice _ (project ha) _)
  have mv : f b=c := by
    apply Subtype.ext
    change reflect (put (P a)) b.val=c.val
    rw [←t,←r]
    exact e
  exact ⟨⟨f,f,inv,inv⟩,fun v w => s.isometric a ha _ _ v.property w.property,mv,
    show f c=b by rw [←mv,inv]⟩

end PHI1Paper.ProjectiveExchange
