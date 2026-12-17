module
public import CutLocus47.ProjectiveConcrete
public import PhiMeans.ChoiceFreeCore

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


theorem reflect_row {a : ι → K} (hx : corr x x=1) (ha : corr a a=1) :
    reflect (put (P a)) (put (P x)) =
    put (P (row x (P a) + row x (P a) - x)) := by
  let m := put (P a)
  let p := put (P x)
  have he : Maps.outer x (row x (P a) + row x (P a) - x)=p*mirror m := by
    rw [Maps.outer_sub,Maps.outer_add,mirror,mul_sub,mul_add,mul_one]
    change Maps.outer x (row x (entry m)) + Maps.outer x (row x (entry m)) - p=_
    rw [Maps.outer_mul]
  rw [←Maps.outer_square hx (row x (P a) + row x (P a) - x),he,star_mul,mirror_self (project ha),(project hx).herm]
  change mirror m * p * mirror m = mirror m * p * (p * mirror m)
  rw [←mul_assoc,mul_assoc (mirror m) p p,(project hx).idem]

theorem twice_turn {v : ι → K} (f : Frame x v) (t : R) :
    reflect (put (P (ray (angle (Rotation.oscillator R) D.norm) x v t))) (put (P x)) =
    put (P (ray (angle (Rotation.oscillator R) D.norm) x v (t+t))) := by
  let o := Rotation.oscillator R
  let a := ray (angle o D.norm) x v t
  have ha := ray_unit (angle o D.norm) f D.norm.conjugate t
  rw [reflect_row f.base ha]
  have z : row x (P a)=o.C t • a := f.row_turn D.norm.conjugate _ _
  have w : row x (P a)+row x (P a)-x=turn x v (o.C (t+t)) (o.S (t+t)) := by
    rw [z,cos_add,sin_add]
    change o.C t • turn x v (o.C t) (o.S t) + o.C t • turn x v (o.C t) (o.S t) - x = _
    have c : o.C t*o.C t-o.S t*o.S t=o.C t*o.C t+o.C t*o.C t-1 := by
      calc
        _ = o.C t*o.C t+o.C t*o.C t-(o.C t*o.C t+o.S t*o.S t) := by ring
        _ = _ := by rw [Scalar.unit]
    rw [turn,turn,c,mul_comm (o.S t) (o.C t)]
    simp only [smul_add,smul_smul,add_smul,sub_smul,one_smul]
    abel
  exact congrArg (fun r => put (P r)) w

include D in
theorem midpoint_mirror (hx : corr x x=1) (hy : corr y y=1) :
    ∃ a : ι → K, corr a a=1 ∧ reflect (put (P a)) (put (P x))=put (P y) := by
  let o := Rotation.oscillator R
  let g := angle o D.norm
  let t := delta o D.norm x y
  have hl : 0 ≤ t := (delta_range o D.norm x y).1
  have hu : t ≤ quarter o := (delta_range o D.norm x y).2
  rcases ltGe 0 t with ht|ht
  · have hh : ∃ v, Frame x v ∧ P (ray g x v t) = P y := by
      rcases ltGe t (quarter o) with h|h
      · exact delta_ray o D.norm hx hy ht h
      · have he : t = g.L := le_antisymm hu h
        have hc : corr x y = 0 := (g.zero _).mp he
        exact ⟨y,⟨hx,hy,hc⟩,by rw [he,ray_limit]⟩
    obtain ⟨v,f,he⟩ := hh
    refine ⟨_,ray_unit g f D.norm.conjugate (Rotation.half t),?_⟩
    exact (twice_turn D f _).trans (by rw [Rotation.half_add];exact congrArg put he)
  have eq := (delta_zero o D.norm hx hy).mp (le_antisymm ht hl)
  exact ⟨x,hx,(reflect_fixed (project hx) rfl).trans (congrArg put eq)⟩

end PHI1Paper.ProjectiveExchange
