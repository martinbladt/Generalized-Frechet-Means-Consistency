module
public import CutLocus47.ProjectiveAffine
@[expose] public noncomputable section

namespace CutLocus47.ProjectiveNoChoice.Affine
open Calculus Scalar Ambient
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

variable {R K J : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R]
  [IsOrderedRing R] [AddLeftStrictMono R] [AddRightStrictMono R]
  [Reciprocal R] [SupSet R] [Scalar.Complete R] [TopologicalSpace R]
  [IntervalBasis R] [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  {D : Parts R K}

/-- Real coordinates on the coefficient algebra. Every operation used by the
atlas is certified componentwise over the scalar line. -/
structure Components (D : Parts R K) (J : Type) where
  get : J → K → R
  make : (J → R) → K
  read_make : ∀ v j, get j (make v) = v j
  make_read : ∀ a, make (fun j => get j a) = a
  add : ∀ j a b, get j (a+b) = get j a + get j b
  scale : ∀ j (t : R) a, get j (t • a) = t * get j a
  real : J
  read_real : ∀ a, get real a = D.re a
  cont : ∀ j, Continuous (get j)
  assemble : ∀ {X : Type} [TopologicalSpace X] {f : X → K} {x : X},
    (∀ j, ContinuousAt (fun z => get j (f z)) x) → ContinuousAt f x
  conj : ∀ {E : Type} [AddCommGroup E] [Module R E] [TopologicalSpace E] {U : Set E} {f : E → K},
    (∀ j, Regular U (fun x => get j (f x))) → ∀ j, Regular U (fun x => get j (star (f x)))
  prod : ∀ {E : Type} [AddCommGroup E] [Module R E] [TopologicalSpace E] {U : Set E} {f g : E → K},
    (∀ j, Regular U (fun x => get j (f x))) → (∀ j, Regular U (fun x => get j (g x))) →
    ∀ j, Regular U (fun x => get j (f x * g x))

section Models
variable (R)

def realComponents [StarRing R] [TrivialStar R] : Components (realParts (R := R)) Unit where
  get _ x := x
  make v := v ()
  read_make _ _ := rfl
  make_read _ := rfl
  add _ _ _ := rfl
  scale _ _ _ := rfl
  real := ()
  read_real _ := rfl
  cont _ := ⟨fun _ h => h⟩
  assemble h := h ()
  conj h _ := by simpa only [star_trivial] using h ()
  prod h k _ := (h ()).mul (k ())

attribute [local instance] complexSpace quaternionSpace

def complexComponents : Components (complexParts (R := R)) Bool where
  get := cp
  make v := ⟨v false,v true⟩
  read_make v j := by cases j <;> rfl
  make_read _ := rfl
  add j _ _ := by cases j <;> rfl
  scale j _ _ := by cases j <;> rfl
  real := false
  read_real _ := rfl
  cont j := ⟨entry_open cp j⟩
  assemble h := assemble_cont cp h
  conj h j := by
    cases j
    · simpa only [cp,QuadraticAlgebra.re_star,zero_mul,add_zero] using h false
    · exact (h true).neg
  prod h k j := by
    cases j
    · simp only [cp,QuadraticAlgebra.re_mul]
      exact ((h false).mul (k false)).add (((Regular.const (-1:R)).mul (h true)).mul (k true))
    · simp only [cp,QuadraticAlgebra.im_mul,zero_mul,add_zero]
      exact ((h false).mul (k true)).add ((h true).mul (k false))

def quaternionComponents : Components (quaternionParts (R := R)) (Bool × Bool) where
  get := qp
  make v := ⟨v (false,false),v (false,true),v (true,false),v (true,true)⟩
  read_make v j := by rcases j with ⟨_|_,_|_⟩ <;> rfl
  make_read _ := rfl
  add j _ _ := by rcases j with ⟨_|_,_|_⟩ <;> rfl
  scale j _ _ := by rcases j with ⟨_|_,_|_⟩ <;> rfl
  real := (false,false)
  read_real _ := rfl
  cont j := ⟨entry_open qp j⟩
  assemble h := assemble_cont qp h
  conj h j := by
    rcases j with ⟨_|_,_|_⟩
    · simpa only [qp,Quaternion.re_star] using h (false,false)
    · exact (h (false,true)).neg
    · exact (h (true,false)).neg
    · exact (h (true,true)).neg
  prod h l j := by
    have a := h (false,false)
    have b := h (false,true)
    have c := h (true,false)
    have d := h (true,true)
    have r := l (false,false)
    have i := l (false,true)
    have j' := l (true,false)
    have k := l (true,true)
    rcases j with ⟨_|_,_|_⟩
    · simp only [qp,Quaternion.re_mul]
      exact (((a.mul r).sub (b.mul i)).sub (c.mul j')).sub (d.mul k)
    · simp only [qp,Quaternion.imI_mul]
      exact (((a.mul i).add (b.mul r)).add (c.mul k)).sub (d.mul j')
    · simp only [qp,Quaternion.imJ_mul]
      exact (((a.mul j').sub (b.mul k)).add (c.mul r)).add (d.mul i)
    · simp only [qp,Quaternion.imK_mul]
      exact (((a.mul k).add (b.mul j')).sub (c.mul i)).add (d.mul r)
end Models

end CutLocus47.ProjectiveNoChoice.Affine
