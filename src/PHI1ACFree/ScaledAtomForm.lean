module

public import PHI1ACFree.PartialAtomForm

@[expose] public section

namespace PHI1ACFree.TreeAtoms
open MaskAlgebra

section Algebra
variable {K : Type*} [CommRing K]

def scaledGram {n : ℕ} (c : K) (d : Mask n → K) (A B : Mask n) : K :=
  c * d A * d B * gram A B

theorem quadratic_scaledGram {n : ℕ} (c : K) (d a : Mask n → K) :
    quadratic (scaledGram c d) a = c * quadratic gram (fun A => d A * a A) := by
  unfold quadratic scaledGram
  calc
    _ = sum (fun A => c * ((d A * a A) *
        sum (fun B => (d B * a B) * gram A B))) := by
      apply congrArg sum
      funext A
      have he : (fun B => a B * (c * d A * d B * gram A B)) =
          (fun B => (c*d A) * ((d B*a B)*gram A B)) := by
        funext B
        ring
      rw [he, sum_mul_left]
      ring
    _ = _ := sum_mul_left _ _

theorem scaledGram_symmetric {n : ℕ} (c : K) (d : Mask n → K) (A B : Mask n) :
    scaledGram c d A B = scaledGram c d B A := by
  unfold scaledGram
  rw [gram_symmetric A B]
  ring

end Algebra

section Positivity
variable {K : Type*} [CommRing K] [PartialOrder K] [IsOrderedRing K]

theorem scaledGram_positive (hs : Partial.PositiveScalars K) {n : ℕ}
    (hn : 2 ≤ n) (c : K) (hc : 0 < c) (d : Mask n → K)
    (hd : ∀ A, Proper A → 0 < d A) (a : Mask n → K)
    (ha : ProperSupport a) (hne : a ≠ 0) : 0 < quadratic (scaledGram c d) a := by
  have hb : ProperSupport (fun A => d A*a A) := by
    intro A hA
    change d A * a A = 0
    rw [ha A hA, mul_zero]
  have hbn : (fun A => d A*a A) ≠ 0 := by
    intro he
    apply hne
    funext A
    by_cases hA : Proper A
    · exact Partial.zero_of_nonzero_mul hs (hd A hA).ne' (congrFun he A)
    · exact ha A hA
  rw [quadratic_scaledGram]
  exact hs.product_positive c _ hc (Partial.gram_positive hs hn _ hb hbn)

end Positivity
end PHI1ACFree.TreeAtoms
