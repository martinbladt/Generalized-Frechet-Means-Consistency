module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

/-! # Algebraic bisector lemmas with explicit data

The first-variation identity and geodesic reversal separate covectors on a bisector.
Polarization identifies a squared-distance bisector with an affine level set. The data in
these arguments are explicit, so neither the statements nor the proofs require choice.
-/

namespace PhiMeans.Geometry

private theorem centre_eq_of_terminal_covector_eq {M V D : Type*}
    (dual : V → D) (hdual : Function.Injective dual) (reverse : V → M)
    {p q : M} {u v : V} (hp : reverse u = p) (hq : reverse v = q)
    (h : dual u = dual v) : p = q :=
  hp.symm.trans ((congrArg reverse (hdual h)).trans hq)

/-- On a bisector, equal distance covectors would give equal terminal velocities and hence
recover the same centre by reversal. This version uses the two terminal vectors explicitly. -/
theorem distance_covectors_ne_of_firstVariation_of_reversal
    {M R C V D : Type*} {p q : M} (hpq : p ≠ q) {r s : R} (hrs : r = s)
    {A B : C} {u v : V} (scale : R → C → D) (dual : V → D)
    (hdual : Function.Injective dual) (reverse : V → M)
    (hGaussP : scale r A = dual u) (hGaussQ : scale s B = dual v)
    (hreverseP : reverse u = p) (hreverseQ : reverse v = q) : A ≠ B := by
  intro hAB
  apply hpq
  apply centre_eq_of_terminal_covector_eq dual hdual reverse hreverseP hreverseQ
  exact hGaussP.symm.trans ((congrArg₂ scale hrs hAB).trans hGaussQ)

/-- First variation and reversal recover a centre from its distance and distance covector.
`scale` converts a distance covector to the squared-distance covector used by first variation. -/
theorem injective_distance_covector_of_firstVariation_of_reversal
    {A M R C V D : Type*} (centre : A → M) (hcentre : Function.Injective centre)
    (radius : A → R) (covector : A → C) (terminal : A → V)
    (scale : R → C → D) (dual : V → D) (hdual : Function.Injective dual)
    (reverse : V → M)
    (hGauss : ∀ a, scale (radius a) (covector a) = dual (terminal a))
    (hreverse : ∀ a, reverse (terminal a) = centre a) :
    Function.Injective (fun a => (radius a, covector a)) := by
  intro a b h
  have hscale := congrArg (fun rc : R × C => scale rc.1 rc.2) h
  apply hcentre
  apply centre_eq_of_terminal_covector_eq dual hdual reverse (hreverse a) (hreverse b)
  exact (hGauss a).symm.trans (hscale.trans (hGauss b))

/-- A pairing with a definite diagonal separates vectors as covectors. -/
theorem injective_pairing_of_diagonal_ne_zero
    {V R : Type*} [AddGroup V] [AddGroup R] (B : V → V → R)
    (hsub : ∀ u v z, B (u - v) z = B u z - B v z)
    (hdiag : ∀ v, B v v = 0 → v = 0) : Function.Injective B := by
  intro u v huv
  apply sub_eq_zero.mp
  apply hdiag
  rw [hsub, congrFun huv (u - v), sub_self]

/-- Polarization gives the equation of the squared-distance bisector in terms of its normal
pairing. The right-hand side gives the level directly from the centres. -/
theorem squaredDistance_bisector_iff_of_polarization
    {V R : Type*} [Sub V] [AddCommGroup R]
    (d₂ : V → V → R) (Q : V → R) (B : V → V → R)
    (hpol : ∀ x a, d₂ x a = Q x + Q a - (2 : ℕ) • B a x)
    (hsub : ∀ a b x, B (a - b) x = B a x - B b x) (x a b : V) :
    d₂ x a = d₂ x b ↔ (2 : ℕ) • B (b - a) x = Q b - Q a := by
  rw [← sub_eq_zero (a := d₂ x a) (b := d₂ x b)]
  have h : d₂ x a - d₂ x b = (2 : ℕ) • B (b - a) x - (Q b - Q a) := by
    rw [hpol x a, hpol x b, hsub]
    simp only [two_nsmul]
    abel
  rw [h, sub_eq_zero]

/-- An explicit point on the bisector gives a translate of the kernel of the separating
covector. In particular this applies with the midpoint supplied as `m`. -/
theorem squaredDistance_bisector_iff_pairing_sub_eq_zero
    {V R : Type*} [Sub V] [AddCommGroup R]
    (d₂ : V → V → R) (Q : V → R) (B : V → V → R)
    (hpol : ∀ x a, d₂ x a = Q x + Q a - (2 : ℕ) • B a x)
    (hsubLeft : ∀ a b x, B (a - b) x = B a x - B b x)
    (hsubRight : ∀ v x y, B v (x - y) = B v x - B v y)
    (htwo : Function.Injective (fun r : R => (2 : ℕ) • r))
    (x a b m : V) (hm : d₂ m a = d₂ m b) :
    d₂ x a = d₂ x b ↔ B (b - a) (x - m) = 0 := by
  have hm' := (squaredDistance_bisector_iff_of_polarization d₂ Q B hpol hsubLeft m a b).mp hm
  rw [squaredDistance_bisector_iff_of_polarization d₂ Q B hpol hsubLeft x a b,
    hsubRight, sub_eq_zero, ← hm']
  exact htwo.eq_iff

/-- The reflection `x ↦ a + b - x` is involutive, exchanges the two centres, and preserves a
squared distance given by an even displacement function. -/
theorem additive_reflection_swaps_and_preserves_squaredDistance
    {V R : Type*} [AddCommGroup V] (d₂ : V → V → R) (Q : V → R)
    (hQ : ∀ v, Q (-v) = Q v) (hd : ∀ x y, d₂ x y = Q (x - y)) (a b : V) :
    Function.Involutive (fun x => a + b - x) ∧ a + b - a = b ∧ a + b - b = a ∧
      ∀ x y, d₂ (a + b - x) (a + b - y) = d₂ x y := by
  refine ⟨fun x => ?_, ?_, ?_, fun x y => ?_⟩
  · change a + b - (a + b - x) = x
    abel
  · abel
  · abel
  · rw [hd, hd, show a + b - x - (a + b - y) = -(x - y) by abel, hQ]

end PhiMeans.Geometry
