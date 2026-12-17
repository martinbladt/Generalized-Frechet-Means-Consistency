module
public import PHI1Paper.PullbackResults
@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1.Hausdorff
open Set BracketedReal ExtendedCutIntegral
open PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational

private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2500) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2500) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2500) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2500) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H
open PHI1ACFree PHI1Paper.Specialize
set_option maxHeartbeats 1300000
variable (em : ∀ P : Prop, P ∨ ¬P)
variable {X : Type} {d : DistanceData C X} {a b x y z w : X}


namespace LocalFlow
open Track
variable {p q : X} {R L s t a₀ b₀ : C} {n : ℕ}

open CutEuclidean PHI1Paper.FiniteCoordinateCompactness
variable {f : Tangent n → X} {g : X → Tangent n}
variable {F : X → Tangent n → X} {G : X → X → Tangent n} {r : Q}

variable {A : (C → X) → C → Prop} {J : Tangent n → Tangent n → Tangent n}

/-- Constant scalar derivative on the unit interval. The error accumulates
over a finite subdivision whose size may depend on the tolerance. -/
theorem affine_derivative {h g : C → C} (dif : HasUniformCutDerivativeOnInterval h g 0 1)
    {m : C} (k : ∀ t, 0≤t → t≤1 → g t=m) {t : C} (pt : 0≤t) (ut : t≤1) :
    h t=h 0+m*t := by
  let E (s : C) := h s-h 0-m*s
  have eq : cutAbs (E t)≤0 := by
    apply BracketedReal.le_of_forall_le_add_ofBase
    intro ε a
    obtain ⟨δ,p,v⟩ := dif ε a
    let P := fun s : Icc (0:C) t => cutAbs (E s.val)≤ofBase ε*s.val
    have zero : P ⟨0,le_rfl,pt⟩ := by
      change cutAbs (h 0-h 0-m*0)≤ofBase ε*0
      rw [sub_self,mul_zero,mul_zero,sub_zero,(cutAbs_eq_zero_iff _).mpr rfl]
    have step (i j : Icc (0:C) t) (l : i.val≤j.val) (b : j.val-i.val≤ofBase δ)
        (old : P i) : P j := by
      have e : cutDistanceData.dist j.val i.val=j.val-i.val := abs_nonneg_eq (sub_nonneg.mpr l)
      have f := v _ _ i.property.1 l (j.property.2.trans ut) (e.le.trans b)
      rw [e,k _ i.property.1 (i.property.2.trans ut)] at f
      have split : E j.val=E i.val+(h j.val-h i.val-m*(j.val-i.val)) := by unfold E;ring
      change cutAbs (E j.val)≤ofBase ε*j.val
      rw [split]
      exact (cutAbs_add_le _ _).trans ((BracketedReal.add_le_add old f).trans_eq (by ring))
    have endpt := cut_interval_induction_of_uniform_step (P:=P) pt p zero step
    rw [_root_.zero_add]
    exact (show cutAbs (E t)≤ofBase ε*t from endpt).trans
      ((mul_le_mul_of_nonneg_left ut (ofBase_le_iff.mpr a.le)).trans_eq (mul_one _))
  have z := (cutAbs_eq_zero_iff _).mp (BracketedReal.le_antisymm eq (cutAbs_nonneg _))
  change h t-h 0-m*t=0 at z
  exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp z)).trans (_root_.add_comm _ _)

/-- Jacobi fields in an orthonormal parallel frame along each radial geodesic.
The Jacobi operator is self-adjoint and kills the radial velocity. The two
derivative equations are tested against every constant vector in the frame. -/
def JacobiData (J : Tangent n → Tangent n → Tangent n) (S : C) :=
  ∀ v, norm v≤S → J v v=v ∧ ∃ H : C → Tangent n → Tangent n,
    (∀ t, 0≤t → t≤1 → H t v=0 ∧ ∀ x y, dot x (H t y)=dot (H t x) y) ∧
    ∀ w, ∃ U V : C → Tangent n, U 0=0 ∧ V 0=w ∧ U 1=J v w ∧
      ∀ z, HasUniformCutDerivativeOnInterval (fun t => dot z (U t)) (fun t => dot z (V t)) 0 1 ∧
        HasUniformCutDerivativeOnInterval (fun t => dot z (V t)) (fun t => -dot z (H t (U t))) 0 1

theorem pair_zero (v : Tangent n) : dot (0 : Tangent n) v=0 := by
  have z := dot_smul (0:C) v v
  rwa [zeroScale,zero_mul] at z

theorem jacobi_gauss (h : JacobiData J R) : Gauss J R := by
  intro v l w
  obtain ⟨e,H,q,k⟩ := h v l
  obtain ⟨U,V,a,b,c,r⟩ := k w
  obtain ⟨i,j⟩ := r v
  have z (t : C) (m : 0≤t) (u : t≤1) : -dot v (H t (U t))=0 := by
    obtain ⟨d,f⟩ := q t m u
    rw [f,d,pair_zero,neg_zero]
  have const (t : C) (m : 0≤t) (u : t≤1) : dot v (V t)=dot v w := by
    have y := affine_derivative j z m u
    change dot v (V t)=dot v (V 0)+0*t at y
    rwa [b,zero_mul,_root_.add_zero] at y
  have t := affine_derivative i const CutAtomCompletion.one_positive.le le_rfl
  change dot v (U 1)=dot v (U 0)+dot v w*1 at t
  rw [c,a,dot_comm v 0,pair_zero,_root_.zero_add,mul_one] at t
  rwa [e]

/- Short-trip lower comparison from the Jacobi equation and an
infinitesimal upper bound on the speed in the pulled-back metric. -/
include em in
theorem jacobi_lower (h : JacobiData J R) (u : C → Tangent n) (l : C)
    (zero : u 0=0) (inside : ∀ t, 0≤t → t≤1 → norm (u t)≤R)
    (speed : FrozenSpeed J u l) : norm (u 1)≤l :=
  radial_length em (jacobi_gauss h) u l (by rw [zero,zero_norm]) inside speed

end LocalFlow

end PhiMeans.ChoiceFree.PHI1.Hausdorff
