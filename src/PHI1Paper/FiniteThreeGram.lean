module

public import PHI1Paper.TreeThreeLeafSymmetry

@[expose] public section

/-! # Explicit two- and three-coordinate positive Gram criteria

All scalar operations are native cut operations. The proof uses completed
squares and a single explicit positive reciprocal, with no determinant or
linear-order library interface that could conceal a choice dependency.
-/

namespace PHI1Paper.FiniteThreeGram

open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open TreePairOrbits

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

def pair {I : Type*} (a b : I) : Fin 2 → I := Fin.cases a (fun _ => b)

def matrix2 (p r q : CutReal) : Fin 2 → Fin 2 → CutReal :=
  pair (pair p r) (pair r q)

def quadratic2 (p r q s t : CutReal) : CutReal := p*s*s+2*r*s*t+q*t*t

def matrix3 (a x y z : CutReal) : Fin 3 → Fin 3 → CutReal :=
  triple (triple a x y) (triple x a z) (triple y z a)

def quadratic3 (a x y z u v w : CutReal) : CutReal :=
  a*(u*u+v*v+w*w)+2*x*u*v+2*y*u*w+2*z*v*w

def determinant3 (a x y z : CutReal) : CutReal :=
  a*a*a+2*x*y*z-a*(x*x+y*y+z*z)

theorem matrix2_symmetric (p r q : CutReal) : Symmetric (matrix2 p r q) := by
  intro i j
  have hi : i=0 ∨ i=1 := by omega
  have hj : j=0 ∨ j=1 := by omega
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rfl

theorem matrix3_symmetric (a x y z : CutReal) : Symmetric (matrix3 a x y z) := by
  intro i j
  have hi : i=0 ∨ i=1 ∨ i=2 := by omega
  have hj : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> rfl

theorem form_matrix2 (p r q : CutReal) (v : Fin 2 → CutReal) :
    form (matrix2 p r q) v v=quadratic2 p r q (v 0) (v 1) := by
  rw [form_nested]
  change v 0*(p*v 0+(r*v 1+0))+(v 1*(r*v 0+(q*v 1+0))+0)=_
  unfold quadratic2
  ring

theorem form_matrix3 (a x y z : CutReal) (v : Fin 3 → CutReal) :
    form (matrix3 a x y z) v v=quadratic3 a x y z (v 0) (v 1) (v 2) := by
  rw [form_nested]
  change v 0*(a*v 0+(x*v 1+(y*v 2+0)))+
    (v 1*(x*v 0+(a*v 1+(z*v 2+0)))+
      (v 2*(y*v 0+(z*v 1+(a*v 2+0)))+0))=_
  unfold quadratic3
  ring

theorem square_nonnegative (x : CutReal) : 0≤x*x := by
  have h := CutEuclideanGram.dot_self_nonnegative (fun _ : Fin 1 => x)
  change 0≤x*x+0 at h
  simpa only [add_zero] using h

theorem positive_inverse_witness (em : ∀ P : Prop, P ∨ ¬P)
    (x : CutReal) (hx : 0<x) : ∃ u : CutReal, 0<u ∧ u*x=1 := by
  have hpos := CutScalars.positive_lower_of_pos em hx
  let u := BracketedReal.reciprocalPositive x hpos
  have hu : u*x=1 := BracketedReal.reciprocalPositive_signedMul hpos
  have hn : 0≤u := (BracketedReal.reciprocalPositive_hasPositiveLowerBound hpos).nonneg
  have hne : u≠0 := by
    intro h
    rw [h,zero_mul] at hu
    exact CutAtomCompletion.one_positive.ne' hu.symm
  exact ⟨u,lt_of_le_of_ne hn (Ne.symm hne),hu⟩

theorem nonnegative_of_positive_factor (em : ∀ P : Prop, P ∨ ¬P)
    {p x : CutReal} (hp : 0<p) (hx : 0≤p*x) : 0≤x := by
  obtain ⟨u,hu,hinv⟩ := positive_inverse_witness em p hp
  have h := mul_nonneg hu.le hx
  rwa [← mul_assoc,hinv,one_mul] at h

theorem positive_of_positive_factor (em : ∀ P : Prop, P ∨ ¬P)
    {p x : CutReal} (hp : 0<p) (hx : 0<p*x) : 0<x := by
  obtain ⟨u,hu,hinv⟩ := positive_inverse_witness em p hp
  have h := CutScalars.product_positive em _ _ hu hx
  rwa [← mul_assoc,hinv,one_mul] at h

theorem quadratic2_nonnegative_iff (em : ∀ P : Prop, P ∨ ¬P)
    (p r q : CutReal) :
    (∀ s t, 0≤quadratic2 p r q s t) ↔ 0≤p ∧ 0≤q ∧ 0≤p*q-r*r := by
  constructor
  · intro h
    have hp : 0≤p := by
      simpa only [quadratic2,mul_one,mul_zero,add_zero] using h 1 0
    have hq : 0≤q := by
      simpa only [quadratic2,mul_one,mul_zero,zero_add] using h 0 1
    refine ⟨hp,hq,?_⟩
    rcases em (p=0) with hz | hz
    · have hPSD : PositiveSemidefinite (matrix2 p r q) :=
        ⟨matrix2_symmetric p r q,fun v => (form_matrix2 p r q v).symm ▸ h (v 0) (v 1)⟩
      have hf : form (matrix2 p r q) (unitCoefficient 0) (unitCoefficient 0)=0 := by
        rw [form_unit]
        exact hz
      have hr := form_eq_zero_of_quadratic_zero_of_zero_cases (CutScalars.zero_cases em)
        (CutScalars.square_positive em) (CutScalars.product_positive em)
        (matrix2 p r q) hPSD (unitCoefficient 0) (unitCoefficient 1) hf
      rw [form_unit] at hr
      change r=0 at hr
      rw [hz,hr,zero_mul,mul_zero,sub_zero]
    · have hpos : 0<p := lt_of_le_of_ne hp (Ne.symm hz)
      have hn := h (-r) p
      have he : quadratic2 p r q (-r) p=p*(p*q-r*r) := by unfold quadratic2; ring
      rw [he] at hn
      exact nonnegative_of_positive_factor em hpos hn
  · rintro ⟨hp,hq,hd⟩ s t
    rcases em (p=0) with hz | hz
    · have hr : r=0 := by
        rw [hz,zero_mul,zero_sub] at hd
        have hrr : r*r≤0 := neg_nonneg.mp hd
        rcases em (r=0) with hr | hr
        · exact hr
        · exact False.elim (not_lt_of_ge hrr (CutScalars.square_positive em r hr))
      have he : quadratic2 p r q s t=q*(t*t) := by rw [hz,hr]; unfold quadratic2; ring
      rw [he]
      exact mul_nonneg hq (square_nonnegative t)
    · have hpos : 0<p := lt_of_le_of_ne hp (Ne.symm hz)
      apply nonnegative_of_positive_factor em hpos
      have he : p*quadratic2 p r q s t=(p*s+r*t)*(p*s+r*t)+(p*q-r*r)*(t*t) := by
        unfold quadratic2
        ring
      rw [he]
      exact add_nonneg (square_nonnegative _) (mul_nonneg hd (square_nonnegative t))

theorem bounds_of_square_bound {a x : CutReal} (ha : 0≤a) (hx : 0≤a*a-x*x) :
    -a≤x ∧ x≤a := by
  have hxx : x*x≤a*a := sub_nonneg.mp hx
  have hu := BracketedReal.le_of_cutMul_self_le_cutMul_self ha hxx
  have hn : -x≤a := BracketedReal.le_of_cutMul_self_le_cutMul_self ha (by
    have he : (-x)*(-x)=x*x := by ring
    rwa [he])
  exact ⟨by simpa only [neg_neg] using neg_le_neg hn,hu⟩

theorem square_bound_of_bounds {a x : CutReal} (hx : -a≤x ∧ x≤a) :
    0≤a*a-x*x := by
  have hp : 0≤a-x := sub_nonneg.mpr hx.2
  have hm : 0≤a+x := by
    have h := sub_nonneg.mpr hx.1
    simpa only [sub_neg_eq_add,add_comm] using h
  have he : a*a-x*x=(a-x)*(a+x) := by ring
  rw [he]
  exact mul_nonneg hp hm

theorem completed_square3 (a x y z u v w : CutReal) :
    a*quadratic3 a x y z u v w=
      (a*u+x*v+y*w)*(a*u+x*v+y*w)+
        quadratic2 (a*a-x*x) (a*z-x*y) (a*a-y*y) v w := by
  unfold quadratic2 quadratic3
  ring

theorem schur_determinant3 (a x y z : CutReal) :
    (a*a-x*x)*(a*a-y*y)-(a*z-x*y)*(a*z-x*y)=a*determinant3 a x y z := by
  unfold determinant3
  ring

theorem positiveSemidefinite_matrix3_iff (em : ∀ P : Prop, P ∨ ¬P)
    (a x y z : CutReal) (ha : 0<a) :
    PositiveSemidefinite (matrix3 a x y z) ↔
      (-a≤x ∧ x≤a) ∧ (-a≤y ∧ y≤a) ∧ (-a≤z ∧ z≤a) ∧
        0≤determinant3 a x y z := by
  constructor
  · intro h
    have hq (u v w : CutReal) : 0≤quadratic3 a x y z u v w := by
      have hh := h.2 (triple u v w)
      rw [form_matrix3] at hh
      exact hh
    have hx : ∀ s t, 0≤quadratic2 a x a s t := by
      intro s t
      have hh := hq s t 0
      have he : quadratic3 a x y z s t 0=quadratic2 a x a s t := by
        unfold quadratic3 quadratic2; ring
      rwa [he] at hh
    have hy : ∀ s t, 0≤quadratic2 a y a s t := by
      intro s t
      have hh := hq s 0 t
      have he : quadratic3 a x y z s 0 t=quadratic2 a y a s t := by
        unfold quadratic3 quadratic2; ring
      rwa [he] at hh
    have hz : ∀ s t, 0≤quadratic2 a z a s t := by
      intro s t
      have hh := hq 0 s t
      have he : quadratic3 a x y z 0 s t=quadratic2 a z a s t := by
        unfold quadratic3 quadratic2; ring
      rwa [he] at hh
    refine ⟨bounds_of_square_bound ha.le ((quadratic2_nonnegative_iff em a x a).mp hx).2.2,
      bounds_of_square_bound ha.le ((quadratic2_nonnegative_iff em a y a).mp hy).2.2,
      bounds_of_square_bound ha.le ((quadratic2_nonnegative_iff em a z a).mp hz).2.2,?_⟩
    obtain ⟨inv,_,hinv⟩ := positive_inverse_witness em a ha
    have hSchur : ∀ s t, 0≤quadratic2 (a*a-x*x) (a*z-x*y) (a*a-y*y) s t := by
      intro s t
      have hh := mul_nonneg ha.le (hq (-inv*(x*s+y*t)) s t)
      rw [completed_square3] at hh
      have hsum : a*(-inv*(x*s+y*t))+x*s+y*t=0 := by
        calc
          _ = -(inv*a)*(x*s+y*t)+(x*s+y*t) := by ring
          _ = _ := by rw [hinv]; ring
      rwa [hsum,zero_mul,zero_add] at hh
    have hd := ((quadratic2_nonnegative_iff em (a*a-x*x) (a*z-x*y) (a*a-y*y)).mp hSchur).2.2
    rw [schur_determinant3] at hd
    exact nonnegative_of_positive_factor em ha hd
  · rintro ⟨hx,hy,_,hd⟩
    have hSchur := (quadratic2_nonnegative_iff em (a*a-x*x) (a*z-x*y) (a*a-y*y)).mpr
      ⟨square_bound_of_bounds hx,square_bound_of_bounds hy,by
        rw [schur_determinant3]
        exact mul_nonneg ha.le hd⟩
    refine ⟨matrix3_symmetric a x y z,?_⟩
    intro v
    rw [form_matrix3]
    apply nonnegative_of_positive_factor em ha
    rw [completed_square3]
    exact add_nonneg (square_nonnegative _) (hSchur (v 1) (v 2))

end PHI1Paper.FiniteThreeGram
