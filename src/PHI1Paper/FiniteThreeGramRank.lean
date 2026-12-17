module

public import PHI1Paper.FiniteThreeGram

@[expose] public section

/-! # Exact ranks of the three-ray Gram region -/

namespace PHI1Paper.FiniteThreeGramRank

open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open TreePairOrbits FiniteThreeGram SharpGramFactor PositiveDefiniteFullRank

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

theorem difference_positive {a b : CutReal} (h : b<a) : 0<a-b := by
  apply lt_of_le_of_ne (sub_nonneg.mpr h.le)
  intro he
  exact h.ne' (sub_eq_zero.mp he.symm)

theorem dot_pair (a b c d : CutReal) : dot (pair a b) (pair c d)=a*c+b*d := by
  change a*c+(b*d+0)=_
  rw [add_zero]

theorem triple_gram_matrix3 {q : ℕ} (P Q R : Fin q → CutReal) (a x y z : CutReal)
    (hP : dot P P=a) (hQ : dot Q Q=a) (hR : dot R R=a)
    (hPQ : dot P Q=x) (hPR : dot P R=y) (hQR : dot Q R=z) :
    ∀ i j : Fin 3, gram (triple P Q R) i j=matrix3 a x y z i j := by
  intro i j
  have hi : i=0 ∨ i=1 ∨ i=2 := by omega
  have hj : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  · exact hP
  · exact hPQ
  · exact hPR
  · exact (dot_comm Q P).trans hPQ
  · exact hQ
  · exact hQR
  · exact (dot_comm R P).trans hPR
  · exact (dot_comm R Q).trans hQR
  · exact hR

theorem quadratic2_positive (em : ∀ P : Prop, P ∨ ¬P)
    (p r q s t : CutReal) (hp : 0<p) (hd : 0<p*q-r*r)
    (hst : s≠0 ∨ t≠0) : 0<quadratic2 p r q s t := by
  rcases em (t=0) with ht | ht
  · have hs : s≠0 := hst.elim id (fun h => False.elim (h ht))
    have he : quadratic2 p r q s t=p*(s*s) := by rw [ht]; unfold quadratic2; ring
    rw [he]
    exact CutScalars.product_positive em _ _ hp (CutScalars.square_positive em s hs)
  · apply positive_of_positive_factor em hp
    have he : p*quadratic2 p r q s t=
        (p*s+r*t)*(p*s+r*t)+(p*q-r*r)*(t*t) := by unfold quadratic2; ring
    rw [he]
    exact add_pos_of_nonneg_of_pos (square_nonnegative _)
      (CutScalars.product_positive em _ _ hd (CutScalars.square_positive em t ht))

theorem matrix2_positiveDefinite (em : ∀ P : Prop, P ∨ ¬P)
    (p r q : CutReal) (hp : 0<p) (hd : 0<p*q-r*r)
    (v : Fin 2 → CutReal) (hv : v≠0) : 0<form (matrix2 p r q) v v := by
  rw [form_matrix2]
  apply quadratic2_positive em p r q (v 0) (v 1) hp hd
  rcases em (v 0=0) with h0 | h0
  · right
    intro h1
    apply hv
    funext i
    have hi : i=0 ∨ i=1 := by omega
    rcases hi with rfl | rfl
    · exact h0
    · exact h1
  · exact Or.inl h0

theorem quadratic2_zero_det_factor (em : ∀ P : Prop, P ∨ ¬P)
    (p r q : CutReal) (hp : 0≤p) (hq : 0≤q) (hd : p*q-r*r=0) :
    ∃ u v : CutReal, u*u=p ∧ u*v=r ∧ v*v=q := by
  rcases em (p=0) with hz | hz
  · have hr : r=0 := by
      have hrr : r*r=0 := by
        have h := hd
        rw [hz,zero_mul,zero_sub,neg_eq_zero] at h
        exact h
      rcases em (r=0) with hr | hr
      · exact hr
      · exact False.elim ((CutScalars.square_positive em r hr).ne' hrr)
    obtain ⟨v,_,hv⟩ := CutRoots.nonnegative_square_root q hq
    exact ⟨0,v,by rw [zero_mul,hz],by rw [zero_mul,hr],hv⟩
  · have hpos : 0<p := lt_of_le_of_ne hp (Ne.symm hz)
    obtain ⟨s,t,hs,ht⟩ := CutRoots.positive_square_root_inverse em p hpos
    have hts : s*t=1 := (mul_comm s t).trans ht
    have ht2 : t*t*p=1 := by
      rw [← hs]
      calc
        _ = (t*s)*(t*s) := by ring
        _ = 1 := by rw [ht,mul_one]
    have hrr : r*r=p*q := (sub_eq_zero.mp hd).symm
    refine ⟨s,t*r,hs,by rw [← mul_assoc,hts,one_mul],?_⟩
    calc
      _ = (t*t)*(r*r) := by ring
      _ = (t*t*p)*q := by rw [hrr]; ring
      _ = q := by rw [ht2,one_mul]

theorem matrix3_factor_two_of_det_zero (em : ∀ P : Prop, P ∨ ¬P)
    (a x y z : CutReal) (ha : 0<a) (hPSD : PositiveSemidefinite (matrix3 a x y z))
    (hdet : determinant3 a x y z=0) :
    ∃ v : Fin 3 → Fin 2 → CutReal, ∀ i j, gram v i j=matrix3 a x y z i j := by
  have hb := (positiveSemidefinite_matrix3_iff em a x y z ha).mp hPSD
  have hp := square_bound_of_bounds hb.1
  have hq := square_bound_of_bounds hb.2.1
  have hd : (a*a-x*x)*(a*a-y*y)-(a*z-x*y)*(a*z-x*y)=0 := by
    rw [schur_determinant3,hdet,mul_zero]
  obtain ⟨u,v,huu,huv,hvv⟩ := quadratic2_zero_det_factor em
    (a*a-x*x) (a*z-x*y) (a*a-y*y) hp hq hd
  obtain ⟨s,t,hs,ht⟩ := CutRoots.positive_square_root_inverse em a ha
  have ht2 : t*t*a=1 := by
    rw [← hs]
    calc
      _ = (t*s)*(t*s) := by ring
      _ = 1 := by rw [ht,mul_one]
  let P := pair s (0 : CutReal)
  let Q := pair (t*x) (t*u)
  let R := pair (t*y) (t*v)
  have hP : dot P P=a := by
    change dot (pair s 0) (pair s 0)=a
    rw [dot_pair,hs,zero_mul,add_zero]
  have hQ : dot Q Q=a := by
    change dot (pair (t*x) (t*u)) (pair (t*x) (t*u))=a
    rw [dot_pair]
    calc
      _ = (t*t)*(x*x+u*u) := by ring
      _ = (t*t)*(a*a) := by rw [huu]; ring
      _ = (t*t*a)*a := by ring
      _ = a := by rw [ht2,one_mul]
  have hR : dot R R=a := by
    change dot (pair (t*y) (t*v)) (pair (t*y) (t*v))=a
    rw [dot_pair]
    calc
      _ = (t*t)*(y*y+v*v) := by ring
      _ = (t*t)*(a*a) := by rw [hvv]; ring
      _ = (t*t*a)*a := by ring
      _ = a := by rw [ht2,one_mul]
  have hPQ : dot P Q=x := by
    change dot (pair s 0) (pair (t*x) (t*u))=x
    rw [dot_pair]
    calc
      _ = (t*s)*x := by ring
      _ = x := by rw [ht,one_mul]
  have hPR : dot P R=y := by
    change dot (pair s 0) (pair (t*y) (t*v))=y
    rw [dot_pair]
    calc
      _ = (t*s)*y := by ring
      _ = y := by rw [ht,one_mul]
  have hQR : dot Q R=z := by
    change dot (pair (t*x) (t*u)) (pair (t*y) (t*v))=z
    rw [dot_pair]
    calc
      _ = (t*t)*(x*y+u*v) := by ring
      _ = (t*t)*(a*z) := by rw [huv]; ring
      _ = (t*t*a)*z := by ring
      _ = z := by rw [ht2,one_mul]
  exact ⟨triple P Q R,triple_gram_matrix3 P Q R a x y z hP hQ hR hPQ hPR hQR⟩

theorem matrix3_positiveDefinite_of_det_positive (em : ∀ P : Prop, P ∨ ¬P)
    (a x y z : CutReal) (ha : 0<a) (hPSD : PositiveSemidefinite (matrix3 a x y z))
    (hdet : 0<determinant3 a x y z) (v : Fin 3 → CutReal) (hv : v≠0) :
    0<form (matrix3 a x y z) v v := by
  have hb := (positiveSemidefinite_matrix3_iff em a x y z ha).mp hPSD
  have hpn := square_bound_of_bounds hb.1
  have hD : 0<(a*a-x*x)*(a*a-y*y)-(a*z-x*y)*(a*z-x*y) := by
    rw [schur_determinant3]
    exact CutScalars.product_positive em _ _ ha hdet
  have hp : 0<a*a-x*x := by
    apply lt_of_le_of_ne hpn
    intro hz
    rw [← hz,zero_mul,zero_sub] at hD
    exact not_lt_of_ge (neg_nonpos.mpr (square_nonnegative _)) hD
  rw [form_matrix3]
  rcases em (v 1=0 ∧ v 2=0) with ht | ht
  · have h0 : v 0≠0 := by
      intro h0
      apply hv
      funext i
      have hi : i=0 ∨ i=1 ∨ i=2 := by omega
      rcases hi with rfl | rfl | rfl
      · exact h0
      · exact ht.1
      · exact ht.2
    have he : quadratic3 a x y z (v 0) (v 1) (v 2)=a*(v 0*v 0) := by
      rw [ht.1,ht.2]
      unfold quadratic3
      ring
    rw [he]
    exact CutScalars.product_positive em _ _ ha (CutScalars.square_positive em _ h0)
  · have htail : v 1≠0 ∨ v 2≠0 := by
      rcases em (v 1=0) with h1 | h1
      · exact Or.inr (fun h2 => ht ⟨h1,h2⟩)
      · exact Or.inl h1
    apply positive_of_positive_factor em ha
    rw [completed_square3]
    exact add_pos_of_nonneg_of_pos (square_nonnegative _)
      (quadratic2_positive em _ _ _ _ _ hp hD htail)

theorem eq_negative_of_square_bound_zero (em : ∀ P : Prop, P ∨ ¬P)
    {a b : CutReal} (hb : b<a) (hz : a*a-b*b=0) : b= -a := by
  obtain ⟨u,_,hu⟩ := positive_inverse_witness em (a-b) (difference_positive hb)
  have hm : (a-b)*(a+b)=0 := by
    calc
      _ = a*a-b*b := by ring
      _ = 0 := hz
  have he := congrArg (fun t : CutReal => u*t) hm
  rw [← mul_assoc,hu,one_mul,mul_zero] at he
  calc
    b = (a+b)-a := by ring
    _ = -a := by rw [he,zero_sub]

theorem positive_principal_minor_of_distinct (em : ∀ P : Prop, P ∨ ¬P)
    (a x y z : CutReal) (ha : 0<a) (hPSD : PositiveSemidefinite (matrix3 a x y z))
    (hx : x<a) (hy : y<a) (hz : z<a) :
    0<a*a-x*x ∨ 0<a*a-y*y ∨ 0<a*a-z*z := by
  have hb := (positiveSemidefinite_matrix3_iff em a x y z ha).mp hPSD
  rcases em (a*a-x*x=0) with h0x | h0x
  · rcases em (a*a-y*y=0) with h0y | h0y
    · rcases em (a*a-z*z=0) with h0z | h0z
      · have hxx := eq_negative_of_square_bound_zero em hx h0x
        have hyy := eq_negative_of_square_bound_zero em hy h0y
        have hzz := eq_negative_of_square_bound_zero em hz h0z
        have hh := hPSD.2 (triple 1 1 1)
        rw [form_matrix3] at hh
        change 0≤quadratic3 a x y z 1 1 1 at hh
        rw [hxx,hyy,hzz] at hh
        have he : quadratic3 a (-a) (-a) (-a) 1 1 1= -(a+a+a) := by
          unfold quadratic3; ring
        rw [he] at hh
        exact False.elim (not_lt_of_ge (neg_nonneg.mp hh) (add_pos (add_pos ha ha) ha))
      · exact Or.inr (Or.inr (lt_of_le_of_ne (square_bound_of_bounds hb.2.2.1) (Ne.symm h0z)))
    · exact Or.inr (Or.inl (lt_of_le_of_ne (square_bound_of_bounds hb.2.1) (Ne.symm h0y)))
  · exact Or.inl (lt_of_le_of_ne (square_bound_of_bounds hb.1) (Ne.symm h0x))

theorem two_vectors_dimension (em : ∀ P : Prop, P ∨ ¬P) {q : ℕ}
    (P Q : Fin q → CutReal) (a x : CutReal)
    (hP : dot P P=a) (hQ : dot Q Q=a) (hPQ : dot P Q=x)
    (ha : 0<a) (hx : 0<a*a-x*x) : 2≤q := by
  have hf : ∀ i j : Fin 2, gram (pair P Q) i j=matrix2 a x a i j := by
    intro i j
    have hi : i=0 ∨ i=1 := by omega
    have hj : j=0 ∨ j=1 := by omega
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact hP
    · exact hPQ
    · exact (dot_comm Q P).trans hPQ
    · exact hQ
  exact (positiveDefinite_factor_dimension_iff em (matrix2 a x a)
    (matrix2_symmetric a x a) (matrix2_positiveDefinite em a x a ha hx)).mp ⟨pair P Q,hf⟩

theorem matrix3_rank_lower_two (em : ∀ P : Prop, P ∨ ¬P)
    {q : ℕ} (a x y z : CutReal) (ha : 0<a)
    (hPSD : PositiveSemidefinite (matrix3 a x y z)) (hx : x<a) (hy : y<a) (hz : z<a)
    (hRank : RankAtMost (matrix3 a x y z) q) : 2≤q := by
  obtain ⟨v,hv⟩ := exists_factor_of_rank_bound em _ hPSD hRank
  rcases positive_principal_minor_of_distinct em a x y z ha hPSD hx hy hz with h | h | h
  · exact two_vectors_dimension em (v 0) (v 1) a x (hv 0 0) (hv 1 1) (hv 0 1) ha h
  · exact two_vectors_dimension em (v 0) (v 2) a y (hv 0 0) (hv 2 2) (hv 0 2) ha h
  · exact two_vectors_dimension em (v 1) (v 2) a z (hv 1 1) (hv 2 2) (hv 1 2) ha h

theorem matrix3_hasRank_two_of_det_zero (em : ∀ P : Prop, P ∨ ¬P)
    (a x y z : CutReal) (ha : 0<a) (hPSD : PositiveSemidefinite (matrix3 a x y z))
    (hx : x<a) (hy : y<a) (hz : z<a) (hd : determinant3 a x y z=0) :
    HasRank (matrix3 a x y z) 2 := by
  obtain ⟨v,hv⟩ := matrix3_factor_two_of_det_zero em a x y z ha hPSD hd
  refine ⟨((factor_iff_positiveSemidefinite_rank_bound em _).mp ⟨v,hv⟩).2,?_⟩
  intro k hk hr
  exact Nat.not_le_of_lt hk (matrix3_rank_lower_two em a x y z ha hPSD hx hy hz hr)

theorem matrix3_hasRank_three_of_det_positive (em : ∀ P : Prop, P ∨ ¬P)
    (a x y z : CutReal) (ha : 0<a) (hPSD : PositiveSemidefinite (matrix3 a x y z))
    (hd : 0<determinant3 a x y z) : HasRank (matrix3 a x y z) 3 :=
  positiveDefinite_hasRank em _ (matrix3_positiveDefinite_of_det_positive em a x y z ha hPSD hd)

end PHI1Paper.FiniteThreeGramRank
