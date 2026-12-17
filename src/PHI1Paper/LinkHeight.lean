module
public import PHI1Paper.LinkSector

@[expose] public section
namespace PHI1Paper.LinkParity
open PhiMeans.ChoiceFree PHI1ACFree CompactAnalysis
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open ProperTreeCoordinates GeneralTreeGram SharpGramFactor FiniteOrthogonalCongruence
open MaskAlgebra ClusterHeights BranchRestriction
set_option autoImplicit false
local instance : IsOrderedRing CutReal := CutScalars.orderedRing
local notation "C" => CutReal
variable (em : ∀ P : Prop, P ∨ ¬P)

theorem zero_act {q : ℕ} (a : Coordinates q) : (0 : C) • a = 0 := by
  funext i; exact zero_mul (a i)

def Above (p a b c d : R3) : Prop := ∃ x y u w z : C,
    0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ u ∧ 0 ≤ w ∧ 0<x+y ∧ 0<u+w ∧ 0<z ∧
    x • a + y • b - (u • c + w • d)=z • p

def Apart (a b c d : R3) := ∀ x y u w : C,
    0≤x → 0≤y → 0≤u → 0≤w → 0<x+y → x • a + y • b ≠ u • c + w • d

variable {a b c d p : R3}

theorem scaled_sum (x y x' y' u w : C) (a b : R3) :
    (u*x+w*x') • a + (u*y+w*y') • b =
    u • (x • a+y • b) + w • (x' • a+y' • b) := by
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring

theorem retract (x y : C) {v w u z : R3} (e : v-w=x • p) (f : u-z=y • p) :
    y • v + x • z = y • w + x • u := by
  have he := sub_eq_iff_eq_add.mp e
  have hf := sub_eq_iff_eq_add.mp f
  rw [he,hf]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring

include em in
theorem above_exclusive (dis : Apart a b c d) (h : Above p a b c d) :
    ¬Above p c d a b := by
  obtain ⟨x,y,u,w,z,hx,hy,hu,hw,hxy,_,hz,e⟩ := h
  rintro ⟨u',w',x',y',z',hu',hw',hx',hy',_,_,hz',f⟩
  have hn := add_nonneg (mul_nonneg hz.le hx') (mul_nonneg hz.le hy')
  have hs := add_pos_of_pos_of_nonneg (CutScalars.product_positive em _ _ hz' hxy) hn
  apply dis (z'*x+z*x') (z'*y+z*y') (z'*u+z*u') (z'*w+z*w')
    (add_nonneg (mul_nonneg hz'.le hx) (mul_nonneg hz.le hx'))
    (add_nonneg (mul_nonneg hz'.le hy) (mul_nonneg hz.le hy'))
    (add_nonneg (mul_nonneg hz'.le hu) (mul_nonneg hz.le hu'))
    (add_nonneg (mul_nonneg hz'.le hw) (mul_nonneg hz.le hw')) ?_
  · rw [scaled_sum,scaled_sum];exact retract z z' e f
  · exact hs.trans_eq (by ring)

def Over (p a c d : R3) : Prop := ∃ z, 0<z ∧ Hit p a c d z
theorem over_left (h : Over p a c d) : Above p a b c d := by
  obtain ⟨z,hz,x,u,w,hx,hu,hw,e⟩ := h
  refine ⟨x,0,u,w,z,hx.le,le_rfl,hu.le,hw.le,by rw [add_zero];exact hx,add_pos hu hw,hz,?_⟩
  rw [zero_act,add_zero];exact e

theorem above_switch (h : Above p a b c d) : Above p b a c d := by
  obtain ⟨x,y,u,w,z,hx,hy,hu,hw,hxy,huv,hz,e⟩ := h
  exact ⟨y,x,u,w,z,hy,hx,hu,hw,by rw [add_comm]; exact hxy,huv,hz,by rw [add_comm (y • b),e]⟩

theorem above_end (h : Above p a b c d) : Above p a b d c := by
  obtain ⟨x,y,u,w,z,hx,hy,hu,hw,hxy,huv,hz,e⟩ := h
  exact ⟨x,y,w,u,z,hx,hy,hw,hu,hxy,by rw [add_comm];exact huv,hz,by rw [add_comm (w • d),e]⟩

theorem apart_switch (h : Apart a b c d) : Apart b a c d := by
  intro x y u w hx hy hu hw hxy e
  apply h y x u w hy hx hu hw (by rw [add_comm];exact hxy)
  rw [add_comm (y • a),e]

include em in
theorem hit_over (dis : Apart a b c d) (no : ¬ Above p c d a b) (h : ∃ z, Hit p a c d z) :
    Over p a c d := by
  obtain ⟨z,hz⟩ := h
  have ne : z≠0 := by
    intro e
    obtain ⟨x,u,w,hx,hu,hw,he⟩ := hz
    rw [e,zero_act] at he
    apply dis x 0 u w hx.le le_rfl hu.le hw.le (by rw [add_zero]; exact hx)
    rw [zero_act,add_zero];exact sub_eq_zero.mp he
  rcases dichotomy em ne with hp|hp
  · exact ⟨z,hp,hz⟩
  · obtain ⟨x,u,w,hx,hu,hw,he⟩ := hz
    apply False.elim;apply no
    refine ⟨u,w,x,0,-z,hu.le,hw.le,hx.le,le_rfl,add_pos hu hw,by rw [add_zero];exact hx,hp,?_⟩
    rw [zero_act,add_zero,neg_act,← he,neg_sub]

end PHI1Paper.LinkParity
