module

public import PHI1Paper.ConeGramClassification

@[expose] public section

/-! # Finite ambient orthogonal congruence without a basis

Two finite native-real coordinate families with the same Gram matrix are
related by an actual ambient linear equivalence preserving the Euclidean
pairing. The construction is a finite sequence of reflections; every
inverse witness remains within the existential proof. Its displacement
lies in any submodule containing both families, which controls the unused
orthogonal complement as well as congruence of the occupied spans.
-/

namespace PHI1Paper.FiniteOrthogonalCongruence

open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Choice.FiniteGram
open FiniteCoordinateSpan SharpGramFactor
open ConeAxis

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

abbrev Coordinates (q : ℕ) := Fin q → CutReal

def PreservesPairing {q : ℕ} (T : Coordinates q ≃ₗ[CutReal] Coordinates q) : Prop :=
  ∀ x y, dot (T x) (T y)=dot x y

theorem dot_sub_left_pi {q : ℕ} (u v w : Coordinates q) :
    dot (u-v) w=dot u w-dot v w := by
  rw [dot_comm (u-v) w]
  change dot w (fun j => u j-v j)=_
  rw [dot_sub_right,dot_comm w u,dot_comm w v]

theorem dot_sub_right_pi {q : ℕ} (u v w : Coordinates q) :
    dot u (v-w)=dot u v-dot u w := dot_sub_right u v w

theorem dot_smul_left {q : ℕ} (c : CutReal) (u v : Coordinates q) :
    dot (c • u) v=c*dot u v := dot_scale_left c u v

theorem dot_smul_right {q : ℕ} (c : CutReal) (u v : Coordinates q) :
    dot u (c • v)=c*dot u v := by
  rw [dot_comm u,dot_smul_left,dot_comm v u]

def reflection {q : ℕ} (w : Coordinates q) (t : CutReal) (x : Coordinates q) : Coordinates q :=
  x-(2*t*dot w x) • w

theorem dot_reflection {q : ℕ} (w : Coordinates q) (t : CutReal)
    (ht : t*dot w w=1) (x : Coordinates q) : dot w (reflection w t x)=-dot w x := by
  rw [reflection,dot_sub_right_pi,dot_smul_right]
  calc
    _ = dot w x-2*(t*dot w w)*dot w x := by ring
    _ = -dot w x := by rw [ht]; ring

theorem reflection_involutive {q : ℕ} (w : Coordinates q) (t : CutReal)
    (ht : t*dot w w=1) : Function.Involutive (reflection w t) := by
  intro x
  unfold reflection
  have h := dot_reflection w t ht x
  change dot w (x-(2*t*dot w x) • w)=-dot w x at h
  rw [h]
  funext j
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem reflection_add {q : ℕ} (w : Coordinates q) (t : CutReal) (x y : Coordinates q) :
    reflection w t (x+y)=reflection w t x+reflection w t y := by
  unfold reflection
  rw [dot_add_right]
  funext j
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem reflection_smul {q : ℕ} (w : Coordinates q) (t c : CutReal) (x : Coordinates q) :
    reflection w t (c • x)=c • reflection w t x := by
  unfold reflection
  rw [dot_smul_right]
  funext j
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

def reflectionEquiv {q : ℕ} (w : Coordinates q) (t : CutReal)
    (ht : t*dot w w=1) : Coordinates q ≃ₗ[CutReal] Coordinates q where
  toFun := reflection w t
  invFun := reflection w t
  left_inv := reflection_involutive w t ht
  right_inv := reflection_involutive w t ht
  map_add' := reflection_add w t
  map_smul' := reflection_smul w t

theorem reflection_preservesPairing {q : ℕ} (w : Coordinates q) (t : CutReal)
    (ht : t*dot w w=1) : PreservesPairing (reflectionEquiv w t ht) := by
  intro x y
  change dot (reflection w t x) (reflection w t y)=dot x y
  have hflip : dot (reflection w t x) w=-dot w x := by
    rw [dot_comm,dot_reflection w t ht]
  change dot (reflection w t x) (y-(2*t*dot w y) • w)=dot x y
  rw [dot_sub_right_pi,dot_smul_right,hflip]
  rw [reflection,dot_sub_left_pi,dot_smul_left,dot_comm w y]
  ring

theorem reflection_fixes_orthogonal {q : ℕ} (w x : Coordinates q) (t : CutReal)
    (h : dot w x=0) : reflection w t x=x := by
  rw [reflection,h,mul_zero]
  funext j
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,zero_mul,sub_zero]

theorem reflection_displacement {q : ℕ} (w x : Coordinates q) (t : CutReal) :
    reflection w t x-x=(-(2*t*dot w x)) • w := by
  funext j
  simp only [reflection,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem reflection_sends_equal_norm {q : ℕ} (u v : Coordinates q)
    (hn : dot u u=dot v v) (t : CutReal)
    (ht : t*dot (u-v) (u-v)=1) : reflection (u-v) t u=v := by
  have hw : dot (u-v) (u-v)=2*dot (u-v) u := by
    rw [dot_sub_left_pi,dot_sub_right_pi,dot_sub_right_pi,dot_sub_left_pi,
      dot_comm v u,hn]
    ring
  have hcoef : 2*t*dot (u-v) u=1 := by
    calc
      _ = t*(2*dot (u-v) u) := by ring
      _ = 1 := by rw [← hw,ht]
  rw [reflection,hcoef,one_smul]
  funext j
  simp only [Pi.sub_apply]
  ring

/-- A single reflection, or the identity, matches any two vectors of equal
norm and moves points only in their linear span. -/
theorem exists_match_equal_norm
    (em : ∀ P : Prop, P ∨ ¬P) {q : ℕ} (u v : Coordinates q)
    (hn : dot u u=dot v v) :
    ∃ T : Coordinates q ≃ₗ[CutReal] Coordinates q,
      PreservesPairing T ∧ T u=v ∧
      (∀ x, dot u x=dot v x → T x=x) ∧
      ∀ W : Submodule CutReal (Coordinates q), u∈W → v∈W → ∀ x, T x-x∈W := by
  rcases em (u=v) with huv | huv
  · refine ⟨LinearEquiv.refl CutReal (Coordinates q),fun _ _ => rfl,huv,
      fun _ _ => rfl,?_⟩
    intro W _ _ x
    change x-x∈W
    rw [sub_self]
    exact W.zero_mem
  · have hw : u-v≠0 := fun h => huv (sub_eq_zero.mp h)
    have hnorm : dot (u-v) (u-v)≠0 :=
      fun h => hw ((CutEuclideanGram.dot_self_zero_iff _).mp h)
    obtain ⟨t,ht⟩ := cut_inverse_witness em _ hnorm
    refine ⟨reflectionEquiv (u-v) t ht,reflection_preservesPairing _ _ ht,
      reflection_sends_equal_norm u v hn t ht,?_,?_⟩
    · intro x hx
      apply reflection_fixes_orthogonal
      rw [dot_sub_left_pi,hx,sub_self]
    · intro W hu hv x
      change reflection (u-v) t x-x∈W
      rw [reflection_displacement]
      exact W.smul_mem _ (W.sub_mem hu hv)

/-- Equal finite Gram matrices give an ambient orthogonal congruence in the
same prescribed coordinate dimension. Its displacement belongs to every
submodule containing both families; the proof constructs no chosen basis. -/
theorem exists_orthogonal_congruence
    (em : ∀ P : Prop, P ∨ ¬P) {r q : ℕ}
    (u v : Fin r → Coordinates q) (hGram : ∀ i j, gram u i j=gram v i j) :
    ∃ T : Coordinates q ≃ₗ[CutReal] Coordinates q,
      PreservesPairing T ∧ (∀ i, T (u i)=v i) ∧
      ∀ W : Submodule CutReal (Coordinates q),
        (∀ i, u i∈W) → (∀ i, v i∈W) → ∀ x, T x-x∈W := by
  induction r with
  | zero =>
    refine ⟨LinearEquiv.refl CutReal (Coordinates q),fun _ _ => rfl,
      (fun i => Fin.elim0 i),?_⟩
    intro W _ _ x
    change x-x∈W
    rw [sub_self]
    exact W.zero_mem
  | succ r ih =>
    obtain ⟨T,hT,hTv,hTrange⟩ := ih (fun i => u i.succ) (fun i => v i.succ)
      (fun i j => hGram i.succ j.succ)
    have hn : dot (T (u 0)) (T (u 0))=dot (v 0) (v 0) := (hT _ _).trans (hGram 0 0)
    obtain ⟨S,hS,hS0,hSfix,hSrange⟩ := exists_match_equal_norm em (T (u 0)) (v 0) hn
    refine ⟨T.trans S,fun x y => (hS (T x) (T y)).trans (hT x y),?_,?_⟩
    · intro i
      refine Fin.cases hS0 (fun i => ?_) i
      change S (T (u i.succ))=v i.succ
      rw [hTv]
      apply hSfix
      calc
        dot (T (u 0)) (v i.succ)=dot (T (u 0)) (T (u i.succ)) := by rw [hTv]
        _ = dot (u 0) (u i.succ) := hT _ _
        _ = dot (v 0) (v i.succ) := hGram 0 i.succ
    · intro W hu hv x
      have hTx := hTrange W (fun i => hu i.succ) (fun i => hv i.succ) x
      have hTu := hTrange W (fun i => hu i.succ) (fun i => hv i.succ) (u 0)
      have hu0 : T (u 0)∈W := by
        have hh := W.add_mem hTu (hu 0)
        rwa [sub_add_cancel] at hh
      have hSx := hSrange W hu0 (hv 0) (T x)
      have hh := W.add_mem hSx hTx
      change S (T x)-x∈W
      have he : (S (T x)-T x)+(T x-x)=S (T x)-x := by
        funext j
        simp only [Pi.sub_apply,Pi.add_apply]
        ring
      rwa [he] at hh

end PHI1Paper.FiniteOrthogonalCongruence
