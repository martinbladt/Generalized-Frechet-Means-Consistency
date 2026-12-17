module
public import PHI1Paper.CurveSymmetries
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

open CutEuclidean PHI1Paper.FiniteCoordinateCompactness
variable {n : ℕ} {p : X} {f : Tangent n → X}



variable [MeasurableSpace X] {ν : Set X → Q → Prop} {w₁ w₂ : X → C}
  {E F : Set X} {k l : C} {μ : CutMeasure X}

/-- A finite lower bound on a possibly infinite mass.
The full rational lower section represents positive infinity. -/
def MassBound (v : Q → Prop) (m : C) := 0≤m ∧ ∀ t, m.lower t → v t

/-- Sums over finitely many disjoint measurable pieces inside E.
A piece with infinite mass allows every finite nonnegative mass bound.
This defines the lower integral without any arithmetic on infinities. -/
inductive PieceSum (ν : Set X → Q → Prop) (w : X → C) : Set X → C → Prop
  | zero (E : Set X) : PieceSum ν w E 0
  | add {E S : Set X} {a m l : C} :
      MeasurableSet S → S ⊆ E → MassBound (ν S) m → 0≤a → (∀ x∈S, a≤w x) →
      PieceSum ν w (E \ S) l → PieceSum ν w E (a*m+l)

def extendedArea (ν : Set X → Q → Prop) (w : X → C) (E : Set X) : Set Q :=
  {r | ∃ l, PieceSum ν w E l ∧ l.lower r}

def ExtendedDensity (μ : CutMeasure X) (ν : Set X → Q → Prop) (w : X → C) : Prop :=
  ∀ E, ∀ e : MeasurableSet E, extendedArea ν w E = {r : Q | (μ.value E e).lower r}

theorem ExtendedDensity.upper (h : ExtendedDensity μ ν w₁)
    (e : MeasurableSet E) (s : PieceSum ν w₁ E l) : l≤μ.value E e := by
  intro r t
  exact (Set.ext_iff.mp (h E e) r).mp ⟨l,s,t⟩

theorem ExtendedDensity.le (h : ExtendedDensity μ ν w₁)
    (e : MeasurableSet E) (s : ∀ l, PieceSum ν w₁ E l → l≤k) : μ.value E e≤k := by
  intro r t
  obtain ⟨l,u,b⟩ := (Set.ext_iff.mp (h E e) r).mpr t
  exact s l u r b

include em in
theorem ExtendedDensity.positive (h : ExtendedDensity μ ν w₁)
    (e : MeasurableSet E) (pos : ∃ m, 0<m ∧ MassBound (ν E) m)
    (pk : 0<k) (bd : ∀ x∈E, k≤w₁ x) : 0<μ.value E e := by
  obtain ⟨m,pm,t⟩ := pos
  have b := h.upper e (.add e (Set.Subset.refl E) t pk.le bd (.zero _))
  rw [_root_.add_zero] at b
  exact (CutScalars.product_positive em _ _ pk pm).trans_le b

/-- Transport each piece under a specified bijection, possibly
increasing its height by a common nonnegative factor. -/
theorem PieceSum.transfer (T : X ≃ X) (inv : Measurable T.symm)
    (cov : ∀ S, MeasurableSet S → ν (T ⁻¹' S)=ν S) (pk : 0≤k)
    (h : PieceSum ν w₁ E l) (map : ∀ x∈E, T x∈F)
    (bd : ∀ x∈E, k*w₁ x≤w₂ (T x)) : PieceSum ν w₂ F (k*l) := by
  induction h generalizing F with
  | zero =>
    rw [mul_zero]
    exact .zero _
  | @add E S a m l e sub t u c _ ih =>
    let B := T.symm ⁻¹' S
    have eq : T ⁻¹' B=S := by
      apply Set.ext
      intro x
      change T.symm (T x)∈S ↔ x∈S
      rw [T.symm_apply_apply]
    have b : MeasurableSet B := inv e
    have tm : MassBound (ν B) m := by rw [←cov B b,eq];exact t
    have im : B ⊆ F := by
      intro y hy
      have g := map _ (sub (show T.symm y∈S from hy))
      rwa [T.apply_symm_apply] at g
    rw [mul_add,←_root_.mul_assoc]
    refine .add b im tm (mul_nonneg pk u) ?_ (ih ?_ ?_)
    · intro y hy
      have g := (mul_le_mul_of_nonneg_left (c (T.symm y) hy) pk).trans
        (bd _ (sub (show T.symm y∈S from hy)))
      rwa [T.apply_symm_apply] at g
    · intro y h
      exact ⟨map _ h.1,fun v => h.2 (eq ▸ (show y∈T ⁻¹' B from v))⟩
    exact fun y h => bd _ h.1

theorem ExtendedDensity.compare (h : ExtendedDensity μ ν w₁)
    (T : X ≃ X) (mt : Measurable T) (inv : Measurable T.symm)
    (cov : ∀ S, MeasurableSet S → ν (T ⁻¹' S)=ν S) (e : MeasurableSet E)
    (bd : ∀ x, T x∈E → w₁ x≤w₁ (T x)) :
    (μ.map T mt).value E e≤μ.value E e := by
  apply h.le (mt e)
  intro l t
  have m := t.transfer (w₂:=w₁) (F:=E) T inv cov CutAtomCompletion.one_positive.le
    (fun _ i => i) (fun x i => by rw [one_mul]; exact bd x i)
  rw [one_mul] at m
  exact h.upper e m

include em in
theorem ExtendedDensity.strict (h : ExtendedDensity μ ν w₁)
    (T : X ≃ X) (mt : Measurable T) (inv : Measurable T.symm)
    (cov : ∀ S, MeasurableSet S → ν (T ⁻¹' S)=ν S) (e : MeasurableSet E)
    (pos : 0<μ.value E e) (pk : 1<k) (bd : ∀ x, T x∈E → k*w₁ x≤w₁ (T x)) :
    (μ.map T mt).value E e<μ.value E e := by
  have kp := CutAtomCompletion.one_positive.trans pk
  obtain ⟨a,pa,eq⟩ := divide_pos em kp pos
  have sm : a<μ.value E e := by
    have z := CutScalars.product_positive em _ _ (sub_pos.mpr pk) pa
    rw [sub_mul,one_mul,eq] at z
    exact sub_pos.mp z
  refine lt_of_le_of_lt (h.le (mt e) ?_) sm
  intro l t
  have g := h.upper e (t.transfer (w₂:=w₁) (F:=E) T inv cov kp.le (fun _ i => i) bd)
  have f := g.trans_eq eq.symm
  obtain ⟨u,pu,ku⟩ := divide_pos em kp CutAtomCompletion.one_positive
  have j := mul_le_mul_of_nonneg_left f pu.le
  rw [←_root_.mul_assoc,←_root_.mul_assoc,_root_.mul_comm u k,ku,one_mul,one_mul] at j
  exact j


end PhiMeans.ChoiceFree.PHI1.Hausdorff
