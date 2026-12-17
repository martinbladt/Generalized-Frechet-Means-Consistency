module

public import PHI1Paper.FiniteOrthogonalCongruence

@[expose] public section

/-! # Definable unique native-real values

The unique value of a specified native-real predicate is defined by the
union of its rational lower cuts. This is the ordinary set-theoretic
unique-value construction, with no arbitrary witness selected. It lets
the unique ambient extension below be defined simultaneously for every
permutation without invoking a choice function.
-/

namespace PHI1Paper.CutUniqueValue

open PhiMeans.ChoiceFree FiniteOrthogonalCongruence

def ofUnique (P : CutReal → Prop) (h : ∃! x, P x) : CutReal where
  lower q := ∃ x, P x ∧ x.lower q
  downward hab hb := by
    obtain ⟨x,hx,hb⟩ := hb
    exact ⟨x,hx,x.downward hab hb⟩
  rounded ha := by
    obtain ⟨x,hx,ha⟩ := ha
    obtain ⟨b,hab,hb⟩ := x.rounded ha
    exact ⟨b,hab,x,hx,hb⟩
  bracket he := by
    obtain ⟨x,hx,hunique⟩ := h
    obtain ⟨l,u,hl,hu,hgap⟩ := x.bracket he
    refine ⟨l,u,⟨x,hx,hl⟩,?_,hgap⟩
    rintro ⟨y,hy,hyu⟩
    have hyx : y=x := hunique y hy
    subst y
    exact hu hyu

theorem ofUnique_eq (P : CutReal → Prop) (h : ∃! x, P x) (x : CutReal) (hx : P x) :
    ofUnique P h=x := by
  apply BracketedReal.ext
  intro q
  constructor
  · rintro ⟨y,hy,hyq⟩
    have he : y=x := ExistsUnique.unique h hy hx
    exact he ▸ hyq
  · intro hxq
    exact ⟨x,hx,hxq⟩

theorem image_existsUnique {A : Type*} (P : A → Prop) (h : ∃! x, P x)
    (f : A → CutReal) : ∃! y, ∃ x, P x ∧ f x=y := by
  obtain ⟨x,hx,hunique⟩ := h
  refine ⟨f x,⟨x,hx,rfl⟩,?_⟩
  rintro y ⟨z,hz,hzy⟩
  rw [hunique z hz] at hzy
  exact hzy.symm

def imageValue {A : Type*} (P : A → Prop) (h : ∃! x, P x) (f : A → CutReal) : CutReal :=
  ofUnique (fun y => ∃ x, P x ∧ f x=y) (image_existsUnique P h f)

theorem imageValue_eq {A : Type*} (P : A → Prop) (h : ∃! x, P x)
    (f : A → CutReal) (x : A) (hx : P x) : imageValue P h f=f x :=
  ofUnique_eq _ _ _ ⟨x,hx,rfl⟩

def uniqueMap {q : ℕ} (P : (Coordinates q ≃ₗ[CutReal] Coordinates q) → Prop)
    (h : ∃! T, P T) (x : Coordinates q) : Coordinates q :=
  fun j => imageValue P h (fun T => T x j)

def uniqueInverseMap {q : ℕ} (P : (Coordinates q ≃ₗ[CutReal] Coordinates q) → Prop)
    (h : ∃! T, P T) (x : Coordinates q) : Coordinates q :=
  fun j => imageValue P h (fun T => T.symm x j)

theorem uniqueMap_eq {q : ℕ} (P : (Coordinates q ≃ₗ[CutReal] Coordinates q) → Prop)
    (h : ∃! T, P T) (T : Coordinates q ≃ₗ[CutReal] Coordinates q) (hT : P T) :
    uniqueMap P h=T := by
  funext x j
  exact imageValue_eq P h (fun S => S x j) T hT

theorem uniqueInverseMap_eq {q : ℕ} (P : (Coordinates q ≃ₗ[CutReal] Coordinates q) → Prop)
    (h : ∃! T, P T) (T : Coordinates q ≃ₗ[CutReal] Coordinates q) (hT : P T) :
    uniqueInverseMap P h=T.symm := by
  funext x j
  exact imageValue_eq P h (fun S => S.symm x j) T hT

def linearEquivOfUnique {q : ℕ}
    (P : (Coordinates q ≃ₗ[CutReal] Coordinates q) → Prop) (h : ∃! T, P T) :
    Coordinates q ≃ₗ[CutReal] Coordinates q where
  toFun := uniqueMap P h
  invFun := uniqueInverseMap P h
  left_inv := by
    obtain ⟨T,hT⟩ := h.exists
    rw [uniqueMap_eq P h T hT,uniqueInverseMap_eq P h T hT]
    exact T.left_inv
  right_inv := by
    obtain ⟨T,hT⟩ := h.exists
    rw [uniqueMap_eq P h T hT,uniqueInverseMap_eq P h T hT]
    exact T.right_inv
  map_add' := by
    obtain ⟨T,hT⟩ := h.exists
    rw [uniqueMap_eq P h T hT]
    exact T.map_add
  map_smul' := by
    obtain ⟨T,hT⟩ := h.exists
    rw [uniqueMap_eq P h T hT]
    exact T.map_smul

theorem linearEquivOfUnique_eq {q : ℕ}
    (P : (Coordinates q ≃ₗ[CutReal] Coordinates q) → Prop) (h : ∃! T, P T)
    (T : Coordinates q ≃ₗ[CutReal] Coordinates q) (hT : P T) : linearEquivOfUnique P h=T := by
  apply LinearEquiv.ext
  intro x
  exact congrFun (uniqueMap_eq P h T hT) x

theorem linearEquivOfUnique_spec {q : ℕ}
    (P : (Coordinates q ≃ₗ[CutReal] Coordinates q) → Prop) (h : ∃! T, P T) :
    P (linearEquivOfUnique P h) := by
  obtain ⟨T,hT⟩ := h.exists
  rw [linearEquivOfUnique_eq P h T hT]
  exact hT

end PHI1Paper.CutUniqueValue
