module

public import PHI1ACFree.CutEuclideanGram

@[expose] public section

/-! # Realization and exact injectivity on finite unions of cones

The actual cut-valued Euclidean distance is used throughout. Supports are
explicit Boolean masks. A PSD matrix supplies the coordinate realization;
no coordinate factor or map is assumed in the existence theorem.
-/

namespace PHI1ACFree.CutConeMaps

open PhiMeans.ChoiceFree
open PHI1Choice.FiniteGram
open PHI1ACFree.PSDGram

variable {K : Type*} [CommRing K]

def Supported {r : ℕ} (mask : Fin r → Bool) (a : Fin r → K) : Prop :=
  ∀ i, mask i=false → a i=0

theorem supported_sub {r : ℕ} (mask : Fin r → Bool) (a b : Fin r → K)
    (ha : Supported mask a) (hb : Supported mask b) : Supported mask (a-b) := by
  intro i hi
  change a i-b i=0
  rw [ha i hi, hb i hi, sub_self]

theorem dot_eq_of_products_eq {r : ℕ} (a f g : Fin r → K)
    (h : ∀ i, a i*f i=a i*g i) : dot a f=dot a g := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change a 0*f 0 + dot (fun i : Fin r => a i.succ) (fun i => f i.succ) =
      a 0*g 0 + dot (fun i : Fin r => a i.succ) (fun i => g i.succ)
    rw [h 0, ih _ _ _ (fun i => h i.succ)]

theorem form_eq_on_support {r : ℕ} (M N : Fin r → Fin r → K)
    (mask : Fin r → Bool) (a b : Fin r → K)
    (ha : Supported mask a) (hb : Supported mask b)
    (hMN : ∀ i j, mask i=true → mask j=true → M i j=N i j) :
    form M a b=form N a b := by
  rw [form_nested, form_nested]
  apply dot_eq_of_products_eq
  intro i
  cases hi : mask i
  · rw [ha i hi, zero_mul, zero_mul]
  · have hr : dot (M i) b=dot (N i) b := by
      rw [dot_comm (M i) b, dot_comm (N i) b]
      apply dot_eq_of_products_eq
      intro j
      cases hj : mask j
      · rw [hb j hj, zero_mul, zero_mul]
      · rw [hMN i j hi hj]
    rw [hr]

section CutReal

variable {r d e : ℕ}

abbrev Coefficients (allowed : (Fin r → CutReal) → Prop) :=
  {a : Fin r → CutReal // allowed a}

def coordinateMap (v : Fin r → Fin d → CutReal)
    (allowed : (Fin r → CutReal) → Prop) : Coefficients allowed → Fin d → CutReal :=
  fun a => combine v a.val

/-- The complete nonintersection condition is an exact quadratic-form test. -/
theorem injective_iff_no_collisions (M : Fin r → Fin r → CutReal)
    (v : Fin r → Fin d → CutReal) (hv : ∀ i j, gram v i j=M i j)
    (allowed : (Fin r → CutReal) → Prop) :
    Function.Injective (coordinateMap v allowed) ↔
      ∀ a b, allowed a → allowed b → form M (a-b) (a-b)=0 → a=b := by
  constructor
  · intro hi a b ha hb hq
    have he := (CutEuclideanGram.coordinate_collision_iff M v hv a b).mpr hq
    exact congrArg Subtype.val (hi (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) he)
  · intro hc a b he
    exact Subtype.ext (hc a.val b.val a.property b.property
      ((CutEuclideanGram.coordinate_collision_iff M v hv a.val b.val).mp he))

theorem supported_distance_eq (M : Fin r → Fin r → CutReal)
    (u : Fin r → Fin d → CutReal) (v : Fin r → Fin e → CutReal)
    (hv : ∀ i j, gram v i j=M i j) (mask : Fin r → Bool)
    (hM : ∀ i j, mask i=true → mask j=true → M i j=gram u i j)
    (a b : Fin r → CutReal) (ha : Supported mask a) (hb : Supported mask b) :
    CutEuclidean.distanceData.dist (combine v a) (combine v b) =
      CutEuclidean.distanceData.dist (combine u a) (combine u b) := by
  have hs : CutEuclidean.distanceData.dist (combine v a) (combine v b) *
      CutEuclidean.distanceData.dist (combine v a) (combine v b) =
      CutEuclidean.distanceData.dist (combine u a) (combine u b) *
      CutEuclidean.distanceData.dist (combine u a) (combine u b) := by
    rw [CutEuclideanGram.distance_squared_eq_form M v hv,
      CutEuclideanGram.distance_squared_eq_form (gram u) u (fun _ _ => rfl)]
    exact form_eq_on_support M (gram u) mask (a-b) (a-b)
      (supported_sub mask a b ha hb) (supported_sub mask a b ha hb) hM
  exact le_antisymm
    (BracketedReal.le_of_cutMul_self_le_cutMul_self
      (CutEuclidean.distanceData.nonnegative _ _) hs.le)
    (BracketedReal.le_of_cutMul_self_le_cutMul_self
      (CutEuclidean.distanceData.nonnegative _ _) hs.ge)

/-- Any PSD completion satisfying the no-collision condition produces an
injective map of the entire coefficient domain, isometric on every specified
cell. The factor and the map are conclusions, not inputs. -/
theorem exists_injective_cellwise_map (em : ∀ P : Prop, P ∨ ¬P)
    {h : ℕ} (M : Fin r → Fin r → CutReal) (hM : PositiveSemidefinite M)
    (u : Fin r → Fin d → CutReal) (masks : Fin h → Fin r → Bool)
    (allowed : (Fin r → CutReal) → Prop)
    (hentries : ∀ c i j, masks c i=true → masks c j=true → M i j=gram u i j)
    (hcollision : ∀ a b, allowed a → allowed b → form M (a-b) (a-b)=0 → a=b) :
    ∃ v : Fin r → Fin r → CutReal,
      (∀ i j, gram v i j=M i j) ∧
      Function.Injective (coordinateMap v allowed) ∧
      ∀ c (a b : Coefficients allowed), Supported (masks c) a.val →
        Supported (masks c) b.val →
        CutEuclidean.distanceData.dist (coordinateMap v allowed a) (coordinateMap v allowed b) =
          CutEuclidean.distanceData.dist (combine u a.val) (combine u b.val) := by
  obtain ⟨v, hv⟩ := CutCoordinates.exists_gram_factor em M hM
  refine ⟨v, hv, (injective_iff_no_collisions M v hv allowed).mpr hcollision, ?_⟩
  intro c a b ha hb
  exact supported_distance_eq M u v hv (masks c) (hentries c) a.val b.val ha hb

end CutReal
end PHI1ACFree.CutConeMaps
