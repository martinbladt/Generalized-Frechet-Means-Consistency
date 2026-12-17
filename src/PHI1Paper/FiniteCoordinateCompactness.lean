module

public import PHI1Paper.CutIntervalCompactness
public import PHI1ACFree.CompactArgminCompactness
public import PHI1ACFree.CutEuclideanGram
public import PHI1ACFree.Native.ChoiceFreeUniformIntegral

@[expose] public section

/-! # Finite-coordinate compactness from the actual scalar interval theorem

This focused extraction retains the finite tube/product, continuous image,
and coordinate-box proofs without the unrelated historical geometric closure.
Compactness is the literal finite-open-subcover property of native cut metrics.
-/
namespace PHI1Paper.FiniteCoordinateCompactness

open PhiMeans.ChoiceFree PhiMeans.ChoiceFree.CutEuclidean
open PHI1ACFree.CompactAnalysis Set BracketedReal
set_option autoImplicit false
universe u v w
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := PHI1ACFree.CutScalars.orderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
variable {X : Type u} {Y : Type v}

/-- The actual uniform rational modulus for a map between cut metrics. -/
def MetricModulus (dx : DistanceData C X) (dy : DistanceData C Y)
    (K : Set X) (f : X → Y) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ δ : Q, 0 < δ ∧
    ∀ x ∈ K, ∀ y ∈ K, dx.dist x y ≤ q δ → dy.dist (f x) (f y) ≤ q ε

/-- The product metric uses the supremum of its two cut distances. -/
def cutProductDistance (dx : DistanceData C X) (dy : DistanceData C Y) :
    DistanceData C (X × Y) where
  dist p t := dx.dist p.1 t.1 ⊔ dy.dist p.2 t.2
  nonnegative p t := (dx.nonnegative p.1 t.1).trans le_sup_left
  eq_zero_iff p t := by
    constructor
    · intro h
      exact Prod.ext ((dx.eq_zero_iff p.1 t.1).mp
          (BracketedReal.le_antisymm (le_sup_left.trans_eq h) (dx.nonnegative _ _)))
        ((dy.eq_zero_iff p.2 t.2).mp
          (BracketedReal.le_antisymm (le_sup_right.trans_eq h) (dy.nonnegative _ _)))
    · intro h
      subst t
      rw [(dx.eq_zero_iff p.1 p.1).mpr rfl, (dy.eq_zero_iff p.2 p.2).mpr rfl, sup_idem]
  symmetric p t := by rw [dx.symmetric p.1 t.1, dy.symmetric p.2 t.2]
  triangle p t z := sup_le
    ((dx.triangle p.1 t.1 z.1).trans (BracketedReal.add_le_add le_sup_left le_sup_left))
    ((dy.triangle p.2 t.2 z.2).trans (BracketedReal.add_le_add le_sup_right le_sup_right))

theorem cutProductDistance_le_iff {dx : DistanceData C X} {dy : DistanceData C Y}
    {p t : X × Y} {r : C} :
    (cutProductDistance dx dy).dist p t ≤ r ↔
      dx.dist p.1 t.1 ≤ r ∧ dy.dist p.2 t.2 ≤ r :=
  sup_le_iff

variable {dx : DistanceData C X} {dy : DistanceData C Y} {K : Set X} {L : Set Y}

private theorem finite_tube {I : Type (max u v w)} {U : I → Set (X × Y)}
    (hL : HasFiniteCutOpenSubcovers.{v, max u v w} dy L)
    (ho : ∀ i, IsCutOpenIn (cutProductDistance dx dy) (K ×ˢ L) (U i))
    (hfull : ∀ p ∈ K ×ˢ L, ∃ i, p ∈ U i) {x : X} (hx : x ∈ K) :
    ∃ r : Q, 0 < r ∧ ∃ seeds : List I,
      ∀ x' ∈ K, dx.dist x x' ≤ q r → ∀ y ∈ L, ∃ i ∈ seeds, (x', y) ∈ U i := by
  let J := {a : Y × I × Q // a.1 ∈ L ∧ 0 < a.2.2 ∧
    ∀ x' ∈ K, dx.dist x x' ≤ q a.2.2 →
      ∀ y ∈ L, dy.dist a.1 y ≤ q a.2.2 → (x', y) ∈ U a.2.1}
  obtain ⟨near, hnear⟩ := hL J
    (fun j => cutRationalOpenBall dy j.1.1 j.1.2.2)
    (fun j => isCutOpenIn_cutRationalOpenBall dy L j.1.1 j.1.2.2) (fun y hy => by
      obtain ⟨i, hi⟩ := hfull (x, y) ⟨hx, hy⟩
      obtain ⟨r, hr, h⟩ := ho i (x, y) ⟨hx, hy⟩ hi
      let j : J := ⟨(y, i, r), hy, hr, fun x' hx' hxx' y' hy' hyy' =>
        h (x', y') ⟨hx', hy'⟩ (cutProductDistance_le_iff.mpr ⟨hxx', hyy'⟩)⟩
      refine ⟨j, 0, hr, ?_⟩
      change dy.dist y y ≤ q 0
      rw [(dy.eq_zero_iff y y).mpr rfl]
      exact le_rfl)
  obtain ⟨r, hr, hmin⟩ := exists_positive_rational_lowerBound_of_list (fun j : J => j.1.2.2) (fun j => j.2.2.1) near
  refine ⟨r, hr, near.map (fun j => j.1.2.1), fun x' hx' hxx' y hy => ?_⟩
  obtain ⟨j, hj, s, hs, hdy⟩ := hnear y hy
  exact ⟨j.1.2.1, List.mem_map.mpr ⟨j, hj, rfl⟩,
    j.2.2.2 x' hx' (hxx'.trans (ofBase_le_iff.mpr (hmin j hj))) y hy
      (hdy.trans (ofBase_le_iff.mpr hs.le))⟩

/-- Two relatively compact cut-metric sets have compact product.
The finite tube argument chooses indices only after extracting finite lists. -/
theorem HasFiniteCutOpenSubcovers.product
    (hK : HasFiniteCutOpenSubcovers.{u, max u v w} dx K)
    (hL : HasFiniteCutOpenSubcovers.{v, max u v w} dy L) :
    HasFiniteCutOpenSubcovers.{max u v, max u v w} (cutProductDistance dx dy) (K ×ˢ L) := by
  intro I U ho hfull
  let J := {a : X × Q × List I // a.1 ∈ K ∧ 0 < a.2.1 ∧
    ∀ x' ∈ K, dx.dist a.1 x' ≤ q a.2.1 →
      ∀ y ∈ L, ∃ i ∈ a.2.2, (x', y) ∈ U i}
  obtain ⟨seeds, hseeds⟩ := hK J
    (fun j => cutRationalOpenBall dx j.1.1 j.1.2.1)
    (fun j => isCutOpenIn_cutRationalOpenBall dx K j.1.1 j.1.2.1) (fun x hx => by
      obtain ⟨r, hr, chosen, hchosen⟩ := finite_tube hL ho hfull hx
      let j : J := ⟨(x, r, chosen), hx, hr, hchosen⟩
      refine ⟨j, 0, hr, ?_⟩
      change dx.dist x x ≤ q 0
      rw [(dx.eq_zero_iff x x).mpr rfl]
      exact le_rfl)
  refine ⟨seeds.flatMap (fun j => j.1.2.2), fun p hp => ?_⟩
  obtain ⟨j, hj, r, hr, hdx⟩ := hseeds p.1 hp.1
  obtain ⟨i, hi, hU⟩ := j.2.2.2 p.1 hp.1 (hdx.trans (ofBase_le_iff.mpr hr.le)) p.2 hp.2
  exact ⟨i, List.mem_flatMap.mpr ⟨j, hj, hi⟩, hU⟩

/-- The subspace formulation of compactness uses the same finite
subcovers as the relative formulation in the ambient cut metric. -/
theorem HasFiniteCutOpenSubcovers.subtype (hK : HasFiniteCutOpenSubcovers.{u, w} dx K) :
    HasFiniteCutOpenSubcovers.{u, w} (PHI1ACFree.CompactAnalysis.cutSubtypeDistanceData dx K) (univ : Set K) := by
  intro I U hOpen hfull
  let V (i : I) : Set X := {x | ∃ hx : x ∈ K, (⟨x, hx⟩ : K) ∈ U i}
  have ho (i : I) : IsCutOpenIn dx K (V i) := by
    intro x hx hV
    obtain ⟨_, h⟩ := hV
    obtain ⟨r, hr, hloc⟩ := hOpen i (⟨x, hx⟩ : K) trivial h
    exact ⟨r, hr, fun y hy hxy => ⟨hy, hloc ⟨y, hy⟩ trivial hxy⟩⟩
  have hf (x : X) (hx : x ∈ K) : ∃ i, x ∈ V i := by
    obtain ⟨i, hi⟩ := hfull ⟨x, hx⟩ trivial
    exact ⟨i, hx, hi⟩
  obtain ⟨seeds, hseeds⟩ := hK I V ho hf
  refine ⟨seeds, fun p _ => ?_⟩
  obtain ⟨i, hi, ⟨_, h⟩⟩ := hseeds p.1 p.2
  exact ⟨i, hi, h⟩

/-- Uniformly continuous images preserve the finite open-subcover
property. Pullback covers retain their original indices. -/
theorem HasFiniteCutOpenSubcovers.image (hK : HasFiniteCutOpenSubcovers.{u, w} dx K)
    (f : X → Y) (hf : MetricModulus dx dy K f) :
    HasFiniteCutOpenSubcovers.{v, w} dy (f '' K) := by
  intro I U hOpen hfull
  have ho (i : I) : IsCutOpenIn dx K (f ⁻¹' U i) := by
    intro x hx hU
    obtain ⟨r, hr, hloc⟩ := hOpen i (f x) ⟨x, hx, rfl⟩ hU
    obtain ⟨s, hs, hmod⟩ := hf r hr
    exact ⟨s, hs, fun y hy hxy => hloc (f y) ⟨y, hy, rfl⟩ (hmod x hx y hy hxy)⟩
  have hCover (x : X) (hx : x ∈ K) : ∃ i, x ∈ f ⁻¹' U i := hfull (f x) ⟨x, hx, rfl⟩
  obtain ⟨seeds, hseeds⟩ := hK I (fun i => f ⁻¹' U i) ho hCover
  refine ⟨seeds, fun p hp => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hp
  exact hseeds x hx

/-- Finite unions preserve the finite open-subcover property.
This applies to a finite stage covered by compact chart images. -/
theorem hasFiniteCutOpenSubcovers_list_union (regions : List (Set X))
    (hregions : ∀ U ∈ regions, HasFiniteCutOpenSubcovers.{u, w} dx U) :
    HasFiniteCutOpenSubcovers.{u, w} dx {x | ∃ U ∈ regions, x ∈ U} := by
  intro I U hOpen hfull
  have coverPart (P : Set X) (hP : P ∈ regions) : ∃ seeds : List I,
      ∀ p ∈ P, ∃ i ∈ seeds, p ∈ U i := by
    have ho (i : I) : IsCutOpenIn dx P (U i) := by
      intro x hx hxi
      obtain ⟨r, hr, hLoc⟩ := hOpen i x ⟨P, hP, hx⟩ hxi
      exact ⟨r, hr, fun y hy hxy => hLoc y ⟨P, hP, hy⟩ hxy⟩
    exact hregions P hP I U ho (fun x hx => hfull x ⟨P, hP, hx⟩)
  have hc (parts : List (Set X)) (h : ∀ P ∈ parts, P ∈ regions) : ∃ seeds : List I,
      ∀ P ∈ parts, ∀ x ∈ P, ∃ i ∈ seeds, x ∈ U i := by
    induction parts with
    | nil => exact ⟨[], fun _ h => (List.not_mem_nil h).elim⟩
    | cons P parts ih =>
      obtain ⟨first, hfirst⟩ := coverPart P (h P List.mem_cons_self)
      obtain ⟨rest, hrest⟩ := ih (fun region hQ => h region (List.mem_cons_of_mem _ hQ))
      refine ⟨first ++ rest, fun region hQ x hx => ?_⟩
      rcases List.mem_cons.mp hQ with e | hQ
      · subst region
        obtain ⟨i, hi, hxi⟩ := hfirst x hx
        exact ⟨i, List.mem_append_left _ hi, hxi⟩
      · obtain ⟨i, hi, hxi⟩ := hrest region hQ x hx
        exact ⟨i, List.mem_append_right _ hi, hxi⟩
  obtain ⟨seeds, hseeds⟩ := hc regions (fun _ hP => hP)
  exact ⟨seeds, fun x ⟨P, hP, hx⟩ => hseeds P hP x hx⟩


theorem coordinate_square_le_dot {n : ℕ} (x : Point Q n) (i : Fin n) :
    x i*x i ≤ PHI1Choice.FiniteGram.dot x x := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact le_add_of_nonneg_right (PHI1ACFree.CutEuclideanGram.dot_self_nonnegative _)
    · exact (ih (fun k => x k.succ) j).trans
        (le_add_of_nonneg_left (cutMul_self_nonneg (x 0)))

theorem cutAbs_coordinate_le_norm {n : ℕ} (x : Point Q n) (i : Fin n) :
    cutAbs (x i) ≤ norm x := by
  apply le_of_cutMul_self_le_cutMul_self (norm_nonnegative x)
  rw [cutAbs_mul_self,norm_mul_self]
  change x i*x i ≤ CutEuclidean.dot x x
  rw [PHI1ACFree.CutEuclideanGram.native_dot_eq_recursive]
  exact coordinate_square_le_dot x i

theorem norm_cons_le {n : ℕ} (x : Point Q (n+1)) :
    norm x ≤ cutAbs (x 0)+norm (fun i : Fin n => x i.succ) := by
  let t : Point Q n := fun i => x i.succ
  have ht := norm_nonnegative t
  have ha := cutAbs_nonneg (x 0)
  apply le_of_cutMul_self_le_cutMul_self (BracketedReal.add_nonneg ha ht)
  have he : norm x*norm x=x 0*x 0+norm t*norm t := by
    rw [norm_mul_self,norm_mul_self]
    change CutEuclidean.dot x x=x 0*x 0+CutEuclidean.dot t t
    rw [PHI1ACFree.CutEuclideanGram.native_dot_eq_recursive,
      PHI1ACFree.CutEuclideanGram.native_dot_eq_recursive]
    rfl
  have hc : 0 ≤ cutAbs (x 0)*norm t+cutAbs (x 0)*norm t :=
    BracketedReal.add_nonneg (mul_nonneg ha ht) (mul_nonneg ha ht)
  calc
    _ = x 0*x 0+norm t*norm t := he
    _ ≤ (x 0*x 0+norm t*norm t)+(cutAbs (x 0)*norm t+cutAbs (x 0)*norm t) :=
      le_add_of_nonneg_right hc
    _ = (cutAbs (x 0)+norm t)*(cutAbs (x 0)+norm t) := by
      rw [← cutAbs_mul_self (x 0)]
      ring

theorem norm_le_nsmul_of_cutAbs_coordinate_le {n : ℕ}
    (x : Point Q n) {D : C} (h : ∀ i, cutAbs (x i) ≤ D) : norm x ≤ n • D := by
  induction n with
  | zero =>
    have he : x=0 := funext (fun i => Fin.elim0 i)
    rw [he,(norm_eq_zero_iff (0 : Point Q 0)).mpr rfl,zero_nsmul]
  | succ n ih =>
    have htail := ih (fun i => x i.succ) (fun i => h i.succ)
    exact (norm_cons_le x).trans ((BracketedReal.add_le_add (h 0) htail).trans_eq
      (by rw [succ_nsmul]; exact _root_.add_comm _ _))

/-- A closed coordinate box with arbitrary cut-valued endpoints. -/
def cutClosedBox25 {n : ℕ} (a b : Point Q n) : Set (Point Q n) :=
  {x | ∀ i, a i ≤ x i ∧ x i ≤ b i}

private theorem cons_uniform_modulus25 (n : ℕ) (K : Set (C × Point Q n)) :
    MetricModulus
      (cutProductDistance cutDistanceData (distanceData : DistanceData C (Point Q n)))
      (distanceData : DistanceData C (Point Q (n+1))) K
      (fun p : C × Point Q n => (Fin.cons p.1 p.2 : Point Q (n+1))) := by
  intro ε hε
  obtain ⟨δ,hδ,hSmall⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance
    ((n+1 : ℕ) : C) hε
  refine ⟨δ,hδ,fun x _ y _ hNear => ?_⟩
  have h := (cutProductDistance_le_iff
    (dx := cutDistanceData) (dy := (distanceData : DistanceData C (Point Q n)))
    (p := x) (t := y) (r := q δ)).mp hNear
  have hHead : cutAbs (x.1-y.1) ≤ q δ := h.1
  have hTail : norm (x.2-y.2) ≤ q δ := h.2
  let u : Point Q (n+1) := Fin.cons x.1 x.2
  let v : Point Q (n+1) := Fin.cons y.1 y.2
  change norm (u-v) ≤ q ε
  have hCoord : ∀ i : Fin (n+1), cutAbs (u i-v i) ≤ q δ := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [u,v,Fin.cons_zero] using hHead
    · simpa only [u,v,Fin.cons_succ,Pi.sub_apply] using
        (cutAbs_coordinate_le_norm (x.2-y.2) j).trans hTail
  calc
    _ ≤ (n+1) • q δ := norm_le_nsmul_of_cutAbs_coordinate_le (u-v) hCoord
    _ = ((n+1 : ℕ) : C)*q δ := nsmul_eq_mul _ _
    _ ≤ cutAbs (((n+1 : ℕ) : C))*q δ :=
      mul_le_mul_of_nonneg_right (le_cutAbs _) (ofBase_le_iff.mpr hδ.le)
    _ ≤ q ε := hSmall

/-- Every closed finite coordinate box is compact for its Euclidean cut
metric, with cover indices in any universe. -/
theorem hasFiniteCutOpenSubcovers_cutClosedBox25
    (em : ∀ P : Prop, P ∨ ¬P) (n : ℕ) (a b : Point Q n)
    (hab : ∀ i, a i ≤ b i) :
    HasFiniteCutOpenSubcovers.{0,w} distanceData (cutClosedBox25 a b) := by
  induction n with
  | zero =>
    intro I U hOpen hCover
    have hzero : (0 : Point Q 0) ∈ cutClosedBox25 a b := fun i => Fin.elim0 i
    obtain ⟨i,hi⟩ := hCover 0 hzero
    refine ⟨[i],fun x _ => ?_⟩
    have hx : x = 0 := funext (fun j => Fin.elim0 j)
    exact ⟨i,List.mem_singleton_self i,hx.symm ▸ hi⟩
  | succ n ih =>
    let tailA : Point Q n := fun i => a i.succ
    let tailB : Point Q n := fun i => b i.succ
    let K : Set (C × Point Q n) := Icc (a 0) (b 0) ×ˢ cutClosedBox25 tailA tailB
    let f : C × Point Q n → Point Q (n+1) := fun p => Fin.cons p.1 p.2
    have hK : HasFiniteCutOpenSubcovers.{0,w}
        (cutProductDistance cutDistanceData distanceData) K :=
      HasFiniteCutOpenSubcovers.product
        (hasFiniteCutOpenSubcovers_cutIcc25 em (hab 0))
        (ih tailA tailB (fun i => hab i.succ))
    have hImage : f '' K = cutClosedBox25 a b := by
      apply Set.ext
      intro x
      constructor
      · rintro ⟨p,hp,rfl⟩ j
        refine Fin.cases ?_ (fun k => ?_) j
        · exact hp.1
        · exact hp.2 k
      · intro hx
        let p : C × Point Q n := (x 0,fun j => x j.succ)
        refine ⟨p,⟨hx 0,fun j => hx j.succ⟩,?_⟩
        funext j
        exact Fin.cases rfl (fun _ => rfl) j
    rw [← hImage]
    exact HasFiniteCutOpenSubcovers.image hK f (cons_uniform_modulus25 n K)

/-- Closed bounded subsets of the actual finite coordinate space are
compact, using the explicit symmetric box with radius |R|. -/
theorem hasFiniteCutOpenSubcovers_boundedClosed25
    (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} {S : Set (Point Q n)}
    (hBound : ∃ R : C, ∀ x ∈ S, norm x ≤ R)
    (hClosed : IsCutOpenIn distanceData univ Sᶜ) :
    HasFiniteCutOpenSubcovers.{0,0} distanceData S := by
  obtain ⟨R,hR⟩ := hBound
  let B := cutAbs R
  have hB : 0 ≤ B := cutAbs_nonneg R
  have hbox := hasFiniteCutOpenSubcovers_cutClosedBox25 em n
    (fun _ => -B) (fun _ => B) (fun _ => (neg_nonpos.mpr hB).trans hB)
  apply hbox.closed_subset_of_em em
  · intro x hx i
    have hi : cutAbs (x i) ≤ B :=
      (cutAbs_coordinate_le_norm x i).trans ((hR x hx).trans (le_cutAbs R))
    have hh := (cutAbs_le_iff hB).mp hi
    exact ⟨neg_le.mp hh.2,hh.1⟩
  · intro x _ hx
    obtain ⟨δ,hδ,hNear⟩ := hClosed x trivial hx
    exact ⟨δ,hδ,fun y _ hxy => hNear y trivial hxy⟩

end PHI1Paper.FiniteCoordinateCompactness
