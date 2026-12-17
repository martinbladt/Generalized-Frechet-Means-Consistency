module
public import PHI1Paper.CatalogPacking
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


open SquareIndexing Lee.Constructive.CountableCoding
open PHI1Paper.CutUniqueValue
variable {q : X} {c s t L : C}

def NamedBudget (d : DistanceData C X) (n : ℕ) (c : C) (E : Set X)
    (D : ℕ → Set X) (δ b : C) : Prop :=
  ∃ (a : Q) (l : List ℕ), 0≤ofBase a ∧ ofBase a≤δ ∧
    Cells d (ofBase a) (l.map D) ∧ Covers E (l.map D) ∧ (l.length:C)*(c*ofBase a^n)≤b

def pushCell (A : ℕ → Set (Tangent n)) (F : ℕ → Tangent n → X) (j : ℕ) : Set X :=
  F (unpair j).1 '' (A (unpair j).1 ∩ catalogCell n (unpair j).2)

include em in
theorem named_packing (R : C) (hr : 0≤R) (A : ℕ → Set (Tangent n))
    (cl : ∀ i, ClosedMesh (euclid n) (A i)) (sub : ∀ i, A i ⊆ {v | norm v≤R})
    (sep : Pairwise (fun i j => DisjointEvents (A i) (A j)))
    (hc : 0≤c) (hL : 0<L) (E : Set X) (F : ℕ → Tangent n → X)
    (sur : ∀ i, ∀ x ∈ E, ∃ y ∈ A i, F i y=x)
    (lip : ∀ i, ∀ y ∈ A i, ∀ w ∈ A i, d.dist (F i y) (F i w) ≤ L*(euclid n).dist y w)
    {δ b : C} (hδ : 0<δ) (hb : 0<b) :
    NamedBudget d n c E (pushCell A F) δ b := by
  obtain ⟨_,u,_,upper,_⟩ := L.bracket ConstructiveRational.zero_lt_fraction_one
  have lu := le_ofBase_of_not_lower upper
  have hu := lt_of_lt_of_le hL lu
  obtain ⟨t,ht,eq⟩ := divide_pos em hu hδ
  obtain ⟨s,hs,eb⟩ := divide_pos em (cost_pos em n hu) hb
  obtain ⟨i,r,U,pr,rt,⟨a,ha⟩,inc,cells,cov,cost⟩ :=
    catalog_packing em R hr A cl sub sep hc ht hs
  obtain ⟨l,hl⟩ := catalog_indices inc
  subst U
  refine ⟨u*a,l.map (pair i),?_⟩
  rw [ofBase_mul,ha]
  refine ⟨mul_nonneg hu.le pr,(mul_le_mul_of_nonneg_left rt hu.le).trans_eq eq,?_,?_,?_⟩
  · intro W hw x hx y hy
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hw
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
    simp only [pushCell,unpair_pair] at hx hy
    obtain ⟨v,⟨av,vj⟩,rfl⟩ := hx
    obtain ⟨w,⟨aw,wj⟩,rfl⟩ := hy
    exact (lip i v av w aw).trans (mul_le_mul lu
      (cells _ (List.mem_map.mpr ⟨j,hj,rfl⟩) v vj w wj) ((euclid n).nonnegative v w) hu.le)
  · intro x hx
    obtain ⟨v,av,rfl⟩ := sur i x hx
    obtain ⟨W,hw,vw⟩ := cov v av
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
    refine ⟨_,List.mem_map.mpr ⟨pair i j,List.mem_map.mpr ⟨j,hj,rfl⟩,rfl⟩,?_⟩
    simp only [pushCell,unpair_pair]
    exact ⟨v,⟨av,vw⟩,rfl⟩
  · rw [List.length_map] at cost ⊢
    rw [mul_pow,mul_left_comm c,mul_left_comm (l.length:C)]
    exact (mul_le_mul_of_nonneg_left cost (cost_pos em n hu).le).trans_eq eb

def bisectorCell (d : DistanceData C X) (p q : X) (f : Tangent n → X) (R : C) :=
  pushCell (site d p q f R) (fun i v => f (stretch i • v))

include em in
theorem bounded_named_grid (hc : 0≤c)
    (nb : Nonbranching d) (rad : Radial d p f) (ne : p≠q)
    (R : C) (hr : 0≤R) {δ b : C} (hδ : 0<δ) (hb : 0<b) :
    NamedBudget d n c (boundedBisector d p q R) (bisectorCell d p q f R) δ b := by
  obtain ⟨L,hL,hf⟩ := rad.lip R hr
  refine named_packing em R hr (site d p q f R) (site_closed em hL hf p q)
    (fun i x hx => (expand_norm (stretch_ge i) x).trans hx.1) (disjoint_sites em nb rad ne R) hc
    (CutScalars.product_positive em _ _ hL (add_pos CutAtomCompletion.one_positive
      CutAtomCompletion.one_positive)) _ (fun i v => f (stretch i • v)) ?_ ?_ hδ hb
  · intro i x hx
    obtain ⟨v,hv,u⟩ := rad.reach x
    obtain ⟨y,hy⟩ := stretch_onto em i v
    refine ⟨y,?_,by rw [hy,hv]⟩
    change norm (stretch i • y)≤R ∧ _ ∧ _
    rw [hy,hv,u]
    exact ⟨hx.1,rfl,hx.2.symm⟩
  · intro i y hy z hz
    apply (hf _ hy.1 _ hz.1).trans
    rw [scaled_dist (stretch_pos i).le,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (stretch_le i) ((euclid n).nonnegative _ _)) hL.le



end PhiMeans.ChoiceFree.PHI1.Hausdorff
