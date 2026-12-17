module
public import PHI1Paper.ClosedContractions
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
open SquareIndexing Lee.Constructive.CountableCoding
variable {c δ : C}

/-- A geometric image cell defined without extending a partial function
or selecting any endpoint outside its actual domain. -/
def relationCell (A : ℕ → Set (Tangent n)) (F : ℕ → Tangent n → X → Prop)
    (j : ℕ) : Set X :=
  {x | ∃ v, (v∈A (unpair j).1 ∧ v∈catalogCell n (unpair j).2) ∧ F (unpair j).1 v x}

include em in
theorem relation_packing (R : C) (hr : 0≤R) (A : ℕ → Set (Tangent n))
    (cl : ∀ i, ClosedMesh (euclid n) (A i)) (sub : ∀ i, A i ⊆ {v | norm v≤R})
    (sep : Pairwise (fun i j => DisjointEvents (A i) (A j)))
    (hc : 0≤c) (hL : 0<L) (E : Set X) (F : ℕ → Tangent n → X → Prop)
    (sur : ∀ i, ∀ x ∈ E, ∃ y ∈ A i, F i y x)
    (lip : ∀ i, ∀ y ∈ A i, ∀ w ∈ A i, ∀ x z, F i y x → F i w z → d.dist x z ≤ L*(euclid n).dist y w)
    {δ b : C} (hδ : 0<δ) (hb : 0<b) :
    NamedBudget d n c E (relationCell A F) δ b := by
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
    simp only [relationCell,unpair_pair] at hx hy
    obtain ⟨v,⟨av,vj⟩,fx⟩ := hx
    obtain ⟨w,⟨aw,wj⟩,fy⟩ := hy
    exact (lip i v av w aw x y fx fy).trans (mul_le_mul lu
      (cells _ (List.mem_map.mpr ⟨j,hj,rfl⟩) v vj w wj) ((euclid n).nonnegative v w) hu.le)
  · intro x hx
    obtain ⟨v,av,fv⟩ := sur i x hx
    obtain ⟨W,hw,vw⟩ := cov v av
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
    refine ⟨_,List.mem_map.mpr ⟨pair i j,List.mem_map.mpr ⟨j,hj,rfl⟩,rfl⟩,?_⟩
    simp only [relationCell,unpair_pair]
    exact ⟨v,⟨av,vw⟩,fv⟩
  · rw [List.length_map] at cost ⊢
    rw [mul_pow,mul_left_comm c,mul_left_comm (l.length:C)]
    exact (mul_le_mul_of_nonneg_left cost (cost_pos em n hu).le).trans_eq eb


def merge (D : ℕ → ℕ → Set X) (k : ℕ) := D (unpair k).1 (unpair k).2

theorem merge_row {D : ℕ → ℕ → Set X} {E : Set X} {i : ℕ}
    (h : NamedBudget d n c E (D i) δ b₀) : NamedBudget d n c E (merge D) δ b₀ := by
  obtain ⟨a,l,r,k,m,g,b⟩ := h
  refine ⟨a,l.map (pair i),r,k,?_,?_,by rw [List.length_map];exact b⟩
  · rw [List.map_map,show merge D ∘ pair i=D i by funext j;rw [Function.comp_apply,merge,unpair_pair]]
    exact m
  rw [List.map_map,show merge D ∘ pair i=D i by funext j;rw [Function.comp_apply,merge,unpair_pair]]
  exact g

variable {f : Tangent n → X} {B : C} {r : Q}

def shadow (d : DistanceData C X) (p q : X) (R B : C) (f : Tangent n → X) (j i : ℕ) :=
  {v | norm v≤B ∧ ∃ x, Site d p q R (dilate j i) (f v) x}

def patchCell (d : DistanceData C X) (p q : X) (R B : C) (f : Tangent n → X) :=
  merge (fun j => relationCell (shadow d p q R B f j)
    (fun i v x => Site d p q R (dilate j i) (f v) x))

include em in
theorem bounded (proper : BallCompact d) (div : Divisible d) (h : LocalEstimate d)
    (ne : p≠q) (pr : 0≤R) (hc : 0≤c) (bp : 0≤B) (pl : 0<L) (rp : 0<r)
    (lip : LipBall d f B L) (sur : ∀ x, d.dist p x≤ofBase r → ∃ u, norm u≤B ∧ f u=x)
    (pδ : 0<δ) (pb : 0<b₀) :
    NamedBudget d n c (boundedBisector d p q R) (patchCell d p q R B f) δ b₀ := by
  have nb := nonbranching_of_local em proper div (opposites h)
  obtain ⟨s,M,ps,pm,g⟩ := uniform em h proper p pr
  obtain ⟨u,pu,us,ur,_⟩ := smaller em ps (positive_gap rp) ps
  obtain ⟨j,lj⟩ := long_enough em R pu
  obtain ⟨K,k,t⟩ := common_bound em div g pm pr j
  have cl (i) : ClosedMesh (euclid n) (shadow d p q R B f j i) :=
    pull_closed em (closed_site em proper pr (CutAtomCompletion.one_positive.trans_le (large j i))) pl lip
  have sep : Pairwise (fun i l => DisjointEvents (shadow d p q R B f j i)
      (shadow d p q R B f j l)) := by
    rintro i l v y ⟨_,x,a⟩ ⟨_,z,b⟩
    exact site_disjoint em div nb ne _ v a b
  have short {i z x} (b : Site d p q R (dilate j i) z x) : d.dist p z≤u :=
    site_small em b (CutAtomCompletion.one_positive.trans_le (large j i)) (lj i)
  apply merge_row (i:=j)
  refine relation_packing em B bp _ cl (fun _ _ m => m.1) sep hc
    (CutScalars.product_positive em _ _ k pl) _ _ ?_ ?_ pδ pb
  · intro i x hx
    obtain ⟨z,a⟩ := site_onto em div (large j i) hx
    obtain ⟨v,b,e⟩ := sur z ((short a).trans ur)
    subst z
    exact ⟨v,⟨b,x,a⟩,a⟩
  intro i v hv w hw x y a b
  have l := t i (f v) x (f w) y ⟨a.1.1,(short a).trans us,a.2.1,a.2.2⟩
    ⟨b.1.1,(short b).trans us,b.2.1,b.2.2⟩
  rw [mul_assoc]
  exact l.trans (mul_le_mul_of_nonneg_left (lip _ hv.1 _ hw.1) k.le)

end LocalFlow

end PhiMeans.ChoiceFree.PHI1.Hausdorff
