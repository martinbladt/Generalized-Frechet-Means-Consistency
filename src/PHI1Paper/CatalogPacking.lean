module
public import PHI1Paper.CatalogGrid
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

def CatalogBudget (n : ℕ) (c : C) (A : Set (Tangent n)) (δ b : C) :=
  ∃ (r : C) (U : List (Set (Tangent n))), 0≤r ∧ r≤δ ∧ (∃ a : Q, ofBase a=r) ∧
    InCatalog U ∧ Cells (euclid n) r U ∧ Covers A U ∧ (U.length:C)*(c*r^n)≤b

include em in
theorem catalog_lower {K : Set (Tangent n)} (compact : HasFiniteCutOpenSubcovers.{0,0} (euclid n) K)
    (A : ℕ → Set (Tangent n)) (cl : ∀ i, ClosedMesh (euclid n) (A i)) (sub : ∀ i, A i ⊆ K)
    (sep : Pairwise (fun i j => DisjointEvents (A i) (A j)))
    (hc : 0≤c) (ht : 0<t) (no : ∀ i, ¬CatalogBudget n c (A i) t s) (k : ℕ) :
    ∃ δ : C, 0<δ ∧ ∀ r : C, 0≤r → r≤δ → (∃ a : Q, ofBase a=r) → ∀ U, InCatalog U → Cells (euclid n) r U →
      (∀ i<k, Covers (A i) U) → k • s ≤ (U.length:C)*(c*r^n) := by
  induction k with
  | zero =>
    refine ⟨t,ht,?_⟩
    intro r pr _ _ U _ _ _
    rw [zero_nsmul]
    have m : 0≤(U.length:C) := by simpa only [Nat.cast_zero] using scalar_mono (Nat.zero_le U.length)
    exact mul_nonneg m (mul_nonneg hc (power_bound pr le_rfl n).1)
  | succ k ih =>
    obtain ⟨a,pa,f'⟩ := ih
    obtain ⟨b,pb,g⟩ := many_separation em compact cl sub sep k k le_rfl
    obtain ⟨δ,pδ,da,db,dt⟩ := smaller em pa pb ht
    refine ⟨δ,pδ,?_⟩
    intro r pr e rat U inc cells all
    obtain ⟨V,W,z,v,w,part⟩ := split_cells em (A k) U
    have av : Covers (A k) V := by
      intro x hx
      obtain ⟨u,l,y⟩ := all k (Nat.lt_succ_self k) x hx
      rcases part u l with j|j
      · exact ⟨u,j,y⟩
      exact ((w u j).2 x hx y).elim
    have aw : ∀ i<k, Covers (A i) W := by
      intro i hi y hy
      obtain ⟨u,l,h⟩ := all i (Nat.lt_succ_of_lt hi) y hy
      rcases part u l with j|j
      · obtain ⟨x,hx,xu⟩ := (v u j).2
        exact (g i hi x hx y hy ((cells u l x xu y h).trans (e.trans db))).elim
      exact ⟨u,j,h⟩
    have wLow := f' r pr (e.trans da) rat W (fun u l => inc u (w u l).1) (fun u l => cells u (w u l).1) aw
    have vLow : s≤(V.length:C)*(c*r^n) := by
      apply CutScalars.le_of_not_reverse_le
      intro l
      apply no k
      exact ⟨r,V,pr,e.trans dt,rat,fun u t => inc u (v u t).1,
        fun u t => cells u (v u t).1,av,l⟩
    rw [succ_nsmul,←z,Nat.cast_add,add_mul,_root_.add_comm (k • s)]
    exact BracketedReal.add_le_add vLow wLow


include em in
theorem catalog_packing (R : C) (hr : 0≤R) (A : ℕ → Set (Tangent n))
    (cl : ∀ i, ClosedMesh (euclid n) (A i)) (sub : ∀ i, A i ⊆ {v | norm v≤R})
    (sep : Pairwise (fun i j => DisjointEvents (A i) (A j)))
    (hc : 0≤c) (ht : 0<t) (hs : 0<s) : ∃ i, CatalogBudget n c (A i) t s := by
  rcases em (∃ i, CatalogBudget n c (A i) t s) with h|no
  · exact h
  exfalso
  have refuse : ∀ i, ¬CatalogBudget n c (A i) t s := fun i b => no ⟨i,b⟩
  obtain ⟨a,ha,ha'⟩ := CutScalars.positive_lower_of_pos em hs
  obtain ⟨B,hB⟩ := coded_grid_cost em n R c hc
  obtain ⟨_,u,_,upper,_⟩ := B.bracket ConstructiveRational.zero_lt_fraction_one
  obtain ⟨k,hk⟩ := Archimedean.arch (u+1) ha
  have sub' : ∀ i, A i ⊆ {v | (euclid n).dist 0 v≤R} := by
    intro i v hv
    change (euclid n).dist 0 v≤R
    rw [(euclid n).symmetric,rad_eq]
    exact sub i hv
  obtain ⟨η,pη,h⟩ := catalog_lower em (tangent_compact em n 0 R hr) A cl sub' sep hc ht refuse k
  obtain ⟨r,U,p,e,l,m,rat,inc,w⟩ := hB η pη
  have bound := (h r p e rat U inc l (fun i _ v hv => m v (sub i hv))).trans w
  have low (j : ℕ) : ofBase (j • a) ≤ j • s := by
    induction j with
    | zero => rw [zero_nsmul,zero_nsmul];exact le_rfl
    | succ j ih =>
      rw [succ_nsmul,succ_nsmul,ofBase_add]
      exact BracketedReal.add_le_add ih (ofBase_le_of_lower ha')
  have bad := ofBase_le_iff.mp ((low k).trans (bound.trans (le_ofBase_of_not_lower upper)))
  exact not_le_of_gt (lt_add_of_pos_right u ConstructiveRational.zero_lt_fraction_one) (hk.trans bad)

end PhiMeans.ChoiceFree.PHI1.Hausdorff
