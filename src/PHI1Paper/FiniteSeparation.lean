module
public import PHI1Paper.GridCost
public import PHI1Paper.Native.Geometry.ChoiceFreeCutRationalGrid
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


def ClosedMesh (d : DistanceData C X) (A : Set X) := ∀ x, Near d A x → x∈A

include em in
theorem ClosedMesh.avoid {A : Set X} (cl : ClosedMesh d A) (no : x∉A) :
    ∃ r : Q, 0<r ∧ ∀ y, d.dist x y≤ofBase r → y∉A := by
  rcases em (∃ r : Q, 0<r ∧ ∀ y, d.dist x y≤ofBase r → y∉A) with g|g
  · exact g
  apply False.elim
  apply no
  apply cl
  intro r p
  rcases em (∃ y∈A, d.dist x y≤ofBase r) with e|e
  · exact e
  exact (g ⟨r,p,fun y l a => e ⟨y,a,l⟩⟩).elim

include em in
theorem pair_separation {A B K : Set X} (compact : HasFiniteCutOpenSubcovers.{0,0} d K)
    (cl : ClosedMesh d A) (cb : ClosedMesh d B) (sub : A ⊆ K) (sep : DisjointEvents A B) :
    ∃ r : C, 0<r ∧ ∀ x∈A, ∀ y∈B, ¬d.dist x y≤r := by
  have g : ∀ x∈K, Locally d (fun u v _ => u∈A → v∈B → False) x := by
    intro x _
    rcases em (x∈A) with l|l
    · obtain ⟨r,p,t⟩ := cb.avoid em (x:=x) (sep x l)
      exact ⟨r,1,p,CutAtomCompletion.one_positive,fun _ v _ h _ => t v h⟩
    obtain ⟨r,p,t⟩ := cl.avoid em l
    exact ⟨r,1,p,CutAtomCompletion.one_positive,fun u _ h _ a _ => t u h a⟩
  obtain ⟨r,_,p,_,h⟩ := uniform_local compact (fun _ _ _ _ _ e => e) g
  exact ⟨_,positive_gap p,fun x hx y hy k => h x (sub hx) y k hx hy⟩

include em in
theorem many_separation {A : ℕ → Set X} {K : Set X}
    (compact : HasFiniteCutOpenSubcovers.{0,0} d K)
    (cl : ∀ i, ClosedMesh d (A i)) (sub : ∀ i, A i ⊆ K)
    (sep : Pairwise (fun i j => DisjointEvents (A i) (A j)))
    (k m : ℕ) (hm : m≤k) :
    ∃ r : C, 0<r ∧ ∀ i<m, ∀ x∈A k, ∀ y∈A i, ¬d.dist x y≤r := by
  induction m with
  | zero => exact ⟨1,CutAtomCompletion.one_positive,fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ m ih =>
    obtain ⟨r,p,t⟩ := ih (Nat.le_of_succ_le hm)
    obtain ⟨s,a,b⟩ := pair_separation em compact (cl k) (cl m) (sub k)
      (sep (Ne.symm (Nat.ne_of_lt hm)))
    obtain ⟨u,l,y,z,_⟩ := smaller em p a a
    refine ⟨u,l,?_⟩
    intro i hi x hx w hw e
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq|lt
    · subst i
      exact b x hx w hw (e.trans z)
    exact t i lt x hx w hw (e.trans y)

include em in
theorem split_cells (A : Set X) (U : List (Set X)) :
    ∃ V W : List (Set X), V.length+W.length=U.length ∧
      (∀ u∈V, u∈U ∧ ∃ x∈A, x∈u) ∧
      (∀ u∈W, u∈U ∧ ∀ x∈A, x∉u) ∧
      ∀ u∈U, u∈V ∨ u∈W := by
  induction U with
  | nil => exact ⟨[],[],rfl,fun _ e => (List.not_mem_nil e).elim,
      fun _ e => (List.not_mem_nil e).elim,fun _ e => (List.not_mem_nil e).elim⟩
  | cons u U ih =>
    obtain ⟨V,W,e,v,w,k⟩ := ih
    rcases em (∃ x∈A,x∈u) with h|h
    · refine ⟨u::V,W,by rw [List.length_cons,List.length_cons,Nat.succ_add,e],?_,?_,?_⟩
      · intro t l
        rcases List.mem_cons.mp l with rfl|b
        · exact ⟨List.mem_cons_self,h⟩
        exact ⟨List.mem_cons_of_mem _ (v t b).1,(v t b).2⟩
      · exact fun t l => ⟨List.mem_cons_of_mem _ (w t l).1,(w t l).2⟩
      · intro t l
        rcases List.mem_cons.mp l with rfl|b
        · exact .inl List.mem_cons_self
        exact (k t b).imp (List.mem_cons_of_mem _) id
    · refine ⟨V,u::W,by rw [List.length_cons,List.length_cons,Nat.add_succ,e],?_,?_,?_⟩
      · exact fun t l => ⟨List.mem_cons_of_mem _ (v t l).1,(v t l).2⟩
      · intro t l
        rcases List.mem_cons.mp l with rfl|b
        · exact ⟨List.mem_cons_self,fun x a g => h ⟨x,a,g⟩⟩
        exact ⟨List.mem_cons_of_mem _ (w t b).1,(w t b).2⟩
      · intro t l
        rcases List.mem_cons.mp l with rfl|b
        · exact .inr List.mem_cons_self
        exact (k t b).imp id (List.mem_cons_of_mem _)

end PhiMeans.ChoiceFree.PHI1.Hausdorff
