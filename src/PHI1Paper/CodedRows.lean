module
public import PHI1Paper.NamedPacking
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

def decodedRadius (a j : ℕ) : C :=
  if j < (decodeNatList (unpair a).2).length then ofBase (rationalAt (unpair a).1) else 0

def decodedPatch (D : ℕ → Set X) (a j : ℕ) : Set X :=
  let l := decodeNatList (unpair a).2
  if e : j<l.length then D l[j] else ∅

def Eligible (d : DistanceData C X) (n : ℕ) (c : C) (E : Set X) (D : ℕ → Set X)
    (δ b : C) (a : ℕ) : Prop :=
  (∀ x∈E, ∃ j, x∈decodedPatch D a j) ∧
  (∀ j, 0≤decodedRadius a j ∧ decodedRadius a j≤δ) ∧
  (∀ j, ∀ x∈decodedPatch D a j, ∀ y∈decodedPatch D a j, d.dist x y≤decodedRadius a j) ∧
  ∀ k, partialSum (fun j => c*(decodedRadius a j)^n) k ≤ b

theorem eligible_exists {E : Set X} {D : ℕ → Set X} {δ b : C} (hn : n≠0)
    (hc : 0≤c) (h : NamedBudget d n c E D δ b) : ∃ a, Eligible d n c E D δ b a := by
  obtain ⟨r,l,p,g,t,m,w⟩ := h
  obtain ⟨i,hi⟩ := rationalAt_surjective r
  let a := pair i (encodeNatList l)
  have rj (j : ℕ) : decodedRadius a j = if j<l.length then ofBase r else 0 := by
    simp only [decodedRadius,a,unpair_pair,hi,decodeNatList_encodeNatList]
  have uj (j : ℕ) : decodedPatch D a j = if e : j<l.length then D l[j] else ∅ := by
    simp only [decodedPatch,a,unpair_pair,decodeNatList_encodeNatList]
  refine ⟨a,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨V,hV,hx⟩ := m x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hV
    obtain ⟨j,hj,hv⟩ := List.getElem_of_mem hv
    exact ⟨j,by rw [uj,dif_pos hj,hv];exact hx⟩
  · intro j
    rw [rj]
    split
    · exact ⟨p,g⟩
    exact ⟨le_rfl,p.trans g⟩
  · intro j
    rw [uj,rj]
    by_cases hj : j<l.length
    · rw [dif_pos hj,if_pos hj]
      exact t _ (List.mem_map.mpr ⟨l[j],List.getElem_mem hj,rfl⟩)
    rw [dif_neg hj]
    exact fun _ e => e.elim
  · intro k
    have e : (fun j => c*(decodedRadius a j)^n) =
        fun j => if decide (j<l.length) then c*ofBase r^n else 0 := by
      funext j
      rw [rj]
      by_cases hj : j<l.length
      · rw [if_pos hj,if_pos (decide_eq_true hj)]
      rw [if_neg hj,if_neg (fun g => hj (of_decide_eq_true g)),zero_pow hn,mul_zero]
    rw [e,finite_partial]
    exact (mul_le_mul_of_nonneg_right (scalar_mono (min_le_right _ _))
      (mul_nonneg hc (power_bound p le_rfl n).1)).trans w

/- The least code is unique propositionally. The radius is an image of
that unique code in the cut reals, and membership is a proposition. -/
include em in
theorem coded_rows {δ : C} (E : ℕ → Set X) (D : ℕ → ℕ → Set X) (B : ℕ → C)
    (hn : n≠0) (hc : 0≤c) (h : ∀ i, NamedBudget d n c (E i) (D i) δ (B i)) :
    ∃ (U : ℕ → ℕ → Set X) (r : ℕ → ℕ → C), ∀ i,
      (∀ x∈E i, ∃ j, x∈U i j) ∧ (∀ j, 0≤r i j ∧ r i j≤δ) ∧
      (∀ j, ∀ x∈U i j, ∀ y∈U i j, d.dist x y≤r i j) ∧
      ∀ k, partialSum (fun j => c*(r i j)^n) k ≤ B i := by
  let P i := LeastNaturalCode (Eligible d n c (E i) (D i) δ (B i))
  have p (i : ℕ) : ∃! a, P i a :=
    leastNaturalCode_existsUnique em _ (eligible_exists hn hc (h i))
  let U (i j : ℕ) := {x | ∃ a, P i a ∧ x∈decodedPatch (D i) a j}
  let r (i j : ℕ) := imageValue (P i) (p i) (fun a => decodedRadius a j)
  refine ⟨U,r,?_⟩
  intro i
  obtain ⟨a,ha,ua⟩ := p i
  have re : r i=decodedRadius a :=
    funext (fun j => imageValue_eq _ _ (fun b => decodedRadius b j) a ha)
  have ue : U i=decodedPatch (D i) a := by
    funext j
    apply Set.ext
    intro x
    constructor
    · rintro ⟨k,hk,hx⟩
      rw [ua k hk] at hx
      exact hx
    · exact fun hx => ⟨a,ha,hx⟩
  rw [ue,re]
  exact ha.1


end PhiMeans.ChoiceFree.PHI1.Hausdorff
