module

public import PHI1ACFree.Native.ChoiceFreeCutDistance
public import Mathlib.Topology.Defs.Basic

@[expose] public section

/-! # The topology of a cut-valued distance -/

open Set

namespace PhiMeans.ChoiceFree

variable {Q X : Type*} [AddCommGroup Q] [LinearOrder Q] [IsOrderedCancelAddMonoid Q]
  [DenselyOrdered Q] [NoMaxOrder Q]

private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h

private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h

open BracketedReal

/-- A ball at a positive base radius uses the existence of a strictly
smaller base upper bound on the cut-valued distance. -/
def cutOpenBall (d : DistanceData (BracketedReal Q) X) (x : X) (r : Q) : Set X :=
  {y | ∃ s < r, d.dist x y ≤ ofBase s}

/-- The topology in which a neighborhood of a point contains a closed
distance ball of positive base radius. -/
def cutDistanceTopology (d : DistanceData (BracketedReal Q) X) : TopologicalSpace X where
  IsOpen U := ∀ x ∈ U, ∃ r > (0 : Q), ∀ y, d.dist x y ≤ ofBase r → y ∈ U
  isOpen_univ := by
    intro x _
    obtain ⟨r, hr⟩ := exists_gt (0 : Q)
    exact ⟨r, hr, fun y _ => mem_univ y⟩
  isOpen_inter := by
    intro U V hU hV x hx
    obtain ⟨r, hr, h₁⟩ := hU x hx.1
    obtain ⟨s, hs, h₂⟩ := hV x hx.2
    refine ⟨min r s, lt_min hr hs, fun y hy => ⟨?_, ?_⟩⟩
    · exact h₁ y (hy.trans (ofBase_le_iff.mpr (min_le_left r s)))
    · exact h₂ y (hy.trans (ofBase_le_iff.mpr (min_le_right r s)))
  isOpen_sUnion := by
    intro U hU x hx
    obtain ⟨V, hV, hxV⟩ := mem_sUnion.mp hx
    obtain ⟨r, hr, hball⟩ := hU V hV x hxV
    exact ⟨r, hr, fun y hy => mem_sUnion.mpr ⟨V, hV, hball y hy⟩⟩

theorem mem_cutOpenBall_self (d : DistanceData (BracketedReal Q) X) (x : X)
    {r : Q} (hr : 0 < r) : x ∈ cutOpenBall d x r := by
  refine ⟨0, hr, ?_⟩
  rw [(d.eq_zero_iff x x).mpr rfl]
  exact BracketedReal.le_refl 0

theorem isOpen_cutOpenBall (d : DistanceData (BracketedReal Q) X) (x : X) (r : Q) :
    @IsOpen X (cutDistanceTopology d) (cutOpenBall d x r) := by
  intro y hy
  obtain ⟨s, hs, hxy⟩ := hy
  have hr : 0 < r - s := sub_pos.mpr hs
  obtain ⟨ε, hε, hε'⟩ := exists_between hr
  refine ⟨ε, hε, fun z hz => ⟨s + ε, ?_, ?_⟩⟩
  · rw [_root_.add_comm]
    exact (lt_sub_iff_add_lt.mp hε')
  · have h := (d.triangle x y z).trans (BracketedReal.add_le_add hxy hz)
    rwa [← ofBase_add] at h

theorem isOpen_cutDistanceTopology_iff (d : DistanceData (BracketedReal Q) X)
    (U : Set X) :
    @IsOpen X (cutDistanceTopology d) U ↔
      ∀ x ∈ U, ∃ r > (0 : Q), cutOpenBall d x r ⊆ U := by
  constructor
  · intro h x hx
    obtain ⟨r, hr, hball⟩ := h x hx
    exact ⟨r, hr, fun y ⟨s, hs, hys⟩ => hball y
      (hys.trans (ofBase_le_iff.mpr hs.le))⟩
  · intro h x hx
    obtain ⟨r, hr, hball⟩ := h x hx
    obtain ⟨s, hs, hsr⟩ := exists_between hr
    exact ⟨s, hs, fun y hy => hball ⟨s, hsr, hy⟩⟩

variable {f : ℕ → X} {x : X}

/-- Sequence convergence defined using the cut-valued distance is equivalent
to eventual membership in every open neighborhood. -/
theorem cutDistance_tendsto_iff (d : DistanceData (BracketedReal Q) X) :
    (∀ ε > (0 : Q), ∃ N : ℕ, ∀ n ≥ N, d.dist x (f n) ≤ ofBase ε) ↔
      ∀ U : Set X, @IsOpen X (cutDistanceTopology d) U → x ∈ U →
        ∃ N : ℕ, ∀ n ≥ N, f n ∈ U := by
  constructor
  · intro h U hU hx
    obtain ⟨ε, hε, hball⟩ := hU x hx
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn => hball (f n) (hN n hn)⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (cutOpenBall d x ε) (isOpen_cutOpenBall d x ε)
      (mem_cutOpenBall_self d x hε)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨s, hs, hdist⟩ := hN n hn
    exact hdist.trans (ofBase_le_iff.mpr hs.le)

end PhiMeans.ChoiceFree
