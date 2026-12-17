module

public import PHI1Paper.Native.ChoiceFreeCutConvexBalance
public import PHI1ACFree.Native.ChoiceFreeUniformIntegral

@[expose] public section
namespace PhiMeans.ChoiceFree
open Set BracketedReal
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2000) : IsOrderedRing Q := BracketedReal.orderedRingOfStrictLinearOrder
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

/-- A local Lipschitz modulus on each bounded nonnegative interval. -/
def HasCutNonnegativeLocalLipschitz (ψ : C → C) : Prop :=
  ∀ B : C, 0 ≤ B → ∃ K : C, 0 ≤ K ∧
    ∀ a b, 0 ≤ a → a ≤ B → 0 ≤ b → b ≤ B →
      cutDistanceData.dist (ψ a) (ψ b) ≤ K * cutDistanceData.dist a b

/-- The nonnegative convex envelope controls its own Lipschitz bound
on every bounded nonnegative interval. -/
theorem hasCutNonnegativeLocalLipschitz_of_convex {ψ : C → C}
    (hconv : HasNonnegativeCutChordConvexity ψ)
    (h₀ : ∀ t, 0 ≤ t → 0 ≤ ψ t)
    (hmon : ∀ a b, 0 ≤ a → a ≤ b → ψ a ≤ ψ b) :
    HasCutNonnegativeLocalLipschitz ψ := by
  intro B hB
  have hB₁ : 0 ≤ B + 1 := hB.trans
    (le_add_of_nonneg_right (ofBase_le_iff.mpr (by decide : (0 : Q) ≤ 1)))
  exact ⟨ψ (B + 1), h₀ _ hB₁, fun a b ha ha' hb hb' =>
    cutAbs_loss_sub_le_of_convex_domination hconv h₀ hmon hmon (fun _ _ => le_rfl) hb ha hb' ha'⟩


end PhiMeans.ChoiceFree
