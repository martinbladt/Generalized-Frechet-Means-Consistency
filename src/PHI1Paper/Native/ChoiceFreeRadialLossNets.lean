module

public import PHI1Paper.Native.ChoiceFreeLocalizedBrackets
@[expose] public section

/-! # Local approximation of a convex radial loss class

Finite compact-open loss nets and finite center nets give a finite
local approximation at every accuracy. A common convex-envelope
bound controls the change of center uniformly over the loss class.
-/

namespace PhiMeans.ChoiceFree

open Set BracketedReal

local notation "C" => CutReal
local notation "Q" => ConstructiveRational

variable {X Λ : Type*}

private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

/-- Finite loss nets on every bounded nonnegative interval, using a fixed
catalog of cut-valued profiles. A net list is needed only at its scale. -/
def HasFiniteCutLossNets (active : Set Λ) (loss : Λ → C → C) (catalog : ℕ → C → C) : Prop :=
  ∀ R : C, 0 ≤ R → ∀ ε : Q, 0 < ε → ∃ L : List ℕ, ∀ φ ∈ active, ∃ j ∈ L,
    ∀ t : C, 0 ≤ t → t ≤ R → cutDistanceData.dist (loss φ t) (catalog j t) ≤ ofBase ε

/-- A single countable catalog for the product of center and loss nets. -/
def cutRadialLossCatalog (d : DistanceData C X) (c : ℕ → X) (g : ℕ → C → C)
    (n : ℕ) (x : X) : C :=
  let (i, j) := localizedIndexSplit n
  g j (d.dist (c i) x)

theorem cutRadialLossCatalog_pair (d : DistanceData C X) (c : ℕ → X) (g : ℕ → C → C)
    (i j : ℕ) (x : X) :
    cutRadialLossCatalog d c g (localizedIndexPair i j) x = g j (d.dist (c i) x) := by
  simp only [cutRadialLossCatalog, localizedIndex_split_pair]

theorem cutRadialLossCatalog_nonnegative (d : DistanceData C X) (c : ℕ → X) (g : ℕ → C → C)
    (hg : ∀ j t, 0 ≤ t → 0 ≤ g j t) (n : ℕ) (x : X) :
    0 ≤ cutRadialLossCatalog d c g n x :=
  hg _ _ (d.nonnegative _ _)

/-- Pairwise catalog representations assemble into the indexed L¹
representations used by the localized uniform law. -/
def cutRadialLossCatalogRepresentation [MeasurableSpace X] {μ : CutMeasure X}
    (d : DistanceData C X) (c : ℕ → X) (g : ℕ → C → C)
    (G : ∀ i j, SimpleL1Representation μ (fun x => g j (d.dist (c i) x)))
    (n : ℕ) : SimpleL1Representation μ (cutRadialLossCatalog d c g n) :=
  G (localizedIndexSplit n).1 (localizedIndexSplit n).2

private theorem distance_toPoint_contracts (d : DistanceData C X) (x y z : X) :
    cutDistanceData.dist (d.dist x z) (d.dist y z) ≤ d.dist x y := by
  apply (cutDistanceData_dist_le_iff (d.nonnegative x y)).mpr
  exact ⟨(d.triangle x y z).trans_eq (_root_.add_comm _ _),
    by rw [← d.symmetric y x, _root_.add_comm]; exact d.triangle y x z⟩

/-- A common envelope bounds the radial loss variations on each core.
The product of finite center and loss nets supplies the local catalog
approximations needed by the integrable-bracket strong law. -/
theorem hasFiniteCutLocalizedApproximations_of_center_and_lossNets
    (d : DistanceData C X) (E : ℕ → Set X)
    {activeCenters : Set X} {c : ℕ → X} (hCenters : HasFiniteCutCenterNets d activeCenters c)
    {activeLosses : Set Λ} {loss : Λ → C → C} {g : ℕ → C → C}
    (hLosses : HasFiniteCutLossNets activeLosses loss g)
    (z : X) {S : C} {R : ℕ → C} (hS : 0 ≤ S) (hR : ∀ k, 0 ≤ R k)
    (hc : ∀ i, d.dist (c i) z ≤ S) (ha : ∀ a ∈ activeCenters, d.dist a z ≤ S)
    (hcore : ∀ k x, x ∈ E k → d.dist z x ≤ R k)
    {ψ : C → C} (hψ₀ : ∀ t, 0 ≤ t → 0 ≤ ψ t)
    (hψ : ∀ s t, 0 ≤ s → s ≤ t → ψ s ≤ ψ t)
    (hconv : ∀ φ ∈ activeLosses, HasNonnegativeCutChordConvexity (loss φ))
    (h₀ : ∀ φ ∈ activeLosses, ∀ t, 0 ≤ t → 0 ≤ loss φ t)
    (hinc : ∀ φ ∈ activeLosses, ∀ s t, 0 ≤ s → s ≤ t → loss φ s ≤ loss φ t)
    (hdom : ∀ φ ∈ activeLosses, ∀ t, 0 ≤ t → loss φ t ≤ ψ t) :
    HasFiniteCutLocalizedApproximations (activeCenters ×ˢ activeLosses) E
      (fun p x => loss p.2 (d.dist p.1 x)) (cutRadialLossCatalog d c g) := by
  intro k n
  let B := S + R k
  let L := ψ (B + 1)
  have hB : 0 ≤ B := BracketedReal.add_nonneg hS (hR k)
  have hOne : (0 : C) ≤ 1 := ofBase_le_iff.mpr (by decide : (0 : Q) ≤ 1)
  have hL : 0 ≤ L := hψ₀ _ (BracketedReal.add_nonneg hB hOne)
  obtain ⟨η, hη, hηsum⟩ := UniformSimpleApproximation.exists_rational_half (natReciprocal_pos n)
  obtain ⟨δ, hδ, ht⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance L hη
  obtain ⟨I, hI⟩ := hCenters δ hδ
  obtain ⟨J, hJ⟩ := hLosses B hB η hη
  refine ⟨I.flatMap (fun i => J.map (localizedIndexPair i)), ?_⟩
  rintro ⟨a, φ⟩ ⟨ha', hφ⟩
  obtain ⟨i, hi, hnear⟩ := hI a ha'
  obtain ⟨j, hj, hprof⟩ := hJ φ hφ
  refine ⟨localizedIndexPair i j, List.mem_flatMap.mpr ⟨i, hi, List.mem_map.mpr ⟨j, hj, rfl⟩⟩,
    fun x hx => ?_⟩
  have Hx : d.dist a x ≤ B := (d.triangle a z x).trans
    (BracketedReal.add_le_add (ha a ha') (hcore k x hx))
  have Hy : d.dist (c i) x ≤ B := (d.triangle (c i) z x).trans
    (BracketedReal.add_le_add (hc i) (hcore k x hx))
  have htail := hprof (d.dist (c i) x) (d.nonnegative _ _) Hy
  have hLipschitz := cutAbs_loss_sub_le_of_convex_domination (hconv φ hφ) (h₀ φ hφ)
    (hinc φ hφ) hψ (hdom φ hφ) (d.nonnegative (c i) x) (d.nonnegative a x) Hy Hx
  have hδ₀ : (0 : C) ≤ ofBase δ := ofBase_le_iff.mpr hδ.le
  have hchange : cutDistanceData.dist (loss φ (d.dist a x)) (loss φ (d.dist (c i) x)) ≤ ofBase η :=
    hLipschitz.trans ((mul_le_mul_of_nonneg_left ((distance_toPoint_contracts d a (c i) x).trans hnear)
      hL).trans ((mul_le_mul_of_nonneg_right (le_cutAbs L) hδ₀).trans ht))
  change cutDistanceData.dist (loss φ (d.dist a x))
    (cutRadialLossCatalog d c g (localizedIndexPair i j) x) ≤ ofBase (natReciprocal n)
  rw [cutRadialLossCatalog_pair, ← hηsum, ofBase_add]
  exact (cutDistanceData.triangle _ (loss φ (d.dist (c i) x)) _).trans
    (BracketedReal.add_le_add hchange htail)

end PhiMeans.ChoiceFree
