module
public import Lee.ExteriorAlgebra
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Sequences
public import Mathlib.Topology.Neighborhoods
set_option autoImplicit false
set_option Elab.async false

/-! Part 58: Lee.Topology.ChoiceFreeFilterSequences
Source SHA256: 689a67f6f6e307c18bf5c91ee8464a654fa222c73c38844a5c65079746bf6436
-/
section LeeChoiceFreePart58







/-!
# Native filter interfaces for the choice-free sequence criteria

Open-neighborhood convergence agrees with native `Filter.Tendsto`. The bridge
itself uses neither excluded middle nor choice. The logical premises in the
closure and converse continuity criteria remain explicit.
-/

@[expose] public section
set_option autoImplicit false

open scoped Topology

namespace Lee.Topology.ChoiceFree

open Set Filter
open Lee.Constructive.CountableChoiceBoundary

universe u v
variable {X : Type u} {Y : Type v}

/-- The order characterization of a native filter infimum, proved from its
raw definition rather than the complete-lattice instance. -/
theorem filter_iInf_lowerBound {I : Sort*} (F : I → Filter X) (G : Filter X)
    (h : ∀ i, G ≤ F i) : G ≤ iInf F := by
  intro U hU
  change U ∈ Filter.sInf (Set.range F) at hU
  unfold Filter.sInf at hU
  change ∀ H : Filter X, (∀ J ∈ Set.range F, H ≤ J) → U ∈ H at hU
  exact hU G (fun J ⟨i, hi⟩ => hi ▸ h i)

/-- The native infimum is below each constituent, without using the
complete-lattice proof fields. -/
theorem filter_iInf_le_component {I : Sort*} (F : I → Filter X) (i : I) :
    iInf F ≤ F i := by
  intro U hU
  change U ∈ Filter.sInf (Set.range F)
  unfold Filter.sInf
  change ∀ H : Filter X, (∀ J ∈ Set.range F, H ≤ J) → U ∈ H
  intro H hH
  exact hH (F i) ⟨i, rfl⟩ hU

/-- The native Filter whose sets contain a natural-number tail. -/
def natTailFilter : Filter Nat where
  sets := {U | ∃ N, ∀ n, N ≤ n → n ∈ U}
  univ_sets := ⟨0, fun _ _ => mem_univ _⟩
  sets_of_superset := fun ⟨N, hN⟩ h => ⟨N, fun n hn => h (hN n hn)⟩
  inter_sets := by
    intro U V ⟨N, hN⟩ ⟨M, hM⟩
    exact ⟨max N M, fun n hn =>
      ⟨hN n (Nat.le_trans (Nat.le_max_left _ _) hn),
       hM n (Nat.le_trans (Nat.le_max_right _ _) hn)⟩⟩

/-- Direct identification with native `atTop`, including its exact Nat order. -/
theorem natTailFilter_eq_atTop : natTailFilter = (atTop : Filter Nat) := by
  have h₁ : natTailFilter ≤ (atTop : Filter Nat) := by
    apply filter_iInf_lowerBound
    intro N U hU
    exact ⟨N, fun n hn => hU hn⟩
  have h₂ : (atTop : Filter Nat) ≤ natTailFilter := by
    intro U ⟨N, hN⟩
    exact filter_iInf_le_component (fun n : Nat => principal (Ici n)) N hN
  apply Filter.ext
  intro U
  exact ⟨fun h => h₂ h, fun h => h₁ h⟩

/-- Eventual membership at native Nat `atTop`, proved without the standard
set-order basis machinery. -/
theorem mem_nat_atTop_iff (U : Set Nat) :
    U ∈ (atTop : Filter Nat) ↔ ∃ N, ∀ n, N ≤ n → n ∈ U := by
  rw [← natTailFilter_eq_atTop]
  rfl

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- The native Filter of sets containing an open neighborhood. -/
def neighborhoodFilterByOpens (x : X) : Filter X where
  sets := {U | ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U}
  univ_sets := ⟨univ, isOpen_univ, mem_univ x, fun _ _ => mem_univ _⟩
  sets_of_superset := fun ⟨V, hV, hx, hVU⟩ h =>
    ⟨V, hV, hx, fun _ hy => h (hVU hy)⟩
  inter_sets := by
    intro U W ⟨V, hV, hxV, hVU⟩ ⟨Z, hZ, hxZ, hZW⟩
    exact ⟨V ∩ Z, hV.inter hZ, ⟨hxV, hxZ⟩,
      fun _ hy => ⟨hVU hy.1, hZW hy.2⟩⟩

/-- Identification with the exact native neighborhood filter. No open set is
selected from a family and no excluded-middle premise is used. -/
theorem neighborhoodFilterByOpens_eq_nhds (x : X) :
    neighborhoodFilterByOpens x = 𝓝 x := by
  have h₁ : neighborhoodFilterByOpens x ≤ 𝓝 x := by
    rw [nhds_def]
    apply filter_iInf_lowerBound
    intro U
    apply filter_iInf_lowerBound
    intro hU V hV
    exact ⟨U, hU.2, hU.1, hV⟩
  have h₂ : 𝓝 x ≤ neighborhoodFilterByOpens x := by
    intro U ⟨V, hV, hx, hVU⟩
    rw [nhds_def]
    apply filter_iInf_le_component _ V
    exact filter_iInf_le_component
      (fun _ : x ∈ V ∧ IsOpen V => principal V) ⟨hx, hV⟩ hVU
  apply Filter.ext
  intro U
  exact ⟨fun h => h₂ h, fun h => h₁ h⟩

/-- Native neighborhood membership with a constructive existential witness. -/
theorem mem_nhds_iff_openNeighborhood (x : X) (U : Set X) :
    U ∈ 𝓝 x ↔ ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U := by
  rw [← neighborhoodFilterByOpens_eq_nhds]
  rfl

/-- Sequential convergence by open neighborhoods is native filter convergence. -/
theorem convergesByOpens_iff_tendsto (s : Nat → X) (x : X) :
    ConvergesByOpens s x ↔ Tendsto s atTop (𝓝 x) := by
  constructor
  · intro h U hU
    obtain ⟨V, hV, hx, hVU⟩ := (mem_nhds_iff_openNeighborhood x U).mp hU
    obtain ⟨N, hN⟩ := h V hV hx
    exact (mem_nat_atTop_iff (s ⁻¹' U)).mpr
      ⟨N, fun n hn => hVU (hN n hn)⟩
  · intro h U hU hx
    have hUn : U ∈ 𝓝 x :=
      (mem_nhds_iff_openNeighborhood x U).mpr ⟨U, hU, hx, fun _ hy => hy⟩
    exact (mem_nat_atTop_iff (s ⁻¹' U)).mp (h hUn)

/-- The existing sequential-closed predicate agrees with the native one. -/
theorem sequentiallyClosedByOpens_iff_isSeqClosed (S : Set X) :
    SequentiallyClosedByOpens S ↔ IsSeqClosed S := by
  constructor
  · intro h s x hs hx
    exact h s hs x ((convergesByOpens_iff_tendsto s x).mpr hx)
  · intro h s hs x hx
    exact h hs ((convergesByOpens_iff_tendsto s x).mp hx)

/-- The existing sequential-continuity predicate agrees with the native one. -/
theorem sequentiallyContinuousByOpens_iff_seqContinuous (f : X → Y) :
    SequentiallyContinuousByOpens f ↔ SeqContinuous f := by
  constructor
  · intro h s x hx
    exact (convergesByOpens_iff_tendsto (f ∘ s) (f x)).mp
      (h s x ((convergesByOpens_iff_tendsto s x).mpr hx))
  · intro h s x hx
    exact (convergesByOpens_iff_tendsto (f ∘ s) (f x)).mpr
      (h ((convergesByOpens_iff_tendsto s x).mp hx))

/-- Native continuity preserves native convergence, without EM or choice. -/
theorem tendsto_comp_of_continuous (f : X → Y) (hf : Continuous f)
    {s : Nat → X} {x : X} (hs : Tendsto s atTop (𝓝 x)) :
    Tendsto (f ∘ s) atTop (𝓝 (f x)) :=
  (convergesByOpens_iff_tendsto (f ∘ s) (f x)).mp
    (((convergesByOpens_iff_tendsto s x).mpr hs).map f hf)

/-- Continuous maps are natively sequentially continuous, directly. -/
theorem seqContinuous_of_continuous (f : X → Y) (hf : Continuous f) :
    SeqContinuous f := by
  intro s x hs
  exact tendsto_comp_of_continuous f hf hs

namespace EnumeratedNeighborhoodBasis

variable {x : X}

/-- Actual points in the decreasing local basis converge in native filters. -/
theorem tendsto_of_mem_decreasing (B : EnumeratedNeighborhoodBasis x)
    (s : Nat → X) (hs : ∀ n, s n ∈ B.decreasing n) :
    Tendsto s atTop (𝓝 x) :=
  (convergesByOpens_iff_tendsto s x).mp (B.converges_of_mem_decreasing s hs)

/-- Positive adherence is native sequential-closure membership with NatChoice
alone. No excluded-middle premise is needed in this positive formulation. -/
theorem adherent_iff_mem_seqClosure (B : EnumeratedNeighborhoodBasis x)
    (hcc : NatChoice.{u}) (S : Set X) :
    AdherentByOpens S x ↔ x ∈ seqClosure S := by
  constructor
  · intro h
    obtain ⟨s, hs, hx⟩ := B.exists_sequence_of_adherent hcc S h
    exact ⟨s, hs, (convergesByOpens_iff_tendsto s x).mp hx⟩
  · rintro ⟨s, hs, hx⟩
    exact adherentByOpens_of_converges S s x hs
      ((convergesByOpens_iff_tendsto s x).mpr hx)

/-- The native closure and native sequential closure agree at the supplied
first-countable point, retaining EM and NatChoice as explicit hypotheses. -/
theorem mem_closure_iff_mem_seqClosure (B : EnumeratedNeighborhoodBasis x)
    (hem : ∀ P : Prop, P ∨ ¬P) (hcc : NatChoice.{u}) (S : Set X) :
    x ∈ closure S ↔ x ∈ seqClosure S :=
  (mem_closure_iff_adherentByOpens_of_excludedMiddle hem S x).trans
    (B.adherent_iff_mem_seqClosure hcc S)

/-- Native interior membership is the native eventual-membership sequence
criterion, with exactly the premises of the open-neighborhood proof. -/
theorem mem_interior_iff_tendsto_eventually_mem (B : EnumeratedNeighborhoodBasis x)
    (hem : ∀ P : Prop, P ∨ ¬P) (hcc : NatChoice.{u}) (S : Set X) :
    x ∈ interior S ↔ ∀ s : Nat → X, Tendsto s atTop (𝓝 x) →
      ∀ᶠ n in atTop, s n ∈ S := by
  constructor
  · intro hx s hs
    exact (mem_nat_atTop_iff (s ⁻¹' S)).mpr
      (eventually_mem_of_mem_interior hx s ((convergesByOpens_iff_tendsto s x).mpr hs))
  · intro h
    apply B.mem_interior_of_sequences_eventually_mem hem hcc S
    intro s hs
    exact (mem_nat_atTop_iff (s ⁻¹' S)).mp
      (h s ((convergesByOpens_iff_tendsto s x).mp hs))

end EnumeratedNeighborhoodBasis

/-- Equality of native sequential and ordinary closures under pointwise
first countability, with no simultaneous selection of local bases. -/
theorem seqClosure_eq_closure_of_firstCountableByOpens
    (hB : FirstCountableByOpens X) (hem : ∀ P : Prop, P ∨ ¬P)
    (hcc : NatChoice.{u}) (S : Set X) : seqClosure S = closure S := by
  apply Set.ext
  intro x
  obtain ⟨B⟩ := hB x
  exact (B.mem_closure_iff_mem_seqClosure hem hcc S).symm

/-- A native Fréchet-Urysohn conclusion; the selection principles remain
arguments of this theorem, never global axioms or instances. -/
theorem frechetUrysohnSpace_of_firstCountableByOpens
    (hB : FirstCountableByOpens X) (hem : ∀ P : Prop, P ∨ ¬P)
    (hcc : NatChoice.{u}) : FrechetUrysohnSpace X := by
  constructor
  intro S x hx
  exact (seqClosure_eq_closure_of_firstCountableByOpens hB hem hcc S).symm ▸ hx

/-- Native closedness and native sequential closedness agree under the
pointwise open-basis hypothesis and the displayed logical premises. -/
theorem isClosed_iff_isSeqClosed_of_firstCountableByOpens
    (hB : FirstCountableByOpens X) (hem : ∀ P : Prop, P ∨ ¬P)
    (hcc : NatChoice.{u}) (S : Set X) : IsClosed S ↔ IsSeqClosed S :=
  (isClosed_iff_sequentiallyClosed_of_firstCountableByOpens hB hem hcc S).trans
    (sequentiallyClosedByOpens_iff_isSeqClosed S)

/-- A native SequentialSpace conclusion with explicit premises. -/
theorem sequentialSpace_of_firstCountableByOpens
    (hB : FirstCountableByOpens X) (hem : ∀ P : Prop, P ∨ ¬P)
    (hcc : NatChoice.{u}) : SequentialSpace X :=
  ⟨fun S hS => (isClosed_iff_isSeqClosed_of_firstCountableByOpens hB hem hcc S).mpr hS⟩

/-- Native continuity is native sequential continuity for a pointwise
first-countable source. No hypothesis is placed on the target topology. -/
theorem continuous_iff_seqContinuous_of_firstCountableByOpens
    (hB : FirstCountableByOpens X) (hem : ∀ P : Prop, P ∨ ¬P)
    (hcc : NatChoice.{u}) (f : X → Y) : Continuous f ↔ SeqContinuous f :=
  (continuous_iff_sequentiallyContinuous_of_firstCountableByOpens hB hem hcc f).trans
    (sequentiallyContinuousByOpens_iff_seqContinuous f)

/-- Native openness is tested by native eventual membership of convergent
sequences, under the displayed pointwise countability and logical premises. -/
theorem isOpen_iff_tendsto_eventually_mem_of_firstCountableByOpens
    (hB : FirstCountableByOpens X) (hem : ∀ P : Prop, P ∨ ¬P)
    (hcc : NatChoice.{u}) (S : Set X) :
    IsOpen S ↔ ∀ x ∈ S, ∀ s : Nat → X, Tendsto s atTop (𝓝 x) →
      ∀ᶠ n in atTop, s n ∈ S := by
  constructor
  · intro hS x hx s hs
    exact (mem_nat_atTop_iff (s ⁻¹' S)).mpr
      ((convergesByOpens_iff_tendsto s x).mpr hs S hS hx)
  · intro h
    apply (isOpen_iff_sequences_eventually_mem_of_firstCountableByOpens hB hem hcc S).mpr
    intro x hx s hs
    exact (mem_nat_atTop_iff (s ⁻¹' S)).mp
      (h x hx s ((convergesByOpens_iff_tendsto s x).mp hs))

end Lee.Topology.ChoiceFree
end -- Close the original anonymous public section.
end LeeChoiceFreePart58

/-! Part 59: Lee.Topology.ChoiceFreeFilterContinuity
Source SHA256: 4e6dc8d3a7fc76b41307ec52fef33f55b167e1ddfd6375e7d907fcf9cb87eb12
-/
section LeeChoiceFreePart59




/-!
# Pointwise native continuity without choice

The direct native neighborhood-filter construction also handles arbitrary
source filters. In particular, native `ContinuousAt` agrees with the usual
open-neighborhood criterion, and native continuity is pointwise continuity.
None of these results needs excluded middle or a selection principle.
-/

@[expose] public section
set_option autoImplicit false

open scoped Topology

namespace Lee.Topology.ChoiceFree

open Set Filter

universe u v w z
variable {X : Type u} {Y : Type v} {Z : Type w} {I : Type z}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Native convergence from an arbitrary source filter is tested against
open neighborhoods; no countability or choice hypothesis is involved. -/
theorem tendsto_nhds_iff_openNeighborhoods (f : I → X) (F : Filter I) (x : X) :
    Tendsto f F (𝓝 x) ↔
      ∀ U : Set X, IsOpen U → x ∈ U → f ⁻¹' U ∈ F := by
  constructor
  · intro h U hU hx
    exact h ((mem_nhds_iff_openNeighborhood x U).mpr
      ⟨U, hU, hx, fun _ hy => hy⟩)
  · intro h U hU
    obtain ⟨V, hV, hx, hVU⟩ := (mem_nhds_iff_openNeighborhood x U).mp hU
    exact F.sets_of_superset (h V hV hx) (fun _ hy => hVU hy)

/-- Native continuity at a point is the usual open-neighborhood criterion. -/
theorem continuousAt_iff_openNeighborhoods (f : X → Y) (x : X) :
    ContinuousAt f x ↔ ∀ V : Set Y, IsOpen V → f x ∈ V →
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ f ⁻¹' V := by
  constructor
  · intro h V hV hx
    exact (mem_nhds_iff_openNeighborhood x (f ⁻¹' V)).mp
      ((tendsto_nhds_iff_openNeighborhoods f (𝓝 x) (f x)).mp h V hV hx)
  · intro h
    apply (tendsto_nhds_iff_openNeighborhoods f (𝓝 x) (f x)).mpr
    intro V hV hx
    exact (mem_nhds_iff_openNeighborhood x (f ⁻¹' V)).mpr (h V hV hx)

/-- Native continuity is native pointwise continuity, constructively. Local
open witnesses are used in Prop and are never selected as a global family. -/
theorem continuous_iff_forall_continuousAt (f : X → Y) :
    Continuous f ↔ ∀ x, ContinuousAt f x := by
  constructor
  · intro h x
    apply (continuousAt_iff_openNeighborhoods f x).mpr
    intro V hV hx
    exact ⟨f ⁻¹' V, h.isOpen_preimage V hV, hx, fun _ hy => hy⟩
  · intro h
    constructor
    intro V hV
    apply isOpen_of_open_neighborhoods
    intro x hx
    exact (continuousAt_iff_openNeighborhoods f x).mp (h x) V hV hx

/-- Identity is natively continuous at every point without global instances. -/
theorem continuousAt_id_direct (x : X) : ContinuousAt (fun y : X => y) x := by
  apply (continuousAt_iff_openNeighborhoods (fun y : X => y) x).mpr
  intro U hU hx
  exact ⟨U, hU, hx, fun _ hy => hy⟩

/-- Constant maps are natively continuous at every specified point. -/
theorem continuousAt_const_direct (x : X) (y : Y) :
    ContinuousAt (fun _ : X => y) x := by
  apply (continuousAt_iff_openNeighborhoods (fun _ : X => y) x).mpr
  intro V _ hy
  exact ⟨univ, isOpen_univ, mem_univ x, fun _ _ => hy⟩

/-- Native pointwise continuity composes directly, using only two local
open-neighborhood witnesses. -/
theorem continuousAt_comp_direct (f : X → Y) (g : Y → Z) (x : X)
    (hf : ContinuousAt f x) (hg : ContinuousAt g (f x)) :
    ContinuousAt (g ∘ f) x := by
  apply (continuousAt_iff_openNeighborhoods (g ∘ f) x).mpr
  intro W hW hx
  obtain ⟨V, hV, hxV, hVW⟩ :=
    (continuousAt_iff_openNeighborhoods g (f x)).mp hg W hW hx
  obtain ⟨U, hU, hxU, hUV⟩ :=
    (continuousAt_iff_openNeighborhoods f x).mp hf V hV hxV
  exact ⟨U, hU, hxU, fun _ hy => hVW (hUV hy)⟩

/-- An arbitrary native filter limit is preserved by continuity at its
specified limit point. No sequence-specific assumption is needed. -/
theorem tendsto_comp_of_continuousAt (f : X → Y) (x : X)
    (hf : ContinuousAt f x) (s : I → X) (F : Filter I)
    (hs : Tendsto s F (𝓝 x)) : Tendsto (f ∘ s) F (𝓝 (f x)) := by
  intro U hU
  exact hs (hf hU)

end Lee.Topology.ChoiceFree
end -- Close the original anonymous public section.
end LeeChoiceFreePart59

/-! Part 60: Lee.Topology.ChoiceFreeFilterCountability
Source SHA256: ef4198a33acd4b0e7d84d632bd85519b13ab3e8d000b6190c53ffca6e6dd0a56
-/
section LeeChoiceFreePart60





/-!
# Native first-countability and open neighborhood bases

Native countable generation gives a countably indexed open neighborhood basis
without any choice principle: use finite lists of interiors of generators.
Explicit excluded middle turns that index into an enumerated local basis by
the previously proved code-fibre construction. In the converse direction the
range-countability input is retained, or supplied by actual equality decisions.
-/

@[expose] public section
set_option autoImplicit false

open scoped Topology

namespace Lee.Topology.ChoiceFree

open Set Filter
open Lee.Constructive.CountableChoiceBoundary

universe u v
variable {X : Type u} {Y : Type v}
variable [TopologicalSpace X] [TopologicalSpace Y]

/-- Generated filter membership has a finite-intersection witness. Taking
interiors shrinks that witness and requires no simultaneous selection. -/
theorem generateSets_exists_listInterior (S : Set (Set X))
    (U : Set X) (hU : Filter.GenerateSets S U) :
    ∃ l : List S, listIntersection (fun V : S => interior V.val) l ⊆ U := by
  induction hU with
  | basic hS =>
    refine ⟨[⟨_, hS⟩], ?_⟩
    intro y hy
    obtain ⟨V, ⟨_, hV⟩, hyV⟩ := hy.1
    exact hV hyV
  | univ => exact ⟨[], fun _ _ => mem_univ _⟩
  | superset _ hUV ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨l, fun _ hy => hUV (hl hy)⟩
  | inter _ _ ihU ihV =>
    obtain ⟨l, hl⟩ := ihU
    obtain ⟨k, hk⟩ := ihV
    refine ⟨l ++ k, ?_⟩
    rw [listIntersection_append]
    exact fun _ hy => ⟨hl hy.1, hk hy.2⟩

/-- A countable generating set for the native neighborhood filter gives a
countably indexed open neighborhood basis. No EM or Countable Choice is used. -/
theorem hasCountableNeighborhoodBasis_of_isCountablyGenerated (x : X)
    (h : (𝓝 x).IsCountablyGenerated) : HasCountableNeighborhoodBasis.{u,u} x := by
  obtain ⟨S, hS, hEq⟩ := h.out
  let : Countable S := hS
  let : Countable (List S) := Lee.Constructive.CountableCoding.countable_list
  have hxInterior : ∀ V : S, x ∈ interior V.val := by
    intro V
    have hV : V.val ∈ 𝓝 x := by
      rw [hEq]
      exact Filter.GenerateSets.basic V.property
    obtain ⟨W, hW, hxW, hWV⟩ := (mem_nhds_iff_openNeighborhood x V.val).mp hV
    exact ⟨W, ⟨hW, hWV⟩, hxW⟩
  refine ⟨List S, listIntersection (fun V : S => interior V.val),
    inferInstance, ?_, ?_⟩
  · intro l
    constructor
    · exact isOpen_listIntersection _ (fun _ => isOpen_interior) l
    · induction l with
      | nil => exact mem_univ x
      | cons V l ih => exact ⟨hxInterior V, ih⟩
  · intro U hU hx
    have hUn : U ∈ 𝓝 x :=
      (mem_nhds_iff_openNeighborhood x U).mpr ⟨U, hU, hx, fun _ hy => hy⟩
    rw [hEq] at hUn
    exact generateSets_exists_listInterior S U hUn

/-- Native countable generation supplies existence of an actual enumerated
open local basis under explicit EM, without Countable Choice. -/
theorem nonempty_enumeratedNeighborhoodBasis_of_isCountablyGenerated
    (hem : ∀ P : Prop, P ∨ ¬P) (x : X) (h : (𝓝 x).IsCountablyGenerated) :
    Nonempty (EnumeratedNeighborhoodBasis x) :=
  nonempty_enumeratedNeighborhoodBasis_of_countable hem x
    (hasCountableNeighborhoodBasis_of_isCountablyGenerated x h)

/-- Native first countability supplies pointwise enumerated open bases.
Only explicit EM is used; local bases are not chosen simultaneously. -/
theorem firstCountableByOpens_of_firstCountableTopology
    (hem : ∀ P : Prop, P ∨ ¬P) (h : FirstCountableTopology X) :
    FirstCountableByOpens X :=
  fun x => nonempty_enumeratedNeighborhoodBasis_of_isCountablyGenerated hem x
    (h.nhds_generated_countable x)

namespace EnumeratedNeighborhoodBasis

variable {x : X}

/-- A supplied open local basis is a native Filter.HasBasis directly. -/
theorem hasBasis_nhds (B : EnumeratedNeighborhoodBasis x) :
    (𝓝 x).HasBasis (fun _ : Nat => True) B.sets := by
  constructor
  intro U
  constructor
  · intro hU
    obtain ⟨V, hV, hxV, hVU⟩ := (mem_nhds_iff_openNeighborhood x U).mp hU
    obtain ⟨n, hn⟩ := B.exists_subset V hV hxV
    exact ⟨n, trivial, fun _ hy => hVU (hn hy)⟩
  · rintro ⟨n, _, hn⟩
    exact (mem_nhds_iff_openNeighborhood x U).mpr
      ⟨B.sets n, B.isOpen n, B.mem n, hn⟩

/-- The native neighborhood filter is generated by the range of the supplied
local basis. No countability claim about that range is needed for this identity. -/
theorem nhds_eq_generate_range (B : EnumeratedNeighborhoodBasis x) :
    𝓝 x = Filter.generate (Set.range B.sets) := by
  apply Filter.ext
  intro U
  constructor
  · intro hU
    obtain ⟨n, _, hn⟩ := (B.hasBasis_nhds.mem_iff' U).mp hU
    exact Filter.GenerateSets.superset (Filter.GenerateSets.basic ⟨n, rfl⟩) hn
  · intro hU
    change Filter.GenerateSets (Set.range B.sets) U at hU
    induction hU with
    | basic hS =>
      obtain ⟨n, rfl⟩ := hS
      exact (mem_nhds_iff_openNeighborhood x (B.sets n)).mpr
        ⟨B.sets n, B.isOpen n, B.mem n, fun _ hy => hy⟩
    | univ => exact (𝓝 x).univ_sets
    | superset _ hUV ih => exact (𝓝 x).sets_of_superset ih hUV
    | inter _ _ ihU ihV => exact (𝓝 x).inter_sets ihU ihV

/-- Native countable generation when the range is supplied as countable. -/
theorem isCountablyGenerated_of_countableRange (B : EnumeratedNeighborhoodBasis x)
    (hB : (Set.range B.sets).Countable) : (𝓝 x).IsCountablyGenerated :=
  ⟨⟨Set.range B.sets, hB, B.nhds_eq_generate_range⟩⟩

/-- Actual equality comparisons make the local-basis range searchable. -/
theorem isCountablyGenerated_of_decidableComparison (B : EnumeratedNeighborhoodBasis x)
    (dec : ∀ n U, Decidable (B.sets n = U)) : (𝓝 x).IsCountablyGenerated :=
  B.isCountablyGenerated_of_countableRange
    (Lee.Constructive.CountableImage.countable_nat_range B.sets dec)

/-- A supplied decidable equality of sets is sufficient comparison data. -/
theorem isCountablyGenerated_of_decidableEq [DecidableEq (Set X)]
    (B : EnumeratedNeighborhoodBasis x) : (𝓝 x).IsCountablyGenerated :=
  B.isCountablyGenerated_of_decidableComparison (fun _ _ => inferInstance)

end EnumeratedNeighborhoodBasis

/-- Pointwise local bases with pointwise range countability give native first
countability. The witnesses are eliminated point by point inside Prop. -/
theorem firstCountableTopology_of_countableLocalBases
    (h : ∀ x : X, ∃ B : EnumeratedNeighborhoodBasis x, (Set.range B.sets).Countable) :
    FirstCountableTopology X := by
  constructor
  intro x
  obtain ⟨B, hB⟩ := h x
  exact B.isCountablyGenerated_of_countableRange hB

/-- A native first-countability conclusion with actual set-comparison data. -/
theorem firstCountableTopology_of_firstCountableByOpens [DecidableEq (Set X)]
    (h : FirstCountableByOpens X) : FirstCountableTopology X := by
  constructor
  intro x
  obtain ⟨B⟩ := h x
  exact B.isCountablyGenerated_of_decidableEq

/-- Equivalence of the native and pointwise open-basis formulations under the
displayed EM and set-decision data; Countable Choice is not used. -/
theorem firstCountableTopology_iff_firstCountableByOpens [DecidableEq (Set X)]
    (hem : ∀ P : Prop, P ∨ ¬P) :
    FirstCountableTopology X ↔ FirstCountableByOpens X :=
  ⟨firstCountableByOpens_of_firstCountableTopology hem,
    firstCountableTopology_of_firstCountableByOpens⟩

/-- The native closure sequence theorem at a point with a countably generated
native neighborhood filter. The remaining selection step is explicit NatChoice. -/
theorem mem_closure_iff_mem_seqClosure_of_isCountablyGenerated
    (hem : ∀ P : Prop, P ∨ ¬P) (hcc : NatChoice.{u})
    (x : X) (h : (𝓝 x).IsCountablyGenerated) (S : Set X) :
    x ∈ closure S ↔ x ∈ seqClosure S := by
  obtain ⟨B⟩ := nonempty_enumeratedNeighborhoodBasis_of_isCountablyGenerated hem x h
  exact B.mem_closure_iff_mem_seqClosure hem hcc S

/-- Native first-countability implies native Fréchet-Urysohn under the stated
EM and Countable Choice premises, without choosing local bases globally. -/
theorem frechetUrysohnSpace_of_firstCountableTopology
    (h : FirstCountableTopology X) (hem : ∀ P : Prop, P ∨ ¬P)
    (hcc : NatChoice.{u}) : FrechetUrysohnSpace X :=
  frechetUrysohnSpace_of_firstCountableByOpens
    (firstCountableByOpens_of_firstCountableTopology hem h) hem hcc

/-- Native first-countability implies native sequentiality with explicit
logical premises. No new instance is installed. -/
theorem sequentialSpace_of_firstCountableTopology
    (h : FirstCountableTopology X) (hem : ∀ P : Prop, P ∨ ¬P)
    (hcc : NatChoice.{u}) : SequentialSpace X :=
  sequentialSpace_of_firstCountableByOpens
    (firstCountableByOpens_of_firstCountableTopology hem h) hem hcc

/-- Native continuous/sequentially-continuous equivalence for a natively
first-countable source and an arbitrary target, with EM and NatChoice visible. -/
theorem continuous_iff_seqContinuous_of_firstCountableTopology
    (h : FirstCountableTopology X) (hem : ∀ P : Prop, P ∨ ¬P)
    (hcc : NatChoice.{u}) (f : X → Y) : Continuous f ↔ SeqContinuous f :=
  continuous_iff_seqContinuous_of_firstCountableByOpens
    (firstCountableByOpens_of_firstCountableTopology hem h) hem hcc f

end Lee.Topology.ChoiceFree
end -- Close the original anonymous public section.
end LeeChoiceFreePart60

/-! Part 61: Lee.LinearAlgebra.ChoiceFreeInteriorCovectors
Source SHA256: 4e3b581b08f92fac5723056bcae5bfd6ab9bdf1ce5716088dd92c3de1e81f7e1
-/
section LeeChoiceFreePart61





/-!
# Contraction of an actual iterated covector wedge

The omission formula is proved for the recursively constructed exterior product.
Deleting a covector uses the explicit order-preserving map `Fin.succAbove`;
the sum is over the actual list `List.finRange`. No vector-space basis,
decomposable spanning assertion, excluded middle, or choice premise is used.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Exterior

/-- Delete exactly one entry from an ordered finite family. -/
def omitEntry {A : Type*} {n : Nat} (f : Fin (n + 1) → A)
    (i : Fin (n + 1)) : Fin n → A := fun j => f (i.succAbove j)

theorem omitEntry_apply {A : Type*} {n : Nat} (f : Fin (n + 1) → A)
    (i : Fin (n + 1)) (j : Fin n) : omitEntry f i j = f (i.succAbove j) := rfl

theorem omitEntry_last {A : Type*} {n : Nat} (f : Fin (n + 1) → A) :
    omitEntry f (Fin.last n) = fun j => f j.castSucc := by
  funext j
  exact congrArg f (Fin.succAbove_last_apply j)

theorem omitEntry_castSucc {A : Type*} {n : Nat} (f : Fin (n + 2) → A)
    (i : Fin (n + 1)) (j : Fin n) :
    omitEntry f i.castSucc j.castSucc =
      omitEntry (fun k : Fin (n + 1) => f k.castSucc) i j := by
  exact congrArg f Fin.castSucc_succAbove_castSucc

theorem omitEntry_castSucc_last {A : Type*} {n : Nat} (f : Fin (n + 2) → A)
    (i : Fin (n + 1)) :
    omitEntry f i.castSucc (Fin.last n) = f (Fin.last (n + 1)) := by
  exact congrArg f (Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i))

variable {R V : Type*} [Field R] [AddCommGroup V] [Module R V]

/-- Insertion into a degree-one form is its value as a scalar zero-form. -/
theorem interior_ofCovector (x : V) (f : V →ₗ[R] R) :
    interior x (ofCovector f) = scalar (f x) := by
  apply AlternatingMap.ext
  intro v
  rfl

variable [CharZero R]

theorem wedgeCovectors_one (f : Fin 1 → V →ₗ[R] R) :
    wedgeCovectors 1 f = ofCovector (f 0) := by
  exact wedge_one_left (ofCovector (f 0))

/-- Exterior multiplication commutes with an explicitly supplied finite list sum. -/
theorem wedge_list_sum_left {m n : Nat} (l : List (V [⋀^Fin m]→ₗ[R] R))
    (b : V [⋀^Fin n]→ₗ[R] R) :
    wedge l.sum b = (l.map fun a => wedge a b).sum := by
  induction l with
  | nil => exact wedge_zero_left b
  | cons a l ih =>
    rw [List.sum_cons, wedge_add_left, List.map_cons, List.sum_cons, ih]

/-- Deleting an earlier entry preserves the last factor of an iterated wedge. -/
theorem wedgeCovectors_omit_castSucc {n : Nat} (f : Fin (n + 2) → V →ₗ[R] R)
    (i : Fin (n + 1)) :
    wedgeCovectors (n + 1) (omitEntry f i.castSucc) =
      wedge (wedgeCovectors n (omitEntry (fun j => f j.castSucc) i))
        (ofCovector (f (Fin.last (n + 1)))) := by
  rw [wedgeCovectors_succ, omitEntry_castSucc_last]
  congr 1
  apply congrArg (wedgeCovectors n)
  funext j
  exact omitEntry_castSucc f i j

/-- The finite omission sum for a family of covectors. -/
def covectorContractionSum {n : Nat} (x : V) (f : Fin (n + 1) → V →ₗ[R] R) :
    V [⋀^Fin n]→ₗ[R] R :=
  ((List.finRange (n + 1)).map fun i =>
    ((-1 : R) ^ i.val * f i x) • wedgeCovectors n (omitEntry f i)).sum

theorem covectorContractionSum_one (x : V) (f : Fin 1 → V →ₗ[R] R) :
    covectorContractionSum x f = scalar (f 0 x) := by
  unfold covectorContractionSum
  rw [List.finRange_succ, List.finRange_zero]
  simp only [List.map_nil, List.map_cons, List.sum_cons, List.sum_nil,
    add_zero, Fin.val_zero, pow_zero, one_mul, wedgeCovectors_zero]
  exact (scalar_smul (f 0 x) 1).symm.trans (congrArg scalar (mul_one (f 0 x)))

theorem covectorContractionSum_succ {n : Nat} (x : V)
    (f : Fin (n + 2) → V →ₗ[R] R) :
    covectorContractionSum x f =
      wedge (covectorContractionSum x (fun j : Fin (n + 1) => f j.castSucc))
        (ofCovector (f (Fin.last (n + 1)))) +
      ((-1 : R) ^ (n + 1) * f (Fin.last (n + 1)) x) •
        wedgeCovectors (n + 1) (fun j => f j.castSucc) := by
  unfold covectorContractionSum
  rw [List.finRange_succ_last, List.map_append, List.map_map, List.sum_append,
    List.map_singleton, List.sum_singleton, omitEntry_last, wedge_list_sum_left,
    List.map_map]
  apply congrArg (fun a => a +
    ((-1 : R) ^ (n + 1) * f (Fin.last (n + 1)) x) •
      wedgeCovectors (n + 1) (fun j => f j.castSucc))
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  change ((-1 : R) ^ i.val * f i.castSucc x) •
      wedgeCovectors (n + 1) (omitEntry f i.castSucc) =
    wedge (((-1 : R) ^ i.val * f i.castSucc x) •
      wedgeCovectors n (omitEntry (fun j => f j.castSucc) i))
      (ofCovector (f (Fin.last (n + 1))))
  rw [wedge_smul_left, wedgeCovectors_omit_castSucc]

/-- Lee's finite omission formula, proved for the actual iterated exterior product. -/
theorem interior_wedgeCovectors (n : Nat) (x : V)
    (f : Fin (n + 1) → V →ₗ[R] R) :
    interior x (wedgeCovectors (n + 1) f) = covectorContractionSum x f := by
  induction n with
  | zero =>
    rw [wedgeCovectors_one, interior_ofCovector, covectorContractionSum_one]
  | succ n ih =>
    rw [wedgeCovectors_succ, covectorContractionSum_succ]
    have h := interior_wedge (m := n) (n := 0) x
      (wedgeCovectors (n + 1) (fun j => f j.castSucc))
      (ofCovector (f (Fin.last (n + 1))))
    change interior x (wedge (wedgeCovectors (n + 1) (fun j => f j.castSucc))
      (ofCovector (f (Fin.last (n + 1))))) = _ at h
    rw [interior_ofCovector, wedge_scalar_right, ih, smul_smul] at h
    exact h

/-- The expanded omission sum, with the deletion and finite summation visible. -/
theorem interior_wedgeCovectors_sum (n : Nat) (x : V)
    (f : Fin (n + 1) → V →ₗ[R] R) :
    interior x (wedgeCovectors (n + 1) f) =
      ((List.finRange (n + 1)).map fun i =>
        ((-1 : R) ^ i.val * f i x) •
          wedgeCovectors n (fun j => f (i.succAbove j))).sum :=
  interior_wedgeCovectors n x f

/- Evaluation commutes with the sum of an explicitly supplied list of forms. -/
omit [CharZero R] in
theorem alternating_list_sum_apply {n : Nat}
    (l : List (V [⋀^Fin n]→ₗ[R] R)) (v : Fin n → V) :
    l.sum v = (l.map fun a => a v).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons]
    change a v + l.sum v = a v + (l.map fun a => a v).sum
    rw [ih]

/-- Evaluation of the omitted-wedge formula on an arbitrary tuple. -/
theorem wedgeCovectors_cons_apply (n : Nat) (x : V)
    (f : Fin (n + 1) → V →ₗ[R] R) (v : Fin n → V) :
    wedgeCovectors (n + 1) f (Fin.cons x v) =
      ((List.finRange (n + 1)).map fun i =>
        ((-1 : R) ^ i.val * f i x) *
          wedgeCovectors n (fun j => f (i.succAbove j)) v).sum := by
  have h := congrArg (fun a : V [⋀^Fin n]→ₗ[R] R => a v)
    (interior_wedgeCovectors_sum n x f)
  rw [interior_apply, alternating_list_sum_apply, List.map_map] at h
  exact h

/-- The empty family is covered by the explicit degree-zero contraction convention. -/
theorem interior_wedgeCovectors_empty (x : V) (f : Fin 0 → V →ₗ[R] R) :
    interiorDegree 0 x (wedgeCovectors 0 f) = 0 := rfl

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart61

/-! Part 62: Lee.LinearAlgebra.ChoiceFreeInteriorCovectorsDeterminant
Source SHA256: 8ae31767f7882ae4643d49bec44a3cfa9e6c451296ee1d5edb0169a367ff1ad1
-/
section LeeChoiceFreePart62





/-!
# First-column and first-row Laplace expansion

The actual finite omission formula, evaluated on coordinate covectors, gives
Laplace expansion of the certified Leibniz determinant. The entries of every
minor are specified by the explicit finite deletion map `Fin.succAbove`.
Transpose invariance gives the corresponding first-row formula.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Exterior

variable {R : Type*} [Field R] [CharZero R]

/-- Laplace expansion along the first column, including the one-by-one case. -/
theorem signedDeterminant_expand_first_column {n : Nat}
    (A : Fin (n + 1) → Fin (n + 1) → R) :
    signedDeterminant A =
      ((List.finRange (n + 1)).map fun i =>
        ((-1 : R) ^ i.val * A i 0) *
          signedDeterminant (fun j k => A (i.succAbove j) k.succ)).sum := by
  have hc : (fun i j => (Fin.cons
      (α := fun _ : Fin (n + 1) => Fin (n + 1) → R)
      (fun k : Fin (n + 1) => A k 0)
      (fun l : Fin n => fun k => A k l.succ) j) i) = A := by
    funext i j
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    · rfl
  have h := wedgeCovectors_cons_apply n (fun i => A i 0)
    (coordinateCovector (R := R) (n + 1)) (fun j i => A i j.succ)
  simpa only [wedgeCovectors_eq_signedDeterminant, coordinateCovector_apply, hc]
    using h

/-- Laplace expansion along the first row, obtained from the column formula
and the already established transpose invariance. -/
theorem signedDeterminant_expand_first_row {n : Nat}
    (A : Fin (n + 1) → Fin (n + 1) → R) :
    signedDeterminant A =
      ((List.finRange (n + 1)).map fun j =>
        ((-1 : R) ^ j.val * A 0 j) *
          signedDeterminant (fun i k => A i.succ (j.succAbove k))).sum := by
  have h := signedDeterminant_expand_first_column (fun i j => A j i)
  rw [signedDeterminant_transpose A] at h
  refine h.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  exact congrArg (fun t : R => ((-1 : R) ^ j.val * A 0 j) * t)
    (signedDeterminant_transpose (fun i k => A i.succ (j.succAbove k)))

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart62

/-! Part 63: Lee.LinearAlgebra.ChoiceFreeIncreasingIndices
Source SHA256: 439c4d6c1a12da9bff1aaf2572a2a11a3f7d26c20b4f08efd5be31040af21276
-/
section LeeChoiceFreePart63




/-!
# Explicit increasing finite multi-indices

Increasing multi-indices are listed directly. Sorting is proved by finite
induction using a minimum position and actual permutations; no basis, finite
type enumeration, or inverse function is selected by choice.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.IncreasingIndices

open Function

/-- Strict increase, expressed using the concrete natural-number coordinates. -/
def Increasing {N k : Nat} (I : Fin k → Fin N) : Prop :=
  ∀ i j, i.val < j.val → (I i).val < (I j).val

def Index (N k : Nat) := {I : Fin k → Fin N // Increasing I}

theorem increasing_injective {N k : Nat} {I : Fin k → Fin N}
    (hI : Increasing I) : Injective I := by
  intro i j hij
  apply Fin.ext
  have he := congrArg Fin.val hij
  by_cases hlt : i.val < j.val
  · have := hI i j hlt
    omega
  · by_cases hgt : j.val < i.val
    · have := hI j i hgt
      omega
    · omega

theorem increasing_le {N k : Nat} {I : Fin k → Fin N}
    (hI : Increasing I) (i j : Fin k) (hij : i.val ≤ j.val) :
    (I i).val ≤ (I j).val := by
  by_cases he : i = j
  · subst j
    exact Nat.le_refl _
  · have hlt : i.val < j.val := by
      have hne : i.val ≠ j.val := fun h => he (Fin.ext h)
      omega
    exact Nat.le_of_lt (hI i j hlt)

theorem increasing_first_le {N k : Nat} {I : Fin (k + 1) → Fin N}
    (hI : Increasing I) (i : Fin (k + 1)) : (I 0).val ≤ (I i).val :=
  increasing_le hI 0 i (Nat.zero_le _)

theorem increasing_tail {N k : Nat} {I : Fin (k + 1) → Fin N}
    (hI : Increasing I) : Increasing (fun i : Fin k => I i.succ) := by
  intro i j hij
  exact hI i.succ j.succ (Nat.succ_lt_succ hij)

/-- A nonempty finite tuple has a minimum entry, proved using finite comparisons. -/
theorem exists_min_position {N : Nat} (k : Nat) (I : Fin (k + 1) → Fin N) :
    ∃ j, ∀ i, (I j).val ≤ (I i).val := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    intro i
    have hi : i = 0 := Fin.ext (by omega)
    subst i
    exact Nat.le_refl _
  | succ k ih =>
    obtain ⟨j, hj⟩ := ih (fun i => I i.castSucc)
    by_cases h : (I (Fin.last (k + 1))).val ≤ (I j.castSucc).val
    · refine ⟨Fin.last (k + 1), ?_⟩
      intro i
      cases i using Fin.lastCases with
      | last => exact Nat.le_refl _
      | cast i => exact Nat.le_trans h (hj i)
    · refine ⟨j.castSucc, ?_⟩
      intro i
      cases i using Fin.lastCases with
      | last => omega
      | cast i => exact hj i

/-- Every injective finite tuple can be put in increasing order by an actual permutation. -/
theorem exists_increasing_reindex {N k : Nat} (I : Fin k → Fin N)
    (hI : Injective I) : ∃ σ : Equiv.Perm (Fin k), Increasing (I ∘ σ) := by
  induction k with
  | zero =>
    refine ⟨1, ?_⟩
    intro i
    exact Fin.elim0 i
  | succ k ih =>
    obtain ⟨j, hj⟩ := exists_min_position k I
    let τ : Equiv.Perm (Fin (k + 1)) := Permutations.swap 0 j
    let T : Fin k → Fin N := fun i => I (τ i.succ)
    have hT : Injective T := by
      intro i l hil
      exact Fin.succ_injective k (τ.injective (hI hil))
    obtain ⟨σ, hσ⟩ := ih T hT
    refine ⟨τ * Exterior.extendTail σ, ?_⟩
    intro i l hil
    cases i using Fin.cases with
    | zero =>
      cases l using Fin.cases with
      | zero => omega
      | succ l =>
        change (I (τ (Exterior.extendTail σ 0))).val <
          (I (τ (Exterior.extendTail σ l.succ))).val
        rw [Exterior.extendTail_zero, Exterior.extendTail_succ]
        have hτ : τ 0 = j := Permutations.swap_apply_left 0 j
        rw [hτ]
        have hle := hj (τ (σ l).succ)
        have hne : I j ≠ I (τ (σ l).succ) := by
          intro he
          have hz : (0 : Fin (k + 1)) = (σ l).succ :=
            τ.injective (hτ.trans (hI he))
          exact Fin.succ_ne_zero (σ l) hz.symm
        have hval : (I j).val ≠ (I (τ (σ l).succ)).val :=
          fun he => hne (Fin.ext he)
        omega
    | succ i =>
      cases l using Fin.cases with
      | zero =>
        have hbad : i.val + 1 < 0 := hil
        omega
      | succ l =>
        change (I (τ (Exterior.extendTail σ i.succ))).val <
          (I (τ (Exterior.extendTail σ l.succ))).val
        rw [Exterior.extendTail_succ, Exterior.extendTail_succ]
        exact hσ i l (Nat.lt_of_succ_lt_succ hil)

/-- Two increasing tuples with the same range have the same entries. -/
theorem increasing_eq_of_range {N k : Nat} {I J : Fin k → Fin N}
    (hI : Increasing I) (hJ : Increasing J)
    (hIJ : ∀ i, ∃ j, I i = J j) (hJI : ∀ j, ∃ i, J j = I i) : I = J := by
  induction k with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    obtain ⟨j, hj⟩ := hIJ 0
    obtain ⟨i, hi⟩ := hJI 0
    have hle := increasing_first_le hI i
    have hge := increasing_first_le hJ j
    rw [← hi] at hle
    rw [← hj] at hge
    have hfirst : I 0 = J 0 := Fin.ext (by omega)
    have htail : (fun i : Fin k => I i.succ) = (fun i : Fin k => J i.succ) := by
      apply ih (increasing_tail hI) (increasing_tail hJ)
      · intro i
        obtain ⟨j, hj⟩ := hIJ i.succ
        cases j using Fin.cases with
        | zero =>
          have hlt := hI 0 i.succ (Nat.zero_lt_succ i.val)
          have he : I i.succ = I 0 := hj.trans hfirst.symm
          rw [he] at hlt
          omega
        | succ j => exact ⟨j, hj⟩
      · intro j
        obtain ⟨i, hi⟩ := hJI j.succ
        cases i using Fin.cases with
        | zero =>
          have hlt := hJ 0 j.succ (Nat.zero_lt_succ j.val)
          have he : J j.succ = J 0 := hi.trans hfirst
          rw [he] at hlt
          omega
        | succ i => exact ⟨i, hi⟩
    funext i
    cases i using Fin.cases with
    | zero => exact hfirst
    | succ i => exact congrFun htail i

theorem increasing_eq_of_reindex {N k : Nat} {I J : Fin k → Fin N}
    (hI : Increasing I) (hJ : Increasing J) (σ : Equiv.Perm (Fin k))
    (h : ∀ i, I i = J (σ i)) : I = J := by
  apply increasing_eq_of_range hI hJ
  · intro i
    exact ⟨σ i, h i⟩
  · intro j
    exact ⟨σ.symm j, (congrArg J (σ.apply_symm_apply j)).symm.trans
      (h (σ.symm j)).symm⟩

/-- Direct finite enumeration of all functions between the concrete index types. -/
def tupleList (N : Nat) : (k : Nat) → List (Fin k → Fin N) :=
  Nat.rec [Fin.elim0] (fun _ l =>
    (List.finRange N).flatMap fun a => l.map (Fin.cons a))

@[simp] theorem tupleList_zero (N : Nat) : tupleList N 0 = [Fin.elim0] := rfl

theorem tupleList_succ (N k : Nat) : tupleList N (k + 1) =
    (List.finRange N).flatMap (fun a => (tupleList N k).map (Fin.cons a)) := rfl

theorem mem_tupleList {N k : Nat} (I : Fin k → Fin N) : I ∈ tupleList N k := by
  induction k with
  | zero =>
    apply List.mem_singleton.mpr
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    apply List.mem_flatMap.mpr
    refine ⟨I 0, List.mem_finRange _, List.mem_map.mpr ?_⟩
    refine ⟨fun i => I i.succ, ih _, ?_⟩
    funext i
    cases i using Fin.cases <;> rfl

theorem nodup_tupleList (N k : Nat) : (tupleList N k).Nodup := by
  induction k with
  | zero => exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | succ k ih =>
    rw [tupleList_succ, List.nodup_flatMap, List.pairwise_iff_getElem]
    constructor
    · intro a _
      apply ih.map
      intro f g hfg
      funext i
      exact congrFun hfg i.succ
    · intro i j hi hj hij f hfi hfj
      obtain ⟨g, _, hgf⟩ := List.mem_map.mp hfi
      obtain ⟨h, _, hhf⟩ := List.mem_map.mp hfj
      have he := congrFun (hgf.trans hhf.symm) 0
      have hsame : i = j := (Lee.ChoiceFree.Permutations.finRangeDistinct N).getElem_inj_iff.mp he
      exact (Nat.ne_of_lt hij) hsame

instance increasingDecidable {N k : Nat} (I : Fin k → Fin N) : Decidable (Increasing I) :=
  inferInstanceAs (Decidable (∀ i j : Fin k, i.val < j.val → (I i).val < (I j).val))

/-- The complete repetition-free list of increasing multi-indices. -/
def indexList (N k : Nat) : List (Index N k) :=
  (tupleList N k).filterMap fun I => if h : Increasing I then some ⟨I, h⟩ else none

theorem mem_indexList {N k : Nat} (I : Index N k) : I ∈ indexList N k := by
  apply List.mem_filterMap.mpr
  refine ⟨I.val, mem_tupleList I.val, ?_⟩
  rw [dif_pos I.property]
  exact congrArg some (Subtype.ext rfl)

theorem nodup_indexList (N k : Nat) : (indexList N k).Nodup := by
  apply (nodup_tupleList N k).filterMap
  intro I J a hI hJ
  by_cases hi : Increasing I
  · rw [dif_pos hi] at hI
    by_cases hj : Increasing J
    · rw [dif_pos hj] at hJ
      have he : (⟨I, hi⟩ : Index N k) = ⟨J, hj⟩ :=
        Option.some.inj ((Option.mem_def.mp hI).trans (Option.mem_def.mp hJ).symm)
      exact congrArg Subtype.val he
    · rw [dif_neg hj] at hJ
      exact False.elim (Option.not_mem_none a hJ)
  · rw [dif_neg hi] at hI
    exact False.elim (Option.not_mem_none a hI)

end Lee.ChoiceFree.IncreasingIndices
end -- Close the original anonymous public section.
end LeeChoiceFreePart63

/-! Part 64: Lee.LinearAlgebra.ChoiceFreeExteriorBasis
Source SHA256: 346918a2a09a6aaff64f8a82dab1fad26e2f5f6cc23d76879146badfd734bd08
-/
section LeeChoiceFreePart64





/-!
# The full exterior coordinate basis from supplied coordinates

Evaluation on increasing coordinate tuples and a finite sum of coordinate
multicovectors are actual inverse linear maps. The coefficient index is an
explicitly enumerated increasing multi-index, not a basis selected by choice.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.ExteriorBasis

open Function
open IncreasingIndices
open Exterior

variable {R V W : Type*} [Field R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Increasing coordinate tuples determine an alternating map, in every characteristic. -/
theorem alternating_ext_increasing {N k : Nat} (E : V ≃ₗ[R] (Fin N → R))
    (a b : V [⋀^Fin k]→ₗ[R] W)
    (h : ∀ I : Index N k,
      a (fun i => FiniteCoordinates.basisVector E (I.val i)) =
      b (fun i => FiniteCoordinates.basisVector E (I.val i))) : a = b := by
  apply FiniteCoordinates.alternating_ext E a b
  intro J
  let : Decidable (∃ i j : Fin k, i ≠ j ∧ J i = J j) := inferInstance
  by_cases hd : ∃ i j : Fin k, i ≠ j ∧ J i = J j
  · obtain ⟨i, j, hij, he⟩ := hd
    exact (a.map_eq_zero_of_eq' (fun l => FiniteCoordinates.basisVector E (J l))
      i j (congrArg (FiniteCoordinates.basisVector E) he) hij).trans
      (b.map_eq_zero_of_eq' (fun l => FiniteCoordinates.basisVector E (J l))
        i j (congrArg (FiniteCoordinates.basisVector E) he) hij).symm
  · have hJ : Injective J := by
      intro i j he
      by_cases hij : i = j
      · exact hij
      · exact False.elim (hd ⟨i, j, hij, he⟩)
    obtain ⟨σ, hσ⟩ := exists_increasing_reindex J hJ
    have he := h ⟨J ∘ σ, hσ⟩
    have ha := Alternation.map_perm_of_isAlternating a.toMultilinearMap
      a.map_eq_zero_of_eq' σ (fun i => FiniteCoordinates.basisVector E (J i))
    have hb := Alternation.map_perm_of_isAlternating b.toMultilinearMap
      b.map_eq_zero_of_eq' σ (fun i => FiniteCoordinates.basisVector E (J i))
    change a.toMultilinearMap ((fun i => FiniteCoordinates.basisVector E (J i)) ∘ σ) =
      b.toMultilinearMap ((fun i => FiniteCoordinates.basisVector E (J i)) ∘ σ) at he
    rw [ha, hb] at he
    have hs := congrArg (fun w : W => PermutationSign.sign (R := R) σ • w) he
    simp only [smul_smul, PermutationSign.sign_square, one_smul] at hs
    exact hs

theorem alternating_eq_zero_increasing {N k : Nat} (E : V ≃ₗ[R] (Fin N → R))
    (a : V [⋀^Fin k]→ₗ[R] W)
    (h : ∀ I : Index N k,
      a (fun i => FiniteCoordinates.basisVector E (I.val i)) = 0) : a = 0 :=
  alternating_ext_increasing E a 0 h

/-- Distinct increasing row and column selections have zero Kronecker determinant. -/
theorem signedDeterminant_kronecker_other {N k : Nat} (I J : Fin k → Fin N)
    (hI : Increasing I) (hJ : Increasing J) (hIJ : I ≠ J) :
    signedDeterminant (fun i j => if J j = I i then (1 : R) else 0) = 0 := by
  change ((Permutations.finPermList k).map fun σ =>
    PermutationSign.sign (R := R) σ *
      finProduct (fun i => if J (σ i) = I i then (1 : R) else 0)).sum = 0
  apply list_sum_zero_of_values
  intro σ _
  have hex : ∃ i, I i ≠ J (σ i) := by
    rcases fin_functions_eq_or_exists_ne I (J ∘ σ) with he | hn
    · exact False.elim (hIJ (increasing_eq_of_reindex hI hJ σ (congrFun he)))
    · exact hn
  obtain ⟨i, hi⟩ := hex
  rw [finProduct_zero_of_eq_zero _ i (if_neg (Ne.symm hi)), mul_zero]

variable [CharZero R]

/-- The coordinate wedge indexed by an increasing multi-index. -/
def basisForm {N k : Nat} (E : V ≃ₗ[R] (Fin N → R)) (I : Index N k) :
    V [⋀^Fin k]→ₗ[R] R := coordinateMulticovector E.toLinearMap I.val

theorem basisForm_self {N k : Nat} (E : V ≃ₗ[R] (Fin N → R)) (I : Index N k) :
    basisForm E I (fun i => FiniteCoordinates.basisVector E (I.val i)) = 1 :=
  coordinateMulticovector_basis_self E I.val (increasing_injective I.property)

theorem basisForm_other {N k : Nat} (E : V ≃ₗ[R] (Fin N → R))
    (I J : Index N k) (hIJ : I ≠ J) :
    basisForm E I (fun i => FiniteCoordinates.basisVector E (J.val i)) = 0 := by
  rw [basisForm, coordinateMulticovector_basis_apply]
  exact signedDeterminant_kronecker_other I.val J.val I.property J.property
    (fun he => hIJ (Subtype.ext he))

/-- Evaluation at increasing coordinate tuples as an actual linear map. -/
def coefficients {N k : Nat} (E : V ≃ₗ[R] (Fin N → R)) :
    (V [⋀^Fin k]→ₗ[R] R) →ₗ[R] (Index N k → R) where
  toFun a I := a (fun i => FiniteCoordinates.basisVector E (I.val i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [CharZero R] in
@[simp] theorem coefficients_apply {N k : Nat} (E : V ≃ₗ[R] (Fin N → R))
    (a : V [⋀^Fin k]→ₗ[R] R) (I : Index N k) :
    coefficients E a I = a (fun i => FiniteCoordinates.basisVector E (I.val i)) := rfl

/-- The explicit finite expansion in the increasing coordinate wedges. -/
def synthesize {N k : Nat} (E : V ≃ₗ[R] (Fin N → R)) (c : Index N k → R) :
    V [⋀^Fin k]→ₗ[R] R :=
  ((indexList N k).map fun I => c I • basisForm E I).sum

omit [CharZero R] in
theorem alternating_list_sum_apply {k : Nat} (l : List (V [⋀^Fin k]→ₗ[R] R))
    (v : Fin k → V) : l.sum v = (l.map fun a => a v).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change a v + l.sum v = a v + (l.map fun b => b v).sum
    rw [ih]

theorem synthesize_apply {N k : Nat} (E : V ≃ₗ[R] (Fin N → R))
    (c : Index N k → R) (v : Fin k → V) :
    synthesize E c v = ((indexList N k).map fun I => c I * basisForm E I v).sum := by
  rw [synthesize, alternating_list_sum_apply, List.map_map]
  rfl

/-- Every prescribed coefficient is recovered exactly from the actual finite sum. -/
theorem synthesize_basis_apply {N k : Nat} (E : V ≃ₗ[R] (Fin N → R))
    (c : Index N k → R) (J : Index N k) :
    synthesize E c (fun j => FiniteCoordinates.basisVector E (J.val j)) = c J := by
  rw [synthesize_apply]
  rw [list_sum_single_no_decision (indexList N k) (nodup_indexList N k)
    J (mem_indexList J) _ (by
      intro I _ hIJ
      rw [basisForm_other E I J hIJ, mul_zero])]
  rw [basisForm_self, mul_one]

theorem coefficients_synthesize {N k : Nat} (E : V ≃ₗ[R] (Fin N → R))
    (c : Index N k → R) : coefficients E (synthesize E c) = c := by
  funext I
  exact synthesize_basis_apply E c I

/-- Every alternating form is its finite increasing-index coordinate expansion. -/
theorem synthesize_coefficients {N k : Nat} (E : V ≃ₗ[R] (Fin N → R))
    (a : V [⋀^Fin k]→ₗ[R] R) : synthesize E (coefficients E a) = a := by
  apply alternating_ext_increasing E
  intro I
  exact synthesize_basis_apply E (coefficients E a) I

/-- The complete coordinate description of alternating forms, including all finite degrees. -/
def coordinatesEquiv {N k : Nat} (E : V ≃ₗ[R] (Fin N → R)) :
    (V [⋀^Fin k]→ₗ[R] R) ≃ₗ[R] (Index N k → R) where
  toFun := coefficients E
  invFun := synthesize E
  left_inv := synthesize_coefficients E
  right_inv := coefficients_synthesize E
  map_add' := (coefficients E).map_add
  map_smul' := (coefficients E).map_smul

@[simp] theorem coordinatesEquiv_apply {N k : Nat} (E : V ≃ₗ[R] (Fin N → R))
    (a : V [⋀^Fin k]→ₗ[R] R) (I : Index N k) :
    coordinatesEquiv E a I = a (fun i => FiniteCoordinates.basisVector E (I.val i)) := rfl

@[simp] theorem coordinatesEquiv_symm_apply {N k : Nat} (E : V ≃ₗ[R] (Fin N → R))
    (c : Index N k → R) : (coordinatesEquiv E).symm c = synthesize E c := rfl

theorem coefficients_injective {N k : Nat} (E : V ≃ₗ[R] (Fin N → R)) :
    Injective (coefficients E : (V [⋀^Fin k]→ₗ[R] R) → Index N k → R) :=
  (coordinatesEquiv E).injective

theorem synthesize_injective {N k : Nat} (E : V ≃ₗ[R] (Fin N → R)) :
    Injective (synthesize E : (Index N k → R) → V [⋀^Fin k]→ₗ[R] R) :=
  (coordinatesEquiv E).symm.injective

/-- The finite coefficient family in a coordinate-wedge expansion is unique. -/
theorem synthesize_eq_iff {N k : Nat} (E : V ≃ₗ[R] (Fin N → R))
    (c : Index N k → R) (a : V [⋀^Fin k]→ₗ[R] R) :
    synthesize E c = a ↔ c = coefficients E a := by
  constructor
  · intro h
    rw [← coefficients_synthesize E c, h]
  · intro h
    rw [h, synthesize_coefficients]

theorem synthesize_eq_zero_iff {N k : Nat} (E : V ≃ₗ[R] (Fin N → R))
    (c : Index N k → R) : synthesize E c = 0 ↔ c = 0 :=
  synthesize_eq_iff E c 0

theorem synthesize_add {N k : Nat} (E : V ≃ₗ[R] (Fin N → R))
    (c d : Index N k → R) : synthesize E (c + d) = synthesize E c + synthesize E d :=
  (coordinatesEquiv E).symm.map_add c d

theorem synthesize_smul {N k : Nat} (E : V ≃ₗ[R] (Fin N → R))
    (r : R) (c : Index N k → R) : synthesize E (r • c) = r • synthesize E c :=
  (coordinatesEquiv E).symm.map_smul r c

/-- Reconstruction as the literal finite sum of the actual coordinate wedges. -/
theorem coordinate_wedge_expansion {N k : Nat} (E : V ≃ₗ[R] (Fin N → R))
    (a : V [⋀^Fin k]→ₗ[R] R) :
    a = ((indexList N k).map fun I =>
      a (fun i => FiniteCoordinates.basisVector E (I.val i)) •
        coordinateMulticovector E.toLinearMap I.val).sum :=
  (synthesize_coefficients E a).symm

end Lee.ChoiceFree.ExteriorBasis
end -- Close the original anonymous public section.
end LeeChoiceFreePart64

/-! Part 65: Lee.LinearAlgebra.ChoiceFreeIncreasingIndicesCount
Source SHA256: 70ce04b634773028a85a25b51698b542d9a6698d4db9b4cb66a4bd6b4224b731
-/
section LeeChoiceFreePart65






/-!
# The exact number of increasing coordinate indices

A second explicit enumeration splits increasing tuples according to whether
their first entry is zero. Its length satisfies Pascal's recurrence. Equality
of the lengths of complete repetition-free lists then identifies the length
of the original coordinate index list with the usual binomial coefficient.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.IncreasingIndices

open Function

def emptyIndex (N : Nat) : Index N 0 :=
  ⟨Fin.elim0, fun i => Fin.elim0 i⟩

/-- Increase every ambient coordinate by one. -/
def shiftIndex {N k : Nat} (I : Index N k) : Index (N + 1) k :=
  ⟨fun i => (I.val i).succ,
    fun i j h => Nat.succ_lt_succ (I.property i j h)⟩

/-- Prepend zero and increase the remaining coordinates by one. -/
def zeroConsIndex {N k : Nat} (I : Index N k) : Index (N + 1) (k + 1) :=
  ⟨Fin.cons (α := fun _ : Fin (k + 1) => Fin (N + 1)) 0
      (fun i => (I.val i).succ), by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        have hbad : 0 < 0 := hij
        omega
      | succ j => exact Nat.zero_lt_succ _
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        have hbad : i.val + 1 < 0 := hij
        omega
      | succ j =>
        exact Nat.succ_lt_succ (I.property i j (Nat.lt_of_succ_lt_succ hij))⟩

theorem shiftIndex_injective {N k : Nat} :
    Injective (shiftIndex : Index N k → Index (N + 1) k) := by
  intro I J h
  apply Subtype.ext
  funext i
  exact Fin.succ_injective N (congrFun (congrArg Subtype.val h) i)

theorem zeroConsIndex_injective {N k : Nat} :
    Injective (zeroConsIndex : Index N k → Index (N + 1) (k + 1)) := by
  intro I J h
  apply Subtype.ext
  funext i
  exact Fin.succ_injective N (congrFun (congrArg Subtype.val h) i.succ)

/-- Lower a tuple whose entries are all positive. -/
def lowerIndex {N k : Nat} (I : Index (N + 1) k)
    (hpos : ∀ i, 0 < (I.val i).val) : Index N k :=
  ⟨fun i => ⟨(I.val i).val - 1, by
      have hb := (I.val i).isLt
      have hp := hpos i
      omega⟩, by
    intro i j hij
    have hi := hpos i
    have hj := hpos j
    have hlt := I.property i j hij
    change (I.val i).val - 1 < (I.val j).val - 1
    omega⟩

theorem shiftIndex_lowerIndex {N k : Nat} (I : Index (N + 1) k)
    (hpos : ∀ i, 0 < (I.val i).val) : shiftIndex (lowerIndex I hpos) = I := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  have hp := hpos i
  change (I.val i).val - 1 + 1 = (I.val i).val
  omega

/-- Every entry after the first is positive, so its tail can always be lowered. -/
def tailLowerIndex {N k : Nat} (I : Index (N + 1) (k + 1)) : Index N k :=
  lowerIndex ⟨fun i => I.val i.succ, increasing_tail I.property⟩ (by
    intro i
    have hlt := I.property 0 i.succ (Nat.zero_lt_succ i.val)
    change 0 < (I.val i.succ).val
    omega)

theorem zeroConsIndex_tailLowerIndex {N k : Nat} (I : Index (N + 1) (k + 1))
    (hzero : (I.val 0).val = 0) : zeroConsIndex (tailLowerIndex I) = I := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  cases i using Fin.cases with
  | zero => exact hzero.symm
  | succ i =>
    have hp := I.property 0 i.succ (Nat.zero_lt_succ i.val)
    change (I.val i.succ).val - 1 + 1 = (I.val i.succ).val
    omega

theorem positive_of_first_ne_zero {N k : Nat} (I : Index (N + 1) (k + 1))
    (hzero : (I.val 0).val ≠ 0) : ∀ i, 0 < (I.val i).val := by
  intro i
  have hle := increasing_first_le I.property i
  omega

/-- Pascal recursion as an actual list construction, using explicit recursors. -/
def recursiveIndexList : (N k : Nat) → List (Index N k) :=
  Nat.rec
    (Nat.rec [emptyIndex 0] (fun _ _ => []))
    (fun N prev => Nat.rec [emptyIndex (N + 1)] (fun k _ =>
      (prev k).map zeroConsIndex ++ (prev (k + 1)).map shiftIndex))

theorem recursiveIndexList_zero (N : Nat) :
    recursiveIndexList N 0 = [emptyIndex N] := by
  cases N <;> rfl

theorem recursiveIndexList_zero_succ (k : Nat) :
    recursiveIndexList 0 (k + 1) = [] := rfl

theorem recursiveIndexList_succ_succ (N k : Nat) :
    recursiveIndexList (N + 1) (k + 1) =
      (recursiveIndexList N k).map zeroConsIndex ++
        (recursiveIndexList N (k + 1)).map shiftIndex := rfl

/-- The recursive list contains every increasing index. -/
theorem mem_recursiveIndexList {N k : Nat} (I : Index N k) :
    I ∈ recursiveIndexList N k := by
  induction N generalizing k with
  | zero =>
    cases k with
    | zero =>
      rw [recursiveIndexList_zero]
      apply List.mem_singleton.mpr
      apply Subtype.ext
      funext i
      exact Fin.elim0 i
    | succ k => exact Fin.elim0 (I.val 0)
  | succ N ih =>
    cases k with
    | zero =>
      rw [recursiveIndexList_zero]
      apply List.mem_singleton.mpr
      apply Subtype.ext
      funext i
      exact Fin.elim0 i
    | succ k =>
      rw [recursiveIndexList_succ_succ]
      by_cases hzero : (I.val 0).val = 0
      · apply List.mem_append_left
        exact List.mem_map.mpr ⟨tailLowerIndex I, ih _, zeroConsIndex_tailLowerIndex I hzero⟩
      · apply List.mem_append_right
        let hp := positive_of_first_ne_zero I hzero
        exact List.mem_map.mpr ⟨lowerIndex I hp, ih _, shiftIndex_lowerIndex I hp⟩

/-- The two recursive branches are disjoint, and neither creates repetitions. -/
theorem nodup_recursiveIndexList (N k : Nat) : (recursiveIndexList N k).Nodup := by
  induction N generalizing k with
  | zero =>
    cases k with
    | zero => exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
    | succ k => exact List.nodup_nil
  | succ N ih =>
    cases k with
    | zero =>
      rw [recursiveIndexList_zero]
      exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
    | succ k =>
      rw [recursiveIndexList_succ_succ, List.nodup_append']
      refine ⟨(ih k).map zeroConsIndex_injective,
        (ih (k + 1)).map shiftIndex_injective, ?_⟩
      intro I hleft hright
      obtain ⟨J, _, hJ⟩ := List.mem_map.mp hleft
      obtain ⟨K, _, hK⟩ := List.mem_map.mp hright
      have h := congrArg (fun L : Index (N + 1) (k + 1) => (L.val 0).val)
        (hJ.trans hK.symm)
      change 0 = (K.val 0).val + 1 at h
      omega

/-- Pascal's recurrence computes the exact length of the recursive list. -/
theorem length_recursiveIndexList (N k : Nat) :
    (recursiveIndexList N k).length = N.choose k := by
  induction N generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => rfl
  | succ N ih =>
    cases k with
    | zero => rw [recursiveIndexList_zero, List.length_singleton, Nat.choose_zero_right]
    | succ k =>
      rw [recursiveIndexList_succ_succ, List.length_append, List.length_map,
        List.length_map, ih k, ih (k + 1), Nat.choose_succ_succ]

/-- The original coordinate index list has exactly the binomial number of entries. -/
theorem length_indexList (N k : Nat) : (indexList N k).length = N.choose k := by
  have hle := FiniteCoordinates.nodup_length_le_of_subset (nodup_indexList N k)
    (l₂ := recursiveIndexList N k) (fun I _ => mem_recursiveIndexList I)
  have hge := FiniteCoordinates.nodup_length_le_of_subset (nodup_recursiveIndexList N k)
    (l₂ := indexList N k) (fun I _ => mem_indexList I)
  exact (Nat.le_antisymm hle hge).trans (length_recursiveIndexList N k)

end Lee.ChoiceFree.IncreasingIndices
end -- Close the original anonymous public section.
end LeeChoiceFreePart65

/-! Part 66: Lee.LinearAlgebra.ChoiceFreeExteriorBasisValues
Source SHA256: 5e85a70aed0a90213bf7bfadf23ffb54cdd489b1a855428250daa6307ef288a9
-/
section LeeChoiceFreePart66




/-!
# Increasing coordinates for arbitrary module-valued alternating maps

The scalar coordinate wedges reconstruct alternating maps with values in any
module. Their coefficients are values in that module, so no coordinates or
basis on the target are supplied or selected. Evaluation and reconstruction
are actual inverse linear maps in every finite degree.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.ExteriorBasis

open Function
open IncreasingIndices
open Exterior

variable {R V W : Type*} [Field R] [CharZero R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Multiply a scalar coordinate wedge by a prescribed module value. -/
def basisFormWithValue {N k : Nat} (E : V ≃ₗ[R] (Fin N → R))
    (I : Index N k) (w : W) : V [⋀^Fin k]→ₗ[R] W where
  toFun v := basisForm E I v • w
  map_update_add' v i x y := by
    rw [(basisForm E I).map_update_add, add_smul]
  map_update_smul' v i c x := by
    rw [(basisForm E I).map_update_smul, smul_eq_mul, mul_smul]
  map_eq_zero_of_eq' v i j h hij := by
    exact (congrArg (fun c : R => c • w)
      ((basisForm E I).map_eq_zero_of_eq' v i j h hij)).trans (zero_smul R w)

@[simp] theorem basisFormWithValue_apply {N k : Nat} (E : V ≃ₗ[R] (Fin N → R))
    (I : Index N k) (w : W) (v : Fin k → V) :
    basisFormWithValue E I w v = basisForm E I v • w := rfl

theorem basisFormWithValue_self {N k : Nat} (E : V ≃ₗ[R] (Fin N → R))
    (I : Index N k) (w : W) :
    basisFormWithValue E I w (fun i => FiniteCoordinates.basisVector E (I.val i)) = w := by
  rw [basisFormWithValue_apply, basisForm_self, one_smul]

theorem basisFormWithValue_other {N k : Nat} (E : V ≃ₗ[R] (Fin N → R))
    (I J : Index N k) (hIJ : I ≠ J) (w : W) :
    basisFormWithValue E I w (fun i => FiniteCoordinates.basisVector E (J.val i)) = 0 := by
  rw [basisFormWithValue_apply, basisForm_other E I J hIJ, zero_smul]

/-- The module-valued coefficient family is actual evaluation on increasing tuples. -/
def coefficientsWithValues {N k : Nat} (E : V ≃ₗ[R] (Fin N → R)) :
    (V [⋀^Fin k]→ₗ[R] W) →ₗ[R] (Index N k → W) where
  toFun a I := a (fun i => FiniteCoordinates.basisVector E (I.val i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [CharZero R] in
@[simp] theorem coefficientsWithValues_apply {N k : Nat} (E : V ≃ₗ[R] (Fin N → R))
    (a : V [⋀^Fin k]→ₗ[R] W) (I : Index N k) :
    coefficientsWithValues E a I = a (fun i => FiniteCoordinates.basisVector E (I.val i)) := rfl

/-- Reconstruct a module-valued alternating map by the explicit finite sum. -/
def synthesizeWithValues {N k : Nat} (E : V ≃ₗ[R] (Fin N → R)) (c : Index N k → W) :
    V [⋀^Fin k]→ₗ[R] W :=
  ((indexList N k).map fun I => basisFormWithValue E I (c I)).sum

omit [CharZero R] in
theorem alternating_values_list_sum_apply {k : Nat}
    (l : List (V [⋀^Fin k]→ₗ[R] W)) (v : Fin k → V) :
    l.sum v = (l.map fun a => a v).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change a v + l.sum v = a v + (l.map fun b => b v).sum
    rw [ih]

theorem synthesizeWithValues_apply {N k : Nat} (E : V ≃ₗ[R] (Fin N → R))
    (c : Index N k → W) (v : Fin k → V) :
    synthesizeWithValues E c v =
      ((indexList N k).map fun I => basisForm E I v • c I).sum := by
  rw [synthesizeWithValues, alternating_values_list_sum_apply, List.map_map]
  rfl

theorem synthesizeWithValues_basis_apply {N k : Nat} (E : V ≃ₗ[R] (Fin N → R))
    (c : Index N k → W) (J : Index N k) :
    synthesizeWithValues E c (fun j => FiniteCoordinates.basisVector E (J.val j)) = c J := by
  rw [synthesizeWithValues_apply]
  rw [list_sum_single_no_decision (indexList N k) (nodup_indexList N k)
    J (mem_indexList J) _ (by
      intro I _ hIJ
      rw [basisForm_other E I J hIJ, zero_smul])]
  rw [basisForm_self, one_smul]

theorem coefficientsWithValues_synthesize {N k : Nat} (E : V ≃ₗ[R] (Fin N → R))
    (c : Index N k → W) : coefficientsWithValues E (synthesizeWithValues E c) = c := by
  funext I
  exact synthesizeWithValues_basis_apply E c I

theorem synthesizeWithValues_coefficients {N k : Nat} (E : V ≃ₗ[R] (Fin N → R))
    (a : V [⋀^Fin k]→ₗ[R] W) : synthesizeWithValues E (coefficientsWithValues E a) = a := by
  apply alternating_ext_increasing E
  intro I
  exact synthesizeWithValues_basis_apply E (coefficientsWithValues E a) I

/-- The full increasing-coordinate equivalence for arbitrary module values. -/
def coordinatesWithValuesEquiv {N k : Nat} (E : V ≃ₗ[R] (Fin N → R)) :
    (V [⋀^Fin k]→ₗ[R] W) ≃ₗ[R] (Index N k → W) where
  toFun := coefficientsWithValues E
  invFun := synthesizeWithValues E
  left_inv := synthesizeWithValues_coefficients E
  right_inv := coefficientsWithValues_synthesize E
  map_add' := (coefficientsWithValues E).map_add
  map_smul' := (coefficientsWithValues E).map_smul

@[simp] theorem coordinatesWithValuesEquiv_apply {N k : Nat} (E : V ≃ₗ[R] (Fin N → R))
    (a : V [⋀^Fin k]→ₗ[R] W) (I : Index N k) :
    coordinatesWithValuesEquiv E a I = a (fun i => FiniteCoordinates.basisVector E (I.val i)) := rfl

@[simp] theorem coordinatesWithValuesEquiv_symm_apply {N k : Nat}
    (E : V ≃ₗ[R] (Fin N → R)) (c : Index N k → W) :
    (coordinatesWithValuesEquiv E).symm c = synthesizeWithValues E c := rfl

theorem coefficientsWithValues_injective {N k : Nat} (E : V ≃ₗ[R] (Fin N → R)) :
    Injective (coefficientsWithValues E : (V [⋀^Fin k]→ₗ[R] W) → Index N k → W) :=
  (coordinatesWithValuesEquiv E).injective

theorem synthesizeWithValues_injective {N k : Nat} (E : V ≃ₗ[R] (Fin N → R)) :
    Injective (synthesizeWithValues E : (Index N k → W) → V [⋀^Fin k]→ₗ[R] W) :=
  (coordinatesWithValuesEquiv E).symm.injective

theorem synthesizeWithValues_eq_iff {N k : Nat} (E : V ≃ₗ[R] (Fin N → R))
    (c : Index N k → W) (a : V [⋀^Fin k]→ₗ[R] W) :
    synthesizeWithValues E c = a ↔ c = coefficientsWithValues E a := by
  constructor
  · intro h
    rw [← coefficientsWithValues_synthesize E c, h]
  · intro h
    rw [h, synthesizeWithValues_coefficients]

theorem synthesizeWithValues_eq_zero_iff {N k : Nat} (E : V ≃ₗ[R] (Fin N → R))
    (c : Index N k → W) : synthesizeWithValues E c = 0 ↔ c = 0 :=
  synthesizeWithValues_eq_iff E c 0

/-- Every module-valued alternating map has the literal finite coordinate expansion. -/
theorem coordinate_wedge_expansion_with_values {N k : Nat}
    (E : V ≃ₗ[R] (Fin N → R)) (a : V [⋀^Fin k]→ₗ[R] W) :
    a = ((indexList N k).map fun I =>
      basisFormWithValue E I (a (fun i => FiniteCoordinates.basisVector E (I.val i)))).sum :=
  (synthesizeWithValues_coefficients E a).symm

end Lee.ChoiceFree.ExteriorBasis
end -- Close the original anonymous public section.
end LeeChoiceFreePart66

/-! Part 67: Lee.LinearAlgebra.ChoiceFreeTopDegree
Source SHA256: e6044bf49d18b1b82ca5a65493f6d77bb225034bd3e41a6dd1075830865d9ae8
-/
section LeeChoiceFreePart67




/-!
# Top-degree alternating maps from actual finite coordinates

An injective finite self-map is extended to an actual permutation using only
finite witnesses. Consequently, a top-degree alternating map is determined by
its value on the ordered coordinate vectors. No characteristic-zero hypothesis,
choice principle, or selected native vector-space basis is needed.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Exterior

open Function

/-- Finite pigeonhole proves surjectivity constructively from injectivity. -/
theorem fin_self_surjective_of_injective {n : Nat} (f : Fin n → Fin n)
    (hf : Injective f) : Surjective f := by
  intro j
  let : Decidable (∃ i : Fin n, f i = j) := inferInstance
  by_cases hj : ∃ i, f i = j
  · exact hj
  · let g : Fin (n + 1) → Fin n := Fin.cons j f
    obtain ⟨i, k, hik, hg⟩ := FiniteCoordinates.duplicate_of_lt (Nat.lt_succ_self n) g
    cases i using Fin.cases with
    | zero =>
      cases k using Fin.cases with
      | zero => exact False.elim (hik rfl)
      | succ k =>
        have he : j = f k := hg
        exact False.elim (hj ⟨k, he.symm⟩)
    | succ i =>
      cases k using Fin.cases with
      | zero =>
        have he : f i = j := hg
        exact False.elim (hj ⟨i, he⟩)
      | succ k =>
        have he : f i = f k := hg
        exact False.elim (hik (congrArg Fin.succ (hf he)))

/-- An actual permutation witnessing a given injective finite self-map.
The inverse witnesses are assembled only over the finite index type. -/
theorem exists_permutation_of_fin_injective {n : Nat} (f : Fin n → Fin n)
    (hf : Injective f) : ∃ σ : Equiv.Perm (Fin n), ∀ i, σ i = f i := by
  obtain ⟨g, hg⟩ := Lee.Constructive.ChoiceBoundary.exists_fin_witnesses
    (fun _ : Fin n => Fin n) (fun j i => f i = j)
    (fin_self_surjective_of_injective f hf)
  refine ⟨{ toFun := f, invFun := g, left_inv := ?_, right_inv := hg }, fun _ => rfl⟩
  intro i
  exact hf (hg (f i))

variable {R V W : Type*} [Field R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- A top-degree alternating map is determined by one ordered frame value. -/
theorem topDegree_ext {n : Nat} (E : V ≃ₗ[R] (Fin n → R))
    (a b : V [⋀^Fin n]→ₗ[R] W)
    (h : a (FiniteCoordinates.basisVector E) = b (FiniteCoordinates.basisVector E)) :
    a = b := by
  apply FiniteCoordinates.alternating_ext E a b
  intro j
  let : Decidable (∃ i k : Fin n, i ≠ k ∧ j i = j k) := inferInstance
  by_cases hj : ∃ i k : Fin n, i ≠ k ∧ j i = j k
  · obtain ⟨i, k, hik, he⟩ := hj
    exact (a.map_eq_zero_of_eq' (fun l => FiniteCoordinates.basisVector E (j l)) i k
      (congrArg (FiniteCoordinates.basisVector E) he) hik).trans
      (b.map_eq_zero_of_eq' (fun l => FiniteCoordinates.basisVector E (j l)) i k
        (congrArg (FiniteCoordinates.basisVector E) he) hik).symm
  · have hinj : Injective j := by
      intro i k he
      by_cases hik : i = k
      · exact hik
      · exact False.elim (hj ⟨i, k, hik, he⟩)
    obtain ⟨σ, hσ⟩ := exists_permutation_of_fin_injective j hinj
    have hv : (fun i => FiniteCoordinates.basisVector E (j i)) =
        FiniteCoordinates.basisVector E ∘ σ := by
      funext i
      exact congrArg (FiniteCoordinates.basisVector E) (hσ i).symm
    rw [hv]
    calc
      a (FiniteCoordinates.basisVector E ∘ σ) =
          PermutationSign.sign (R := R) σ • a (FiniteCoordinates.basisVector E) :=
        Alternation.map_perm_of_isAlternating a.toMultilinearMap
          a.map_eq_zero_of_eq' σ (FiniteCoordinates.basisVector E)
      _ = PermutationSign.sign (R := R) σ • b (FiniteCoordinates.basisVector E) :=
        congrArg (fun w => PermutationSign.sign (R := R) σ • w) h
      _ = b (FiniteCoordinates.basisVector E ∘ σ) :=
        (Alternation.map_perm_of_isAlternating b.toMultilinearMap
          b.map_eq_zero_of_eq' σ (FiniteCoordinates.basisVector E)).symm

theorem topDegree_ext_iff {n : Nat} (E : V ≃ₗ[R] (Fin n → R))
    (a b : V [⋀^Fin n]→ₗ[R] W) :
    a = b ↔ a (FiniteCoordinates.basisVector E) = b (FiniteCoordinates.basisVector E) :=
  ⟨fun h => congrArg (fun c : V [⋀^Fin n]→ₗ[R] W => c (FiniteCoordinates.basisVector E)) h,
    topDegree_ext E a b⟩

theorem topDegree_eq_zero_iff {n : Nat} (E : V ≃ₗ[R] (Fin n → R))
    (a : V [⋀^Fin n]→ₗ[R] W) :
    a = 0 ↔ a (FiniteCoordinates.basisVector E) = 0 := topDegree_ext_iff E a 0

/-- The value at the ordered coordinate vectors, as an actual linear map. -/
def topDegreeCoefficient {n : Nat} (E : V ≃ₗ[R] (Fin n → R)) :
    (V [⋀^Fin n]→ₗ[R] W) →ₗ[R] W where
  toFun a := a (FiniteCoordinates.basisVector E)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem topDegreeCoefficient_apply {n : Nat} (E : V ≃ₗ[R] (Fin n → R))
    (a : V [⋀^Fin n]→ₗ[R] W) :
    topDegreeCoefficient E a = a (FiniteCoordinates.basisVector E) := rfl

theorem topDegreeCoefficient_injective {n : Nat} (E : V ≃ₗ[R] (Fin n → R)) :
    Injective (topDegreeCoefficient (W := W) E) := fun a b h => topDegree_ext E a b h

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart67

/-! Part 68: Lee.LinearAlgebra.ChoiceFreeTopDegreeVolume
Source SHA256: a7d2d561548711aae48b274d929fa860b16ec3f6400042f52e1be6bdc12cbadf
-/
section LeeChoiceFreePart68





/-!
# Coordinate volume and module-valued top-degree reconstruction

For actual finite coordinates, the determinant volume form supplies a linear
equivalence from top-degree alternating maps to their module of values.
The equivalence is constructed directly, including its inverse, and applies
in degree zero. The current determinant interface uses a characteristic-zero field.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Exterior

variable {R V W : Type*} [Field R] [CharZero R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- The volume form of the supplied ordered coordinate system. -/
def coordinateVolume {n : Nat} (E : V ≃ₗ[R] (Fin n → R)) :
    V [⋀^Fin n]→ₗ[R] R := coordinateMulticovector E.toLinearMap (fun i => i)

theorem coordinateVolume_apply {n : Nat} (E : V ≃ₗ[R] (Fin n → R))
    (v : Fin n → V) : coordinateVolume E v = signedDeterminant (fun i j => E (v j) i) :=
  coordinateMulticovector_apply E.toLinearMap (fun i => i) v

theorem coordinateVolume_basis {n : Nat} (E : V ≃ₗ[R] (Fin n → R)) :
    coordinateVolume E (FiniteCoordinates.basisVector E) = 1 :=
  coordinateMulticovector_basis_self E (fun i => i) (fun _ _ h => h)

theorem coordinateVolume_ne_zero {n : Nat} (E : V ≃ₗ[R] (Fin n → R)) :
    coordinateVolume E ≠ 0 := by
  intro h
  have he := coordinateVolume_basis E
  rw [h] at he
  exact zero_ne_one he

/-- Two actual finite coordinate systems on one vector space have the same size.
Nonzero coordinate volume and above-coordinate-degree vanishing prove this
without any native finite-dimensionality or dimension-selection interface. -/
theorem coordinateCount_eq {n m : Nat} (E : V ≃ₗ[R] (Fin n → R))
    (F : V ≃ₗ[R] (Fin m → R)) : n = m := by
  have hnm : ¬ n < m := by
    intro h
    exact coordinateVolume_ne_zero F
      (FiniteCoordinates.alternating_eq_zero_of_degree_gt E h (coordinateVolume F))
  have hmn : ¬ m < n := by
    intro h
    exact coordinateVolume_ne_zero E
      (FiniteCoordinates.alternating_eq_zero_of_degree_gt F h (coordinateVolume E))
  omega

/-- Multiply the scalar coordinate volume by a prescribed module value. -/
def topDegreeWithValue {n : Nat} (E : V ≃ₗ[R] (Fin n → R)) (w : W) :
    V [⋀^Fin n]→ₗ[R] W where
  toFun v := coordinateVolume E v • w
  map_update_add' v i x y := by
    rw [(coordinateVolume E).map_update_add, add_smul]
  map_update_smul' v i c x := by
    rw [(coordinateVolume E).map_update_smul, smul_eq_mul, mul_smul]
  map_eq_zero_of_eq' v i j h hij := by
    exact (congrArg (fun c : R => c • w)
      ((coordinateVolume E).map_eq_zero_of_eq' v i j h hij)).trans (zero_smul R w)

@[simp] theorem topDegreeWithValue_apply {n : Nat} (E : V ≃ₗ[R] (Fin n → R))
    (w : W) (v : Fin n → V) : topDegreeWithValue E w v = coordinateVolume E v • w := rfl

theorem topDegreeWithValue_basis {n : Nat} (E : V ≃ₗ[R] (Fin n → R)) (w : W) :
    topDegreeWithValue E w (FiniteCoordinates.basisVector E) = w := by
  rw [topDegreeWithValue_apply, coordinateVolume_basis, one_smul]

theorem topDegreeWithValue_add {n : Nat} (E : V ≃ₗ[R] (Fin n → R)) (w z : W) :
    topDegreeWithValue E (w + z) = topDegreeWithValue E w + topDegreeWithValue E z := by
  apply AlternatingMap.ext
  intro v
  exact smul_add (coordinateVolume E v) w z

theorem topDegreeWithValue_smul {n : Nat} (E : V ≃ₗ[R] (Fin n → R)) (c : R) (w : W) :
    topDegreeWithValue E (c • w) = c • topDegreeWithValue E w := by
  apply AlternatingMap.ext
  intro v
  exact smul_comm (coordinateVolume E v) c w

/-- Evaluation and reconstruction are mutually inverse without selecting a basis. -/
def topDegreeEquiv {n : Nat} (E : V ≃ₗ[R] (Fin n → R)) :
    (V [⋀^Fin n]→ₗ[R] W) ≃ₗ[R] W where
  toFun a := a (FiniteCoordinates.basisVector E)
  invFun := topDegreeWithValue E
  left_inv a := topDegree_ext E _ a (topDegreeWithValue_basis E _)
  right_inv := topDegreeWithValue_basis E
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem topDegreeEquiv_apply {n : Nat} (E : V ≃ₗ[R] (Fin n → R))
    (a : V [⋀^Fin n]→ₗ[R] W) : topDegreeEquiv E a = a (FiniteCoordinates.basisVector E) := rfl

@[simp] theorem topDegreeEquiv_symm_apply {n : Nat} (E : V ≃ₗ[R] (Fin n → R)) (w : W) :
    (topDegreeEquiv E).symm w = topDegreeWithValue E w := rfl

theorem topDegree_reconstruct {n : Nat} (E : V ≃ₗ[R] (Fin n → R))
    (a : V [⋀^Fin n]→ₗ[R] W) :
    topDegreeWithValue E (a (FiniteCoordinates.basisVector E)) = a :=
  (topDegreeEquiv E).symm_apply_apply a

/-- Every top-degree module-valued alternating map is its frame value times the
explicit determinant of the input coordinates. -/
theorem topDegree_apply {n : Nat} (E : V ≃ₗ[R] (Fin n → R))
    (a : V [⋀^Fin n]→ₗ[R] W) (v : Fin n → V) :
    a v = signedDeterminant (fun i j => E (v j) i) • a (FiniteCoordinates.basisVector E) := by
  have h := congrArg (fun b : V [⋀^Fin n]→ₗ[R] W => b v) (topDegree_reconstruct E a)
  simpa only [topDegreeWithValue_apply, coordinateVolume_apply] using h.symm

theorem topDegree_eq_smul_volume {n : Nat} (E : V ≃ₗ[R] (Fin n → R))
    (a : V [⋀^Fin n]→ₗ[R] R) :
    a = a (FiniteCoordinates.basisVector E) • coordinateVolume E := by
  apply topDegree_ext E
  change a (FiniteCoordinates.basisVector E) =
    a (FiniteCoordinates.basisVector E) * coordinateVolume E (FiniteCoordinates.basisVector E)
  rw [coordinateVolume_basis, mul_one]

theorem topDegree_normalized_unique {n : Nat} (E : V ≃ₗ[R] (Fin n → R))
    (a : V [⋀^Fin n]→ₗ[R] R) (h : a (FiniteCoordinates.basisVector E) = 1) :
    a = coordinateVolume E := by
  rw [topDegree_eq_smul_volume E a, h, one_smul]

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart68

/-! Part 69: Lee.LinearAlgebra.ChoiceFreeDeterminantMultiplicativity
Source SHA256: 503f31f25a7590007d69228c20cc74c5aa35edbe8971f1c546cd1a062de95682
-/
section LeeChoiceFreePart69




/-!
# Multiplicativity of the explicit finite Leibniz determinant

The matrix action and matrix product are the ordinary coordinate formulas,
written using the actual finite list of indices. Pulling back the determinant
alternating form and using top-degree uniqueness proves multiplicativity.
No native Matrix.det, native finite-set sum, or unproved determinant identity
is used.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Exterior

variable {R : Type*} [Field R]

local instance determinantDirectInv : Inv R := DivisionRing.toDivInvMonoid.toInv

/-- Matrix action as an actual native linear map, with explicit coordinate sums. -/
def matrixLinear {m n : Nat} (A : Fin m → Fin n → R) :
    (Fin n → R) →ₗ[R] (Fin m → R) where
  toFun v i := ((List.finRange n).map fun j => A i j * v j).sum
  map_add' v w := by
    funext i
    change ((List.finRange n).map fun j => A i j * (v j + w j)).sum =
      ((List.finRange n).map fun j => A i j * v j).sum +
      ((List.finRange n).map fun j => A i j * w j).sum
    simp only [mul_add, Symmetrization.list_sum_add]
  map_smul' c v := by
    funext i
    change ((List.finRange n).map fun j => A i j * (c * v j)).sum =
      c * ((List.finRange n).map fun j => A i j * v j).sum
    have he : (List.finRange n).map (fun j => A i j * (c * v j)) =
        (List.finRange n).map (fun j => c * (A i j * v j)) := by
      apply List.map_congr_left
      intro j _
      exact mul_left_comm (A i j) c (v j)
    rw [he]
    exact Symmetrization.list_sum_smul (List.finRange n) c (fun j => A i j * v j)

@[simp] theorem matrixLinear_apply {m n : Nat} (A : Fin m → Fin n → R)
    (v : Fin n → R) (i : Fin m) :
    matrixLinear A v i = ((List.finRange n).map fun j => A i j * v j).sum := rfl

/-- The ordinary rectangular matrix product, explicitly summed over its inner index. -/
def matrixProduct {l m n : Nat} (A : Fin l → Fin m → R) (B : Fin m → Fin n → R) :
    Fin l → Fin n → R := fun i j => ((List.finRange m).map fun k => A i k * B k j).sum

@[simp] theorem matrixProduct_apply {l m n : Nat}
    (A : Fin l → Fin m → R) (B : Fin m → Fin n → R) (i : Fin l) (j : Fin n) :
    matrixProduct A B i j = ((List.finRange m).map fun k => A i k * B k j).sum := rfl

theorem matrixLinear_column {m n : Nat} (A : Fin m → Fin n → R) (j : Fin n) :
    matrixLinear A (FiniteCoordinates.standard j) = fun i => A i j := by
  funext i
  rw [matrixLinear_apply]
  have h := FiniteCoordinates.sum_map_single (List.finRange n) (Lee.ChoiceFree.Permutations.finRangeDistinct n)
    j (List.mem_finRange j) (fun k => A i k * FiniteCoordinates.standard (R := R) j k) (by
      intro k _ hkj
      rw [FiniteCoordinates.standard, if_neg (Ne.symm hkj), mul_zero])
  rw [h, FiniteCoordinates.standard, if_pos rfl, mul_one]

theorem matrixProduct_column {l m n : Nat}
    (A : Fin l → Fin m → R) (B : Fin m → Fin n → R) (j : Fin n) :
    matrixLinear A (fun k => B k j) = fun i => matrixProduct A B i j := rfl

variable [CharZero R]

theorem determinantAlternating_standard (n : Nat) :
    determinantAlternating (R := R) n (FiniteCoordinates.standard (R := R)) = 1 := by
  rw [determinantAlternating_apply]
  change signedDeterminant (fun i j : Fin n => if j = i then (1 : R) else 0) = 1
  rw [signedDeterminant_transpose (fun i j : Fin n => if i = j then (1 : R) else 0)]
  exact signedDeterminant_identity n

/-- Pulling the determinant form back by the actual matrix action scales it
by the certified Leibniz determinant. -/
theorem pullback_determinantAlternating_matrixLinear {n : Nat}
    (A : Fin n → Fin n → R) :
    pullback (determinantAlternating n) (matrixLinear A) =
      signedDeterminant A • determinantAlternating n := by
  apply topDegree_ext (LinearEquiv.refl R (Fin n → R))
  change determinantAlternating n (fun j => matrixLinear A (FiniteCoordinates.standard j)) =
    signedDeterminant A * determinantAlternating n (FiniteCoordinates.standard (R := R))
  have h : (fun j => matrixLinear A (FiniteCoordinates.standard j)) =
      (fun j i => A i j) := by
    funext j
    exact matrixLinear_column A j
  rw [h, determinantAlternating_apply, determinantAlternating_standard, mul_one]

/-- Multiplicativity of the actual finite signed determinant sum. -/
theorem signedDeterminant_matrixProduct {n : Nat} (A B : Fin n → Fin n → R) :
    signedDeterminant (matrixProduct A B) = signedDeterminant A * signedDeterminant B := by
  have h := congrArg (fun a : (Fin n → R) [⋀^Fin n]→ₗ[R] R => a (fun j i => B i j))
    (pullback_determinantAlternating_matrixLinear A)
  change determinantAlternating n (fun j => matrixLinear A (fun i => B i j)) =
    signedDeterminant A * determinantAlternating n (fun j i => B i j) at h
  rw [determinantAlternating_apply, determinantAlternating_apply] at h
  exact h

theorem signedDeterminant_matrixProduct_comm {n : Nat} (A B : Fin n → Fin n → R) :
    signedDeterminant (matrixProduct A B) = signedDeterminant (matrixProduct B A) := by
  rw [signedDeterminant_matrixProduct, signedDeterminant_matrixProduct, mul_comm]

/-- Factoring a square matrix through fewer coordinates forces its determinant
to vanish, without a rank or basis-selection interface. -/
theorem signedDeterminant_product_eq_zero_of_inner_lt {k N : Nat}
    (A : Fin k → Fin N → R) (B : Fin N → Fin k → R) (hNk : N < k) :
    signedDeterminant (matrixProduct A B) = 0 := by
  let a := pullback (determinantAlternating k) (matrixLinear A)
  have ha : a = 0 := FiniteCoordinates.alternating_eq_zero_of_degree_gt
    (LinearEquiv.refl R (Fin N → R)) hNk a
  have h := congrArg (fun c : (Fin N → R) [⋀^Fin k]→ₗ[R] R => c (fun j i => B i j)) ha
  change determinantAlternating k (fun j => matrixLinear A (fun i => B i j)) = 0 at h
  rw [determinantAlternating_apply] at h
  exact h

theorem signedDeterminant_product_ne_zero_iff {n : Nat} (A B : Fin n → Fin n → R) :
    signedDeterminant (matrixProduct A B) ≠ 0 ↔
      signedDeterminant A ≠ 0 ∧ signedDeterminant B ≠ 0 := by
  rw [signedDeterminant_matrixProduct]
  constructor
  · intro h
    constructor
    · intro hA
      apply h
      rw [hA, zero_mul]
    · intro hB
      apply h
      rw [hB, mul_zero]
  · rintro ⟨hA, hB⟩ h
    apply hB
    calc
      signedDeterminant B = 1 * signedDeterminant B := (one_mul _).symm
      _ = ((signedDeterminant A)⁻¹ * signedDeterminant A) * signedDeterminant B := by
        rw [inv_mul_cancel₀ hA]
      _ = (signedDeterminant A)⁻¹ * (signedDeterminant A * signedDeterminant B) := mul_assoc _ _ _
      _ = 0 := by rw [h, mul_zero]

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart69

/-! Part 70: Lee.LinearAlgebra.ChoiceFreeDeterminantEndomorphisms
Source SHA256: c5f1dd5f9921886f2536c0b10ea31444df63eb1ddd17fe2d11ac05d01ea90225
-/
section LeeChoiceFreePart70




/-!
# Determinants of endomorphisms from actual finite coordinates

The determinant is constructed using a supplied coordinate equivalence and is
proved independent of that choice of data. Every top-degree alternating form
transforms by the same scalar. Composition and actual inverse equivalences
give multiplicativity and inverse laws without choosing any basis.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Exterior

variable {R V : Type*} [Field R] [CharZero R] [AddCommGroup V] [Module R V]

local instance endomorphismDirectInv : Inv R := DivisionRing.toDivInvMonoid.toInv

omit [CharZero R] in
/-- Pullback with arbitrary module values, built from the certified finite-index constructors. -/
def modulePullback {U W : Type*} [AddCommGroup U] [Module R U]
    [AddCommGroup W] [Module R W] {n : Nat}
    (a : V [⋀^Fin n]→ₗ[R] W) (F : U →ₗ[R] V) : U [⋀^Fin n]→ₗ[R] W :=
  Alternation.nativeOfAlternating (Symmetrization.pullback a.toMultilinearMap F)
    (Alternation.pullback_isAlternating a.toMultilinearMap a.map_eq_zero_of_eq' F)

omit [CharZero R] in
@[simp] theorem modulePullback_apply {U W : Type*} [AddCommGroup U] [Module R U]
    [AddCommGroup W] [Module R W] {n : Nat}
    (a : V [⋀^Fin n]→ₗ[R] W) (F : U →ₗ[R] V) (v : Fin n → U) :
    modulePullback a F v = a (fun i => F (v i)) := rfl

omit [CharZero R] in
theorem modulePullback_scalar {U : Type*} [AddCommGroup U] [Module R U]
    {n : Nat} (a : V [⋀^Fin n]→ₗ[R] R) (F : U →ₗ[R] V) :
    modulePullback a F = pullback a F := rfl

/-- Determinant of a linear endomorphism in a supplied coordinate system. -/
def coordinateDeterminant {n : Nat} (E : V ≃ₗ[R] (Fin n → R)) (A : V →ₗ[R] V) : R :=
  coordinateVolume E (fun i => A (FiniteCoordinates.basisVector E i))

theorem coordinateDeterminant_eq_signedDeterminant {n : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (A : V →ₗ[R] V) :
    coordinateDeterminant E A =
      signedDeterminant (fun i j => E (A (FiniteCoordinates.basisVector E j)) i) :=
  coordinateVolume_apply E _

/-- Every module-valued top-degree alternating map transforms by the same determinant. -/
theorem pullback_topDegree {W : Type*} [AddCommGroup W] [Module R W]
    {n : Nat} (E : V ≃ₗ[R] (Fin n → R))
    (A : V →ₗ[R] V) (a : V [⋀^Fin n]→ₗ[R] W) :
    modulePullback a A = coordinateDeterminant E A • a := by
  apply topDegree_ext E
  change a (fun i => A (FiniteCoordinates.basisVector E i)) =
    coordinateDeterminant E A • a (FiniteCoordinates.basisVector E)
  rw [coordinateDeterminant_eq_signedDeterminant]
  exact topDegree_apply E a _

/-- Independence from the supplied coordinate system, without selecting one. -/
theorem coordinateDeterminant_independent {n : Nat}
    (E F : V ≃ₗ[R] (Fin n → R)) (A : V →ₗ[R] V) :
    coordinateDeterminant E A = coordinateDeterminant F A := by
  have h := congrArg (fun a : V [⋀^Fin n]→ₗ[R] R => a (FiniteCoordinates.basisVector F))
    (pullback_topDegree E A (coordinateVolume F))
  change coordinateDeterminant F A =
    coordinateDeterminant E A * coordinateVolume F (FiniteCoordinates.basisVector F) at h
  rw [coordinateVolume_basis, mul_one] at h
  exact h.symm

/-- Independence also allows the coordinate sizes to be given separately;
their equality is proved from the two actual equivalences. -/
theorem coordinateDeterminant_independent_sizes {n m : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (F : V ≃ₗ[R] (Fin m → R)) (A : V →ₗ[R] V) :
    coordinateDeterminant E A = coordinateDeterminant F A := by
  have h := coordinateCount_eq E F
  cases h
  exact coordinateDeterminant_independent E F A

theorem coordinateDeterminant_id {n : Nat} (E : V ≃ₗ[R] (Fin n → R)) :
    coordinateDeterminant E (LinearMap.id : V →ₗ[R] V) = 1 := coordinateVolume_basis E

/-- Composition multiplies the coordinate-independent determinant scalar. -/
theorem coordinateDeterminant_comp {n : Nat} (E : V ≃ₗ[R] (Fin n → R))
    (A B : V →ₗ[R] V) :
    coordinateDeterminant E (A.comp B) = coordinateDeterminant E A * coordinateDeterminant E B := by
  have h := congrArg (fun a : V [⋀^Fin n]→ₗ[R] R =>
    a (fun i => B (FiniteCoordinates.basisVector E i)))
    (pullback_topDegree E A (coordinateVolume E))
  exact h

theorem coordinateDeterminant_matrixLinear {n : Nat} (A : Fin n → Fin n → R) :
    coordinateDeterminant (LinearEquiv.refl R (Fin n → R)) (matrixLinear A) =
      signedDeterminant A := by
  rw [coordinateDeterminant_eq_signedDeterminant]
  congr 1
  funext i j
  change matrixLinear A (FiniteCoordinates.standard j) i = A i j
  exact congrFun (matrixLinear_column A j) i

/-- The two actual inverse linear maps have determinant product one. -/
theorem coordinateDeterminant_equiv_mul_symm {n : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (F : V ≃ₗ[R] V) :
    coordinateDeterminant E F.toLinearMap * coordinateDeterminant E F.symm.toLinearMap = 1 := by
  rw [← coordinateDeterminant_comp]
  have h : F.toLinearMap.comp F.symm.toLinearMap = (LinearMap.id : V →ₗ[R] V) := by
    apply LinearMap.ext
    intro v
    exact F.apply_symm_apply v
  rw [h, coordinateDeterminant_id]

theorem coordinateDeterminant_equiv_ne_zero {n : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (F : V ≃ₗ[R] V) :
    coordinateDeterminant E F.toLinearMap ≠ 0 := by
  intro hz
  have h := coordinateDeterminant_equiv_mul_symm E F
  rw [hz, zero_mul] at h
  exact zero_ne_one h

theorem coordinateDeterminant_symm {n : Nat}
    (E : V ≃ₗ[R] (Fin n → R)) (F : V ≃ₗ[R] V) :
    coordinateDeterminant E F.symm.toLinearMap = (coordinateDeterminant E F.toLinearMap)⁻¹ := by
  have hz := coordinateDeterminant_equiv_ne_zero E F
  have h := coordinateDeterminant_equiv_mul_symm E F
  calc
    coordinateDeterminant E F.symm.toLinearMap =
        1 * coordinateDeterminant E F.symm.toLinearMap := (one_mul _).symm
    _ = ((coordinateDeterminant E F.toLinearMap)⁻¹ * coordinateDeterminant E F.toLinearMap) *
        coordinateDeterminant E F.symm.toLinearMap := by rw [inv_mul_cancel₀ hz]
    _ = (coordinateDeterminant E F.toLinearMap)⁻¹ *
        (coordinateDeterminant E F.toLinearMap * coordinateDeterminant E F.symm.toLinearMap) :=
      mul_assoc _ _ _
    _ = (coordinateDeterminant E F.toLinearMap)⁻¹ := by rw [h, mul_one]

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart70

/-! Part 71: Lee.LinearAlgebra.ChoiceFreeDeterminantCauchyBinet
Source SHA256: 6a1867220c7168d9c339855b55d9f71d589123ed0483450673ff01ecbc3e3d76
-/
section LeeChoiceFreePart71





/-!
# Rectangular Cauchy--Binet from the actual exterior coordinate expansion

The minor sum is indexed by the explicit finite list of increasing tuples.
It is obtained by expanding the pullback of the determinant form and evaluating
on the columns of the second matrix.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Exterior

variable {R : Type*} [Field R] [CharZero R]

/-- Restrict the columns of a rectangular matrix along an actual index tuple. -/
def columnMinor {k N : Nat} (A : Fin k → Fin N → R) (I : Fin k → Fin N) :
    Fin k → Fin k → R := fun i j => A i (I j)

/-- Restrict the rows of a rectangular matrix along an actual index tuple. -/
def rowMinor {k N : Nat} (B : Fin N → Fin k → R) (I : Fin k → Fin N) :
    Fin k → Fin k → R := fun i j => B (I i) j

omit [CharZero R] in
theorem list_sum_alternating_apply {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {k : Nat}
    (l : List (V [⋀^Fin k]→ₗ[R] W)) (v : Fin k → V) :
    l.sum v = (l.map fun a => a v).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change a v + l.sum v = a v + (l.map fun b => b v).sum
    rw [ih]

/-- The rectangular Cauchy--Binet formula, with a fully constructed finite
minor sum and the independently defined Leibniz determinant. -/
theorem signedDeterminant_cauchyBinet {k N : Nat}
    (A : Fin k → Fin N → R) (B : Fin N → Fin k → R) :
    signedDeterminant (matrixProduct A B) =
      ((IncreasingIndices.indexList N k).map fun I =>
        signedDeterminant (columnMinor A I.val) * signedDeterminant (rowMinor B I.val)).sum := by
  let a := pullback (determinantAlternating k) (matrixLinear A)
  have h := congrArg (fun c : (Fin N → R) [⋀^Fin k]→ₗ[R] R => c (fun j i => B i j))
    (ExteriorBasis.coordinate_wedge_expansion (LinearEquiv.refl R (Fin N → R)) a)
  rw [list_sum_alternating_apply, List.map_map] at h
  have hl : a (fun j i => B i j) = signedDeterminant (matrixProduct A B) := by
    change determinantAlternating k (fun j => matrixLinear A (fun i => B i j)) = _
    rw [determinantAlternating_apply]
    rfl
  rw [hl] at h
  rw [h]
  apply congrArg List.sum
  apply List.map_congr_left
  intro I _
  change a (fun i => FiniteCoordinates.standard (I.val i)) *
      coordinateMulticovector (LinearEquiv.refl R (Fin N → R)).toLinearMap I.val
        (fun j i => B i j) = _
  have hc : a (fun i => FiniteCoordinates.standard (I.val i)) =
      signedDeterminant (columnMinor A I.val) := by
    change determinantAlternating k (fun j => matrixLinear A (FiniteCoordinates.standard (I.val j))) = _
    have he : (fun j => matrixLinear A (FiniteCoordinates.standard (I.val j))) =
        (fun j i => A i (I.val j)) := by
      funext j
      exact matrixLinear_column A (I.val j)
    rw [he, determinantAlternating_apply]
    rfl
  rw [hc, coordinateMulticovector_apply]
  rfl

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart71

/-! Part 72: Lee.LinearAlgebra.ChoiceFreeAlternatingPullback
Source SHA256: e51d36227f909077bd717abd011f23e1ff0e56e4068397f2054be48c1dcf69bf
-/
section LeeChoiceFreePart72




/-!
# Choice-free functorial pullback of alternating maps

The certified finite-index pullback is linear on the actual space of forms,
contravariantly functorial, and an actual linear equivalence when its input is
an actual linear equivalence. Output linear maps commute with pullback and
contraction. The constructions work over a commutative semiring and include
degree zero, without coordinates, finite-dimensionality or selected inverses.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Exterior

variable {R U V W X Z : Type*} [CommSemiring R]
  [AddCommMonoid U] [Module R U] [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W] [AddCommMonoid X] [Module R X]
  [AddCommMonoid Z] [Module R Z]

theorem pullbackAlternating_id {n : Nat} (a : V [⋀^Fin n]→ₗ[R] W) :
    pullbackAlternating a (LinearMap.id : V →ₗ[R] V) = a := by
  apply AlternatingMap.ext
  intro v
  rfl

/-- Pullback reverses the order of composition of actual linear maps. -/
theorem pullbackAlternating_comp {n : Nat} (a : V [⋀^Fin n]→ₗ[R] W)
    (F : U →ₗ[R] V) (G : X →ₗ[R] U) :
    pullbackAlternating a (F.comp G) =
      pullbackAlternating (pullbackAlternating a F) G := by
  apply AlternatingMap.ext
  intro v
  rfl

theorem pullbackAlternating_zero {n : Nat} (F : U →ₗ[R] V) :
    pullbackAlternating (0 : V [⋀^Fin n]→ₗ[R] W) F = 0 := by
  apply AlternatingMap.ext
  intro v
  rfl

theorem pullbackAlternating_add {n : Nat} (a b : V [⋀^Fin n]→ₗ[R] W)
    (F : U →ₗ[R] V) :
    pullbackAlternating (a + b) F = pullbackAlternating a F + pullbackAlternating b F := by
  apply AlternatingMap.ext
  intro v
  rfl

theorem pullbackAlternating_smul {n : Nat} (r : R) (a : V [⋀^Fin n]→ₗ[R] W)
    (F : U →ₗ[R] V) :
    pullbackAlternating (r • a) F = r • pullbackAlternating a F := by
  apply AlternatingMap.ext
  intro v
  rfl

/-- Pullback by a supplied map as an actual linear map on alternating forms. -/
def alternatingPullbackLinear (n : Nat) (F : U →ₗ[R] V) :
    (V [⋀^Fin n]→ₗ[R] W) →ₗ[R] (U [⋀^Fin n]→ₗ[R] W) where
  toFun a := pullbackAlternating a F
  map_add' a b := pullbackAlternating_add a b F
  map_smul' r a := pullbackAlternating_smul r a F

@[simp] theorem alternatingPullbackLinear_apply (n : Nat) (F : U →ₗ[R] V)
    (a : V [⋀^Fin n]→ₗ[R] W) :
    alternatingPullbackLinear n F a = pullbackAlternating a F := rfl

theorem alternatingPullbackLinear_id (n : Nat) :
    alternatingPullbackLinear (W := W) n (LinearMap.id : V →ₗ[R] V) = LinearMap.id := by
  apply LinearMap.ext
  intro a
  exact pullbackAlternating_id a

theorem alternatingPullbackLinear_comp (n : Nat) (F : U →ₗ[R] V) (G : X →ₗ[R] U) :
    alternatingPullbackLinear (W := W) n (F.comp G) =
      (alternatingPullbackLinear n G).comp (alternatingPullbackLinear n F) := by
  apply LinearMap.ext
  intro a
  exact pullbackAlternating_comp a F G

/-- Pullback by an actual equivalence, using its given inverse. -/
def alternatingPullbackEquiv (n : Nat) (F : U ≃ₗ[R] V) :
    (V [⋀^Fin n]→ₗ[R] W) ≃ₗ[R] (U [⋀^Fin n]→ₗ[R] W) where
  toFun a := pullbackAlternating a F.toLinearMap
  invFun a := pullbackAlternating a F.symm.toLinearMap
  left_inv a := by
    apply AlternatingMap.ext
    intro v
    change a (fun i => F (F.symm (v i))) = a v
    apply congrArg a
    funext i
    exact F.apply_symm_apply (v i)
  right_inv a := by
    apply AlternatingMap.ext
    intro v
    change a (fun i => F.symm (F (v i))) = a v
    apply congrArg a
    funext i
    exact F.symm_apply_apply (v i)
  map_add' a b := pullbackAlternating_add a b F.toLinearMap
  map_smul' r a := pullbackAlternating_smul r a F.toLinearMap

@[simp] theorem alternatingPullbackEquiv_apply (n : Nat) (F : U ≃ₗ[R] V)
    (a : V [⋀^Fin n]→ₗ[R] W) :
    alternatingPullbackEquiv n F a = pullbackAlternating a F.toLinearMap := rfl

@[simp] theorem alternatingPullbackEquiv_symm_apply (n : Nat) (F : U ≃ₗ[R] V)
    (a : U [⋀^Fin n]→ₗ[R] W) :
    (alternatingPullbackEquiv n F).symm a = pullbackAlternating a F.symm.toLinearMap := rfl

theorem alternatingPullbackEquiv_symm (n : Nat) (F : U ≃ₗ[R] V) :
    (alternatingPullbackEquiv (W := W) n F).symm = alternatingPullbackEquiv n F.symm := by
  apply LinearEquiv.ext
  intro a
  rfl

theorem alternatingPullbackEquiv_refl (n : Nat) :
    alternatingPullbackEquiv (W := W) n (LinearEquiv.refl R V) =
      LinearEquiv.refl R (V [⋀^Fin n]→ₗ[R] W) := by
  apply LinearEquiv.ext
  intro a
  exact pullbackAlternating_id a

theorem alternatingPullbackEquiv_trans (n : Nat) (F : U ≃ₗ[R] V) (G : X ≃ₗ[R] U) :
    alternatingPullbackEquiv (W := W) n (G.trans F) =
      (alternatingPullbackEquiv n F).trans (alternatingPullbackEquiv n G) := by
  apply LinearEquiv.ext
  intro a
  apply AlternatingMap.ext
  intro v
  rfl

theorem alternatingPullbackEquiv_injective (n : Nat) (F : U ≃ₗ[R] V) :
    Function.Injective (alternatingPullbackEquiv (W := W) n F) :=
  (alternatingPullbackEquiv n F).injective

theorem alternatingPullbackEquiv_surjective (n : Nat) (F : U ≃ₗ[R] V) :
    Function.Surjective (alternatingPullbackEquiv (W := W) n F) :=
  (alternatingPullbackEquiv n F).surjective

/-- A linear map on output values commutes with pullback on input variables. -/
theorem pullbackAlternating_compAlternatingMap {n : Nat}
    (a : V [⋀^Fin n]→ₗ[R] W) (F : U →ₗ[R] V) (L : W →ₗ[R] Z) :
    pullbackAlternating (L.compAlternatingMap a) F =
      L.compAlternatingMap (pullbackAlternating a F) := by
  apply AlternatingMap.ext
  intro v
  rfl

/-- Output postcomposition as an actual linear map on spaces of forms. -/
def alternatingPostcomposeLinear (n : Nat) (L : W →ₗ[R] Z) :
    (V [⋀^Fin n]→ₗ[R] W) →ₗ[R] (V [⋀^Fin n]→ₗ[R] Z) where
  toFun a := L.compAlternatingMap a
  map_add' a b := by
    apply AlternatingMap.ext
    intro v
    exact L.map_add (a v) (b v)
  map_smul' r a := by
    apply AlternatingMap.ext
    intro v
    exact L.map_smul r (a v)

@[simp] theorem alternatingPostcomposeLinear_apply (n : Nat) (L : W →ₗ[R] Z)
    (a : V [⋀^Fin n]→ₗ[R] W) :
    alternatingPostcomposeLinear n L a = L.compAlternatingMap a := rfl

theorem alternatingPostcomposeLinear_id (n : Nat) :
    alternatingPostcomposeLinear (V := V) n (LinearMap.id : W →ₗ[R] W) = LinearMap.id := by
  apply LinearMap.ext
  intro a
  apply AlternatingMap.ext
  intro v
  rfl

theorem alternatingPostcomposeLinear_comp (n : Nat) (L : W →ₗ[R] Z) (M : Z →ₗ[R] X) :
    alternatingPostcomposeLinear (V := V) n (M.comp L) =
      (alternatingPostcomposeLinear n M).comp (alternatingPostcomposeLinear n L) := by
  apply LinearMap.ext
  intro a
  apply AlternatingMap.ext
  intro v
  rfl

/-- The two actual linear operators satisfy the input/output naturality square. -/
theorem alternatingPullbackLinear_postcompose (n : Nat) (F : U →ₗ[R] V)
    (L : W →ₗ[R] Z) :
    (alternatingPullbackLinear n F).comp (alternatingPostcomposeLinear n L) =
      (alternatingPostcomposeLinear n L).comp (alternatingPullbackLinear n F) := by
  apply LinearMap.ext
  intro a
  exact pullbackAlternating_compAlternatingMap a F L

/-- Contraction intertwines the actual pullback operators in every degree. -/
theorem interiorDegreeLinear_pullback (n : Nat) (F : U →ₗ[R] V) (x : U) :
    (interiorDegreeLinear (W := W) n x).comp (alternatingPullbackLinear n F) =
      (alternatingPullbackLinear (n - 1) F).comp (interiorDegreeLinear n (F x)) := by
  apply LinearMap.ext
  intro a
  exact interiorDegree_pullbackAlternating n F x a

/-- Contraction intertwines actual output postcomposition operators. -/
theorem interiorDegreeLinear_postcompose (n : Nat) (L : W →ₗ[R] Z) (x : V) :
    (interiorDegreeLinear n x).comp (alternatingPostcomposeLinear n L) =
      (alternatingPostcomposeLinear (n - 1) L).comp (interiorDegreeLinear n x) := by
  apply LinearMap.ext
  intro a
  exact interiorDegree_compAlternatingMap n L x a

/-- A prescribed module value as a genuine degree-zero alternating map. -/
def alternatingZeroForm (w : W) : V [⋀^Fin 0]→ₗ[R] W where
  toFun _ := w
  map_update_add' _ i _ _ := Fin.elim0 i
  map_update_smul' _ i _ _ := Fin.elim0 i
  map_eq_zero_of_eq' _ i _ _ _ := Fin.elim0 i

@[simp] theorem alternatingZeroForm_apply (w : W) (v : Fin 0 → V) :
    alternatingZeroForm (R := R) w v = w := rfl

/-- All zero-forms are reconstructed from their value on the unique empty tuple. -/
theorem alternatingZeroForm_reconstruct (a : V [⋀^Fin 0]→ₗ[R] W) :
    alternatingZeroForm (R := R) (a Fin.elim0) = a := by
  apply AlternatingMap.ext
  intro v
  change a Fin.elim0 = a v
  apply congrArg a
  funext i
  exact Fin.elim0 i

/-- Degree-zero alternating maps are their module of values, for every domain. -/
def alternatingZeroFormEquiv : (V [⋀^Fin 0]→ₗ[R] W) ≃ₗ[R] W where
  toFun a := a Fin.elim0
  invFun := alternatingZeroForm
  left_inv := alternatingZeroForm_reconstruct
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem alternatingZeroFormEquiv_apply (a : V [⋀^Fin 0]→ₗ[R] W) :
    alternatingZeroFormEquiv a = a Fin.elim0 := rfl

@[simp] theorem alternatingZeroFormEquiv_symm_apply (w : W) :
    (alternatingZeroFormEquiv (R := R) (V := V)).symm w = alternatingZeroForm w := rfl

theorem pullbackAlternating_zeroForm (w : W) (F : U →ₗ[R] V) :
    pullbackAlternating (alternatingZeroForm (R := R) w) F = alternatingZeroForm w := by
  apply AlternatingMap.ext
  intro v
  rfl

theorem alternatingZeroFormEquiv_pullback (a : V [⋀^Fin 0]→ₗ[R] W)
    (F : U →ₗ[R] V) :
    alternatingZeroFormEquiv (pullbackAlternating a F) = alternatingZeroFormEquiv a := by
  change a (fun i : Fin 0 => F (Fin.elim0 i)) = a Fin.elim0
  apply congrArg a
  funext i
  exact Fin.elim0 i

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart72

/-! Part 73: Lee.LinearAlgebra.ChoiceFreeExteriorPullbackLaws
Source SHA256: 2e60d9b7707fbff49b2cc2c501022d571d754f1c0228ff20b50f8e25f57e9037
-/
section LeeChoiceFreePart73






/-!
# Compatibility of functorial pullback with the actual exterior product

The semiring-level pullback is identified with the earlier module-valued and
scalar interfaces. Its actual linear operators and equivalences preserve the
constructed scalar zero-forms, covectors and exterior products. No abstract
graded-algebra transport or selected basis is used.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Exterior

variable {R U V W : Type*} [Field R]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- The two certified module-valued constructions have the same actual values. -/
theorem pullbackAlternating_eq_modulePullback {n : Nat}
    (a : V [⋀^Fin n]→ₗ[R] W) (F : U →ₗ[R] V) :
    pullbackAlternating a F = modulePullback a F := by
  apply AlternatingMap.ext
  intro v
  rfl

theorem alternatingPullbackLinear_apply_modulePullback {n : Nat}
    (F : U →ₗ[R] V) (a : V [⋀^Fin n]→ₗ[R] W) :
    alternatingPullbackLinear n F a = modulePullback a F :=
  pullbackAlternating_eq_modulePullback a F

theorem alternatingPullbackLinear_apply_scalar {n : Nat}
    (F : U →ₗ[R] V) (a : V [⋀^Fin n]→ₗ[R] R) :
    alternatingPullbackLinear n F a = pullback a F :=
  pullbackAlternating_eq_pullback a F

theorem alternatingPullbackEquiv_apply_modulePullback {n : Nat}
    (F : U ≃ₗ[R] V) (a : V [⋀^Fin n]→ₗ[R] W) :
    alternatingPullbackEquiv n F a = modulePullback a F.toLinearMap :=
  pullbackAlternating_eq_modulePullback a F.toLinearMap

theorem alternatingPullbackEquiv_apply_scalar {n : Nat}
    (F : U ≃ₗ[R] V) (a : V [⋀^Fin n]→ₗ[R] R) :
    alternatingPullbackEquiv n F a = pullback a F.toLinearMap :=
  pullbackAlternating_eq_pullback a F.toLinearMap

theorem alternatingZeroForm_eq_scalar (c : R) :
    alternatingZeroForm (R := R) (V := V) c = scalar c := by
  apply AlternatingMap.ext
  intro v
  rfl

theorem alternatingPullbackLinear_scalar (F : U →ₗ[R] V) (c : R) :
    alternatingPullbackLinear 0 F (scalar c) = scalar c := by
  apply AlternatingMap.ext
  intro v
  rfl

theorem alternatingPullbackEquiv_scalar (F : U ≃ₗ[R] V) (c : R) :
    alternatingPullbackEquiv 0 F (scalar c) = scalar c :=
  alternatingPullbackLinear_scalar F.toLinearMap c

theorem alternatingPullbackLinear_ofCovector (F : U →ₗ[R] V) (f : V →ₗ[R] R) :
    alternatingPullbackLinear 1 F (ofCovector f) = ofCovector (f.comp F) := by
  rw [alternatingPullbackLinear_apply_scalar, pullback_ofCovector]

theorem alternatingPullbackEquiv_ofCovector (F : U ≃ₗ[R] V) (f : V →ₗ[R] R) :
    alternatingPullbackEquiv 1 F (ofCovector f) = ofCovector (f.comp F.toLinearMap) :=
  alternatingPullbackLinear_ofCovector F.toLinearMap f

variable [CharZero R]

/-- The actual pullback operators preserve the already constructed graded product. -/
theorem alternatingPullbackLinear_wedge {m n : Nat} (F : U →ₗ[R] V)
    (a : V [⋀^Fin m]→ₗ[R] R) (b : V [⋀^Fin n]→ₗ[R] R) :
    alternatingPullbackLinear (m + n) F (wedge a b) =
      wedge (alternatingPullbackLinear m F a) (alternatingPullbackLinear n F b) := by
  rw [alternatingPullbackLinear_apply_scalar, alternatingPullbackLinear_apply_scalar,
    alternatingPullbackLinear_apply_scalar, pullback_wedge]

/-- Supplied linear equivalences induce degreewise equivalences preserving wedge products. -/
theorem alternatingPullbackEquiv_wedge {m n : Nat} (F : U ≃ₗ[R] V)
    (a : V [⋀^Fin m]→ₗ[R] R) (b : V [⋀^Fin n]→ₗ[R] R) :
    alternatingPullbackEquiv (m + n) F (wedge a b) =
      wedge (alternatingPullbackEquiv m F a) (alternatingPullbackEquiv n F b) :=
  alternatingPullbackLinear_wedge F.toLinearMap a b

theorem alternatingPullbackLinear_wedgeCovectors (n : Nat) (F : U →ₗ[R] V)
    (f : Fin n → V →ₗ[R] R) :
    alternatingPullbackLinear n F (wedgeCovectors n f) =
      wedgeCovectors n (fun i => (f i).comp F) := by
  rw [alternatingPullbackLinear_apply_scalar, pullback_wedgeCovectors]

theorem alternatingPullbackEquiv_wedgeCovectors (n : Nat) (F : U ≃ₗ[R] V)
    (f : Fin n → V →ₗ[R] R) :
    alternatingPullbackEquiv n F (wedgeCovectors n f) =
      wedgeCovectors n (fun i => (f i).comp F.toLinearMap) :=
  alternatingPullbackLinear_wedgeCovectors n F.toLinearMap f

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart73

/-! Part 74: Lee.LinearAlgebra.ChoiceFreeExteriorCoordinateChange
Source SHA256: 5eb56c4ed7985f01e06cbcef046ea931b865825684cf2a3718d78c9cea3ab1bc
-/
section LeeChoiceFreePart74





/-!
# Explicit coefficients of pullback for alternating maps

Actual coordinate equivalences on the domain and codomain turn pullback into
an actual linear map between the coefficient spaces. Every matrix entry of
that map is an explicitly selected minor of the coordinate matrix. Values
may lie in an arbitrary module, with no coordinates supplied on that module.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.ExteriorBasis

open Function
open IncreasingIndices
open Exterior

variable {R U V Z W : Type*} [Field R]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup Z] [Module R Z] [AddCommGroup W] [Module R W]

/-- The rectangular coordinate matrix of an actual linear map. -/
def linearCoordinateMatrix {m n : Nat} (E : U ≃ₗ[R] (Fin m → R))
    (F : V ≃ₗ[R] (Fin n → R)) (L : U →ₗ[R] V) : Fin n → Fin m → R :=
  fun i j => F (L (FiniteCoordinates.basisVector E j)) i

@[simp] theorem linearCoordinateMatrix_apply {m n : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : U →ₗ[R] V) (i : Fin n) (j : Fin m) :
    linearCoordinateMatrix E F L i j = F (L (FiniteCoordinates.basisVector E j)) i := rfl

/-- The minor indexed by target-coordinate rows and domain-coordinate columns. -/
def pullbackMinor {m n k : Nat} (E : U ≃ₗ[R] (Fin m → R))
    (F : V ≃ₗ[R] (Fin n → R)) (L : U →ₗ[R] V)
    (I : Index n k) (J : Index m k) : R :=
  signedDeterminant (fun i j => linearCoordinateMatrix E F L (I.val i) (J.val j))

@[simp] theorem pullbackMinor_apply {m n k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : U →ₗ[R] V) (I : Index n k) (J : Index m k) :
    pullbackMinor E F L I J =
      signedDeterminant (fun i j => F (L (FiniteCoordinates.basisVector E (J.val j))) (I.val i)) := rfl

variable [CharZero R]

/-- Evaluation of a coordinate wedge on an image frame is its actual minor. -/
theorem basisForm_image_frame {m n k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : U →ₗ[R] V) (I : Index n k) (J : Index m k) :
    basisForm F I (fun j => L (FiniteCoordinates.basisVector E (J.val j))) =
      pullbackMinor E F L I J := by
  rw [basisForm, coordinateMulticovector_apply]
  rfl

theorem pullbackMinor_id_self {m k : Nat} (E : U ≃ₗ[R] (Fin m → R))
    (I : Index m k) : pullbackMinor E E (LinearMap.id : U →ₗ[R] U) I I = 1 :=
  (basisForm_image_frame E E LinearMap.id I I).symm.trans (basisForm_self E I)

theorem pullbackMinor_id_other {m k : Nat} (E : U ≃ₗ[R] (Fin m → R))
    (I J : Index m k) (hIJ : I ≠ J) :
    pullbackMinor E E (LinearMap.id : U →ₗ[R] U) I J = 0 :=
  (basisForm_image_frame E E LinearMap.id I J).symm.trans (basisForm_other E I J hIJ)

/-- Pullback transported through the two actual increasing-coordinate equivalences. -/
def coefficientPullback {m n k : Nat} (E : U ≃ₗ[R] (Fin m → R))
    (F : V ≃ₗ[R] (Fin n → R)) (L : U →ₗ[R] V) :
    (Index n k → W) →ₗ[R] (Index m k → W) :=
  (coefficientsWithValues E).comp
    ((alternatingPullbackLinear k L).comp (coordinatesWithValuesEquiv F).symm.toLinearMap)

@[simp] theorem coefficientPullback_apply {m n k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : U →ₗ[R] V) (c : Index n k → W) (J : Index m k) :
    coefficientPullback E F L c J =
      synthesizeWithValues F c (fun j => L (FiniteCoordinates.basisVector E (J.val j))) := rfl

/-- Every output coefficient is the literal finite minor-weighted sum. -/
theorem coefficientPullback_apply_minors {m n k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : U →ₗ[R] V) (c : Index n k → W) (J : Index m k) :
    coefficientPullback E F L c J =
      ((indexList n k).map fun I => pullbackMinor E F L I J • c I).sum := by
  rw [coefficientPullback_apply, synthesizeWithValues_apply]
  apply congrArg List.sum
  apply List.map_congr_left
  intro I _
  rw [basisForm_image_frame]

/-- Coefficients commute with the actual domain pullback. -/
theorem coefficientPullback_coefficients {m n k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : U →ₗ[R] V) (a : V [⋀^Fin k]→ₗ[R] W) :
    coefficientPullback E F L (coefficientsWithValues F a) =
      coefficientsWithValues E (pullbackAlternating a L) := by
  change coefficientsWithValues E
      (pullbackAlternating (synthesizeWithValues F (coefficientsWithValues F a)) L) = _
  rw [synthesizeWithValues_coefficients]

/-- Reconstructing transformed coefficients gives the actual pulled-back map. -/
theorem coefficientPullback_synthesize {m n k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : U →ₗ[R] V) (c : Index n k → W) :
    synthesizeWithValues E (coefficientPullback E F L c) =
      pullbackAlternating (synthesizeWithValues F c) L := by
  change synthesizeWithValues E
      (coefficientsWithValues E (pullbackAlternating (synthesizeWithValues F c) L)) = _
  exact synthesizeWithValues_coefficients E _

/-- The coefficient formula for an arbitrary module-valued alternating map. -/
theorem coefficients_pullback_apply {m n k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : U →ₗ[R] V) (a : V [⋀^Fin k]→ₗ[R] W) (J : Index m k) :
    coefficientsWithValues E (pullbackAlternating a L) J =
      ((indexList n k).map fun I =>
        pullbackMinor E F L I J • coefficientsWithValues F a I).sum := by
  rw [← coefficientPullback_coefficients E F L a]
  exact coefficientPullback_apply_minors E F L _ J

theorem coefficientPullback_id {m k : Nat} (E : U ≃ₗ[R] (Fin m → R)) :
    coefficientPullback (W := W) (k := k) E E (LinearMap.id : U →ₗ[R] U) =
      LinearMap.id := by
  apply LinearMap.ext
  intro c
  funext I
  change synthesizeWithValues E c
    (fun j => FiniteCoordinates.basisVector E (I.val j)) = c I
  exact synthesizeWithValues_basis_apply E c I

/-- The contravariant composition law holds for the actual coefficient maps. -/
theorem coefficientPullback_comp {m n p k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (G : Z ≃ₗ[R] (Fin p → R)) (L : U →ₗ[R] V) (M : V →ₗ[R] Z) :
    coefficientPullback (W := W) (k := k) E G (M.comp L) =
      (coefficientPullback E F L).comp (coefficientPullback F G M) := by
  apply LinearMap.ext
  intro c
  change coefficientsWithValues E (pullbackAlternating (synthesizeWithValues G c) (M.comp L)) =
    coefficientsWithValues E
      (pullbackAlternating (synthesizeWithValues F (coefficientPullback F G M c)) L)
  rw [coefficientPullback_synthesize]
  apply congrArg (coefficientsWithValues E)
  apply AlternatingMap.ext
  intro v
  rfl

/-- A linear map on the coefficient values commutes with the finite pullback formula. -/
theorem coefficientPullback_map_values {W' : Type*} [AddCommGroup W'] [Module R W']
    {m n k : Nat} (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : U →ₗ[R] V) (H : W →ₗ[R] W') (c : Index n k → W) (J : Index m k) :
    coefficientPullback E F L (fun I => H (c I)) J =
      H (coefficientPullback E F L c J) := by
  rw [coefficientPullback_apply_minors, coefficientPullback_apply_minors,
    FiniteCoordinates.linear_map_list_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro I _
  exact (H.map_smul (pullbackMinor E F L I J) (c I)).symm

/-- Each pulled-back coordinate wedge is its explicit expansion in domain wedges. -/
theorem pullback_basisForm_expansion {m n k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : U →ₗ[R] V) (I : Index n k) :
    pullbackAlternating (basisForm F I) L =
      ((indexList m k).map fun J => pullbackMinor E F L I J • basisForm E J).sum := by
  rw [coordinate_wedge_expansion E (pullbackAlternating (basisForm F I) L)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro J _
  change basisForm F I (fun j => L (FiniteCoordinates.basisVector E (J.val j))) •
      basisForm E J = _
  rw [basisForm_image_frame]

/-- Literal composition of the coordinate minors, with all intermediate indices enumerated. -/
theorem pullbackMinor_comp {m n p k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (G : Z ≃ₗ[R] (Fin p → R)) (L : U →ₗ[R] V) (M : V →ₗ[R] Z)
    (I : Index p k) (J : Index m k) :
    pullbackMinor E G (M.comp L) I J =
      ((indexList n k).map fun K =>
        pullbackMinor F G M I K * pullbackMinor E F L K J).sum := by
  have h := coefficients_pullback_apply E F L (pullbackAlternating (basisForm G I) M) J
  change basisForm G I (fun j => (M.comp L) (FiniteCoordinates.basisVector E (J.val j))) = _ at h
  rw [basisForm_image_frame] at h
  refine h.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro K _
  change pullbackMinor E F L K J *
      basisForm G I (fun j => M (FiniteCoordinates.basisVector F (K.val j))) = _
  rw [basisForm_image_frame, mul_comm]

end Lee.ChoiceFree.ExteriorBasis
end -- Close the original anonymous public section.
end LeeChoiceFreePart74

/-! Part 75: Lee.LinearAlgebra.ChoiceFreeExteriorCoordinateCocycle
Source SHA256: bed5fde5dc5b49173a5308636c2485bd4cb25f27101ad934fdaa59c57accb14f
-/
section LeeChoiceFreePart75




/-!
# Actual coordinate-change equivalences and their cocycle laws

The inverse coordinate maps already constructed on alternating forms give
explicit linear equivalences between coefficient spaces. Identity, inverse,
and cocycle equations are proved, together with the corresponding literal
finite minor sums. Coordinate systems are supplied data throughout.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.ExteriorBasis

open IncreasingIndices
open Exterior

variable {R U V Z W : Type*} [Field R] [CharZero R]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup Z] [Module R Z] [AddCommGroup W] [Module R W]

/-- Pullback by an actual linear equivalence, expressed in supplied coordinates. -/
def coefficientPullbackEquiv {m n k : Nat} (E : U ≃ₗ[R] (Fin m → R))
    (F : V ≃ₗ[R] (Fin n → R)) (L : U ≃ₗ[R] V) :
    (Index n k → W) ≃ₗ[R] (Index m k → W) :=
  ((coordinatesWithValuesEquiv F).symm.trans (alternatingPullbackEquiv k L)).trans
    (coordinatesWithValuesEquiv E)

@[simp] theorem coefficientPullbackEquiv_apply {m n k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : U ≃ₗ[R] V) (c : Index n k → W) :
    coefficientPullbackEquiv E F L c = coefficientPullback E F L.toLinearMap c := rfl

@[simp] theorem coefficientPullbackEquiv_symm_apply {m n k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : U ≃ₗ[R] V) (c : Index m k → W) :
    (coefficientPullbackEquiv E F L).symm c =
      coefficientPullback F E L.symm.toLinearMap c := rfl

theorem coefficientPullbackEquiv_symm {m n k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : U ≃ₗ[R] V) :
    (coefficientPullbackEquiv (W := W) (k := k) E F L).symm =
      coefficientPullbackEquiv F E L.symm := by
  apply LinearEquiv.ext
  intro c
  rfl

theorem coefficientPullbackEquiv_refl {m k : Nat} (E : U ≃ₗ[R] (Fin m → R)) :
    coefficientPullbackEquiv (W := W) (k := k) E E (LinearEquiv.refl R U) =
      LinearEquiv.refl R (Index m k → W) := by
  apply LinearEquiv.ext
  intro c
  exact congrArg (fun T : (Index m k → W) →ₗ[R] (Index m k → W) => T c)
    (coefficientPullback_id E)

theorem coefficientPullbackEquiv_trans {m n p k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (G : Z ≃ₗ[R] (Fin p → R)) (L : U ≃ₗ[R] V) (M : V ≃ₗ[R] Z) :
    coefficientPullbackEquiv (W := W) (k := k) E G (L.trans M) =
      (coefficientPullbackEquiv F G M).trans (coefficientPullbackEquiv E F L) := by
  apply LinearEquiv.ext
  intro c
  exact congrArg (fun T : (Index p k → W) →ₗ[R] (Index m k → W) => T c)
    (coefficientPullback_comp E F G L.toLinearMap M.toLinearMap)

/-- Change from the coefficients for E to the coefficients for F. -/
def coordinateChange {m n k : Nat} (E : V ≃ₗ[R] (Fin m → R))
    (F : V ≃ₗ[R] (Fin n → R)) : (Index m k → W) ≃ₗ[R] (Index n k → W) :=
  (coordinatesWithValuesEquiv E).symm.trans (coordinatesWithValuesEquiv F)

@[simp] theorem coordinateChange_apply {m n k : Nat}
    (E : V ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R)) (c : Index m k → W) :
    coordinateChange E F c = coefficientsWithValues F (synthesizeWithValues E c) := rfl

/-- Coordinate change is the coefficient pullback of the identity map on V. -/
theorem coordinateChange_toLinearMap {m n k : Nat}
    (E : V ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R)) :
    (coordinateChange (W := W) (k := k) E F).toLinearMap =
      coefficientPullback F E (LinearMap.id : V →ₗ[R] V) := by
  apply LinearMap.ext
  intro c
  funext J
  rfl

/-- The literal determinant-minor formula for a change of coordinate coefficients. -/
theorem coordinateChange_apply_minors {m n k : Nat}
    (E : V ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (c : Index m k → W) (J : Index n k) :
    coordinateChange E F c J =
      ((indexList m k).map fun I =>
        pullbackMinor F E (LinearMap.id : V →ₗ[R] V) I J • c I).sum := by
  change coefficientPullback F E (LinearMap.id : V →ₗ[R] V) c J = _
  exact coefficientPullback_apply_minors F E LinearMap.id c J

theorem coordinateChange_coefficients {m n k : Nat}
    (E : V ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (a : V [⋀^Fin k]→ₗ[R] W) :
    coordinateChange E F (coefficientsWithValues E a) = coefficientsWithValues F a := by
  rw [coordinateChange_apply, synthesizeWithValues_coefficients]

theorem coordinateChange_synthesize {m n k : Nat}
    (E : V ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R)) (c : Index m k → W) :
    synthesizeWithValues F (coordinateChange E F c) = synthesizeWithValues E c := by
  rw [coordinateChange_apply, synthesizeWithValues_coefficients]

theorem coordinateChange_refl {m k : Nat} (E : V ≃ₗ[R] (Fin m → R)) :
    coordinateChange (W := W) (k := k) E E = LinearEquiv.refl R (Index m k → W) := by
  apply LinearEquiv.ext
  intro c
  exact coefficientsWithValues_synthesize E c

theorem coordinateChange_symm {m n k : Nat}
    (E : V ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R)) :
    (coordinateChange (W := W) (k := k) E F).symm = coordinateChange F E := by
  apply LinearEquiv.ext
  intro c
  rfl

/-- The actual transition equivalences satisfy the exact cocycle equation. -/
theorem coordinateChange_trans {m n p k : Nat}
    (E : V ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (G : V ≃ₗ[R] (Fin p → R)) :
    (coordinateChange (W := W) (k := k) E F).trans (coordinateChange F G) =
      coordinateChange E G := by
  apply LinearEquiv.ext
  intro c
  change coefficientsWithValues G
      (synthesizeWithValues F (coefficientsWithValues F (synthesizeWithValues E c))) = _
  rw [synthesizeWithValues_coefficients]
  rfl

theorem coordinateChange_trans_apply {m n p k : Nat}
    (E : V ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (G : V ≃ₗ[R] (Fin p → R)) (c : Index m k → W) :
    coordinateChange F G (coordinateChange E F c) = coordinateChange E G c :=
  congrArg (fun T : (Index m k → W) ≃ₗ[R] (Index p k → W) => T c)
    (coordinateChange_trans E F G)

/-- The two opposite coordinate-change minor matrices multiply to the identity on the diagonal. -/
theorem coordinateMinor_inverse_self {m n k : Nat}
    (E : V ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R)) (I : Index m k) :
    ((indexList n k).map fun J =>
      pullbackMinor F E (LinearMap.id : V →ₗ[R] V) I J *
        pullbackMinor E F (LinearMap.id : V →ₗ[R] V) J I).sum = 1 := by
  have h := pullbackMinor_comp E F E (LinearMap.id : V →ₗ[R] V) LinearMap.id I I
  exact h.symm.trans (pullbackMinor_id_self E I)

/-- The off-diagonal entries of the same inverse product vanish. -/
theorem coordinateMinor_inverse_other {m n k : Nat}
    (E : V ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (I J : Index m k) (hIJ : I ≠ J) :
    ((indexList n k).map fun K =>
      pullbackMinor F E (LinearMap.id : V →ₗ[R] V) I K *
        pullbackMinor E F (LinearMap.id : V →ₗ[R] V) K J).sum = 0 := by
  have h := pullbackMinor_comp E F E (LinearMap.id : V →ₗ[R] V) LinearMap.id I J
  exact h.symm.trans (pullbackMinor_id_other E I J hIJ)

end Lee.ChoiceFree.ExteriorBasis
end -- Close the original anonymous public section.
end LeeChoiceFreePart75

/-! Part 76: Lee.LinearAlgebra.ChoiceFreeCompoundMatrices
Source SHA256: e6d68aec16620e07ed660537625406d267b6748b1557f2e802e08862dbcaf4af
-/
section LeeChoiceFreePart76




/-!
# Explicit compound matrices and their composition

Every entry is the independently defined determinant of an actual selected
minor. Matrix products over increasing indices are explicit finite list sums.
Cauchy--Binet proves composition; identity and inverse laws use no selected
basis, selected inverse, or native finite-set enumeration.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.Exterior

open IncreasingIndices

variable {R : Type*} [Field R]

/-- The usual identity matrix, with an explicit finite equality test. -/
def identityMatrix (n : Nat) : Fin n → Fin n → R :=
  fun i j => if j = i then 1 else 0

/-- The compound matrix consists of all increasing row-and-column minors. -/
def compoundMatrix {m n : Nat} (k : Nat) (A : Fin m → Fin n → R) :
    Index m k → Index n k → R :=
  fun I J => signedDeterminant (fun i j => A (I.val i) (J.val j))

@[simp] theorem compoundMatrix_apply {m n k : Nat} (A : Fin m → Fin n → R)
    (I : Index m k) (J : Index n k) :
    compoundMatrix k A I J = signedDeterminant (fun i j => A (I.val i) (J.val j)) := rfl

/-- The ordered complete list of increasing indices defines the matrix product. -/
def compoundProduct {l m n : Nat} (k : Nat)
    (P : Index l k → Index m k → R) (Q : Index m k → Index n k → R) :
    Index l k → Index n k → R :=
  fun I J => ((indexList m k).map fun K => P I K * Q K J).sum

@[simp] theorem compoundProduct_apply {l m n k : Nat}
    (P : Index l k → Index m k → R) (Q : Index m k → Index n k → R)
    (I : Index l k) (J : Index n k) :
    compoundProduct k P Q I J = ((indexList m k).map fun K => P I K * Q K J).sum := rfl

theorem signedDeterminant_empty (A : Fin 0 → Fin 0 → R) : signedDeterminant A = 1 := by
  have h : A = (fun i j : Fin 0 => if i = j then (1 : R) else 0) := by
    funext i
    exact Fin.elim0 i
  rw [h, signedDeterminant_identity]

theorem signedDeterminant_one_by_one (A : Fin 1 → Fin 1 → R) :
    signedDeterminant A = A 0 0 := by
  have hz (i : Fin 1) : i = 0 := Fin.ext (by omega)
  have h : A = (fun i j : Fin 1 => if i = j then A 0 0 else 0) := by
    funext i j
    rw [hz i, hz j, if_pos rfl]
  rw [h, signedDeterminant_diagonal, finProduct_succ, finProduct_zero, one_mul]
  exact (if_pos (rfl : (0 : Fin 1) = 0)).symm

/-- Degree zero is represented by the scalar one, in every ambient size. -/
theorem compoundMatrix_degree_zero {m n : Nat} (A : Fin m → Fin n → R)
    (I : Index m 0) (J : Index n 0) : compoundMatrix 0 A I J = 1 :=
  signedDeterminant_empty _

/-- Degree one recovers the original selected matrix entry. -/
theorem compoundMatrix_degree_one {m n : Nat} (A : Fin m → Fin n → R)
    (I : Index m 1) (J : Index n 1) :
    compoundMatrix 1 A I J = A (I.val 0) (J.val 0) := signedDeterminant_one_by_one _

/-- The full increasing coordinate tuple, supplied directly. -/
def fullIndex (n : Nat) : Index n n := ⟨fun i => i, fun _ _ h => h⟩

theorem compoundMatrix_top {n : Nat} (A : Fin n → Fin n → R) :
    compoundMatrix n A (fullIndex n) (fullIndex n) = signedDeterminant A := rfl

theorem compoundMatrix_transpose {m n k : Nat} (A : Fin m → Fin n → R)
    (I : Index m k) (J : Index n k) :
    compoundMatrix k (fun j i => A i j) J I = compoundMatrix k A I J :=
  signedDeterminant_transpose (fun i j => A (I.val i) (J.val j))

theorem compoundMatrix_identity_self {n k : Nat} (I : Index n k) :
    compoundMatrix k (identityMatrix (R := R) n) I I = 1 := by
  change signedDeterminant (fun i j => if I.val j = I.val i then (1 : R) else 0) = 1
  have hm : (fun i j : Fin k => if I.val j = I.val i then (1 : R) else 0) =
      (fun i j : Fin k => if i = j then (1 : R) else 0) := by
    funext i j
    by_cases h : i = j
    · subst j
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg (fun he => h (increasing_injective I.property he).symm),
        if_neg h]
  rw [hm, signedDeterminant_identity]

theorem compoundMatrix_identity_other {n k : Nat} (I J : Index n k) (hIJ : I ≠ J) :
    compoundMatrix k (identityMatrix (R := R) n) I J = 0 :=
  ExteriorBasis.signedDeterminant_kronecker_other I.val J.val I.property J.property
    (fun h => hIJ (Subtype.ext h))

theorem compoundProduct_identity_left {m n k : Nat}
    (P : Index m k → Index n k → R) :
    compoundProduct k (compoundMatrix k (identityMatrix m)) P = P := by
  funext I J
  rw [compoundProduct_apply]
  rw [list_sum_single_no_decision (indexList m k) (nodup_indexList m k)
    I (mem_indexList I) _ (by
      intro K _ hKI
      rw [compoundMatrix_identity_other I K (Ne.symm hKI), zero_mul])]
  rw [compoundMatrix_identity_self, one_mul]

theorem compoundProduct_identity_right {m n k : Nat}
    (P : Index m k → Index n k → R) :
    compoundProduct k P (compoundMatrix k (identityMatrix n)) = P := by
  funext I J
  rw [compoundProduct_apply]
  rw [list_sum_single_no_decision (indexList n k) (nodup_indexList n k)
    J (mem_indexList J) _ (by
      intro K _ hKJ
      rw [compoundMatrix_identity_other K J hKJ, mul_zero])]
  rw [compoundMatrix_identity_self, mul_one]

theorem finProduct_const (n : Nat) (c : R) :
    finProduct (fun _ : Fin n => c) = c ^ n := by
  induction n with
  | zero => rw [finProduct_zero, pow_zero]
  | succ n ih => rw [finProduct_succ, ih, pow_succ]

/-- The explicit determinant is homogeneous of the matrix size. -/
theorem signedDeterminant_scale {n : Nat} (c : R) (A : Fin n → Fin n → R) :
    signedDeterminant (fun i j => c * A i j) = c ^ n * signedDeterminant A := by
  unfold signedDeterminant
  have h (σ : Equiv.Perm (Fin n)) :
      PermutationSign.sign (R := R) σ * finProduct (fun i => c * A i (σ i)) =
        c ^ n * (PermutationSign.sign (R := R) σ * finProduct (fun i => A i (σ i))) := by
    rw [finProduct_mul (fun _ : Fin n => c) (fun i => A i (σ i)), finProduct_const]
    exact mul_left_comm _ _ _
  have hm : (Permutations.finPermList n).map
      (fun σ => PermutationSign.sign (R := R) σ * finProduct (fun i => c * A i (σ i))) =
      (Permutations.finPermList n).map
        (fun σ => c ^ n * (PermutationSign.sign (R := R) σ * finProduct (fun i => A i (σ i)))) := by
    apply List.map_congr_left
    intro σ _
    exact h σ
  rw [hm]
  exact Symmetrization.list_sum_smul (Permutations.finPermList n) (c ^ n)
    (fun σ => PermutationSign.sign (R := R) σ * finProduct (fun i => A i (σ i)))

theorem compoundMatrix_scale {m n k : Nat} (c : R) (A : Fin m → Fin n → R)
    (I : Index m k) (J : Index n k) :
    compoundMatrix k (fun i j => c * A i j) I J = c ^ k * compoundMatrix k A I J :=
  signedDeterminant_scale c _

variable [CharZero R]

/-- Cauchy--Binet for every selected minor, with rectangular ambient dimensions. -/
theorem compoundMatrix_matrixProduct_apply {l m n k : Nat}
    (A : Fin l → Fin m → R) (B : Fin m → Fin n → R)
    (I : Index l k) (J : Index n k) :
    compoundMatrix k (matrixProduct A B) I J =
      ((indexList m k).map fun K => compoundMatrix k A I K * compoundMatrix k B K J).sum := by
  exact signedDeterminant_cauchyBinet (fun i r => A (I.val i) r)
    (fun r j => B r (J.val j))

/-- Compound matrices preserve actual matrix multiplication. -/
theorem compoundMatrix_matrixProduct {l m n : Nat} (k : Nat)
    (A : Fin l → Fin m → R) (B : Fin m → Fin n → R) :
    compoundMatrix k (matrixProduct A B) =
      compoundProduct k (compoundMatrix k A) (compoundMatrix k B) := by
  funext I J
  exact compoundMatrix_matrixProduct_apply A B I J

/-- A supplied right inverse induces a right inverse for every compound matrix. -/
theorem compoundMatrix_right_inverse {m n : Nat} (k : Nat)
    (A : Fin m → Fin n → R) (B : Fin n → Fin m → R)
    (hAB : matrixProduct A B = identityMatrix m) :
    compoundProduct k (compoundMatrix k A) (compoundMatrix k B) =
      compoundMatrix k (identityMatrix m) := by
  rw [← compoundMatrix_matrixProduct, hAB]

/-- A supplied left inverse induces a left inverse for every compound matrix. -/
theorem compoundMatrix_left_inverse {m n : Nat} (k : Nat)
    (A : Fin m → Fin n → R) (B : Fin n → Fin m → R)
    (hBA : matrixProduct B A = identityMatrix n) :
    compoundProduct k (compoundMatrix k B) (compoundMatrix k A) =
      compoundMatrix k (identityMatrix n) := by
  rw [← compoundMatrix_matrixProduct, hBA]

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart76

/-! Part 77: Lee.LinearAlgebra.ChoiceFreeExteriorContinuity
Source SHA256: b6b66c8d83964aa55c35ed9b937ebf96188cefe68a770ab77e18a5a8331aed29
-/
section LeeChoiceFreePart77





/-!
# Continuity of explicit finite determinants and compound entries

All conclusions use the native `Continuous` predicate on the supplied scalar
and parameter topologies. Joint continuity of a scalar operation is expressed
by its usual open-neighborhood condition, and is proved equivalent to native
`Continuous` for the certified open-rectangle product topology.

The hypotheses concern only addition, multiplication, and the input entries.
No determinant, minor, or finite-sum continuity conclusion is assumed. The
empty sums and products are included, and characteristic zero is unnecessary.
-/

@[expose] public section
set_option autoImplicit false

namespace Lee.Topology.ChoiceFree

variable {A B C X : Type*}
  [tA : TopologicalSpace A] [tB : TopologicalSpace B]
  [tC : TopologicalSpace C] [TopologicalSpace X]

local instance instJointNeighborhoodProductTopology : TopologicalSpace (A × B) :=
  productTopology tA tB

/-- The usual open-neighborhood criterion for joint continuity of a binary
operation, with all neighborhoods supplied existentially at each point. -/
def JointNeighborhoodContinuous (op : A → B → C) : Prop :=
  ∀ (a : A) (b : B) (U : Set C), IsOpen U → op a b ∈ U →
    ∃ V : Set A, ∃ W : Set B,
      IsOpen V ∧ IsOpen W ∧ a ∈ V ∧ b ∈ W ∧
        ∀ a' ∈ V, ∀ b' ∈ W, op a' b' ∈ U

/-- The neighborhood criterion is exactly joint continuity for the certified
product topology; this is an equivalence of actual native continuity claims. -/
theorem jointNeighborhoodContinuous_iff_continuous_product (op : A → B → C) :
    JointNeighborhoodContinuous op ↔
      @Continuous (A × B) C (productTopology tA tB) tC
        (fun p => op p.1 p.2) := by
  constructor
  · intro h
    constructor
    intro U hU p hp
    obtain ⟨V, W, hV, hW, hpV, hpW, hVW⟩ := h p.1 p.2 U hU hp
    exact ⟨V, W, hV, hW, hpV, hpW,
      fun q hq => hVW q.1 hq.1 q.2 hq.2⟩
  · intro h a b U hU hab
    have hpre := h.isOpen_preimage U hU
    obtain ⟨V, W, hV, hW, haV, hbW, hVW⟩ := hpre (a, b) hab
    exact ⟨V, W, hV, hW, haV, hbW,
      fun a' ha' b' hb' => hVW (show (a', b') ∈ V ×ˢ W from ⟨ha', hb'⟩)⟩

/-- Applying a jointly continuous binary operation to two continuous maps
preserves native continuity on an arbitrary parameter space. -/
theorem continuous_binary_of_jointNeighborhoodContinuous
    {op : A → B → C} (hop : JointNeighborhoodContinuous op)
    (f : X → A) (g : X → B) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => op (f x) (g x)) :=
  ((jointNeighborhoodContinuous_iff_continuous_product op).mp hop).comp
    (continuous_product_pair f g hf hg)

end Lee.Topology.ChoiceFree

namespace Lee.ChoiceFree.Exterior

open Lee.Topology.ChoiceFree

variable {X R : Type*} [TopologicalSpace X] [TopologicalSpace R]

/-- An actual finite list sum of continuous scalar-valued functions is
continuous whenever scalar addition satisfies its joint neighborhood law. -/
theorem continuous_list_sum [AddMonoid R]
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    {ι : Type*} (l : List ι) (f : X → ι → R)
    (hf : ∀ i ∈ l, Continuous (fun x => f x i)) :
    Continuous (fun x => (l.map (f x)).sum) := by
  induction l with
  | nil => exact continuous_constant 0
  | cons i l ih =>
    have hi := hf i List.mem_cons_self
    have ht := ih (fun j hj => hf j (List.mem_cons_of_mem i hj))
    exact continuous_binary_of_jointNeighborhoodContinuous hadd
      (fun x => f x i) (fun x => (l.map (f x)).sum) hi ht

/-- An actual finite list product of continuous scalar-valued functions is
continuous whenever scalar multiplication satisfies its joint neighborhood law. -/
theorem continuous_list_prod [Monoid R]
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    {ι : Type*} (l : List ι) (f : X → ι → R)
    (hf : ∀ i ∈ l, Continuous (fun x => f x i)) :
    Continuous (fun x => (l.map (f x)).prod) := by
  induction l with
  | nil => exact continuous_constant 1
  | cons i l ih =>
    have hi := hf i List.mem_cons_self
    have ht := ih (fun j hj => hf j (List.mem_cons_of_mem i hj))
    exact continuous_binary_of_jointNeighborhoodContinuous hmul
      (fun x => f x i) (fun x => (l.map (f x)).prod) hi ht

variable [Field R]

/-- Continuity of the recursively defined ordered product, including degree zero. -/
theorem continuous_finProduct
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    {n : Nat} (f : X → Fin n → R)
    (hf : ∀ i, Continuous (fun x => f x i)) :
    Continuous (fun x => finProduct (f x)) := by
  simpa only [finProduct_eq_list_prod] using
    continuous_list_prod hmul (List.finRange n) f (fun i _ => hf i)

/-- The independently defined Leibniz determinant varies continuously when
its entries do, using only joint continuity of scalar addition and multiplication. -/
theorem continuous_signedDeterminant
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    {n : Nat} (A : X → Fin n → Fin n → R)
    (hA : ∀ i j, Continuous (fun x => A x i j)) :
    Continuous (fun x => signedDeterminant (A x)) := by
  unfold signedDeterminant
  apply continuous_list_sum hadd
  intro σ _
  exact continuous_binary_of_jointNeighborhoodContinuous hmul
    (fun _ => PermutationSign.sign (R := R) σ)
    (fun x => finProduct (fun i => A x i (σ i)))
    (continuous_constant _)
    (continuous_finProduct hmul _ (fun i => hA i (σ i)))

/-- Any supplied row and column selections give a continuous minor determinant;
injectivity of the selections is unnecessary for this continuity assertion. -/
theorem continuous_selectedMinor
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    {m n k : Nat} (A : X → Fin m → Fin n → R)
    (hA : ∀ i j, Continuous (fun x => A x i j))
    (I : Fin k → Fin m) (J : Fin k → Fin n) :
    Continuous (fun x => signedDeterminant (fun i j => A x (I i) (J j))) :=
  continuous_signedDeterminant hadd hmul _ (fun i j => hA (I i) (J j))

/-- Every entry of every compound matrix is a continuous scalar-valued map. -/
theorem continuous_compoundMatrix_entry
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    {m n k : Nat} (A : X → Fin m → Fin n → R)
    (hA : ∀ i j, Continuous (fun x => A x i j))
    (I : IncreasingIndices.Index m k) (J : IncreasingIndices.Index n k) :
    Continuous (fun x => compoundMatrix k (A x) I J) :=
  continuous_selectedMinor hadd hmul A hA I.val J.val

/-- The actual compound-matrix coefficient transformation is continuous when
both the matrix entries and the source coefficients vary continuously. -/
theorem continuous_compoundCoefficientTransform
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    {m n k : Nat} (A : X → Fin m → Fin n → R)
    (hA : ∀ i j, Continuous (fun x => A x i j))
    (c : X → IncreasingIndices.Index m k → R)
    (hc : ∀ I, Continuous (fun x => c x I))
    (J : IncreasingIndices.Index n k) :
    Continuous (fun x => ((IncreasingIndices.indexList m k).map
      (fun I => compoundMatrix k (A x) I J * c x I)).sum) := by
  apply continuous_list_sum hadd
  intro I _
  exact continuous_binary_of_jointNeighborhoodContinuous hmul
    (fun x => compoundMatrix k (A x) I J) (fun x => c x I)
    (continuous_compoundMatrix_entry hadd hmul A hA I J) (hc I)

end Lee.ChoiceFree.Exterior
end -- Close the original anonymous public section.
end LeeChoiceFreePart77

/-! Part 78: Lee.LinearAlgebra.ChoiceFreeExteriorCoordinateMatrices
Source SHA256: 733a3d88d8a09e761ce306d4a8b5b3a5c1ac1ac1a9872356387b1982cb0410ce
-/
section LeeChoiceFreePart78





/-!
# Compound matrices and continuity of actual coefficient transformations

The actual pullback and coordinate-change operators are identified with the
transposed compound-matrix action. For parameter-dependent supplied coordinate
systems and linear maps, continuous matrix entries and continuous input
coefficients give continuous output coefficients. Values may lie in an
arbitrary topological module, with joint continuity of its addition and scalar
action expressed by the certified open-neighborhood conditions.

No topology on a chosen basis space, no inverse selection, and no continuity
of the desired coefficient transformation is assumed.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.ExteriorBasis

open IncreasingIndices Exterior
open Lee.Topology.ChoiceFree

variable {X R U V W : Type*} [Field R]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- Pullback minors are the entries of the actual compound matrix, with
target-coordinate rows and domain-coordinate columns. -/
theorem pullbackMinor_eq_compoundMatrix {m n k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : U →ₗ[R] V) (I : Index n k) (J : Index m k) :
    pullbackMinor E F L I J =
      compoundMatrix k (linearCoordinateMatrix E F L) I J := rfl

/-- Actual pullback minors are continuous when the entries of the supplied
parameter-dependent coordinate matrix are continuous. -/
theorem continuous_pullbackMinor [TopologicalSpace X] [TopologicalSpace R]
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    {m n k : Nat} (E : X → U ≃ₗ[R] (Fin m → R))
    (F : X → V ≃ₗ[R] (Fin n → R)) (L : X → U →ₗ[R] V)
    (hA : ∀ i j, Continuous (fun x => linearCoordinateMatrix (E x) (F x) (L x) i j))
    (I : Index n k) (J : Index m k) :
    Continuous (fun x => pullbackMinor (E x) (F x) (L x) I J) :=
  continuous_compoundMatrix_entry hadd hmul _ hA I J

variable [CharZero R]

/-- The actual coefficient pullback is the transposed compound action. -/
theorem coefficientPullback_apply_compound {m n k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : U →ₗ[R] V) (c : Index n k → W) (J : Index m k) :
    coefficientPullback E F L c J =
      ((indexList n k).map fun I =>
        compoundMatrix k (linearCoordinateMatrix E F L) I J • c I).sum :=
  coefficientPullback_apply_minors E F L c J

theorem coefficients_pullback_apply_compound {m n k : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : U →ₗ[R] V) (a : V [⋀^Fin k]→ₗ[R] W) (J : Index m k) :
    coefficientsWithValues E (pullbackAlternating a L) J =
      ((indexList n k).map fun I =>
        compoundMatrix k (linearCoordinateMatrix E F L) I J •
          coefficientsWithValues F a I).sum :=
  coefficients_pullback_apply E F L a J

/-- E-to-F coefficient changes use the matrix E composed with the supplied
inverse of F, with the compound entries acting in transposed order. -/
theorem coordinateChange_apply_compound {m n k : Nat}
    (E : V ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (c : Index m k → W) (J : Index n k) :
    coordinateChange E F c J =
      ((indexList m k).map fun I =>
        compoundMatrix k (linearCoordinateMatrix F E (LinearMap.id : V →ₗ[R] V)) I J •
          c I).sum :=
  coordinateChange_apply_minors E F c J

variable [TopologicalSpace X] [TopologicalSpace R] [TopologicalSpace W]

/-- The actual coefficient pullback preserves continuous coefficient
families whenever the actual coordinate matrix entries vary continuously. -/
theorem continuous_coefficientPullback_apply
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    (hsmul : JointNeighborhoodContinuous (fun a : R => fun w : W => a • w))
    {m n k : Nat} (E : X → U ≃ₗ[R] (Fin m → R))
    (F : X → V ≃ₗ[R] (Fin n → R)) (L : X → U →ₗ[R] V)
    (hA : ∀ i j, Continuous (fun x => linearCoordinateMatrix (E x) (F x) (L x) i j))
    (c : X → Index n k → W) (hc : ∀ I, Continuous (fun x => c x I))
    (J : Index m k) :
    Continuous (fun x => coefficientPullback (E x) (F x) (L x) (c x) J) := by
  have h : Continuous (fun x => ((indexList n k).map fun I =>
      pullbackMinor (E x) (F x) (L x) I J • c x I).sum) := by
    apply continuous_list_sum hWadd
    intro I _
    exact continuous_binary_of_jointNeighborhoodContinuous hsmul
      (fun x => pullbackMinor (E x) (F x) (L x) I J) (fun x => c x I)
      (continuous_pullbackMinor hadd hmul E F L hA I J) (hc I)
  simpa only [coefficientPullback_apply_minors] using h

/-- Continuous coefficients of actual alternating maps remain continuous
after actual parameter-dependent pullback. -/
theorem continuous_coefficients_pullback_apply
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    (hsmul : JointNeighborhoodContinuous (fun a : R => fun w : W => a • w))
    {m n k : Nat} (E : X → U ≃ₗ[R] (Fin m → R))
    (F : X → V ≃ₗ[R] (Fin n → R)) (L : X → U →ₗ[R] V)
    (hA : ∀ i j, Continuous (fun x => linearCoordinateMatrix (E x) (F x) (L x) i j))
    (a : X → V [⋀^Fin k]→ₗ[R] W)
    (ha : ∀ I, Continuous (fun x => coefficientsWithValues (F x) (a x) I))
    (J : Index m k) :
    Continuous (fun x => coefficientsWithValues (E x)
      (pullbackAlternating (a x) (L x)) J) := by
  have h := continuous_coefficientPullback_apply hadd hmul hWadd hsmul E F L hA
    (fun x => coefficientsWithValues (F x) (a x)) ha J
  simpa only [coefficientPullback_coefficients] using h

/-- Actual coordinate-change equivalences carry continuously varying
coefficients to continuously varying coefficients under the entrywise
continuity condition on their supplied transition matrices. -/
theorem continuous_coordinateChange_apply
    (hadd : JointNeighborhoodContinuous (fun a b : R => a + b))
    (hmul : JointNeighborhoodContinuous (fun a b : R => a * b))
    (hWadd : JointNeighborhoodContinuous (fun a b : W => a + b))
    (hsmul : JointNeighborhoodContinuous (fun a : R => fun w : W => a • w))
    {m n k : Nat} (E : X → V ≃ₗ[R] (Fin m → R))
    (F : X → V ≃ₗ[R] (Fin n → R))
    (hA : ∀ i j, Continuous (fun x =>
      linearCoordinateMatrix (F x) (E x) (LinearMap.id : V →ₗ[R] V) i j))
    (c : X → Index m k → W) (hc : ∀ I, Continuous (fun x => c x I))
    (J : Index n k) :
    Continuous (fun x => coordinateChange (E x) (F x) (c x) J) := by
  change Continuous (fun x => coefficientPullback (F x) (E x)
    (LinearMap.id : V →ₗ[R] V) (c x) J)
  exact continuous_coefficientPullback_apply hadd hmul hWadd hsmul F E
    (fun _ => LinearMap.id) hA c hc J

end Lee.ChoiceFree.ExteriorBasis
end -- Close the original anonymous public section.
end LeeChoiceFreePart78

/-! Part 79: Lee.LinearAlgebra.ChoiceFreeLinearCoordinateMatrices
Source SHA256: deb467f4c87dc31927f3d71af828f009f5db6dbc4e037b79c57187c7d1a61533
-/
section LeeChoiceFreePart79




/-!
# Actual linear coordinate matrices and inverse equations

The existing rectangular coordinate matrix acts by the actual supplied
coordinate maps. Composition and identity therefore give literal finite
matrix-product equations, including both inverse equations for a supplied
linear equivalence. These results hold over any field and use no choice of
coordinates or inverse.
-/

@[expose] public section
set_option autoImplicit false
namespace Lee.ChoiceFree.ExteriorBasis

open FiniteCoordinates Exterior

variable {R U V Z : Type*} [Field R]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup Z] [Module R Z]

/-- A coordinate-valued linear map acts on the explicit finite coordinate sum
by the actual matrix of its values on the supplied frame. -/
theorem linearMap_coordinateSum_matrix {m n : Nat}
    (T : U →ₗ[R] (Fin n → R)) (e : Fin m → U) (c : Fin m → R) :
    T (coordinateSum e c) = matrixLinear (fun i j => T (e j) i) c := by
  funext i
  rw [coordinateSum, linear_map_list_sum, list_sum_apply, List.map_map]
  change ((List.finRange m).map fun j => T (c j • e j) i).sum =
    ((List.finRange m).map fun j => T (e j) i * c j).sum
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  rw [T.map_smul]
  exact mul_comm _ _

/-- The coordinate matrix acts by F after L after the supplied inverse of E. -/
theorem matrixLinear_linearCoordinateMatrix {m n : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : U →ₗ[R] V) (c : Fin m → R) :
    matrixLinear (linearCoordinateMatrix E F L) c = F (L (E.symm c)) := by
  calc
    matrixLinear (linearCoordinateMatrix E F L) c =
        (F.toLinearMap.comp L) (coordinateSum (basisVector E) c) :=
      (linearMap_coordinateSum_matrix (F.toLinearMap.comp L) (basisVector E) c).symm
    _ = F (L (E.symm c)) := by
      rw [coordinateSum_basisVector]
      rfl

theorem matrixLinear_linearCoordinateMatrix_coordinates {m n : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : U →ₗ[R] V) (v : U) :
    matrixLinear (linearCoordinateMatrix E F L) (E v) = F (L v) := by
  rw [matrixLinear_linearCoordinateMatrix, E.symm_apply_apply]

/-- Equality with the actual conjugated native linear map. -/
theorem matrixLinear_linearCoordinateMatrix_eq {m n : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : U →ₗ[R] V) :
    matrixLinear (linearCoordinateMatrix E F L) =
      F.toLinearMap.comp (L.comp E.symm.toLinearMap) := by
  apply LinearMap.ext
  intro c
  exact matrixLinear_linearCoordinateMatrix E F L c

theorem linearCoordinateMatrix_id {n : Nat} (E : U ≃ₗ[R] (Fin n → R)) :
    linearCoordinateMatrix E E (LinearMap.id : U →ₗ[R] U) = identityMatrix n := by
  funext i j
  exact congrFun (coordinates_basisVector E j) i

/-- Rectangular coordinate matrices turn actual map composition into the
literal finite matrix product. -/
theorem linearCoordinateMatrix_comp {m n p : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (G : Z ≃ₗ[R] (Fin p → R)) (L : U →ₗ[R] V) (M : V →ₗ[R] Z) :
    linearCoordinateMatrix E G (M.comp L) =
      matrixProduct (linearCoordinateMatrix F G M) (linearCoordinateMatrix E F L) := by
  funext i j
  symm
  change matrixLinear (linearCoordinateMatrix F G M) (F (L (basisVector E j))) i =
    G (M (L (basisVector E j))) i
  rw [matrixLinear_linearCoordinateMatrix, F.symm_apply_apply]

/-- The matrix of the supplied inverse is an actual right inverse. -/
theorem linearCoordinateMatrix_equiv_right_inverse {m n : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : U ≃ₗ[R] V) :
    matrixProduct (linearCoordinateMatrix E F L.toLinearMap)
      (linearCoordinateMatrix F E L.symm.toLinearMap) = identityMatrix n := by
  rw [← linearCoordinateMatrix_comp F E F L.symm.toLinearMap L.toLinearMap]
  have h : L.toLinearMap.comp L.symm.toLinearMap = (LinearMap.id : V →ₗ[R] V) := by
    apply LinearMap.ext
    intro v
    exact L.apply_symm_apply v
  rw [h, linearCoordinateMatrix_id]

/-- The same supplied inverse also gives the actual left inverse equation. -/
theorem linearCoordinateMatrix_equiv_left_inverse {m n : Nat}
    (E : U ≃ₗ[R] (Fin m → R)) (F : V ≃ₗ[R] (Fin n → R))
    (L : U ≃ₗ[R] V) :
    matrixProduct (linearCoordinateMatrix F E L.symm.toLinearMap)
      (linearCoordinateMatrix E F L.toLinearMap) = identityMatrix m :=
  linearCoordinateMatrix_equiv_right_inverse F E L.symm

end Lee.ChoiceFree.ExteriorBasis
end -- Close the original anonymous public section.
end LeeChoiceFreePart79

