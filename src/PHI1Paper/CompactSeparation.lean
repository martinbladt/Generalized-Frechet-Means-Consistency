module

public import PHI1ACFree.CompactArgminCompactness
public import PHI1Paper.ObjectiveTopology
public import PHI1Paper.ExtendedBounds
public import PHI1Paper.LossFamilySeparation

@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
variable {X : Type u}

/-- Compact continuous objective families have a common pair gap.
No uniform modulus is part of the hypotheses. -/
theorem epi_pair_of_continuous (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {K : Set X} (hK : HasFiniteCutOpenSubcovers.{u,u} d K)
    (A : Set (X → C)) (hA : HasObjectiveUniformSubcovers.{u,u} K A)
    (hCont : ∀ f ∈ A, CutContinuousOn d K f)
    (hUnique : ∀ f ∈ A, UniqueMinOn K f) {ε : Q} (hε : 0 < ε) :
    ∃ δ : Q, 0 < δ ∧ ∀ f ∈ A, ∀ m ∈ cutArgminSet f K, ∀ x ∈ K, ∀ y ∈ K,
      q ε ≤ d.dist x y → f m+f m+q δ ≤ f x+f y :=
  epi_pair em d hK A hA (fun f hf => continuousOn_uniformScalarModulus d hK (hCont f hf)) hUnique hε

/-- The positive-gap formulation for every positive cut-real distance. -/
theorem epi_of_continuous (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {K : Set X} (hK : HasFiniteCutOpenSubcovers.{u,u} d K)
    (A : Set (X → C)) (hA : HasObjectiveUniformSubcovers.{u,u} K A)
    (hCont : ∀ f ∈ A, CutContinuousOn d K f)
    (hUnique : ∀ f ∈ A, UniqueMinOn K f) {ε : C} (hε : HasPositiveLowerBound ε) :
    ∃ δ : Q, 0 < δ ∧ ∀ f ∈ A, ∀ m ∈ cutArgminSet f K, ∀ x ∈ K,
      ε ≤ d.dist x m → f m+q δ ≤ f x := by
  obtain ⟨r,hr,hR⟩ := hε
  obtain ⟨δ,hδ,hGap⟩ := epi em d hK A hA
    (fun f hf => continuousOn_uniformScalarModulus d hK (hCont f hf)) hUnique hr
  exact ⟨δ,hδ,fun f hf m hm x hx hFar => hGap f hf m hm x hx
    ((ofBase_le_of_lower hR).trans hFar)⟩

/-- Objective differences at the points outside the epsilon neighborhood
of a minimum. Quantifying over minima avoids constructing a selector. -/
def objectiveSeparationValues (d : DistanceData C X) (K : Set X) (f : X → C) (ε : C) : Set C :=
  {v | ∃ m ∈ cutArgminSet f K, ∃ x ∈ K, ε ≤ d.dist x m ∧ v = f x-f m}

/-- The actual nested separation infimum from the compact-family lemma. -/
def compactFamilySeparation (d : DistanceData C X) (K : Set X) (A : Set (X → C)) (ε : C) : Set Q :=
  extendedInfimumFamily (fun f : A => extendedInfimum (objectiveSeparationValues d K f.val ε))

theorem compactFamilySeparation_eq_flat (d : DistanceData C X) (K : Set X)
    (A : Set (X → C)) (ε : C) :
    compactFamilySeparation d K A ε =
      extendedInfimum {v | ∃ f : A, v ∈ objectiveSeparationValues d K f.val ε} :=
  extendedInfimumFamily_eq_flat _

theorem objectiveSeparationValues_nonnegative (d : DistanceData C X) (K : Set X)
    (f : X → C) (ε : C) : ∀ v ∈ objectiveSeparationValues d K f ε, 0 ≤ v := by
  rintro v ⟨m,hm,x,hx,_,rfl⟩
  exact sub_nonneg.mpr (hm.2 x hx)

/-- Empty competitor sets have exactly the article's +infinity value. -/
theorem objectiveSeparation_empty_infimum (d : DistanceData C X) (K : Set X)
    (f : X → C) (ε : C)
    (hEmpty : ∀ m ∈ cutArgminSet f K, ∀ x ∈ K, ¬ ε ≤ d.dist x m) :
    extendedInfimum (objectiveSeparationValues d K f ε) = univ := by
  have hSet : objectiveSeparationValues d K f ε = ∅ := by
    apply Set.ext
    intro v
    constructor
    · rintro ⟨m,hm,x,hx,hFar,_⟩
      exact (hEmpty m hm x hx hFar).elim
    · intro h; exact h.elim
  rw [hSet,extendedInfimum_empty]

/-- For a unique attained minimum, quantification over all minimizers
gives exactly the usual competitor-value set for that minimum. -/
theorem objectiveSeparationValues_eq_of_unique
    (d : DistanceData C X) (K : Set X) (f : X → C) (ε : C)
    {m : X} (hm : IsCutMinOn f K m) (hUnique : ∀ x, IsCutMinOn f K x → x = m) :
    objectiveSeparationValues d K f ε =
      (fun x => f x-f m) '' {x | x ∈ K ∧ ε ≤ d.dist x m} := by
  apply Set.ext
  intro v
  constructor
  · rintro ⟨m',hm',x,hx,hFar,hv⟩
    rw [hUnique m' hm'] at hFar hv
    exact ⟨x,⟨hx,hFar⟩,hv.symm⟩
  · rintro ⟨x,⟨hx,hFar⟩,rfl⟩
    exact ⟨m,hm,x,hx,hFar,rfl⟩

/-- Article `epi` with its actual nested extended infimum, derived from
topological continuity and compactness. Strict positivity means that
zero belongs to the strict lower cut. -/
theorem epi_extended (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {K : Set X} (hK : HasFiniteCutOpenSubcovers.{u,u} d K)
    (A : Set (X → C)) (hA : HasObjectiveUniformSubcovers.{u,u} K A)
    (hCont : ∀ f ∈ A, CutContinuousOn d K f)
    (hUnique : ∀ f ∈ A, UniqueMinOn K f) {ε : C} (hε : HasPositiveLowerBound ε) :
    (0 : Q) ∈ compactFamilySeparation d K A ε := by
  rw [compactFamilySeparation_eq_flat,zero_mem_extendedInfimum_iff]
  obtain ⟨δ,hδ,hGap⟩ := epi_of_continuous em d hK A hA hCont hUnique hε
  refine ⟨δ,hδ,?_⟩
  rintro v ⟨f,m,hm,x,hx,hFar,rfl⟩
  exact (le_sub_iff_add_le).mpr (by
    simpa only [_root_.add_comm] using hGap f.val f.property m hm x hx hFar)

/-- The same endpoint stated directly with open covers in the actual
uniform topology, rather than a separate compactness abbreviation. -/
theorem epi_extended_of_topology_covers (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {K : Set X} (hK : HasFiniteCutOpenSubcovers.{u,u} d K)
    (A : Set (X → C))
    (hA : ∀ (I : Type u) (U : I → Set A),
      (∀ i, @IsOpen A (objectiveUniformTopology K A) (U i)) →
      (∀ f : A, ∃ i, f ∈ U i) → ∃ L : List I, ∀ f : A, ∃ i ∈ L, f ∈ U i)
    (hCont : ∀ f ∈ A, CutContinuousOn d K f)
    (hUnique : ∀ f ∈ A, UniqueMinOn K f) {ε : C} (hε : HasPositiveLowerBound ε) :
    (0 : Q) ∈ compactFamilySeparation d K A ε :=
  epi_extended em d hK A ((hasObjectiveUniformSubcovers_iff_topology_covers K A).mpr hA)
    hCont hUnique hε

/-- At-most-one population minimizer is sufficient: compactness and
topological continuity derive the existence part uniformly in the family. -/
theorem epi_extended_of_atMostOne (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {K : Set X} (hK : HasFiniteCutOpenSubcovers.{u,u} d K)
    (hKne : K.Nonempty) (A : Set (X → C))
    (hA : HasObjectiveUniformSubcovers.{u,u} K A)
    (hCont : ∀ f ∈ A, CutContinuousOn d K f)
    (hUnique : ∀ f ∈ A, ∀ x ∈ cutArgminSet f K, ∀ y ∈ cutArgminSet f K, x = y)
    {ε : C} (hε : HasPositiveLowerBound ε) :
    (0 : Q) ∈ compactFamilySeparation d K A ε := by
  apply epi_extended em d hK A hA hCont _ hε
  intro f hf
  obtain ⟨m,hm⟩ := continuousOn_exists_min em d hK hKne (hCont f hf)
  exact ⟨m,hm,fun x hx => hUnique f hf x hx m hm⟩

end PhiMeans.ChoiceFree.PHI1
