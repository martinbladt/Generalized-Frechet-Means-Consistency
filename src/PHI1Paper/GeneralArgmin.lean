module

public import PHI1Paper.CenteredHausdorff
public import PHI1Paper.CompactLocalization

@[expose] public section

/-! # The general H1--H4 argmin theorem

Population minima and their common upper envelope are actual cut infima and
suprema. All minimizers remain relational, including the nonunique case.
The hypotheses ensure empirical attainment only eventually; the literal
Hausdorff supremum is consequently constructed on a uniformly valid tail.
-/
namespace PhiMeans.ChoiceFree.PHI1

open PHI1ACFree.CompactAnalysis
open Set BracketedReal
set_option autoImplicit false
universe u v
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

variable {X : Type u} {T : Type v}

theorem argminNegativeObjective_nonempty (F : X → C)
    (hMin : (cutArgminSet F univ).Nonempty) : ∃ t : C, ∃ x, t = -F x := by
  obtain ⟨x,_⟩ := hMin
  exact ⟨-F x,x,rfl⟩

theorem argminNegativeObjective_bounded (F : X → C)
    (hMin : (cutArgminSet F univ).Nonempty) :
    ∃ M : C, ∀ t : C, (∃ x, t = -F x) → t ≤ M := by
  obtain ⟨m,hm⟩ := hMin
  refine ⟨-F m,fun t ht => ?_⟩
  obtain ⟨x,rfl⟩ := ht
  exact neg_le_neg (hm.2 x trivial)

/-- The population minimum value as an actual cut infimum. No minimizer
is extracted from the proposition asserting attainment. -/
def argminMinimumValue (em : ∀ P : Prop, P ∨ ¬ P) (F : X → C)
    (hMin : (cutArgminSet F univ).Nonempty) : C :=
  -cutSupOfBoundedEM em (fun t => ∃ x, t = -F x)
    (argminNegativeObjective_nonempty F hMin) (argminNegativeObjective_bounded F hMin)

theorem argminMinimumValue_isGLB (em : ∀ P : Prop, P ∨ ¬ P) (F : X → C)
    (hMin : (cutArgminSet F univ).Nonempty) :
    IsGLB (Set.range F) (argminMinimumValue em F hMin) := by
  have H := cutSupOfBoundedEM_spec em (fun t => ∃ x, t = -F x)
    (argminNegativeObjective_nonempty F hMin) (argminNegativeObjective_bounded F hMin)
  constructor
  · intro t ht
    obtain ⟨x,rfl⟩ := ht
    have h := H.1 _ ⟨x,rfl⟩
    change -cutSupOfBoundedEM em _ _ _ ≤ F x
    simpa only [neg_neg] using neg_le_neg h
  · intro a ha
    have h := H.2 (-a) (fun t ht => by
      obtain ⟨x,rfl⟩ := ht
      exact neg_le_neg (ha ⟨x,rfl⟩))
    change a ≤ -cutSupOfBoundedEM em _ _ _
    simpa only [neg_neg] using neg_le_neg h

theorem argminMinimumValue_eq (em : ∀ P : Prop, P ∨ ¬ P) (F : X → C)
    (hMin : (cutArgminSet F univ).Nonempty) {m : X}
    (hm : m ∈ cutArgminSet F univ) : argminMinimumValue em F hMin = F m := by
  apply BracketedReal.le_antisymm
  · exact (argminMinimumValue_isGLB em F hMin).1 ⟨m,rfl⟩
  · apply (argminMinimumValue_isGLB em F hMin).2
    intro a ha
    obtain ⟨x,rfl⟩ := ha
    exact hm.2 x trivial

/-- The actual common minimum-value supremum M in H1. Its boundedness is
a proposition, and its construction uses no minimizer map. -/
def argminMinimumSup (em : ∀ P : Prop, P ∨ ¬ P) (F : T → X → C)
    (hT : Nonempty T) (hMin : ∀ t, (cutArgminSet (F t) univ).Nonempty)
    (hBound : ∃ M : C, ∀ t, argminMinimumValue em (F t) (hMin t) ≤ M) : C :=
  cutSupOfBoundedEM em (fun a => ∃ t, argminMinimumValue em (F t) (hMin t) = a)
    (by obtain ⟨t⟩ := hT; exact ⟨_,t,rfl⟩)
    (by obtain ⟨M,hM⟩ := hBound; exact ⟨M,fun a ha => by obtain ⟨t,rfl⟩ := ha; exact hM t⟩)

theorem argminMinimumSup_isLUB (em : ∀ P : Prop, P ∨ ¬ P) (F : T → X → C)
    (hT : Nonempty T) (hMin : ∀ t, (cutArgminSet (F t) univ).Nonempty)
    (hBound : ∃ M : C, ∀ t, argminMinimumValue em (F t) (hMin t) ≤ M) :
    IsLUB (Set.range (fun t => argminMinimumValue em (F t) (hMin t)))
      (argminMinimumSup em F hT hMin hBound) := by
  have H := cutSupOfBoundedEM_spec em
    (fun a => ∃ t, argminMinimumValue em (F t) (hMin t) = a)
    (by obtain ⟨t⟩ := hT; exact ⟨_,t,rfl⟩)
    (by obtain ⟨M,hM⟩ := hBound; exact ⟨M,fun a ha => by obtain ⟨t,rfl⟩ := ha; exact hM t⟩)
  exact ⟨fun _ ha => H.1 _ ha,fun _ ha => H.2 _ (fun _ hx => ha hx)⟩

/-- A lower bound for the actual point-to-set distance is exactly the
same lower bound for every distance to the nonempty set. -/
theorem le_pointSetDistance_iff (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (x : X) (S : Set X) (hS : S.Nonempty) (a : C) :
    a ≤ pointSetDistance em d x S hS ↔ ∀ y ∈ S, a ≤ d.dist x y := by
  constructor
  · exact fun h y hy => h.trans (pointSetDistance_le em d x S hS hy)
  · intro h
    apply (pointSetDistance_isGLB em d x S hS).2
    intro b hb
    obtain ⟨y,hy,rfl⟩ := hb
    exact h y hy

/-- H3 in its uniform rational-accuracy formulation, simultaneously in
the index and the point. No error supremum is assumed finite at early n. -/
def ArgminUniformConvergence (A : Set X) (F : T → X → C)
    (G : ℕ → T → X → C) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t, ∀ x ∈ A,
    cutDistanceData.dist (G n t x) (F t x) ≤ q ε

/-- The uniformly valid tail supplied by the general theorem. -/
def ArgminCompactTail (d : DistanceData C X) (G : ℕ → T → X → C)
    (A : Set X) (N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ t,
    (cutArgminSet (G n t) univ).Nonempty ∧
    HasFiniteCutOpenSubcovers.{u,u} d (cutArgminSet (G n t) univ) ∧
    cutArgminSet (G n t) univ ⊆ A

/-- H1--H3 and compact continuity already imply eventual attainment,
compactness and the same common trap, without uniqueness of population
minimizers and without imposing properness beyond the supplied compact A. -/
theorem argmin_eventually_nonempty_compact_of_moduli
    (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X)
    (F : T → X → C) (G : ℕ → T → X → C) (A : Set X)
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d A)
    (hMin : ∀ t, (cutArgminSet (F t) univ).Nonempty)
    (hIn : ∀ t, cutArgminSet (F t) univ ⊆ A)
    (M : C) (hM : ∀ t, ∀ m ∈ cutArgminSet (F t) univ, F t m ≤ M)
    (hTrap : ∃ N : ℕ, ∀ n ≥ N, ∀ t, ∀ y ∉ A, M+1 ≤ G n t y)
    (hMod : ∀ n t, CutUniformScalarModulus d A (G n t))
    (hUniform : ArgminUniformConvergence A F G) :
    ∃ N : ℕ, ArgminCompactTail d G A N := by
  obtain ⟨r,hr,hrr⟩ := UniformSimpleApproximation.exists_rational_half
    (ConstructiveRational.zero_lt_fraction_one : (0 : Q) < 1)
  change r+r = (1 : Q) at hrr
  have hr1 : r < 1 := by rw [← hrr]; exact lt_add_of_pos_right _ hr
  obtain ⟨N₀,hN₀⟩ := hTrap
  obtain ⟨N₁,hN₁⟩ := hUniform r hr
  refine ⟨max N₀ N₁,fun n hn t => ?_⟩
  obtain ⟨m,hm⟩ := hMin t
  have hmA := hIn t hm
  have hAnchor : G n t m ≤ M+q r :=
    (((cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hr.le)).mp
      (hN₁ n ((le_max_right _ _).trans hn) t m hmA)).1).trans
      (BracketedReal.add_le_add (hM t m hm) le_rfl)
  have hSublevel (x : X) (hx : G n t x ≤ G n t m) : x ∈ A := by
    rcases em (x ∈ A) with h | h
    · exact h
    · have hFalse : M+q (1 : Q) ≤ M+q r :=
        (hN₀ n ((le_max_left _ _).trans hn) t x h).trans (hx.trans hAnchor)
      exact ((not_le_of_gt hr1) (ofBase_le_iff.mp (cut_le_of_add_left_le hFalse))).elim
  obtain ⟨hNe,hC⟩ := cutArgminSet_univ_nonempty_compact_of_sublevelTrap_of_em
    d hCompact (hMod n t) em m hmA hSublevel
  exact ⟨hNe,hC,fun x hx => hSublevel x (hx.2 m trivial)⟩

/-- H4 together with H3 controls every global empirical minimizer. The
population set can contain arbitrarily many points; no selector occurs. -/
theorem argmin_eventually_near_of_uniform_gap
    (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X)
    (F : T → X → C) (G : ℕ → T → X → C) (A : Set X)
    (hMin : ∀ t, (cutArgminSet (F t) univ).Nonempty)
    (hIn : ∀ t, cutArgminSet (F t) univ ⊆ A)
    (hTrap : ∃ N : ℕ, ∀ n ≥ N, ∀ t, cutArgminSet (G n t) univ ⊆ A)
    (hUniform : ArgminUniformConvergence A F G)
    (hGap : ∀ ε : Q, 0 < ε → ∃ δ : Q, 0 < δ ∧
      ∀ t, ∀ x ∈ A,
        q ε ≤ pointSetDistance em d x (cutArgminSet (F t) univ) (hMin t) →
        argminMinimumValue em (F t) (hMin t)+q δ ≤ F t x) :
    ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t,
      ∀ x ∈ cutArgminSet (G n t) univ,
        ∃ m ∈ cutArgminSet (F t) univ, d.dist x m ≤ q ε := by
  intro ε hε
  obtain ⟨δ,hδ,hGapδ⟩ := hGap ε hε
  obtain ⟨s,hs,hss⟩ := UniformSimpleApproximation.exists_rational_half hδ
  obtain ⟨η,hη,hηη⟩ := UniformSimpleApproximation.exists_rational_half hs
  have hsδ : s < δ := by rw [← hss]; exact lt_add_of_pos_right _ hs
  obtain ⟨N₀,hN₀⟩ := hTrap
  obtain ⟨N₁,hN₁⟩ := hUniform η hη
  refine ⟨max N₀ N₁,fun n hn t x hx => ?_⟩
  rcases em (∃ m ∈ cutArgminSet (F t) univ, d.dist x m ≤ q ε) with hNear | hNot
  · exact hNear
  · have hxA := hN₀ n ((le_max_left _ _).trans hn) t hx
    have hFar : q ε ≤ pointSetDistance em d x (cutArgminSet (F t) univ) (hMin t) := by
      apply (le_pointSetDistance_iff em d x _ (hMin t) _).mpr
      intro m hm
      exact FiniteMeasurablePartition.cut_le_of_not_ge (fun h => hNot ⟨m,hm,h⟩)
    obtain ⟨m,hm⟩ := hMin t
    have hη0 : (0 : C) ≤ q η := ofBase_le_iff.mpr hη.le
    have hxClose := (cutDistanceData_dist_le_iff hη0).mp
      (hN₁ n ((le_max_right _ _).trans hn) t x hxA)
    have hmClose := (cutDistanceData_dist_le_iff hη0).mp
      (hN₁ n ((le_max_right _ _).trans hn) t m (hIn t hm))
    have hUpper : F t x ≤ F t m+q s := calc
      _ ≤ G n t x+q η := hxClose.2
      _ ≤ G n t m+q η := BracketedReal.add_le_add (hx.2 m trivial) le_rfl
      _ ≤ (F t m+q η)+q η := BracketedReal.add_le_add hmClose.1 le_rfl
      _ = F t m+q s := by rw [_root_.add_assoc, ← ofBase_add,hηη]
    have hLower := hGapδ t x hxA hFar
    rw [argminMinimumValue_eq em (F t) (hMin t) hm] at hLower
    exact ((not_le_of_gt hsδ) (ofBase_le_iff.mp
      (cut_le_of_add_left_le (hLower.trans hUpper)))).elim

/-- The literal family supremum for a tail on which all empirical argmin
sets are nonempty compact. Its finiteness is proved by the theorem below. -/
def argminTailHausdorffSup (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (F : T → X → C) (G : ℕ → T → X → C)
    (N : ℕ) (hT : Nonempty T)
    (hMin : ∀ t, (cutArgminSet (F t) univ).Nonempty)
    (hEmp : ∀ n t, (cutArgminSet (G (n+N) t) univ).Nonempty ∧
      HasFiniteCutOpenSubcovers.{u,u} d (cutArgminSet (G (n+N) t) univ))
    (hBound : ∀ n, ∃ B : C, ∀ t,
      oneSidedHausdorff em d (cutArgminSet (G (n+N) t) univ)
        (cutArgminSet (F t) univ) (hEmp n t).1 (hEmp n t).2 (hMin t) ≤ B)
    (n : ℕ) : C :=
  familyHausdorffSup em d (fun t => cutArgminSet (G (n+N) t) univ)
    (fun t => cutArgminSet (F t) univ) (hEmp n) hMin hT (hBound n)

theorem argminTailHausdorffSup_isLUB (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (F : T → X → C) (G : ℕ → T → X → C)
    (N : ℕ) (hT : Nonempty T)
    (hMin : ∀ t, (cutArgminSet (F t) univ).Nonempty)
    (hEmp : ∀ n t, (cutArgminSet (G (n+N) t) univ).Nonempty ∧
      HasFiniteCutOpenSubcovers.{u,u} d (cutArgminSet (G (n+N) t) univ))
    (hBound : ∀ n, ∃ B : C, ∀ t,
      oneSidedHausdorff em d (cutArgminSet (G (n+N) t) univ)
        (cutArgminSet (F t) univ) (hEmp n t).1 (hEmp n t).2 (hMin t) ≤ B)
    (n : ℕ) :
    IsLUB (Set.range (fun t => oneSidedHausdorff em d (cutArgminSet (G (n+N) t) univ)
      (cutArgminSet (F t) univ) (hEmp n t).1 (hEmp n t).2 (hMin t)))
      (argminTailHausdorffSup em d F G N hT hMin hEmp hBound n) := by
  apply familyHausdorffSup_isLUB

/-- Deterministic H1--H4 conclusion with an actual scalar Hausdorff
supremum on a uniformly valid tail. Moduli will be derived from the
article's topological continuity assumptions in the public adapter. -/
theorem argmin_Hausdorff_of_moduli
    (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X)
    (F : T → X → C) (G : ℕ → T → X → C) (hT : Nonempty T) (A : Set X)
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d A)
    (hMin : ∀ t, (cutArgminSet (F t) univ).Nonempty)
    (hIn : ∀ t, cutArgminSet (F t) univ ⊆ A)
    (M : C) (hM : ∀ t, ∀ m ∈ cutArgminSet (F t) univ, F t m ≤ M)
    (hTrap : ∃ N : ℕ, ∀ n ≥ N, ∀ t, ∀ y ∉ A, M+1 ≤ G n t y)
    (hMod : ∀ n t, CutUniformScalarModulus d A (G n t))
    (hUniform : ArgminUniformConvergence A F G)
    (hGap : ∀ ε : Q, 0 < ε → ∃ δ : Q, 0 < δ ∧
      ∀ t, ∀ x ∈ A,
        q ε ≤ pointSetDistance em d x (cutArgminSet (F t) univ) (hMin t) →
        argminMinimumValue em (F t) (hMin t)+q δ ≤ F t x) :
    ∃ N : ℕ,
    ∃ hEmp : ∀ n t, (cutArgminSet (G (n+N) t) univ).Nonempty ∧
      HasFiniteCutOpenSubcovers.{u,u} d (cutArgminSet (G (n+N) t) univ),
    ∃ hBound : ∀ n, ∃ B : C, ∀ t,
      oneSidedHausdorff em d (cutArgminSet (G (n+N) t) univ)
        (cutArgminSet (F t) univ) (hEmp n t).1 (hEmp n t).2 (hMin t) ≤ B,
      (∀ n t, cutArgminSet (G (n+N) t) univ ⊆ A) ∧
      CutConvergesTo (argminTailHausdorffSup em d F G N hT hMin hEmp hBound) 0 := by
  obtain ⟨N₀,hValid⟩ := argmin_eventually_nonempty_compact_of_moduli em d F G A
    hCompact hMin hIn M hM hTrap hMod hUniform
  have hNear := argmin_eventually_near_of_uniform_gap em d F G A hMin hIn
    ⟨N₀,fun n hn t => (hValid n hn t).2.2⟩ hUniform hGap
  obtain ⟨N₁,hNear₁⟩ := hNear 1 ConstructiveRational.zero_lt_fraction_one
  let N := max N₀ N₁
  have hIndex₀ (n : ℕ) : N₀ ≤ n+N := (le_max_left N₀ N₁).trans (Nat.le_add_left N n)
  have hIndex₁ (n : ℕ) : N₁ ≤ n+N := (le_max_right N₀ N₁).trans (Nat.le_add_left N n)
  let hEmp (n : ℕ) (t : T) : (cutArgminSet (G (n+N) t) univ).Nonempty ∧
      HasFiniteCutOpenSubcovers.{u,u} d (cutArgminSet (G (n+N) t) univ) :=
    ⟨(hValid (n+N) (hIndex₀ n) t).1,(hValid (n+N) (hIndex₀ n) t).2.1⟩
  have hBound (n : ℕ) : ∃ B : C, ∀ t,
      oneSidedHausdorff em d (cutArgminSet (G (n+N) t) univ)
        (cutArgminSet (F t) univ) (hEmp n t).1 (hEmp n t).2 (hMin t) ≤ B := by
    refine ⟨q 1,fun t => oneSidedHausdorff_le_of_near em d _ _
      (hEmp n t).1 (hEmp n t).2 (hMin t) (hNear₁ (n+N) (hIndex₁ n) t)⟩
  refine ⟨N,hEmp,hBound,(fun n t => (hValid (n+N) (hIndex₀ n) t).2.2),?_⟩
  apply cutConvergesTo_iff_dist.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := hNear ε hε
  refine ⟨K,fun n hn => ?_⟩
  have hSmall := familyHausdorffSup_le_of_near em d
    (fun t => cutArgminSet (G (n+N) t) univ) (fun t => cutArgminSet (F t) univ)
    (hEmp n) hMin hT (hBound n) (hK (n+N) (hn.trans (Nat.le_add_right n N)))
  have hNonnegative := familyHausdorffSup_nonnegative em d
    (fun t => cutArgminSet (G (n+N) t) univ) (fun t => cutArgminSet (F t) univ)
    (hEmp n) hMin hT (hBound n)
  apply (cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hε.le)).mpr
  refine ⟨?_,?_⟩
  · rw [_root_.zero_add]
    exact hSmall
  · exact hNonnegative.trans (le_add_of_nonneg_right (ofBase_le_iff.mpr hε.le))

end PhiMeans.ChoiceFree.PHI1
