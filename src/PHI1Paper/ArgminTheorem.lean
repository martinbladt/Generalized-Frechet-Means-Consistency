module

public import PHI1Paper.GeneralArgmin
public import PHI1ACFree.CompactContinuity
public import PHI1Paper.ExtendedBounds

@[expose] public section

/-! # PHI1's H1--H4 theorem with actual extended bounds

H1 uses actual finite minimum values and their supremum. H2 uses an actual
extended infimum, including its empty-set convention. H3 uses the actual
extended supremum of all objective errors. H4 uses the actual extended
infimum of gaps outside neighbourhoods of the entire population argmin.
Only ordinary topological continuity, not supplied moduli, is assumed.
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

/-- Constructive binary minimum, expressed through the native cut join. -/
def argminBinaryMin (a b : C) : C := -((-a) ⊔ (-b))

theorem le_argminBinaryMin_iff (a b c : C) :
    a ≤ argminBinaryMin b c ↔ a ≤ b ∧ a ≤ c := by
  constructor
  · intro h
    have hb : argminBinaryMin b c ≤ b := by
      simpa only [argminBinaryMin,neg_neg] using
        (neg_le_neg (le_sup_left : -b ≤ (-b) ⊔ (-c)))
    have hc : argminBinaryMin b c ≤ c := by
      simpa only [argminBinaryMin,neg_neg] using
        (neg_le_neg (le_sup_right : -c ≤ (-b) ⊔ (-c)))
    exact ⟨h.trans hb,h.trans hc⟩
  · intro h
    have h' : (-b) ⊔ (-c) ≤ -a := sup_le (neg_le_neg h.1) (neg_le_neg h.2)
    simpa only [argminBinaryMin,neg_neg] using neg_le_neg h'

/-- The literal extended infimum in H2; empty complements give +infinity. -/
def argminExteriorInfimum (F : T → X → C) (G : ℕ → T → X → C)
    (A : Set X) (n : ℕ) : Set Q :=
  extendedInfimum {a | ∃ t, ∃ y ∉ A, a = argminBinaryMin (G n t y) (F t y)}

theorem argminExteriorInfimum_lower_iff (F : T → X → C)
    (G : ℕ → T → X → C) (A : Set X) (n : ℕ) (b : C) :
    finiteLowerCut b ⊆ argminExteriorInfimum F G A n ↔
      ∀ t, ∀ y ∉ A, b ≤ G n t y ∧ b ≤ F t y := by
  unfold argminExteriorInfimum
  rw [finiteLowerCut_subset_extendedInfimum_iff]
  constructor
  · intro h t y hy
    exact (le_argminBinaryMin_iff b _ _).mp (h _ ⟨t,y,hy,rfl⟩)
  · intro h a ha
    obtain ⟨t,y,hy,rfl⟩ := ha
    exact (le_argminBinaryMin_iff b _ _).mpr (h t y hy)

/-- Actual extended supremum of the joint objective error at prefix n. -/
def argminObjectiveErrorSup (F : T → X → C) (G : ℕ → T → X → C)
    (A : Set X) (n : ℕ) : Set Q :=
  extendedSupremum {a | ∃ t, ∃ x ∈ A, a = cutDistanceData.dist (G n t x) (F t x)}

theorem argminObjectiveErrorSup_upper_iff (F : T → X → C)
    (G : ℕ → T → X → C) (A : Set X) (n : ℕ) (b : C) :
    argminObjectiveErrorSup F G A n ⊆ finiteLowerCut b ↔
      ∀ t, ∀ x ∈ A, cutDistanceData.dist (G n t x) (F t x) ≤ b := by
  unfold argminObjectiveErrorSup
  rw [extendedSupremum_subset_finiteLowerCut_iff]
  constructor
  · exact fun h t x hx => h _ ⟨t,x,hx,rfl⟩
  · intro h a ha
    obtain ⟨t,x,hx,rfl⟩ := ha
    exact h t x hx

theorem argminObjectiveErrorSup_nonnegative (F : T → X → C)
    (G : ℕ → T → X → C) (A : Set X) (hT : Nonempty T)
    (hA : A.Nonempty) (n : ℕ) : finiteLowerCut 0 ⊆ argminObjectiveErrorSup F G A n := by
  obtain ⟨t⟩ := hT
  obtain ⟨x,hx⟩ := hA
  intro r hr
  exact ⟨_,⟨t,x,hx,rfl⟩,cutDistanceData.nonnegative (G n t x) (F t x) r hr⟩

/-- H3's actual error-supremum convergence is exactly the uniform
rational-accuracy predicate. Nonnegativity of the error supplies the
other side of convergence at zero. -/
theorem argminUniformConvergence_iff_errorSup (F : T → X → C)
    (G : ℕ → T → X → C) (A : Set X) :
    ArgminUniformConvergence A F G ↔
      ∀ η : C, HasPositiveLowerBound η → ∃ N : ℕ, ∀ n ≥ N,
        argminObjectiveErrorSup F G A n ⊆ finiteLowerCut η := by
  constructor
  · intro h η hη
    obtain ⟨r,hr,hLower⟩ := hη
    obtain ⟨N,hN⟩ := h r hr
    refine ⟨N,fun n hn => (argminObjectiveErrorSup_upper_iff F G A n η).mpr ?_⟩
    exact fun t x hx => (hN n hn t x hx).trans (ofBase_le_of_lower hLower)
  · intro h ε hε
    obtain ⟨N,hN⟩ := h (q ε) (ofBase_hasPositiveLowerBound hε)
    exact ⟨N,fun n hn => (argminObjectiveErrorSup_upper_iff F G A n (q ε)).mp (hN n hn)⟩

/-- The gap values for one parameter, with the whole nonempty argmin
set in the distance constraint. -/
def argminGapValues (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X)
    (F : T → X → C) (hMin : ∀ t, (cutArgminSet (F t) univ).Nonempty)
    (A : Set X) (ε : C) (t : T) : Set C :=
  {a | ∃ x ∈ A,
    ε ≤ pointSetDistance em d x (cutArgminSet (F t) univ) (hMin t) ∧
    a = F t x-argminMinimumValue em (F t) (hMin t)}

/-- The actual extended separation gap Delta(epsilon) in H4. -/
def argminSeparationInfimum (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X)
    (F : T → X → C) (hMin : ∀ t, (cutArgminSet (F t) univ).Nonempty)
    (A : Set X) (ε : C) : Set Q :=
  extendedInfimum {a | ∃ t, a ∈ argminGapValues em d F hMin A ε t}

/-- The family-wide gap is literally the nested extended infimum.
An empty competitor set at any individual parameter contributes +infinity. -/
theorem argminSeparationInfimum_eq_nested (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (F : T → X → C)
    (hMin : ∀ t, (cutArgminSet (F t) univ).Nonempty) (A : Set X) (ε : C) :
    argminSeparationInfimum em d F hMin A ε =
      extendedInfimumFamily (fun t => extendedInfimum (argminGapValues em d F hMin A ε t)) :=
  (extendedInfimumFamily_eq_flat (argminGapValues em d F hMin A ε)).symm

/-- The finite minimum subtraction has the intended lower-bound semantics. -/
theorem argminGapValues_infimum_lower_iff (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (F : T → X → C)
    (hMin : ∀ t, (cutArgminSet (F t) univ).Nonempty) (A : Set X) (ε b : C) (t : T) :
    finiteLowerCut b ⊆ extendedInfimum (argminGapValues em d F hMin A ε t) ↔
      ∀ x ∈ A, ε ≤ pointSetDistance em d x (cutArgminSet (F t) univ) (hMin t) →
        argminMinimumValue em (F t) (hMin t)+b ≤ F t x := by
  rw [finiteLowerCut_subset_extendedInfimum_iff]
  constructor
  · intro h x hx hFar
    have H := le_sub_iff_add_le.mp (h _ ⟨x,hx,hFar,rfl⟩)
    simpa only [_root_.add_comm] using H
  · intro h a ha
    obtain ⟨x,hx,hFar,rfl⟩ := ha
    apply le_sub_iff_add_le.mpr
    simpa only [_root_.add_comm] using h x hx hFar

theorem argminSeparationInfimum_pos_iff (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) (F : T → X → C)
    (hMin : ∀ t, (cutArgminSet (F t) univ).Nonempty) (A : Set X) (ε : C) :
    (0 : Q) ∈ argminSeparationInfimum em d F hMin A ε ↔
      ∃ δ : Q, 0 < δ ∧ ∀ t, ∀ x ∈ A,
        ε ≤ pointSetDistance em d x (cutArgminSet (F t) univ) (hMin t) →
        argminMinimumValue em (F t) (hMin t)+q δ ≤ F t x := by
  unfold argminSeparationInfimum
  rw [zero_mem_extendedInfimum_iff]
  constructor
  · rintro ⟨δ,hδ,h⟩
    refine ⟨δ,hδ,fun t x hx hFar => ?_⟩
    have H := le_sub_iff_add_le.mp (h _ ⟨t,x,hx,hFar,rfl⟩)
    simpa only [_root_.add_comm] using H
  · rintro ⟨δ,hδ,h⟩
    refine ⟨δ,hδ,fun a ha => ?_⟩
    obtain ⟨t,x,hx,hFar,rfl⟩ := ha
    apply le_sub_iff_add_le.mpr
    simpa only [_root_.add_comm] using h t x hx hFar

/-- PHI1 Lemma `argmin`, with H1--H4 expressed using actual finite and
extended extrema. The Heine--Borel premise and population continuity are
retained from the article, although the proof needs only the supplied
compact trap and continuity of the empirical objectives on it. No unique
minimizers, given moduli, chosen witnesses or early empirical attainment
are assumed. The conclusion constructs the literal supremum on a valid tail. -/
theorem argmin_Hausdorff
    (em : ∀ P : Prop, P ∨ ¬ P) (d : DistanceData C X) (_hProper : ProperMetric d)
    (F : T → X → C) (G : ℕ → T → X → C) (hT : Nonempty T)
    (_hF : ∀ t, @Continuous X C (cutDistanceTopology d) (cutDistanceTopology cutDistanceData) (F t))
    (hG : ∀ n t, @Continuous X C (cutDistanceTopology d) (cutDistanceTopology cutDistanceData) (G n t))
    (hH1 : ∀ t, (cutArgminSet (F t) univ).Nonempty ∧
      HasFiniteCutOpenSubcovers.{u,u} d (cutArgminSet (F t) univ))
    (hBound : ∃ B : C, ∀ t, argminMinimumValue em (F t) (hH1 t).1 ≤ B)
    (A : Set X) (hCompact : HasFiniteCutOpenSubcovers.{u,u} d A)
    (hIn : ∀ t, cutArgminSet (F t) univ ⊆ A)
    (hH2 : ∃ N : ℕ, ∀ n ≥ N,
      finiteLowerCut (argminMinimumSup em F hT (fun t => (hH1 t).1) hBound+1) ⊆
        argminExteriorInfimum F G A n)
    (hH3 : ∀ η : C, HasPositiveLowerBound η → ∃ N : ℕ, ∀ n ≥ N,
      argminObjectiveErrorSup F G A n ⊆ finiteLowerCut η)
    (hH4 : ∀ ε : C, HasPositiveLowerBound ε →
      (0 : Q) ∈ argminSeparationInfimum em d F (fun t => (hH1 t).1) A ε) :
    ∃ N : ℕ,
    ∃ hEmp : ∀ n t, (cutArgminSet (G (n+N) t) univ).Nonempty ∧
      HasFiniteCutOpenSubcovers.{u,u} d (cutArgminSet (G (n+N) t) univ),
    ∃ hTailBound : ∀ n, ∃ B : C, ∀ t,
      oneSidedHausdorff em d (cutArgminSet (G (n+N) t) univ)
        (cutArgminSet (F t) univ) (hEmp n t).1 (hEmp n t).2 (hH1 t).1 ≤ B,
      (∀ n t, cutArgminSet (G (n+N) t) univ ⊆ A) ∧
      CutConvergesTo (argminTailHausdorffSup em d F G N hT (fun t => (hH1 t).1) hEmp hTailBound) 0 := by
  let M := argminMinimumSup em F hT (fun t => (hH1 t).1) hBound
  have hM : ∀ t, ∀ m ∈ cutArgminSet (F t) univ, F t m ≤ M := by
    intro t m hm
    rw [← argminMinimumValue_eq em (F t) (hH1 t).1 hm]
    exact (argminMinimumSup_isLUB em F hT (fun t => (hH1 t).1) hBound).1 ⟨t,rfl⟩
  have hTrap : ∃ N : ℕ, ∀ n ≥ N, ∀ t, ∀ y ∉ A, M+1 ≤ G n t y := by
    obtain ⟨N,hN⟩ := hH2
    refine ⟨N,fun n hn t y hy => ?_⟩
    exact ((argminExteriorInfimum_lower_iff F G A n (M+1)).mp (hN n hn) t y hy).1
  have hMod : ∀ n t, CutUniformScalarModulus d A (G n t) :=
    fun n t => continuous_uniformScalarModulus d hCompact (hG n t)
  apply argmin_Hausdorff_of_moduli em d F G hT A hCompact
    (fun t => (hH1 t).1) hIn M hM hTrap hMod
    ((argminUniformConvergence_iff_errorSup F G A).mpr hH3)
  intro ε hε
  exact (argminSeparationInfimum_pos_iff em d F (fun t => (hH1 t).1) A (q ε)).mp
    (hH4 (q ε) (ofBase_hasPositiveLowerBound hε))

end PhiMeans.ChoiceFree.PHI1
