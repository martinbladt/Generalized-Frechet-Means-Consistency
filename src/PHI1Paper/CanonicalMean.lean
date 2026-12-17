module
public import PHI1Paper.MeanFunction
@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral
open PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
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

namespace PointModel
open PHI1Paper.CutUniqueValue
variable {X : Type u} {Ψ : Set (C → C)}

/-- The carrier of singleton subsets, with no chosen element attached. -/
def Point (X : Type u) := {S : Set X // ∃! x, x ∈ S}

def point (x : X) : Point X := ⟨{x},x,rfl,fun _ e => e⟩

theorem point_spec (P : Point X) {x : X} : point x=P ↔ x∈P.val := by
  constructor
  · intro h
    rw [←h]
    exact rfl
  · intro h
    apply Subtype.ext
    apply Set.ext
    intro y
    change y=x ↔ y∈P.val
    exact ⟨fun e => e.symm ▸ h,fun k => P.property.unique k h⟩

theorem point_bijective : Function.Bijective (point : X → Point X) := by
  constructor
  · intro x y e
    exact (point_spec (point y)).mp e
  intro P
  obtain ⟨x,h⟩ := P.property.exists
  exact ⟨x,(point_spec P).mpr h⟩

def evaluate (P : Point X) (f : X → C) := imageValue (fun x => x∈P.val) P.property f

theorem evaluate_point (x : X) (f : X → C) : evaluate (point x) f=f x :=
  imageValue_eq _ _ _ _ (show x∈(point x).val from rfl)

def separation (d : DistanceData C X) (P R : Point X) : C :=
  evaluate P (fun x => evaluate R (d.dist x))

theorem separation_point (d : DistanceData C X) (x y : X) :
    separation d (point x) (point y)=d.dist x y := by
  rw [separation,evaluate_point,evaluate_point]

def metric (d : DistanceData C X) : DistanceData C (Point X) where
  dist := separation d
  nonnegative P R := by
    obtain ⟨x,rfl⟩ := point_bijective.2 P
    obtain ⟨y,rfl⟩ := point_bijective.2 R
    rw [separation_point]
    exact d.nonnegative x y
  eq_zero_iff P R := by
    obtain ⟨x,rfl⟩ := point_bijective.2 P
    obtain ⟨y,rfl⟩ := point_bijective.2 R
    rw [separation_point,d.eq_zero_iff]
    exact ⟨congrArg point,fun e => point_bijective.1 e⟩
  symmetric P R := by
    obtain ⟨x,rfl⟩ := point_bijective.2 P
    obtain ⟨y,rfl⟩ := point_bijective.2 R
    rw [separation_point,separation_point,d.symmetric]
  triangle P R S := by
    obtain ⟨x,rfl⟩ := point_bijective.2 P
    obtain ⟨y,rfl⟩ := point_bijective.2 R
    obtain ⟨z,rfl⟩ := point_bijective.2 S
    rw [separation_point,separation_point,separation_point]
    exact d.triangle x y z

theorem isometry (d : DistanceData C X) (x y : X) :
    (metric d).dist (point x) (point y)=d.dist x y := separation_point d x y

theorem open_iff (d : DistanceData C X) (U : Set (Point X)) :
    @IsOpen _ (cutDistanceTopology (metric d)) U ↔
      @IsOpen _ (cutDistanceTopology d) (point ⁻¹' U) := by
  constructor
  · intro h x hx
    obtain ⟨r,p,k⟩ := h (point x) hx
    exact ⟨r,p,fun y hy => k (point y) ((isometry d x y).trans_le hy)⟩
  intro h P hp
  obtain ⟨x,rfl⟩ := point_bijective.2 P
  obtain ⟨r,p,k⟩ := h x hp
  refine ⟨r,p,?_⟩
  intro R hr
  obtain ⟨y,rfl⟩ := point_bijective.2 R
  exact k y ((isometry d x y).symm.trans_le hr)

theorem description_iff :
    HasDescriptions X ↔ ∃ g : Point X → X, ∀ x, g (point x)=x := by
  constructor
  · rintro ⟨get,h⟩
    exact ⟨fun P => get _ P.property, fun x => h _ (point x).property⟩
  rintro ⟨g,k⟩
  refine ⟨fun P h => g ⟨P,h⟩,fun P h => ?_⟩
  obtain ⟨x,hx⟩ := h.exists
  have e : point x=(⟨P,h⟩ : Point X) := (point_spec _).mpr hx
  change P (g (⟨P,h⟩ : Point X))
  rw [←e,k]
  exact hx

/-- This actual function is determined pointwise by the original means. -/
def lift (M : Ψ → Set X) (h : ∀ φ, ∃! x, x∈M φ) : Ψ → Point X :=
  fun φ => ⟨M φ,h φ⟩

theorem realized (d : DistanceData C X) (M : Ψ → Set X)
    (h : ∃! G, ContinuousMeanGraph d M G) :
    ∃! m : Ψ → Point X, (∀ φ x, point x=m φ ↔ x∈M φ) ∧
      @Continuous Ψ (Point X) (lossWindowTopology Ψ) (cutDistanceTopology (metric d)) m := by
  obtain ⟨G,hG,_⟩ := h
  have hM (φ : Ψ) : ∃! x, x∈M φ := by
    obtain ⟨x,hx,k⟩ := hG.function φ
    exact ⟨x,(hG.graph _ _).mp hx,fun y hy => k y ((hG.graph _ _).mpr hy)⟩
  let m := lift M hM
  have mEq (φ : Ψ) (x : X) : point x=m φ ↔ x∈M φ := point_spec (m φ)
  letI : TopologicalSpace Ψ := lossWindowTopology Ψ
  letI : TopologicalSpace (Point X) := cutDistanceTopology (metric d)
  refine ⟨m,⟨mEq,⟨?_⟩⟩,?_⟩
  · intro U hU
    have e : m ⁻¹' U = {φ | ∃ x, (φ,x) ∈ G ∧ x ∈ point ⁻¹' U} := by
      apply Set.ext
      intro φ
      constructor
      · intro t
        obtain ⟨x,k⟩ := (hG.function φ).exists
        refine ⟨x,k,?_⟩
        change point x∈U
        rw [(mEq φ x).mpr ((hG.graph _ _).mp k)]
        exact t
      rintro ⟨x,k,l⟩
      change m φ∈U
      rw [←(mEq φ x).mpr ((hG.graph _ _).mp k)]
      exact l
    rw [e]
    exact hG.continuous _ ((open_iff d U).mp hU)
  · intro f hf
    funext φ
    obtain ⟨x,hx⟩ := (hM φ).exists
    exact ((hf.1 φ x).mpr hx).symm.trans ((mEq φ x).mpr hx)

variable [MeasurableSpace X]

theorem ordinary_population_map (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty) (ψ : C → C) (hψ : FiniteGrowthLoss ψ)
    (hΨ : ∀ φ ∈ Ψ, FiniteGrowthLoss φ)
    (hDom : ∀ φ ∈ Ψ, ∀ t, 0 ≤ t → φ t ≤ ψ t)
    (hSome : FiniteSomewhere μ d ψ) (hCompact : HasLossOpenSubcovers.{u} Ψ)
    (hUnique : ∀ φ : Ψ, ∀ x ∈ meanSet μ d φ.val, ∀ y ∈ meanSet μ d φ.val, x = y) :
    ∃! m : Ψ → Point X, (∀ φ x, point x=m φ ↔ x∈meanSet μ d φ.val) ∧
      @Continuous Ψ (Point X) (lossWindowTopology Ψ) (cutDistanceTopology (metric d)) m :=
  realized d _ (ordinary_mean_graph em μ hProb d hBorel hProper Ψ hne ψ hψ hΨ hDom hSome hCompact hUnique)

theorem centered_population_map (em : ∀ P : Prop, P ∨ ¬ P)
    (μ : CutMeasure X) (hProb : μ.total = 1) (d : DistanceData C X)
    (hBorel : BorelCompatible d) (hProper : ProperMetric d)
    (Ψ : Set (C → C)) (hne : Ψ.Nonempty)
    (hΨ : ∀ φ ∈ Ψ, AdmissibleLoss φ) (hCompact : HasLossOpenSubcovers.{u} Ψ) (z : X)
    (hMoment : HasCenteredMoment em μ d Ψ hne hΨ hCompact z)
    (hUnique : ∀ φ : Ψ, ∀ x ∈ cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ,
      ∀ y ∈ cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ, x = y) :
    ∃! m : Ψ → Point X, (∀ φ x, point x=m φ ↔ x∈cutArgminSet (centeredObjective em μ d Ψ hne hΨ hCompact z hMoment φ) univ) ∧
      @Continuous Ψ (Point X) (lossWindowTopology Ψ) (cutDistanceTopology (metric d)) m :=
  realized d _ (centered_mean_graph em μ hProb d hBorel hProper Ψ hne hΨ hCompact z hMoment hUnique)

end PointModel

end PhiMeans.ChoiceFree.PHI1
