module
public import PHI1Paper.BallVolume
public import PHI1Paper.LossElementary

@[expose] public section
namespace PhiMeans.ChoiceFree.PHI1.Hausdorff
open PHI1ACFree.CompactAnalysis
open Set BracketedReal ExtendedCutIntegral
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2500) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2500) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H
universe u
variable {X : Type u}

/-- Affine speed on [0,1]. Values of the parametrization outside that
interval play no role. -/
def Segment (d : DistanceData C X) (γ : C → X) : Prop :=
  ∀ s t, 0≤s → s≤t → t≤1 →
    d.dist (γ s) (γ t)=(t-s)*d.dist (γ 0) (γ 1)

def Joined (d : DistanceData C X) : Prop :=
  ∀ x y, x≠y → ∃ γ, Segment d γ ∧ γ 0=x ∧ γ 1=y

/-- Point symmetries reverse the parametrization of each minimizing
segment at its midpoint. They are specified independently of the law. -/
def Symmetries (d : DistanceData C X) : Prop :=
  ∀ z, ∃ R : X ≃ X, (∀ x y, d.dist (R x) (R y)=d.dist x y) ∧
    ∀ γ, Segment d γ → γ cutHalf=z → ∀ t : C, 0≤t → t≤1 → R (γ t)=γ (1-t)

theorem has_swap {d : DistanceData C X} (join : Joined d) (sy : Symmetries d)
    (p y : X) (h : y≠p) : Nonempty (CutMetricSwap d p y) := by
  obtain ⟨γ,hγ,hp,hy⟩ := join p y h.symm
  obtain ⟨R,i,f⟩ := sy (γ cutHalf)
  have u : (0 : C) ≤ 1 := ofBase_le_iff.mpr ConstructiveRational.zero_lt_fraction_one.le
  have a := f γ hγ rfl 0 le_rfl u
  have b := f γ hγ rfl 1 u le_rfl
  rw [sub_zero,hp,hy] at a
  rw [sub_self,hp,hy] at b
  exact ⟨⟨R,i,a,b⟩⟩

/-- Metric and measured form of the symmetric-space conclusion. The
input volume is specified by Hausdorff cover costs. Its invariance,
coherence and positivity on balls at the center are all conclusions. -/
theorem symm_Hausdorff (em : ∀ P : Prop, P ∨ ¬P) (d : DistanceData C X) (p : X)
    (join : Joined d) (sy : Symmetries d)
    (proper : ∀ k, HasFiniteCutOpenSubcovers.{u,u} d (cutIntegerClosedBall d p k)) :
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ (n : ℕ) (c : C) (V : Volume d p n c) (μ : CutMeasure X) (ρ φ : C → C),
    HasPositiveLowerBound μ.total →
    (∀ t, 0≤t → 0≤ρ t) → (∀ t, 0≤t → 0≤φ t) →
    StrictAntiOn ρ (metricDistanceInterval d) → StrictMonoOn φ (Ici 0) →
    HasCoherentWindowDensity μ V.windows (fun x => ρ (d.dist p x)) →
    (∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) →
    radialMinimizers μ d φ = {p} := by
  let : MeasurableSpace X := cutBorelSpace d
  intro n c V μ ρ φ mass hr hf dec inc law fin
  have borel := cutBorelSpace_open_measurable d
  apply symm_of_strictProfiles_cutBorelMetricSwaps em d p μ V.windows rfl ρ φ
    hr hf dec inc law ?_ ?_ fin
  · intro y ne
    obtain ⟨R⟩ := has_swap join sy p y ne
    exact ⟨R,V.covariant R.equiv R.borel_measurable.1 R.isometry⟩
  · obtain ⟨z,hz⟩ := cutMeasureSupport_nonempty_of_proper d μ em borel p proper mass
    rcases em (z=p) with h|h
    · exact ball_positive em V μ borel hr dec law hz (Equiv.refl _)
        (fun _ _ => rfl) (fun _ e => e) h
    · obtain ⟨R⟩ := has_swap join sy p z h
      exact ball_positive em V μ borel hr dec law hz R.equiv R.isometry
        R.borel_measurable.1 R.competitor

end PhiMeans.ChoiceFree.PHI1.Hausdorff
