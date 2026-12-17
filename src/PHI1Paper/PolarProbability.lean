module
public import PHI1Paper.PolarWeight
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




namespace Polar
open CoordinateAtlas Energy CutEuclidean Track LocalFlow LengthConverse
set_option maxHeartbeats 4900000
set_option maxRecDepth 8200
variable {n : ℕ} {p q : X} {r s t u h l k δ σ τ ε : C}
local notation "E" => Tangent n

open PHI1Paper.AntipodalProbability CutSimpleFunction
variable [MeasurableSpace X] {V : CutMeasure X} {K : C} {ν : Set X → Q → Prop}
  {f : X → C} {A B D : Set X}

local notation "P" => cutPi
variable {L c z₀ : C} {μ : CutMeasure X} {H : Supplied d 2 z₀} {B₀ : Cylinder X}

include em in
theorem total_weight (p : 0<c) (i : 0≤L) (j : L≤2) (v : Restricted ν univ V)
    (u : Cumulative V f (2*P) (areaPrim L))
    (h : ExtendedDensity μ ν (fun x => factor c (f x))) :
    2*P*μ.total=c*mass L := by
  have a (s t : Icc (0:C) 1) (l : s.val≤t.val) : areaPrim L s.val≤areaPrim L t.val := by
    obtain ⟨e,w⟩ := u.cut em s.property t.property l
    exact sub_nonneg.mp ((mul_nonneg u.weight.le (V.nonnegative _ e)).trans_eq w)
  have k := squeeze_eq em a (uniform_factor em c)
    (measure_bounds em p v u h) (primitive_bounds em i j p) ⟨1,one,le_rfl⟩
  have m : μ.value _ (cap_event u ⟨1,one,le_rfl⟩)=μ.total :=
    μ.value_congr (full_cap u.radius) _ measurableSet_univ
  change 2*P*μ.value _ (cap_event u ⟨1,one,le_rfl⟩)=c*(totalPrim L 1-totalPrim L 0) at k
  rwa [m,(totals L).1] at k

include em in
theorem normalizing_equation (L : C) (c : C) (e : c*mass L=2*P) :
    8*(20-L)*(c*(150*P))=5*P := by
  apply cancel_factor em (CutScalars.product_positive em _ _ (pos (by decide : 0<2)) pi_pos)
  exact Eq.trans (by unfold mass;ring : _ = (c*mass L)*(5*P)) (by rw [e];ring)

include em in
/-- The two identities on the unweighted geometry determine a unique
positive constant and a unique normalized weighted law. -/
theorem normalized_law (i : 0≤L) (j : L≤2) (h : Poles d a b) (area : CapArea H a L) :
    ∃ c, 0<c ∧ 8*(20-L)*c=5*P ∧ ∃ μ : CutMeasure X, μ.total=1 ∧
      ExtendedDensity μ (fun S => below (H.mass S)) (fun x => c*tilt (d.dist a x)) ∧
      ∀ c' : C, 0<c' → ∀ η : CutMeasure X, η.total=1 →
        ExtendedDensity η (fun S => below (H.mass S)) (fun x => c'*tilt (d.dist a x)) →
        c'=c ∧ η=μ := by
  obtain ⟨V,v,u⟩ := area.finite em h.range
  obtain ⟨k,p,e⟩ := divide_pos em (mass_positive em j) u.weight
  rw [mul_comm] at e
  have z := CutScalars.product_positive em _ _ (pos (by decide : 0<150)) pi_pos
  have l := CutScalars.product_positive em _ _ p z
  let w := fun x => factor k (d.dist a x)
  have posw : ∀ x, 0≤w x := fun x => (factor_positive em p _).le
  have bd : ∀ x, w x≤factor k 0 :=
    fun x => factor_weak em p start (h.range x) (h.range x).1
  obtain ⟨μ,g⟩ := density_exists em posw bd (factor_positive em p _) v
  have prob : μ.total=1 := by
    apply cancel_factor em u.weight
    rw [mul_one]
    exact (total_weight em p i j v u g).trans e
  refine ⟨_,l,normalizing_equation em L _ e,μ,prob,g,?_⟩
  intro c' r η t s
  obtain ⟨k',p',e'⟩ := divide_pos em z r
  rw [mul_comm] at e'
  rw [←e'] at s
  have m := (total_weight em p' i j v u s).symm
  rw [t,mul_one] at m
  have kn : k'=k := by
    apply cancel_factor em (mass_positive em j)
    rw [mul_comm _ k',m,mul_comm _ k,e]
  subst k'
  exact ⟨e'.symm,density_unique s g⟩

/-- No probability law, normalization constant, marginal, or objective
formula is supplied to the pole comparison. -/
theorem counterexample_of_area (p : 1<L) (q : L≤2)
    (h : PolarMetric d B₀ L) (area : CapArea H B₀.north L) :
    let u := h.poles em
    ∃ c, 0<c ∧ 8*(20-L)*c=5*P ∧ ∃ μ : CutMeasure X, μ.total=1 ∧
      ExtendedDensity μ (fun S => below (H.mass S)) (fun x => c*tilt (d.dist B₀.north x)) ∧
      (∀ x, HasFiniteValue μ (fun y => (d.dist x y)^2)) ∧
      8*(20-L)*(objective em μ u B₀.south-objective em μ u B₀.north)=15*(1-L) ∧
      StrictAntiOn (fun t => c*tilt t) (Icc (0:C) 1) ∧
      objective em μ u B₀.south<objective em μ u B₀.north ∧
      B₀.north∉radialMinimizers μ d (fun t => t^2) ∧
      (L=2 → 48*(objective em μ u B₀.south-objective em μ u B₀.north)= -5) := by
  have u := h.poles em
  obtain ⟨c,k,l,μ,t,g,_⟩ := normalized_law em (one.trans p.le) q u area
  exact ⟨c,k,l,μ,t,g,u.finite em μ,loss_difference em (one.trans p.le) q u area k t g,
    not_mean em p q u area k t g⟩

end Polar
end PhiMeans.ChoiceFree.PHI1.Hausdorff
