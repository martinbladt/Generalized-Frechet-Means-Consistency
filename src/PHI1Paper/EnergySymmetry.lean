module
public import PHI1Paper.EnergyTransport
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



namespace Energy
open CutEuclidean Track LocalFlow LengthConverse
set_option maxHeartbeats 4300000
set_option maxRecDepth 7200
variable {n : ℕ} {p q : X} {r s t u h L R V : C}
local notation "E" => Tangent n

variable {A : (C → X) → C → Prop} {S : X → X}

/-- At each point a global involution carries coordinate segments
without increasing speed budgets. In one chart at the point its
differential is minus the identity. -/
def MinusIdentity (A : (C → X) → C → Prop) (n : ℕ) (S : X → X) (p : X) :=
  ∃ (F : Tangent n → X), ∃ g G D N B K,
    F 0=p ∧ Regular G D B K ∧ MetricNorm G N B ∧ Coordinates A F g N B ∧
    ∀ ε : C, 0<ε → ∃ δ : C, 0<δ ∧
      ∀ x, norm x≤δ → norm (g (S (F x))+x)≤ε*norm x

def Symmetric (A : (C → X) → C → Prop) (n : ℕ) :=
  ∀ p, ∃ S : X → X, (∀ x, S (S x)=x) ∧ S p=p ∧
    Carries A A n S ∧ MinusIdentity A n S p

theorem Symmetric.charts (h : Symmetric A n) : Riemannian A n := by
  intro p
  obtain ⟨_,_,_,u,_⟩ := h p
  exact u.source p

theorem isolated_point (a : Routes A) (b : SeparatedRoutes A)
    (m : MinusIdentity A n S p) :
    ∃ ρ, 0<ρ ∧ ∀ x, routeDist em a p x≤ρ → S x=x → x=p := by
  obtain ⟨F,g,G,D,N,B,K,h,z,l,c,j⟩ := m
  obtain ⟨R,V,r⟩ := radii em z.radius z.bound
  have f := fibres em z l r
  have u := to_rules em c r
  have k := inner_coordinates em a b f u
  rw [h] at k
  obtain ⟨δ,pd,w⟩ := j _ CutAtomCompletion.one_positive
  obtain ⟨ρ,pr,hr,hd,_⟩ := smaller em (half_inside em (half_inside em r.size).1).1
    (half_inside em pd).1 pd
  refine ⟨ρ,pr,?_⟩
  intro x hx sx
  obtain ⟨i,ex⟩ := k x (hx.trans hr)
  have t := i.trans (le_add_of_nonneg_right r.size.le)
  have j₀ : norm (0 : E)≤R+R := ((norm_eq_zero_iff _).mpr rfl).trans_le
    (BracketedReal.add_nonneg r.size.le r.size.le)
  have t₀ : norm (g x-0)≤R+R := by rw [sub_zero];exact t
  have b₀ := (bilateral f (polygonal_metric em a b f u) j₀ t₀).2
  rw [sub_zero,h,ex] at b₀
  have e₀ : norm (g x)≤δ := b₀.trans ((two_mul _).trans_le
    ((join (hx.trans hd) (hx.trans hd)).trans_eq (cutHalf_mul_add_self _)))
  have e := w _ e₀
  rw [ex,sx,one_mul,←two_smul C (g x),scaled_norm (show (0:C)≤2 from natural 2),two_mul] at e
  have v := (norm_eq_zero_iff _).mp (BracketedReal.le_antisymm
    (calc_le e (by ring)) (norm_nonnegative (g x)))
  rw [v,h] at ex
  exact ex.symm

theorem Symmetric.isolated (a : Routes A) (b : SeparatedRoutes A)
    (m : Symmetric A n) : IsolatedSymmetries (pathMetric em a b) := by
  intro p
  obtain ⟨S,i,k,c,d⟩ := m p
  obtain ⟨ρ,h,l⟩ := isolated_point em a b d
  refine ⟨⟨S,S,i,i⟩,ρ,?_,i,k,h,l⟩
  intro x y
  have r := Carries.distance em a b a b c (S x) (S y)
  rw [i,i] at r
  exact BracketedReal.le_antisymm (Carries.distance em a b a b c x y) r

theorem symmetric_proper (a : Routes A) (b : SeparatedRoutes A)
    (m : Symmetric A n) : BallCompact (pathMetric em a b) :=
  proper_of_symmetry em (path_intrinsic em a b) (from_curves em a b m.charts) (m.isolated em a b)

theorem all_swaps (a : Routes A) (b : SeparatedRoutes A)
    (m : Symmetric A n) (p y : X) (ne : y≠p) :
    Nonempty (CutMetricSwap (pathMetric em a b) p y) :=
  exchange em (path_intrinsic em a b) (from_curves em a b m.charts)
    (symmetric_proper em a b m) (m.isolated em a b) p y ne

theorem unique_mean (a : Routes A) (b : SeparatedRoutes A) (m : Symmetric A n)
    (p : X) (c : C) :
    let d := pathMetric em a b
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ (H : Supplied d n c) (μ : CutMeasure X) (ρ φ : C → C),
    HasPositiveLowerBound μ.total →
    (∀ t, 0≤t → 0≤ρ t) → (∀ t, 0≤t → 0≤φ t) →
    StrictAntiOn ρ (range (d.dist p)) → StrictMonoOn φ (Ici 0) →
    ExtendedDensity μ (fun S => below (H.mass S)) (fun x => ρ (d.dist p x)) →
    (∀ y, HasFiniteValue μ (fun x => φ (d.dist y x))) →
    radialMinimizers μ d φ = {p} :=
  (Mass.center em p (all_swaps em a b m p) n c).supplied

theorem symmetric_bisector (a : Routes A) (b : SeparatedRoutes A) (m : Symmetric A n)
    (ne : p≠q) {c : C} (hc : 0≤c) :
    let d := pathMetric em a b
    letI : MeasurableSpace X := cutBorelSpace d
    ∀ H : Supplied d n c, MeasurableSet (bisector d p q) ∧ H.mass (bisector d p q)=some 0 := by
  letI : MeasurableSpace X := cutBorelSpace (pathMetric em a b)
  dsimp only
  intro H
  have w := from_curves em a b m.charts
  have u := path_intrinsic em a b
  exact local_bisector em (cutBorelSpace_open_measurable _) H (symmetric_proper em a b m)
    u (local_estimate em u w) (patch em w p) ne hc

end Energy
end PhiMeans.ChoiceFree.PHI1.Hausdorff
