module
public import PHI1Paper.PolarBrackets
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

local notation "P" => cutPi
variable {L i j : C} {f g F G : C → C}

def mass (L : C) := 480*P*(20-L)
def totalPrim (L x : C) := P*prim L x

theorem totals (L : C) :
    totalPrim L 1-totalPrim L 0=mass L ∧ momentPrim L 1-momentPrim L 0=900*P*(1-L) := by
  unfold totalPrim momentPrim aux prim mass
  rw [cs_one,cs_zero,sn_zero,sn_one]
  constructor <;> ring

include em in
theorem mass_positive (q : L≤2) : 0<mass L := by
  have v : 0<20-L := (pos (by decide : 0<18)).trans_le (calc_le q (by ring))
  exact CutScalars.product_positive em _ _ (CutScalars.product_positive em _ _
    (pos (by decide : 0<480)) pi_pos) v

include em in
theorem density_nonneg (p : 0≤L) (q : L≤2) (x : C) (k : UnitTime x) : 0≤density L x := by
  rcases em (0=x) with a|a
  · rw [←a,density,sn_zero,mul_zero,zero_mul,zero_mul]
  rcases em (x=1) with b|b
  · rw [b,density,sn_one,mul_zero,zero_mul,zero_mul]
  exact (density_positive em p q (lt_of_le_of_ne k.1 a) (lt_of_le_of_ne k.2 b)).le

include em in
theorem Jet.inc (u : Jet F f) (v : Jet G g) (h : UnitTime i) (w : UnitTime j) (k : i≤j)
    (t : ∀ x, i≤x → x≤j → f x≤g x) : F j-F i≤G j-G i := by
  have l := increment_bound ((u.minus v).uniform em)
    (UpperSum.single (b:=0) h.1 k w.2 (fun x p q => sub_nonpos.mpr (t _ p q)))
  exact calc_le l (by ring)

theorem Jet.scaled (u : Jet F f) (a : C) : Jet (fun t => a*F t) (fun t => a*f t) :=
  ((Jet.const a).times u).rewrite (fun _ => by ring)

theorem sq_mono {x y : C} (h : 0≤x) (j : x≤y) : x^2≤y^2 := by
  rw [pow_two,pow_two]
  exact mul_le_mul_of_nonnegative h h j j

variable {r₀ : X → C} (radial : ∀ x, UnitTime (r₀ x))

include em radial in
theorem above (p : 0≤L) (q : L≤2) (e : 0<ε) :
    StepTest r₀ (fun x => (1-r₀ x)^2) (fun x => (r₀ x)^2) (totalPrim L) (momentPrim L) ε := by
  obtain ⟨δ,d,h⟩ := small_gain em (natural 2) e
  refine ⟨δ,d,?_⟩
  intro i j u v k w
  refine ⟨(1-i)^2,i^2,square_pos_weak em _,fun x a _ =>
    ⟨sq_mono (sub_nonneg.mpr (radial x).2) (sub_le_sub_left a 1),sq_mono u.1 a⟩,?_⟩
  have m (x : C) (s : i≤x) (t : x≤j) : ((1-i)^2-i^2-ε)*density L x≤balance L x :=
    mul_le_mul_of_nonneg_right (calc_le
      (h _ (sub_nonneg.mpr s) ((sub_le_sub_right t i).trans w)) (by ring) :
        (1-i)^2-i^2-ε≤1-2*x) (density_nonneg em p q x ⟨u.1.trans s,t.trans v.2⟩)
  have b := Jet.inc em ((prim_d L).scaled _) (moment_d L) u v k m
  unfold totalPrim
  exact calc_le b (by ring)

include em radial in
theorem below_moment (p : 0≤L) (q : L≤2) (e : 0<ε) :
    StepTest r₀ (fun x => (r₀ x)^2) (fun x => (1-r₀ x)^2)
      (totalPrim L) (fun t => -momentPrim L t) ε := by
  obtain ⟨δ,d,h⟩ := small_gain em (natural 2) e
  refine ⟨δ,d,?_⟩
  intro i j u v k w
  refine ⟨j^2,(1-j)^2,square_pos_weak em _,fun x _ a =>
    ⟨sq_mono (radial x).1 a,sq_mono (sub_nonneg.mpr v.2) (sub_le_sub_left a 1)⟩,?_⟩
  have m (x : C) (s : i≤x) (t : x≤j) : balance L x≤((1-j)^2-j^2+ε)*density L x :=
    mul_le_mul_of_nonneg_right (calc_le
      (h _ (sub_nonneg.mpr t) ((sub_le_sub_left s j).trans w)) (by ring) :
        1-2*x≤(1-j)^2-j^2+ε) (density_nonneg em p q x ⟨u.1.trans s,t.trans v.2⟩)
  have b := Jet.inc em (moment_d L) ((prim_d L).scaled _) u v k m
  unfold totalPrim
  exact calc_le b (by ring)

variable [MeasurableSpace X] {μ : CutMeasure X}

theorem expectations (p : 0≤L) (q : L≤2) (u : Cumulative μ r₀ (mass L) (totalPrim L))
    (h₀ : HasFiniteValue μ (fun x => (r₀ x)^2)) (h₁ : HasFiniteValue μ (fun x => (1-r₀ x)^2)) :
    mass L*(finiteValue em μ _ (fun x => square_pos_weak em (1-r₀ x)) h₁-
      finiteValue em μ _ (fun x => square_pos_weak em (r₀ x)) h₀)=900*P*(1-L) := by
  have a := compare em u (totals L).1 (fun x => square_pos_weak em (1-r₀ x)) (fun x => square_pos_weak em (r₀ x)) h₁ h₀ (fun _ => above em u.radius p q)
  have b := compare em u (totals L).1 (fun x => square_pos_weak em (r₀ x)) (fun x => square_pos_weak em (1-r₀ x)) h₀ h₁ (fun _ => below_moment em u.radius p q)
  rw [←(totals L).2]
  exact BracketedReal.le_antisymm a (calc_le b (by ring))

end Polar
end PhiMeans.ChoiceFree.PHI1.Hausdorff
