module
public import PHI1Paper.PolarShape
public import PHI1Paper.AntipodalProbability
public import PHI1Paper.Native.ChoiceFreeCutRelationalSimple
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

open CutSimpleFunction
variable [MeasurableSpace X] {μ : CutMeasure X} {r₀ : X → C} {M : C} {F H : C → C}
  {f g : X → C} {i j : C}

def cap (r₀ : X → C) (t : C) := {x | 0<t ∧ r₀ x≤t}

structure Cumulative (μ : CutMeasure X) (r₀ : X → C) (M : C) (F : C → C) : Prop where
  radius : ∀ x, UnitTime (r₀ x)
  weight : 0<M
  events : ∀ t, UnitTime t → ∃ h : MeasurableSet (cap r₀ t), M*μ.value _ h=F t-F 0

omit [MeasurableSpace X] in
include em in
theorem band_range (h : ∀ x, UnitTime (r₀ x)) (x : X)
    (a : x∈cap r₀ j ∩ (cap r₀ i)ᶜ) : i≤r₀ x ∧ r₀ x≤j := by
  refine ⟨?_,a.1.2⟩
  rcases cut_le_total_of_em em i (r₀ x) with e|e
  · exact e
  rcases em (i=r₀ x) with m|m
  · exact m.le
  exact (a.2 ⟨(h x).1.trans_lt (lt_of_le_of_ne e (Ne.symm m)),e⟩).elim

include em in
theorem Cumulative.cut (u : Cumulative μ r₀ M F) (v : UnitTime i) (w : UnitTime j) (k : i≤j) :
    ∃ h : MeasurableSet (cap r₀ j ∩ (cap r₀ i)ᶜ), M*μ.value _ h=F j-F i := by
  obtain ⟨a,s⟩ := u.events i v
  obtain ⟨b,t⟩ := u.events j w
  refine ⟨measurableSet_inter_of_em em b a.compl,?_⟩
  have e : cap r₀ j ∩ cap r₀ i=cap r₀ i := Set.ext fun _ =>
    ⟨fun x => x.2,fun x => ⟨⟨x.1.trans_le k,x.2.trans k⟩,x⟩⟩
  have p := μ.value_congr e (measurableSet_inter_of_em em b a) a
  rw [CutMeasure.value_split em μ b a,p,mul_add,s] at t
  exact add_left_cancel (t.trans (by ring : F j-F 0=(F i-F 0)+(F j-F i)))

def Bracket (μ : CutMeasure X) (r₀ f g : X → C) (M : C) (F H : C → C) (ε t : C) :=
  ∃ s v : CutSimpleFunction X,
    (∀ x∈cap r₀ t, f x≤s.toFun x ∧ 0≤v.toFun x ∧ v.toFun x≤g x) ∧
    (∀ x∉cap r₀ t, s.toFun x=0 ∧ v.toFun x=0) ∧
    M*(s.integral μ-v.integral μ)≤H t-H 0+ε*(F t-F 0)

theorem empty_bracket (μ : CutMeasure X) (r₀ f g : X → C) (M : C) (F H : C → C) (ε : C) :
    Bracket μ r₀ f g M F H ε 0 := by
  refine ⟨.const 0,.const 0,fun _ h => (lt_irrefl _ h.1).elim,fun _ _ => ⟨rfl,rfl⟩,?_⟩
  exact le_of_eq (by ring)

include em in
theorem extend_bracket (u : Cumulative μ r₀ M F) (v : UnitTime i) (w : UnitTime j) (k : i≤j)
    {a b : C} (p : 0≤b)
    (h : ∀ x, i≤r₀ x → r₀ x≤j → f x≤a ∧ b≤g x)
    (bound : (a-b)*(F j-F i) ≤ H j-H i+ε*(F j-F i))
    (old : Bracket μ r₀ f g M F H ε i) : Bracket μ r₀ f g M F H ε j := by
  obtain ⟨s,t,z,m,n⟩ := old
  obtain ⟨l,e⟩ := u.cut em v w k
  let B := cap r₀ j ∩ (cap r₀ i)ᶜ
  let U := relationalIndicator em B l
  refine ⟨s.add (U a),t.add (U b),?_,?_,?_⟩
  · intro x hx
    change f x≤s.toFun x+(U a).toFun x ∧ 0≤t.toFun x+(U b).toFun x ∧ t.toFun x+(U b).toFun x≤g x
    rcases em (x∈cap r₀ i) with hi|hi
    · have L (c : C) : (U c).toFun x=0 :=
        relationalIndicator_not_mem em B l c (fun d => d.2 hi)
      rw [L,L,_root_.add_zero,_root_.add_zero]
      exact z x hi
    have hB : x∈B := ⟨hx,hi⟩
    have L (c : C) : (U c).toFun x=c := relationalIndicator_mem em B l c hB
    have d := band_range em u.radius x hB
    have y := h x d.1 d.2
    rw [L,L,(m x hi).1,(m x hi).2,_root_.zero_add,_root_.zero_add]
    exact ⟨y.1,p,y.2⟩
  · intro x hx
    have hi : x∉cap r₀ i := fun d => hx ⟨d.1.trans_le k,d.2.trans k⟩
    have L (c : C) : (U c).toFun x=0 :=
      relationalIndicator_not_mem em B l c (fun d => hx d.1)
    change s.toFun x+(U a).toFun x=0 ∧ t.toFun x+(U b).toFun x=0
    rw [L,L,_root_.add_zero,_root_.add_zero]
    exact m x hi
  unfold U
  rw [CutSimpleFunction.integral_add,CutSimpleFunction.integral_add,
    relationalIndicator_integral,relationalIndicator_integral]
  have q : M*(a*μ.value B l-b*μ.value B l)≤H j-H i+ε*(F j-F i) :=
    (show M*(a*μ.value B l-b*μ.value B l)=(a-b)*(F j-F i) by rw [←e];ring).trans_le bound
  exact calc_le (join n q) (by ring)

def StepTest (r₀ f g : X → C) (F H : C → C) (ε : C) :=
  ∃ δ : Q, 0<δ ∧ ∀ i j : C, UnitTime i → UnitTime j → i≤j → j-i≤ofBase δ →
    ∃ a b, 0≤b ∧ (∀ x, i≤r₀ x → r₀ x≤j → f x≤a ∧ b≤g x) ∧
    (a-b)*(F j-F i)≤H j-H i+ε*(F j-F i)

theorem compare (u : Cumulative μ r₀ M F) (norm : F 1-F 0=M)
    (p : ∀ x, 0≤f x) (q : ∀ x, 0≤g x) (i : HasFiniteValue μ f) (j : HasFiniteValue μ g)
    (h : ∀ ε, 0<ε → StepTest r₀ f g F H ε) :
    M*(finiteValue em μ f p i-finiteValue em μ g q j)≤H 1-H 0 := by
  apply BracketedReal.le_of_forall_le_add_ofBase
  intro e pe
  obtain ⟨η,y,w⟩ := divide_pos em u.weight (positive_gap pe)
  obtain ⟨δ,a,b⟩ := h η y
  let R := fun t : Icc (0:C) 1 => Bracket μ r₀ f g M F H η t.val
  have step (s t : Icc (0:C) 1) (k : s.val≤t.val) (l : t.val-s.val≤ofBase δ)
      (old : R s) : R t := by
    obtain ⟨_,_,p,h,d⟩ := b _ _ s.property t.property k l
    exact extend_bracket em u s.property t.property k p h d old
  obtain ⟨s,t,h,_,m⟩ := cut_interval_induction_of_uniform_step (P:=R) one a
    (empty_bracket μ r₀ f g M F H η) step
  have r (x : X) := h x ⟨CutAtomCompletion.one_positive,(u.radius x).2⟩
  have l := (finiteValue_spec em μ q j).1 t (fun x => (r x).2)
  have k := (finiteValue_spec em μ p i).2 (s.integral μ) (fun c hc =>
    CutSimpleFunction.integral_mono μ (fun x => (hc x).2.trans (r x).1))
  have z := mul_le_mul_of_nonneg_left (sub_le_sub k l) u.weight.le
  rw [norm,mul_comm η M,w] at m
  exact z.trans m

end Polar
end PhiMeans.ChoiceFree.PHI1.Hausdorff
