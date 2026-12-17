module
public import PHI1Paper.EnergyPathMetric
public import PHI1Paper.SetPopulation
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




namespace CoordinateAtlas
open Energy CutEuclidean Track LocalFlow LengthConverse
set_option maxHeartbeats 4900000
set_option maxRecDepth 8200
variable {n : ℕ} {p q : X} {r s t u h l k δ σ τ ε : C}
local notation "E" => Tangent n

/-- Coordinate data, with no choice of one frame at every point.
Extensions outside the specified ball are immaterial. -/
structure Frame (X : Type) (n : ℕ) where
  put : Tangent n → X
  get : X → Tangent n
  radius : C
  speed : Tangent n → Tangent n → C

def Dir (s : C) := s=1 ∨ s= -1
def UnitTime (s : C) := 0≤s ∧ s≤1

variable {J : Set (Frame X n)} {O : Set X → Prop}
  {f g : Frame X n} {γ η : C → X}

structure NormLaws (f : Frame X n) : Prop where
  nonneg : ∀ x v, norm x≤f.radius → 0≤f.speed x v
  definite : ∀ x v, norm x≤f.radius → f.speed x v=0 → v=0
  hom : ∀ x v, norm x≤f.radius → ∀ c : C, 0≤c → f.speed x (c • v)=c*f.speed x v
  neg : ∀ x v, norm x≤f.radius → f.speed x (-v)=f.speed x v

theorem NormLaws.zero (m : NormLaws f) {x : E} (i : norm x≤f.radius) : f.speed x 0=0 := by
  have e := m.hom x x i 0 le_rfl
  rw [zeroScale,zero_mul] at e
  exact e

def Supply (J : Set (Frame X n)) :=
  ∀ p, ∃ f∈J, f.put 0=p ∧ 0<f.radius

/-- A one-sided straight germ. v points away from t, also on the left. -/
def Side (J : Set (Frame X n)) (γ : C → X) (l t σ : C) :=
  ∃ f∈J, ∃ x v, norm x≤f.radius ∧ f.put x=γ t ∧ f.speed x v≤l ∧
    ∃ δ : C, 0<δ ∧ ∀ h : C, 0≤h → h≤δ → UnitTime (t+σ*h) →
      norm (x+h • v)≤f.radius ∧ f.put (x+h • v)=γ (t+σ*h)

/-- One may change coordinates and velocity at a corner. -/
def Paths (J : Set (Frame X n)) (γ : C → X) (l : C) :=
  0≤l ∧ (l=0 → ∀ t, UnitTime t → γ t=γ 0) ∧
    ∀ t, UnitTime t → ∀ σ, Dir σ → Side J γ l t σ

theorem right : Dir 1 := .inl rfl
theorem left : Dir (-1) := .inr rfl
theorem start : UnitTime 0 := ⟨le_rfl,one⟩
theorem finish : UnitTime 1 := ⟨one,le_rfl⟩

theorem stationary (s : Supply J) (m : ∀ f∈J, NormLaws f) (p : X) (hl : 0≤l) :
    Trip (Paths J) p p l := by
  obtain ⟨f,j,h,r⟩ := s p
  have i : norm (0 : E)≤f.radius := ((norm_eq_zero_iff _).mpr rfl).trans_le r.le
  refine ⟨fun _ => p,⟨hl,fun _ _ _ => rfl,?_⟩,rfl,rfl⟩
  intro t _ σ _
  refine ⟨f,j,0,0,i,h,((m _ j).zero i).trans_le hl,1,CutAtomCompletion.one_positive,?_⟩
  intro a _ _ _
  rw [smul_zero,_root_.add_zero]
  exact ⟨i,h⟩

theorem side_step (x y : E) (t h : C) :
    blend x y (t-h)=blend x y t+h • (-(y-x)) := by unfold blend;module

theorem straight (m : ∀ f∈J, NormLaws f) (j : f∈J)
    {x y : E} (i : norm x≤f.radius) (a : norm y≤f.radius)
    (z : Leg f.speed x y l) : Trip (Paths J) (f.put x) (f.put y) l := by
  have h := origin z
  have p := ((m _ j).nonneg _ _ i).trans h
  refine ⟨fun t => f.put (blend x y t),⟨p,?_,?_⟩,congrArg f.put (blend0 _ _),congrArg f.put (blend1 _ _)⟩
  · intro e t _
    have d := (m _ j).definite _ _ i (BracketedReal.le_antisymm (h.trans_eq e) ((m _ j).nonneg _ _ i))
    have v : y=x := sub_eq_zero.mp d
    dsimp only
    rw [v,blend0,show blend x x t=x by unfold blend;module]
  intro t u σ dir
  have b := norm_blend i a u.1 u.2
  rcases dir with rfl|rfl
  · refine ⟨f,j,_,y-x,b,rfl,z _ u.1 u.2,1,CutAtomCompletion.one_positive,?_⟩
    intro r _ _ k
    rw [one_mul] at k ⊢
    rw [←Energy.advance]
    exact ⟨norm_blend i a k.1 k.2,rfl⟩
  refine ⟨f,j,_,-(y-x),b,rfl,((m _ j).neg _ _ b).trans_le (z _ u.1 u.2),
    1,CutAtomCompletion.one_positive,?_⟩
  intro r _ _ k
  rw [show t+(-1:C)*r=t-r by ring] at k ⊢
  rw [←side_step]
  exact ⟨norm_blend i a k.1 k.2,rfl⟩

include em in
theorem Side.retime (m : ∀ f∈J, NormLaws f) (a : Side J γ l t σ) (pk : 0<k)
    (e : γ t=η s) (pd : 0<δ)
    (h : ∀ u, 0≤u → u≤δ → UnitTime (s+τ*u) →
      UnitTime (t+σ*(k*u)) ∧ γ (t+σ*(k*u))=η (s+τ*u)) :
    Side J η (k*l) s τ := by
  obtain ⟨f,j,x,v,i,w,hv,d,p,b⟩ := a
  obtain ⟨z,pz,g⟩ := divide_pos em pk p
  obtain ⟨y,py,yd,yz,_⟩ := smaller em pd pz pz
  refine ⟨f,j,x,k • v,i,w.trans e,((m _ j).hom _ _ i k pk.le).trans_le
    (mul_le_mul_of_nonneg_left hv pk.le),y,py,?_⟩
  intro u pu uy k₀
  have q := h u pu (uy.trans yd) k₀
  have r := b (k*u) (mul_nonneg pk.le pu)
    ((mul_le_mul_of_nonneg_left (uy.trans yz) pk.le).trans_eq g) q.1
  rw [smul_smul,_root_.mul_comm u k]
  exact ⟨r.1,r.2.trans q.2⟩

include em in
theorem reverse_path (m : ∀ f∈J, NormLaws f) (a : Paths J γ l) :
    Paths J (fun t => γ (1-t)) l := by
  have rev (t) (u : UnitTime t) : UnitTime (1-t) :=
    ⟨sub_nonneg.mpr u.2,sub_le_self _ u.1⟩
  refine ⟨a.1,fun e t u => (a.2.1 e _ (rev _ u)).trans (a.2.1 e _ (rev _ start)).symm,?_⟩
  intro t u σ p
  have i : Dir (-σ) := by rcases p with rfl|rfl; exact left;rw [neg_neg];exact right
  have h := a.2.2 _ (rev _ u) _ i
  have g := Side.retime em (η:=fun s => γ (1-s)) (s:=t) (τ:=σ) m h
    CutAtomCompletion.one_positive rfl CutAtomCompletion.one_positive (by
      intro z _ _ v
      rw [show 1-t+ -σ*(1*z)=1-(t+σ*z) by ring]
      exact ⟨rev _ v,rfl⟩)
  rw [one_mul] at g
  exact g

include em in
theorem restrict_trip (supply : Supply J) (m : ∀ f∈J, NormLaws f) (a : Paths J γ l)
    (ps : 0≤s) (st : s≤t) (t1 : t≤1) : Trip (Paths J) (γ s) (γ t) ((t-s)*l) := by
  have p := sub_nonneg.mpr st
  rcases em (s=t) with e|e
  · rw [e,sub_self,zero_mul];exact stationary supply m _ le_rfl
  have q := sub_pos.mpr (lt_of_le_of_ne st e)
  let β := fun z => γ (s+(t-s)*z)
  have b0 : β 0=γ s := by unfold β;rw [mul_zero,_root_.add_zero]
  have b1 : β 1=γ t := by unfold β;rw [mul_one,add_sub_cancel]
  have lies (z) (u : UnitTime z) : UnitTime (s+(t-s)*z) :=
    ⟨BracketedReal.add_nonneg ps (mul_nonneg p u.1),
     ((join le_rfl (mul_le_mul_of_nonneg_left u.2 p)).trans_eq
       (by rw [mul_one,add_sub_cancel] : s+(t-s)*1=t)).trans t1⟩
  refine ⟨β,⟨mul_nonneg p a.1,?_,?_⟩,b0,b1⟩
  · intro y z u
    have hl : l=0 := by
      rcases em (l=0) with w|w
      · exact w
      have d := CutScalars.product_positive em _ _ q (lt_of_le_of_ne a.1 (Ne.symm w))
      exact (d.ne' y).elim
    exact (a.2.1 hl _ (lies _ u)).trans (a.2.1 hl _ (lies _ start)).symm
  intro z u σ i
  apply Side.retime em (η:=β) (s:=z) (τ:=σ) m (a.2.2 _ (lies z u) σ i) q rfl CutAtomCompletion.one_positive
  intro w _ _ v
  rw [show s+(t-s)*z+σ*((t-s)*w)=s+(t-s)*(z+σ*w) by ring]
  exact ⟨lies _ v,rfl⟩

end CoordinateAtlas
end PhiMeans.ChoiceFree.PHI1.Hausdorff
