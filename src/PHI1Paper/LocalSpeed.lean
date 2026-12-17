module
public import PHI1Paper.LocalReflections
public import PHI1Paper.FiniteCoordinateCompactness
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

open CutEuclidean PHI1Paper.FiniteCoordinateCompactness
variable {n : ℕ}

theorem finite_upper {J : Type} (f : J → C) (h : ∀ i, 0<f i) (l : List J) :
    ∃ b : C, 0<b ∧ ∀ i∈l, f i≤b := by
  induction l with
  | nil => exact ⟨1,CutAtomCompletion.one_positive,fun _ e => (List.not_mem_nil e).elim⟩
  | cons j l ih =>
    obtain ⟨b,p,k⟩ := ih
    refine ⟨f j+b,add_pos (h j) p,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|e
    · exact le_add_of_nonneg_right p.le
    exact (k i e).trans (le_add_of_nonneg_left (h j).le)

def Locally (d : DistanceData C X) (P : X → X → C → Prop) (x : X) :=
  ∃ (r : Q) (L : C), 0<r ∧ 0<L ∧ ∀ y z,
    d.dist x y≤ofBase r → d.dist x z≤ofBase r → P y z L

theorem uniform_local {P : X → X → C → Prop} {K : Set X}
    (k : HasFiniteCutOpenSubcovers.{0,0} d K)
    (mono : ∀ x y l m, l≤m → P x y l → P x y m)
    (h : ∀ x∈K, Locally d P x) :
    ∃ (r : Q) (L : C), 0<r ∧ 0<L ∧ ∀ x∈K, ∀ y, d.dist x y≤ofBase r → P x y L := by
  let J := {a : X × Q × C // 0<a.2.1 ∧ 0<a.2.2 ∧ ∀ y z,
    d.dist a.1 y≤ofBase (a.2.1+a.2.1) → d.dist a.1 z≤ofBase (a.2.1+a.2.1) →
    P y z a.2.2}
  let U := fun i : J => cutRationalOpenBall d i.val.1 i.val.2.1
  have cover : ∀ x ∈ K, ∃ i : J, x ∈ U i := by
    intro x hx
    obtain ⟨r,L,p,s,w⟩ := h x hx
    obtain ⟨t,a,b⟩ := exists_rational_half p
    subst r
    exact ⟨⟨(x,t,L),a,s,w⟩,0,a,((d.eq_zero_iff x x).mpr rfl).le⟩
  obtain ⟨l,hl⟩ := k J U (fun i => isCutOpenIn_cutRationalOpenBall _ _ _ _) cover
  obtain ⟨δ,p,c⟩ := exists_positive_rational_lowerBound_of_list (fun i : J => i.val.2.1)
    (fun i => i.property.1) l
  obtain ⟨L,w,g⟩ := finite_upper (fun i : J => i.val.2.2) (fun i => i.property.2.1) l
  refine ⟨δ,L,p,w,?_⟩
  intro x hx y t
  obtain ⟨i,hi,s,a,b⟩ := hl x hx
  have lo : d.dist i.val.1 x ≤ ofBase i.val.2.1 := b.trans (ofBase_le_iff.mpr a.le)
  apply mono _ _ _ _ (g i hi)
  apply i.property.2.2
  · exact lo.trans (ofBase_le_iff.mpr (le_add_of_nonneg_right i.property.1.le))
  rw [ofBase_add]
  exact (d.triangle _ _ _).trans (BracketedReal.add_le_add lo (t.trans (ofBase_le_iff.mpr (c i hi))))

include em in
theorem tangent_compact (n : ℕ) : BallCompact (euclid n) := by
  intro p R hr
  apply hasFiniteCutOpenSubcovers_boundedClosed25 em
  · refine ⟨norm p+R,fun x hx => ?_⟩
    exact (norm_le x p).trans (BracketedReal.add_le_add le_rfl
      (((euclid n).symmetric _ _).trans_le hx))
  intro x _ no
  have hi : R < (euclid n).dist p x :=
    lt_of_le_of_ne (CutScalars.le_of_not_reverse_le no) (fun e => no e.ge)
  have a := (distance_scalar (euclid n) p x).sub (fixed _ R)
  obtain ⟨r,t,h⟩ := a.pos em (sub_pos.mpr hi)
  exact ⟨r,t,fun y _ e l => (not_le_of_gt (sub_pos.mp (h y e))) l⟩

theorem steps (x : C) {r : Q} (p : 0<r) : ∃ n : ℕ, x ≤ n • ofBase r := by
  obtain ⟨_,u,_,h,_⟩ := x.bracket ConstructiveRational.zero_lt_fraction_one
  obtain ⟨n,k⟩ := Archimedean.arch u p
  have e : ofBase (n • r)=n • ofBase r := by
    clear k
    induction n with
    | zero => rfl
    | succ n ih => rw [succ_nsmul,ofBase_add,ih,succ_nsmul]
  exact ⟨n,((le_ofBase_of_not_lower h).trans (ofBase_le_iff.mpr k)).trans_eq e⟩

def Speed (d : DistanceData C X) (γ : C → X) (v : C) (s t : C) : Prop :=
  0≤s → s≤t → d.dist (γ s) (γ t)=(t-s)*v

include em in
theorem travel {γ : C → X} {v : C}
    (localSpeed : ∀ x : C, 0≤x → Locally cutDistanceData (fun s t _ => Speed d γ v s t) x)
    (s t : C) (hs : 0≤s) (st : s≤t) : d.dist (γ s) (γ t) ≤ (t-s)*v := by
  obtain ⟨δ,_,p,_,h⟩ := uniform_local (hasFiniteCutOpenSubcovers_cutIcc25.{0} em st)
    (P:=fun a b _ => Speed d γ v a b) (fun _ _ _ _ _ e => e)
    (fun a l => localSpeed a (hs.trans l.1))
  have one (a b : C) (l : s≤a) (r : a≤b) (w : b≤t) (e : b≤a+ofBase δ) :
      d.dist (γ a) (γ b)=(b-a)*v :=
    h a ⟨l,r.trans w⟩ b ((cutDistanceData_dist_le_iff (positive_gap p).le).mpr
      ⟨r.trans (le_add_of_nonneg_right (positive_gap p).le),e⟩) (hs.trans l) r
  obtain ⟨k,g⟩ := steps (t-s) p
  have aux (i : ℕ) (b : C) (l : s≤b) (r : b≤t) (a : b-s≤i • ofBase δ) :
      d.dist (γ s) (γ b)≤(b-s)*v := by
    induction i generalizing b with
    | zero =>
      rw [zero_smul] at a
      exact (one _ _ le_rfl l r (sub_le_iff_le_add'.mp (a.trans (positive_gap p).le))).le
    | succ i ih =>
      let y := s+i • ofBase δ
      rcases cut_le_total_of_em em b y with m|m
      · exact ih _ l r (sub_le_iff_le_add'.mpr m)
      have sy : s≤y := le_add_of_nonneg_right (nsmul_nonneg (positive_gap p).le _)
      have by' : b≤y+ofBase δ := by
        rw [succ_nsmul,sub_le_iff_le_add',←_root_.add_assoc] at a
        exact a
      refine (d.triangle _ (γ y) _).trans ?_
      rw [one y b sy m r by']
      have hy := ih y sy (m.trans r) (sub_le_iff_le_add'.mpr le_rfl)
      exact (BracketedReal.add_le_add hy le_rfl).trans_eq (by ring)
  exact aux k t st le_rfl g

end PhiMeans.ChoiceFree.PHI1.Hausdorff

