module
public import PHI1Paper.CanonicalRay
public import PHI1Paper.GlobalOuterNull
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


namespace LocalFlow
open Track
variable {p q : X} {R L s t a₀ b₀ : C} {n : ℕ}

/-- Continue an incoming short minimizing segment by the fraction t of
its original length. Only continuations which are minimizing are tested. -/
def Extends (d : DistanceData C X) (a b x : X) (t : C) :=
  Between d a b x ∧ d.dist b x=t*d.dist a b

def Comparison (d : DistanceData C X) (b y : X) (s L : C) :=
  ∀ a w x z t, 0≤t → t≤1 → d.dist a b≤s → d.dist w y≤s →
    Extends d a b x t → Extends d w y z t →
    d.dist x z≤L*(d.dist a w+d.dist b y)

def LocalEstimate (d : DistanceData C X) :=
  ∀ p, ∃ (r : Q) (s L : C), 0<r ∧ 0<s ∧ 0<L ∧ ∀ b y,
    d.dist p b≤ofBase r → d.dist p y≤ofBase r → Comparison d b y s L

def UniformEstimate (d : DistanceData C X) (p : X) (R s L : C) :=
  ∀ b, d.dist p b≤R → ∀ y, Comparison d b y s L

def controlled (d : DistanceData C X) (b y : X) (K : C) :=
  ∀ s, 0≤s → K*s≤1 → Comparison d b y s K

theorem shrink (h : Comparison d b y s L) (l : t≤s) (k : L≤a₀) :
    Comparison d b y t a₀ := by
  intro a w x z i u v m n c e
  exact (h a w x z i u v (m.trans l) (n.trans l) c e).trans
    (mul_le_mul_of_nonneg_right k (BracketedReal.add_nonneg (d.nonnegative _ _) (d.nonnegative _ _)))

include em in
theorem local_control (h : LocalEstimate d) (p : X) : Locally d (controlled d) p := by
  obtain ⟨r,s,L,u,v,w,f⟩ := h p
  obtain ⟨i,pi,g⟩ := divide_pos em v CutAtomCompletion.one_positive
  refine ⟨r,i+L,u,add_pos pi w,?_⟩
  intro b y j k t pt m
  have l : t≤s := by
    apply le_of_cut_mul_le_mul_right (CutScalars.positive_lower_of_pos em pi)
    rw [g]
    exact ((mul_comm t i).le.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right w.le) pt)).trans m
  exact shrink (f b y j k) l (le_add_of_nonneg_left pi.le)

include em in
theorem uniform (h : LocalEstimate d) (proper : BallCompact d) (p : X) (pr : 0≤R) :
    ∃ s L, 0<s ∧ 0<L ∧ UniformEstimate d p R s L := by
  obtain ⟨r,K,u,v,g⟩ := uniform_local (P:=controlled d) (proper p _ pr) (by
    intro b y l m t e j pj a
    exact shrink (e j pj ((mul_le_mul_of_nonneg_right t pj).trans a)) le_rfl t)
    (fun z _ => local_control em h z)
  have o := CutAtomCompletion.one_positive
  obtain ⟨z,pz,k⟩ := divide_pos em v o
  obtain ⟨s,ps,sr,sz,_⟩ := smaller em (positive_gap u) pz pz
  have m := (mul_le_mul_of_nonneg_left sz v.le).trans_eq k
  have c := add_pos o (add_pos o o)
  refine ⟨s,K+(1+(1+1)),ps,add_pos v c,?_⟩
  intro b hb y
  rcases cut_le_total_of_em em (d.dist b y) (ofBase r) with l|l
  · exact shrink (g b hb y l s ps.le m) le_rfl (le_add_of_nonneg_right c.le)
  intro a w x z' t _ t1 e f i j
  have b1 := (mul_le_mul_of_nonneg_right t1 (d.nonnegative a b)).trans_eq (one_mul _)
  have b2 := (mul_le_mul_of_nonneg_right t1 (d.nonnegative w y)).trans_eq (one_mul _)
  have ux : d.dist x b≤d.dist b y := (d.symmetric _ _).trans_le
    (i.2.trans_le (b1.trans (e.trans (sr.trans l))))
  have uz := j.2.trans_le (b2.trans (f.trans (sr.trans l)))
  calc
    _ ≤ d.dist x b+(d.dist b y+d.dist y z') :=
      (d.triangle x b _).trans (BracketedReal.add_le_add le_rfl (d.triangle _ y _))
    _ ≤ d.dist b y+(d.dist b y+d.dist b y) :=
      BracketedReal.add_le_add ux (BracketedReal.add_le_add le_rfl uz)
    _ = (1+(1+1))*d.dist b y := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (d.nonnegative a w)) c.le).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left v.le)
        (BracketedReal.add_nonneg (d.nonnegative _ _) (d.nonnegative _ _)))

theorem opposites (h : LocalEstimate d) : LocalOpposites d := by
  intro z
  obtain ⟨r,s,L,u,v,_,f⟩ := h z
  have q : d.dist z z≤ofBase r := ((d.eq_zero_iff _ _).mpr rfl).trans_le (ofBase_le_iff.mpr u.le)
  refine ⟨s,v,?_⟩
  intro a x y b j k t g
  have l := (d.symmetric a z).trans_le b
  have w := f z z q q a a x y 1 CutAtomCompletion.one_positive.le le_rfl l l
    ⟨t.flip,by rw [one_mul,d.symmetric a z,j]⟩ ⟨g.flip,by rw [one_mul,d.symmetric a z,k]⟩
  rw [(d.eq_zero_iff a a).mpr rfl,(d.eq_zero_iff z z).mpr rfl,_root_.zero_add,mul_zero] at w
  exact (d.eq_zero_iff x y).mp (BracketedReal.le_antisymm w (d.nonnegative _ _))

end LocalFlow

end PhiMeans.ChoiceFree.PHI1.Hausdorff
