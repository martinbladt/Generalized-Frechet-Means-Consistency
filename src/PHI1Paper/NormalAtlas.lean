module
public import PHI1Paper.GlobalHausdorff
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

open CutEuclidean
variable {n : ℕ} {p : X} {f : Tangent n → X}

/-- Upper first-order distance estimate in orthonormal coordinates at the origin. -/
def TangentEstimate (d : DistanceData C X) (f : Tangent n → X) : Prop :=
  ∀ u v, ∀ ε : Q, 0<ε → ∃ t : C, 0<t ∧ t≤1 ∧
    d.dist (f (t • u)) (f (t • v)) ≤ t*(norm (u-v)+ofBase ε)

theorem euclidean_antipode (u v : Tangent n) (e : norm u=norm v)
    (l : norm u + norm v ≤ norm (u-v)) : u= -v := by
  have g : norm (u-v) = norm u + norm v := by
    refine BracketedReal.le_antisymm ?_ l
    rw [sub_eq_add_neg,←norm_neg v]
    exact norm_add_le _ _
  have par : normSq (u+v) + normSq (u-v) =
      (normSq u+normSq v)+(normSq u+normSq v) := by
    have a (x : Tangent n) : dot x (u+v) = dot x u+dot x v := by
      rw [dot_comm x (u+v),dot_add,dot_comm u x,dot_comm v x]
    have b (x : Tangent n) : dot x (u-v) = dot x u-dot x v := by
      rw [dot_comm x (u-v),dot_sub,dot_comm u x,dot_comm v x]
    unfold normSq
    rw [dot_add,dot_sub,a,a,b,b]
    ring
  have h : normSq (u+v)=0 := by
    rw [←norm_mul_self (u-v),←norm_mul_self u,←norm_mul_self v,g,e] at par
    calc
      _ = ((norm v*norm v+norm v*norm v)+(norm v*norm v+norm v*norm v)) -
          (norm v+norm v)*(norm v+norm v) := by rw [←par];ring
      _ = 0 := by ring
  exact eq_neg_of_add_eq_zero_left ((normSq_eq_zero_iff _).mp h)

include em in
theorem antipodal_lifts (h : NormalData d p f) (est : TangentEstimate d f)
    {u v : Tangent n} (e : norm u=norm v)
    (a : d.dist (f u) (f v)=norm u+norm v) : u= -v := by
  apply euclidean_antipode u v e
  apply close_le em CutAtomCompletion.one_positive
  intro ε r
  obtain ⟨t,pt,lt,g⟩ := est u v ε r
  have step (x : Tangent n) : d.dist (f (t • x)) (f x) ≤ (1-t)*norm x := by
    have b := h.arc em x _ _ pt.le lt
    rwa [unitScale] at b
  have m := (d.triangle (f u) (f (t • u)) (f v)).trans
    (BracketedReal.add_le_add ((d.symmetric _ _).trans_le (step u))
      ((d.triangle _ (f (t • v)) _).trans (BracketedReal.add_le_add g (step v))))
  have k : t*(norm u+norm v) ≤ t*(norm (u-v)+ofBase ε) := by
    calc
      _ = d.dist (f u) (f v) - ((1-t)*norm u+(1-t)*norm v) := by rw [a];ring
      _ ≤ _ := by
        rw [sub_le_iff_le_add]
        exact m.trans_eq (by ring)
  obtain ⟨b,hb,w⟩ := divide_pos em pt CutAtomCompletion.one_positive
  have x := mul_le_mul_of_nonneg_right k hb.le
  rw [_root_.mul_comm t,_root_.mul_comm t,_root_.mul_assoc,_root_.mul_assoc,w,mul_one,mul_one] at x
  rwa [one_mul]

/-- Every center has exponential coordinates, with no simultaneous selection. -/
def NormalAtlas (d : DistanceData C X) (n : ℕ) :=
  ∀ z, ∃ f : Tangent n → X, NormalData d z f ∧ TangentEstimate d f

include em in
theorem opposites_of_atlas (a : NormalAtlas d n) : LocalOpposites d := by
  intro z
  obtain ⟨f,h,e⟩ := a z
  obtain ⟨r,p,k⟩ := h.chart
  refine ⟨r,p,?_⟩
  intro u v w l b c A B
  obtain ⟨i,hi,ei⟩ := k u l
  obtain ⟨j,hj,ej⟩ := k v (b.trans_le l)
  obtain ⟨m,hm,em'⟩ := k w (c.trans_le l)
  have t := antipodal_lifts em h e (u:=j) (v:=i) (by rw [ei,ej,b]) (by
    rw [hj,hi,ei,ej,d.symmetric z v];exact A)
  have y := antipodal_lifts em h e (u:=m) (v:=i) (by rw [ei,em',c]) (by
    rw [hm,hi,ei,em',d.symmetric z w];exact B)
  rw [←hj,←hm,t,y]

end PhiMeans.ChoiceFree.PHI1.Hausdorff

