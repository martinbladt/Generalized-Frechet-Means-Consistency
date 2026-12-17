module
public import PHI1Paper.FinitePacking
public import PHI1Paper.Native.Geometry.ChoiceFreeCutRationalGrid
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
variable {n : ℕ} {p : X} {f : Tangent n → X}


variable {q : X} {c : C}

include em in
theorem site_closed {R L : C} (hL : 0<L) (lip : LipBall d f R L) (p q : X) (i : ℕ) :
    ClosedMesh (euclid n) (site d p q f R i) := by
  intro x near
  have moved (r : Q) (hr : 0<r) :
      ∃ y, (norm y≤R ∧ d.dist p (f y)=norm y ∧ d.dist q (f y)=norm y) ∧
        (euclid n).dist (stretch i • x) y ≤ stretch i * ofBase r := by
    obtain ⟨y,h,g⟩ := near r hr
    refine ⟨stretch i • y,h,?_⟩
    rw [scaled_dist (stretch_pos i).le]
    exact mul_le_mul_of_nonneg_left g (stretch_pos i).le
  let v := stretch i • x
  have lv : norm v≤R := by
    apply close_le em (stretch_pos i)
    intro r hr
    obtain ⟨y,g,h⟩ := moved r hr
    exact (norm_le v y).trans (BracketedReal.add_le_add g.1 h)
  have each (z : X) (pick : z=p ∨ z=q) : d.dist z (f v)=norm v := by
    have u := CutScalars.product_positive em _ _ hL (stretch_pos i)
    have b (r : Q) (hr : 0<r) : ∃ y, d.dist z (f y)=norm y ∧
        (euclid n).dist v y ≤ stretch i * ofBase r ∧
        d.dist (f v) (f y) ≤ (L*stretch i)*ofBase r := by
      obtain ⟨y,⟨a,g,t⟩,h⟩ := moved r hr
      refine ⟨y,?_,h,?_⟩
      · rcases pick with rfl|rfl
        · exact g
        · exact t
      rw [mul_assoc]
      exact (lip _ lv _ a).trans (mul_le_mul_of_nonneg_left h hL.le)
    apply BracketedReal.le_antisymm
    · apply close_le em (add_pos (stretch_pos i) u)
      intro r hr
      obtain ⟨y,e,g,h⟩ := b r hr
      rw [add_mul,←_root_.add_assoc]
      apply (d.triangle _ (f y) _).trans
      rw [e,d.symmetric (f y) (f v)]
      refine BracketedReal.add_le_add ((norm_le y v).trans ?_) h
      rw [(euclid n).symmetric y v]
      exact BracketedReal.add_le_add le_rfl g
    · apply close_le em (add_pos u (stretch_pos i))
      intro r hr
      obtain ⟨y,e,g,h⟩ := b r hr
      rw [add_mul,←_root_.add_assoc]
      apply (norm_le v y).trans
      rw [←e]
      exact BracketedReal.add_le_add ((d.triangle _ (f v) _).trans
        (BracketedReal.add_le_add le_rfl h)) g
  exact ⟨lv,each p (.inl rfl),each q (.inr rfl)⟩


include em in
theorem bounded_null_grid (hc : 0≤c)
    (nb : Nonbranching d) (rad : Radial d p f) (ne : p≠q)
    (R : C) (hr : 0≤R) : ¬Lower d n c (boundedBisector d p q R) 0 := by
  obtain ⟨L,hL,hf⟩ := rad.lip R hr
  apply mesh_packing em R hr (site d p q f R) (site_closed em hL hf p q)
    (fun i x hx => (expand_norm (stretch_ge i) x).trans hx.1) (disjoint_sites em nb rad ne R) hc
    (CutScalars.product_positive em _ _ hL (add_pos CutAtomCompletion.one_positive
      CutAtomCompletion.one_positive)) _ (fun i v => f (stretch i • v))
  · intro i x hx
    obtain ⟨v,hv,u⟩ := rad.reach x
    obtain ⟨y,hy⟩ := stretch_onto em i v
    refine ⟨y,?_,by rw [hy,hv]⟩
    change norm (stretch i • y)≤R ∧ _ ∧ _
    rw [hy,hv,u]
    exact ⟨hx.1,rfl,hx.2.symm⟩
  · intro i y hy z hz
    apply (hf _ hy.1 _ hz.1).trans
    rw [scaled_dist (stretch_pos i).le,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (stretch_le i) ((euclid n).nonnegative _ _)) hL.le


include em in
theorem finite_from_grid [MeasurableSpace X] (H : Supplied d n c) (hc : 0≤c)
    (rad : Radial d p f) : FiniteWindows H p := by
  intro E b no
  obtain ⟨R,hr,t⟩ := cutMetricWindowSets_boundedFrom d p b p
  obtain ⟨L,hL,hf⟩ := rad.lip R hr
  let K : Set (Tangent n) := {v | norm v≤R}
  obtain ⟨B,hB⟩ := finite_grid_cost em n R c hc
  obtain ⟨_,v,_,big,_⟩ := (L^n*B).bracket ConstructiveRational.zero_lt_fraction_one
  have l := H.spec _ b.1 v
  rw [no] at l
  obtain ⟨δ,w,a,h,neg⟩ := l.mp trivial
  obtain ⟨s,hs,g⟩ := divide_pos em hL a
  obtain ⟨r,U,a',b',cell,cov,bound⟩ := hB s hs
  have tk : Budget (euclid n) n c K s B := by
    obtain ⟨F,u,j,i,o,y,l'⟩ := finite_budget (n:=n) cov cell a' b' hc
    exact ⟨F,u,j,i,o,y,fun m => (l' m).trans bound⟩
  have sur : ∀ x∈E, ∃ y∈K, f y=x := by
    intro x e
    obtain ⟨y,fy,ny⟩ := rad.reach x
    exact ⟨y,ny.trans_le ((d.symmetric _ _).trans_le (t x e)),fy⟩
  have j := budget_image (d:=d) hL.le f sur hf tk
  rw [g] at j
  obtain ⟨U,r,o,m,sc,di,z⟩ := j
  exact neg ⟨U,r,o,m,sc,di,fun k => (z k).trans
    ((le_ofBase_of_not_lower big).trans h.le)⟩


end PhiMeans.ChoiceFree.PHI1.Hausdorff
