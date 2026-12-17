module
public import PHI1Paper.BallSequence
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


namespace Rinow
open CountableCharts SquareIndexing LengthConverse PHI1Paper.FiniteCoordinateCompactness
variable {U : ℕ → Set X} {p q : X} {R S : C}

def CompleteGraphs (d : DistanceData C X) :=
  ∀ G : ℕ → X → Prop, (∀ i, ∃! x, G i x) →
    (∀ t : Q, 0<t → ∃ n, ∀ i j, n≤i → i≤j → ∀ x y, G i x → G j y → d.dist x y≤ofBase t) →
    ∃ p, ∀ t : Q, 0<t → ∃ n, ∀ i, n≤i → ∀ x, G i x → d.dist p x≤ofBase t

def Complete (d : DistanceData C X) :=
  ∀ u : ℕ → X, (∀ t : Q, 0<t → ∃ n, ∀ i j, n≤i → i≤j → d.dist (u i) (u j)≤ofBase t) →
    ∃ p, ∀ t : Q, 0<t → ∃ n, ∀ i, n≤i → d.dist p (u i)≤ofBase t

theorem to_graphs (h : Complete d) (spec : HasDescriptions X) : CompleteGraphs d := by
  obtain ⟨pick,s⟩ := spec
  intro G u a
  let v (i : ℕ) := pick _ (u i)
  have f (i : ℕ) : G i (v i) := s _ _
  obtain ⟨p,g⟩ := h v (by
    intro t ht
    obtain ⟨n,k⟩ := a t ht
    exact ⟨n,fun i j l e => k i j l e _ _ (f i) (f j)⟩)
  refine ⟨p,fun t ht => ?_⟩
  obtain ⟨n,k⟩ := g t ht
  exact ⟨n,fun i l x e => (u i).unique (f i) e ▸ k i l⟩

theorem of_graphs (h : CompleteGraphs d) : Complete d := by
  intro u a
  obtain ⟨p,g⟩ := h (fun i x => x=u i) (fun i => ⟨u i,rfl,fun _ e => e⟩) (by
    intro t ht
    obtain ⟨n,k⟩ := a t ht
    refine ⟨n,?_⟩
    rintro i j l e _ _ rfl rfl
    exact k i j l e)
  refine ⟨p,fun t ht => ?_⟩
  obtain ⟨n,k⟩ := g t ht
  exact ⟨n,fun i l => k i l _ rfl⟩

variable {A B D : X × C}

include em in
theorem near_inf (b : Bad d A.1 A.2) (U : ℕ → Set X) {t : Q} (pt : 0<t) :
    ∃ n B, B∈walk d U A n ∧ ∀ j D, D∈walk d U A j → ¬ofBase t+scaledRadius D≤scaledRadius B := by
  rcases em (∃ n B, B∈walk d U A n ∧ ∀ j D, D∈walk d U A j → ¬ofBase t+scaledRadius D≤scaledRadius B) with a|a
  · exact a
  exfalso
  have iter (m : ℕ) : ∃ n B, B∈walk d U A n ∧ m • ofBase t + scaledRadius B≤scaledRadius A := by
    induction m with
    | zero => exact ⟨0,A,rfl,by rw [zero_nsmul,_root_.zero_add]⟩
    | succ m ih =>
      obtain ⟨n,B,v,c⟩ := ih
      rcases em (∃ j D, D∈walk d U A j ∧ ofBase t+scaledRadius D≤scaledRadius B) with g|g
      · obtain ⟨j,D,w,e⟩ := g
        refine ⟨j,D,w,?_⟩
        rw [succ_nsmul,_root_.add_assoc]
        exact (BracketedReal.add_le_add le_rfl e).trans c
      exact False.elim (a ⟨n,B,v,fun j D w e => g ⟨j,D,w,e⟩⟩)
  obtain ⟨m,h⟩ := steps (scaledRadius A + ofBase t) pt
  obtain ⟨_,B,w,l⟩ := iter m
  exact (not_le_of_gt (lt_add_of_pos_right (scaledRadius A) (positive_gap pt)))
    ((h.trans (le_add_of_nonneg_right (scaledRadius_pos (bad_walk b w)))).trans l)

def centres (d : DistanceData C X) (U : ℕ → Set X) (A : X × C) (i : ℕ) (x : X) :=
  ∃ B∈walk d U A i, B.1=x

include em in
theorem converges (l : Intrinsic d) (basis : Basis d U) (loc : ∀ x, CompactAt d x)
    (b : Bad d A.1 A.2) (c : CompleteGraphs d) :
    ∃ p, ∀ t : Q, 0<t → ∃ n, ∀ i, n≤i → ∀ B∈walk d U A i, d.dist p B.1≤ofBase t := by
  have vis := visited em l basis loc b
  have u (i : ℕ) : ∃! x, centres d U A i x := by
    obtain ⟨B,h,v⟩ := vis i
    refine ⟨B.1,⟨B,h,rfl⟩,?_⟩
    rintro _ ⟨D,s,rfl⟩
    exact congrArg Prod.fst (v D s)
  obtain ⟨p,g⟩ := c (centres d U A) u (by
    intro t pt
    obtain ⟨n,B,w,h⟩ := near_inf em b U pt
    refine ⟨n,?_⟩
    rintro i j v e _ _ ⟨D,s,rfl⟩ ⟨E,k,rfl⟩
    rcases cut_le_total_of_em em (d.dist D.1 E.1) (ofBase t) with a|a
    · exact a
    have t1 := travel_bound basis v w s
    have t2 := travel_bound basis e s k
    exact (h j E k (((BracketedReal.add_le_add a le_rfl).trans t2).trans
      ((le_add_of_nonneg_left (d.nonnegative _ _)).trans t1))).elim)
  refine ⟨p,fun t ht => ?_⟩
  obtain ⟨n,k⟩ := g t ht
  exact ⟨n,fun i l B w => k i l _ ⟨B,w,rfl⟩⟩

/- Closed balls are compact. No uniform neighbourhood size is assumed. -/
include em in
theorem proper_graphs (l : Intrinsic d) (basis : Basis d U) (loc : ∀ x, CompactAt d x)
    (c : CompleteGraphs d) : BallCompact d := by
  intro x R pr
  rcases em (Compact d x R) with k|k
  · exact k
  exfalso
  let A := (x,R)
  have b : Bad d A.1 A.2 := ⟨pr,k⟩
  obtain ⟨p,f⟩ := converges em l basis loc b c
  obtain ⟨r,hr,i,good⟩ := fit_near em (loc p)
  obtain ⟨t,pt,lower⟩ := low i
  obtain ⟨m,g⟩ := f r hr
  obtain ⟨n,B,v,a⟩ := near_inf em b U pt
  obtain ⟨D,w,_⟩ := visited em l basis loc b (max m n)
  obtain ⟨E,h⟩ := move_exists em l basis loc (bad_walk b w)
  have t1 := travel_bound basis (le_max_right m n) v w
  exact a (max m n+1) E ⟨D,w,h⟩ ((radius_drop h (good _ (g _ (le_max_left m n) D w)) lower).trans
    ((le_add_of_nonneg_left (d.nonnegative _ _)).trans t1))

include em in
theorem proper (l : Intrinsic d) (basis : Basis d U) (loc : ∀ x, CompactAt d x)
    (c : Complete d) (spec : HasDescriptions X) : BallCompact d :=
  proper_graphs em l basis loc (to_graphs c spec)

end Rinow

end PhiMeans.ChoiceFree.PHI1.Hausdorff
