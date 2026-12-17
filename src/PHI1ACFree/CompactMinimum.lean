module

public import PHI1ACFree.CompactCore

@[expose] public section

namespace PHI1ACFree.CompactAnalysis
open PhiMeans.ChoiceFree
open Set BracketedReal
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a + 1, lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := CutScalars.orderedRing
variable {X : Type u}

/-- Membership in the candidate set together with the global minimum
inequality against every candidate. -/
def IsCutMinOn (F : X → C) (K : Set X) (x : X) : Prop :=
  x ∈ K ∧ ∀ y ∈ K, F x ≤ F y

/-- The full population minimizer set, without selecting a representative. -/
def cutArgminSet (F : X → C) (K : Set X) : Set X :=
  {x | IsCutMinOn F K x}

theorem IsCutMinOn.value_eq {F : X → C} {K : Set X} {x y : X}
    (hx : IsCutMinOn F K x) (hy : IsCutMinOn F K y) : F x = F y :=
  BracketedReal.le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)

/-- Explicit classical logic gives comparability of two located cuts.
The result is a proposition, not a chosen order structure. -/
theorem cut_le_total_of_em (em : ∀ P : Prop, P ∨ ¬ P) (a b : C) :
    a ≤ b ∨ b ≤ a := by
  rcases em (HasPositiveLowerBound (a-b)) with h | h
  · exact Or.inr (sub_nonneg.mp h.nonneg)
  · exact Or.inl (sub_nonpos.mp (CutScalars.nonpos_of_no_positive_lower h))

/-- A failed cut inequality has a positive rational improvement under
the explicitly supplied excluded-middle principle. -/
theorem exists_positive_cut_gap_of_not_le_of_em
    (em : ∀ P : Prop, P ∨ ¬ P) {a b : C} (h : ¬ a ≤ b) :
    ∃ s : Q, 0 < s ∧ b + q s ≤ a := by
  rcases em (HasPositiveLowerBound (a-b)) with hpos | hnot
  · obtain ⟨s,hs,hLower⟩ := hpos
    refine ⟨s,hs,?_⟩
    exact (BracketedReal.add_le_add (BracketedReal.le_refl b)
      (ofBase_le_of_lower hLower)).trans_eq (by abel)
  · exact False.elim (h (sub_nonpos.mp (CutScalars.nonpos_of_no_positive_lower hnot)))

/-- Finite comparison under EM proves existence of a least value on a
nonempty finite list. It does not extract a selector into the data universe. -/
theorem exists_cut_least_in_cons_of_em {Y : Type*}
    (em : ∀ P : Prop, P ∨ ¬ P) (F : Y → C) (first : Y) (rest : List Y) :
    ∃ x ∈ first :: rest, ∀ y ∈ first :: rest, F x ≤ F y := by
  induction rest generalizing first with
  | nil =>
      refine ⟨first,List.mem_cons_self,fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with h | h
      · subst y
        exact le_rfl
      · exact (List.not_mem_nil h).elim
  | cons next rest ih =>
      obtain ⟨x,hx,hLeast⟩ := ih next
      rcases cut_le_total_of_em em (F first) (F x) with h | h
      · refine ⟨first,List.mem_cons_self,fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with heq | hy
        · subst y
          exact le_rfl
        · exact h.trans (hLeast y hy)
      · refine ⟨x,List.mem_cons_of_mem first hx,fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with heq | hy
        · subst y
          exact h
        · exact hLeast y hy

/-- Cancellation used by the finite-cover and convergence estimates. -/
theorem cut_le_of_add_left_le {a b c : C} (h : a+b ≤ a+c) : b ≤ c := by
  have hh := BracketedReal.add_le_add (BracketedReal.le_refl (-a)) h
  simpa only [← _root_.add_assoc,neg_add_cancel,_root_.zero_add] using hh

/-- A positive rational improvement cannot return to the same value. -/
theorem cut_positive_gap_irrefl {a : C} {s : Q} (hs : 0 < s)
    (h : a+q s ≤ a) : False := by
  have h' : a+q s ≤ a+0 := h.trans_eq (_root_.add_zero a).symm
  exact (not_le_of_gt hs) (ofBase_le_iff.mp (cut_le_of_add_left_le h'))

/-- Spending half an objective gap on continuity leaves the other half. -/
theorem cut_halfGap_transfer {a b c : C} {s : Q}
    (hGap : a+q (s+s) ≤ b) (hVariation : b ≤ c+q s) :
    a+q s ≤ c := by
  have h := BracketedReal.add_le_add (hGap.trans hVariation)
    (BracketedReal.le_refl (-(q s)))
  simpa only [ofBase_add,_root_.add_assoc,add_neg_cancel,_root_.add_zero] using h

private structure CutImprovementPatch (d : DistanceData C X) (K : Set X) (F : X → C) where
  center : X
  competitor : X
  radius : Q
  gap : Q
  center_mem : center ∈ K
  competitor_mem : competitor ∈ K
  radius_pos : 0 < radius
  gap_pos : 0 < gap
  improves : ∀ y ∈ K, d.dist center y ≤ q radius → F competitor+q gap ≤ F y

/-- A uniformly continuous cut-valued function on a nonempty compact
cut-metric set attains its minimum under explicit propositional EM.
The compactness assumption is the actual finite-open-subcover property. -/
theorem exists_isCutMinOn_of_compact_of_em
    (d : DistanceData C X) {K : Set X} {F : X → C}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) (hNonempty : K.Nonempty)
    (hMod : CutUniformScalarModulus d K F) (em : ∀ P : Prop, P ∨ ¬ P) :
    ∃ m : X, IsCutMinOn F K m := by
  rcases em (∃ m : X, IsCutMinOn F K m) with hMin | hNoMin
  · exact hMin
  · exfalso
    have hImprove (x : X) (hx : x ∈ K) :
        ∃ y ∈ K, ∃ s : Q, 0 < s ∧ F y+q s ≤ F x := by
      rcases em (∃ y ∈ K, HasPositiveLowerBound (F x-F y)) with h | h
      · obtain ⟨y,hy,s,hs,hLower⟩ := h
        refine ⟨y,hy,s,hs,?_⟩
        exact (BracketedReal.add_le_add (BracketedReal.le_refl (F y))
          (ofBase_le_of_lower hLower)).trans_eq (by abel)
      · apply False.elim
        apply hNoMin
        refine ⟨x,hx,fun y hy => ?_⟩
        exact sub_nonpos.mp (CutScalars.nonpos_of_no_positive_lower
          (fun hpos => h ⟨y,hy,hpos⟩))
    let I := CutImprovementPatch d K F
    have hLocal (x : X) (hx : x ∈ K) : ∃ i : I, i.center = x := by
      obtain ⟨y,hy,s,hs,hGap⟩ := hImprove x hx
      obtain ⟨t,ht,htt⟩ := exists_rational_half hs
      obtain ⟨r,hr,hVariation⟩ := hMod t ht
      refine ⟨⟨x,y,r,t,hx,hy,hr,ht,?_⟩,rfl⟩
      intro z hz hdist
      apply cut_halfGap_transfer (b := F x)
      · rw [htt]
        exact hGap
      · exact hVariation x hx z hz hdist
    obtain ⟨seeds,hCover⟩ := hCompact I
      (fun i => cutRationalOpenBall d i.center i.radius)
      (fun i => isCutOpenIn_cutRationalOpenBall d K i.center i.radius) (fun x hx => by
        obtain ⟨i,hi⟩ := hLocal x hx
        refine ⟨i,0,i.radius_pos,?_⟩
        change d.dist i.center x ≤ q 0
        rw [hi,(d.eq_zero_iff x x).mpr rfl]
        exact le_rfl)
    obtain ⟨x,hx⟩ := hNonempty
    obtain ⟨first,_,_⟩ := hCover x hx
    obtain ⟨least,_,hLeast⟩ := exists_cut_least_in_cons_of_em em
      (fun i : I => F i.competitor) first seeds
    obtain ⟨patch,hPatch,s,hs,hNear⟩ := hCover least.competitor least.competitor_mem
    have hImproves := patch.improves least.competitor least.competitor_mem
      (hNear.trans (ofBase_le_iff.mpr hs.le))
    exact cut_positive_gap_irrefl patch.gap_pos
      (hImproves.trans (hLeast patch (List.mem_cons_of_mem first hPatch)))

/-- Compact attainment makes the whole argmin set nonempty without
specifying any minimizer-selection function. -/
theorem cutArgminSet_nonempty_of_compact_of_em
    (d : DistanceData C X) {K : Set X} {F : X → C}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) (hNonempty : K.Nonempty)
    (hMod : CutUniformScalarModulus d K F) (em : ∀ P : Prop, P ∨ ¬ P) :
    (cutArgminSet F K).Nonempty :=
  exists_isCutMinOn_of_compact_of_em d hCompact hNonempty hMod em

end PHI1ACFree.CompactAnalysis
