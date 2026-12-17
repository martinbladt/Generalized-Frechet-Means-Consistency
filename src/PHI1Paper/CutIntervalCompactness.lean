module

public import PHI1Paper.CutSupremum
public import PHI1ACFree.CompactMinimum

@[expose] public section

/-! # Closed cut-real intervals are compact under explicit propositional EM

The supremum of finitely covered initial intervals is defined directly by its
lower cut. An open neighborhood at that supremum extends one finite cover.
Only individual witnesses and finite lists are opened inside propositions;
no sequence of subdivisions, radii, points, or cover indices is selected.
-/

namespace PhiMeans.ChoiceFree

open Set BracketedReal PHI1ACFree.CompactAnalysis
set_option autoImplicit false

local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance : IsOrderedRing C := PHI1ACFree.CutScalars.orderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder

private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

universe w

/-- A bounded supremum is approached by one member of its defining family
at any positive rational tolerance. No family of approximants is chosen. -/
theorem exists_near_cutSupOfBoundedEM25
    (em : ∀ P : Prop, P ∨ ¬P) (F : C → Prop)
    (hne : ∃ x, F x) (hb : ∃ B : C, ∀ x, F x → x ≤ B)
    {ε : Q} (hε : 0 < ε) :
    ∃ x, F x ∧ cutSupOfBoundedEM em F hne hb ≤ x+q ε := by
  let c := cutSupOfBoundedEM em F hne hb
  rcases em (∃ x, F x ∧ c ≤ x+q ε) with h | h
  · exact h
  · have hUpper : ∀ x, F x → x ≤ c-q ε := by
      intro x hx
      rcases cut_le_total_of_em em x (c-q ε) with hle | hle
      · exact hle
      · exact (h ⟨x,hx,sub_le_iff_le_add.mp hle⟩).elim
    have hc : c ≤ c-q ε := (cutSupOfBoundedEM_spec em F hne hb).2 _ hUpper
    have hz : q ε ≤ (0 : C) := calc
      q ε = c+(q ε-c) := by ring
      _ ≤ (c-q ε)+(q ε-c) := BracketedReal.add_le_add hc le_rfl
      _ = 0 := by ring
    exact ((not_le_of_gt hε) (ofBase_le_iff.mp hz)).elim

/-- Every relative open cover of a closed cut-real interval has a finite
subcover. The cover index type may live in any universe. Explicit EM is
used propositionally; fan uniformity and countable choice are not inputs. -/
theorem hasFiniteCutOpenSubcovers_cutIcc25
    (em : ∀ P : Prop, P ∨ ¬P) {a b : C} (hab : a ≤ b) :
    HasFiniteCutOpenSubcovers.{0,w} cutDistanceData (Icc a b) := by
  intro I U hOpen hCover
  let F (t : C) : Prop := a ≤ t ∧ t ≤ b ∧
    ∃ seeds : List I, ∀ x : C, a ≤ x → x ≤ t → ∃ i ∈ seeds, x ∈ U i
  have ha : F a := by
    obtain ⟨i,hi⟩ := hCover a ⟨le_rfl,hab⟩
    refine ⟨le_rfl,hab,[i],fun x hax hxa => ?_⟩
    have hx : x = a := BracketedReal.le_antisymm hxa hax
    exact ⟨i,List.mem_singleton_self i,hx.symm ▸ hi⟩
  have hne : ∃ x, F x := ⟨a,ha⟩
  have hb : ∃ B : C, ∀ x, F x → x ≤ B := ⟨b,fun _ h => h.2.1⟩
  let c := cutSupOfBoundedEM em F hne hb
  have hc := cutSupOfBoundedEM_spec em F hne hb
  have hac : a ≤ c := hc.1 a ha
  have hcb : c ≤ b := hc.2 b (fun _ h => h.2.1)
  obtain ⟨i,hi⟩ := hCover c ⟨hac,hcb⟩
  obtain ⟨r,hr,hBall⟩ := hOpen i c ⟨hac,hcb⟩ hi
  obtain ⟨t,ht,hNear⟩ := exists_near_cutSupOfBoundedEM25 em F hne hb hr
  obtain ⟨seeds,hSeeds⟩ := ht.2.2
  have hExtend (d : C) (hcd : c ≤ d) (hdb : d ≤ b) (hdc : d ≤ c+q r) : F d := by
    refine ⟨hac.trans hcd,hdb,i::seeds,fun x hax hxd => ?_⟩
    rcases cut_le_total_of_em em x t with hxt | htx
    · obtain ⟨j,hj,hU⟩ := hSeeds x hax hxt
      exact ⟨j,List.mem_cons_of_mem _ hj,hU⟩
    · refine ⟨i,List.mem_cons_self,hBall x ⟨hax,hxd.trans hdb⟩ ?_⟩
      apply (cutDistanceData_dist_le_iff (ofBase_le_iff.mpr hr.le)).mpr
      exact ⟨hNear.trans (BracketedReal.add_le_add htx le_rfl),hxd.trans hdc⟩
  rcases cut_le_total_of_em em (c+q r) b with hleft | hright
  · have hbad : c+q r ≤ c := hc.1 _
      (hExtend _ (le_add_of_nonneg_right (ofBase_le_iff.mpr hr.le)) hleft le_rfl)
    have hz : q r ≤ (0 : C) := calc
      q r = (c+q r)+(-c) := by ring
      _ ≤ c+(-c) := BracketedReal.add_le_add hbad le_rfl
      _ = 0 := add_neg_cancel c
    exact ((not_le_of_gt hr) (ofBase_le_iff.mp hz)).elim
  · obtain ⟨chosen,hChosen⟩ := (hExtend b hcb le_rfl hright).2.2
    exact ⟨chosen,fun x hx => hChosen x hx.1 hx.2⟩

end PhiMeans.ChoiceFree
