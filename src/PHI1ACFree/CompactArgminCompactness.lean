module

public import PHI1ACFree.CompactArgminConsistency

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

private def dropNone {I : Type u} : List (Option I) → List I
  | [] => []
  | none :: rest => dropNone rest
  | some i :: rest => i :: dropNone rest

private theorem mem_dropNone {I : Type u} (i : I) : ∀ l : List (Option I),
    some i ∈ l → i ∈ dropNone l := by
  intro l
  induction l with
  | nil => exact fun h => (List.not_mem_nil h).elim
  | cons j l ih =>
    intro h
    cases j with
    | none =>
      rcases List.mem_cons.mp h with h | h
      · cases h
      · exact ih h
    | some j =>
      rcases List.mem_cons.mp h with h | h
      · have hij : i = j := Option.some.inj h
        cases hij
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

/-- A relatively closed subset of a compact cut-metric set is compact.
Only propositional excluded middle is used to extend its relative covers. -/
theorem HasFiniteCutOpenSubcovers.closed_subset_of_em
    {d : DistanceData C X} {K S : Set X}
    (hK : HasFiniteCutOpenSubcovers.{u,u} d K)
    (em : ∀ P : Prop, P ∨ ¬ P) (hSK : S ⊆ K)
    (hClosed : IsCutOpenIn d K Sᶜ) : HasFiniteCutOpenSubcovers.{u,u} d S := by
  intro I U hOpen hCover
  let V : Option I → Set X
    | none => Sᶜ
    | some i => U i ∪ Sᶜ
  have ho : ∀ i, IsCutOpenIn d K (V i) := by
    intro i
    cases i with
    | none => exact hClosed
    | some i =>
      intro x hx hxV
      rcases em (x ∈ S) with hxS | hxS
      · have hxU : x ∈ U i := hxV.elim (fun h => h) (fun h => (h hxS).elim)
        obtain ⟨r, hr, hloc⟩ := hOpen i x hxS hxU
        refine ⟨r, hr, fun y hy hxy => ?_⟩
        rcases em (y ∈ S) with hyS | hyS
        · exact Or.inl (hloc y hyS hxy)
        · exact Or.inr hyS
      · obtain ⟨r, hr, hloc⟩ := hClosed x hx hxS
        exact ⟨r, hr, fun y hy hxy => Or.inr (hloc y hy hxy)⟩
  obtain ⟨l, hl⟩ := hK (Option I) V ho (fun x hx => by
    rcases em (x ∈ S) with hxS | hxS
    · obtain ⟨i, hi⟩ := hCover x hxS
      exact ⟨some i, Or.inl hi⟩
    · exact ⟨none, hxS⟩)
  refine ⟨dropNone l, fun x hx => ?_⟩
  obtain ⟨i, hi, hxV⟩ := hl x (hSK hx)
  cases i with
  | none => exact (hxV hx).elim
  | some i =>
    exact ⟨i, mem_dropNone i l hi, hxV.elim (fun h => h) (fun h => (h hx).elim)⟩

/-- A continuous objective's entire argmin set on a compact domain is
compact, even when it contains more than one point. -/
theorem cutArgminSet_compact_of_compact_of_em
    (d : DistanceData C X) {K : Set X} {F : X → C}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) (hNonempty : K.Nonempty)
    (hMod : CutUniformScalarModulus d K F) (em : ∀ P : Prop, P ∨ ¬ P) :
    HasFiniteCutOpenSubcovers.{u,u} d (cutArgminSet F K) := by
  obtain ⟨m, hm⟩ := exists_isCutMinOn_of_compact_of_em d hCompact hNonempty hMod em
  apply hCompact.closed_subset_of_em (S := cutArgminSet F K) em (fun _ hx => hx.1)
  intro x hx hn
  have hNotLe : ¬ F x ≤ F m := by
    intro h
    exact hn ⟨hx, fun y hy => h.trans (hm.2 y hy)⟩
  obtain ⟨s, hs, hGap⟩ := exists_positive_cut_gap_of_not_le_of_em em hNotLe
  obtain ⟨t, ht, htt⟩ := exists_rational_half hs
  obtain ⟨r, hr, hVariation⟩ := hMod t ht
  refine ⟨r, hr, fun y hy hxy hMin => ?_⟩
  have hg : F m + q (t+t) ≤ F x := by rw [htt]; exact hGap
  have htrans := cut_halfGap_transfer hg (hVariation x hx y hy hxy)
  exact cut_positive_gap_irrefl ht (htrans.trans (hMin.2 m hm.1))

/-- The complete argmin set of an actual continuous objective on a
nonempty compact native metric set is nonempty and compact. -/
theorem continuousOn_argmin_nonempty_compact (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {K : Set X} {F : X → C}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) (hNonempty : K.Nonempty)
    (hCont : CutContinuousOn d K F) :
    (cutArgminSet F K).Nonempty ∧ HasFiniteCutOpenSubcovers.{u,u} d (cutArgminSet F K) := by
  have hMod := continuousOn_uniformScalarModulus d hCompact hCont
  exact ⟨cutArgminSet_nonempty_of_compact_of_em d hCompact hNonempty hMod em,
    cutArgminSet_compact_of_compact_of_em d hCompact hNonempty hMod em⟩

/-- Topological continuity also supplies the positive uniform gap away
from the whole minimizer set; uniqueness is not required. -/
theorem continuousOn_argmin_separation (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {K : Set X} {F : X → C}
    (hCompact : HasFiniteCutOpenSubcovers.{u,u} d K) (hNonempty : K.Nonempty)
    (hCont : CutContinuousOn d K F) :
    ∀ ε : Q, 0 < ε → ∃ δ : Q, 0 < δ ∧
      ∀ m ∈ cutArgminSet F K, ∀ x ∈ K,
        (∀ z ∈ cutArgminSet F K, q ε ≤ d.dist x z) → F m+q δ ≤ F x :=
  cutArgmin_uniform_separation_of_compact_of_em d hCompact hNonempty
    (continuousOn_uniformScalarModulus d hCompact hCont) em

end PHI1ACFree.CompactAnalysis
