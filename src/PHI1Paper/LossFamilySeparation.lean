module

public import PHI1Paper.LossFamilyTopology

@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal ExtendedCutIntegral PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u w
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
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

variable {X : Type u}

/-- For one uniformly continuous objective on a compact set, a single
positive gap controls all pairs separated by a prescribed distance. -/
theorem fixed_pair_gap (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {K : Set X} (hK : HasFiniteCutOpenSubcovers.{u,u} d K)
    {f : X → C} (hMod : CutUniformScalarModulus d K f) (hUnique : UniqueMinOn K f)
    {ε : Q} (hε : 0 < ε) :
    ∃ g : Q, 0 < g ∧ ∀ m ∈ cutArgminSet f K, ∀ x ∈ K, ∀ y ∈ K,
      q ε ≤ d.dist x y → f m+f m+q g ≤ f x+f y := by
  obtain ⟨m,hm,hM⟩ := hUnique
  obtain ⟨s,hs,hss⟩ := PHI1ACFree.CompactAnalysis.exists_rational_half hε
  obtain ⟨t,ht,htt⟩ := PHI1ACFree.CompactAnalysis.exists_rational_half hs
  have hsε : s < ε := by rw [← hss]; exact lt_add_of_pos_right _ hs
  obtain ⟨g,hg,hCases⟩ := cutArgmin_uniform_near_or_gap_of_compact_of_em d hK hMod em hm ht
  refine ⟨g,hg,fun m' hm' x hx y hy hFar => ?_⟩
  rw [hM m' hm']
  rcases hCases x hx with ⟨z,hz,hxz⟩ | hX
  · rcases hCases y hy with ⟨v,hv,hyv⟩ | hY
    · rw [hM z hz] at hxz
      rw [hM v hv] at hyv
      have hd : d.dist x y ≤ q s := ((d.triangle x m y).trans
        (BracketedReal.add_le_add hxz ((d.symmetric m y).trans_le hyv))).trans_eq
          (by rw [← ofBase_add,htt])
      exact ((not_le_of_gt hsε) (ofBase_le_iff.mp (hFar.trans hd))).elim
    · exact (show f m+f m+q g = f m+(f m+q g) by abel).trans_le
        (BracketedReal.add_le_add (hm.2 x hx) hY)
  · exact (show f m+f m+q g = (f m+q g)+f m by abel).trans_le
      (BracketedReal.add_le_add hX (hm.2 y hy))

/-- Transfer a pair gap to a uniform neighborhood, without selecting
minimizers for every member of that neighborhood. -/
theorem pair_gap_transfer {K : Set X} {f g : X → C} {η s G : Q}
    (hη : 0 < η) (hBudget : q η+q η+q s+(q η+q η) = q G)
    (hClose : ObjectiveCloseOn K g f η) {m n x y : X}
    (hm : IsCutMinOn f K m) (hn : IsCutMinOn g K n) (hx : x ∈ K) (hy : y ∈ K)
    (hGap : f m+f m+q G ≤ f x+f y) :
    g n+g n+q s ≤ g x+g y := by
  have hη0 : (0 : C) ≤ q η := ofBase_le_iff.mpr hη.le
  have hVal := (hn.2 m hm.1).trans ((cutDistanceData_dist_le_iff hη0).mp (hClose m hm.1)).1
  have hX := ((cutDistanceData_dist_le_iff hη0).mp (hClose x hx)).2
  have hY := ((cutDistanceData_dist_le_iff hη0).mp (hClose y hy)).2
  have H : g n+g n+q s+(q η+q η) ≤ g x+g y+(q η+q η) := calc
    _ = (g n+g n)+(q s+(q η+q η)) := by abel
    _ ≤ ((f m+q η)+(f m+q η))+(q s+(q η+q η)) :=
      BracketedReal.add_le_add (BracketedReal.add_le_add hVal hVal) le_rfl
    _ = f m+f m+q G := by rw [← hBudget]; abel
    _ ≤ f x+f y := hGap
    _ ≤ (g x+q η)+(g y+q η) := BracketedReal.add_le_add hX hY
    _ = _ := by abel
  have H' := BracketedReal.add_le_add H (le_rfl : -(q η+q η) ≤ -(q η+q η))
  simpa only [_root_.add_assoc,add_neg_cancel,_root_.add_zero] using H'

/-- The uniform pair separation underlying `epi`. Compactness is used
only on the objective family; unique minima remain pointwise existential. -/
theorem epi_pair (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {K : Set X} (hK : HasFiniteCutOpenSubcovers.{u,u} d K)
    (A : Set (X → C)) (hA : HasObjectiveUniformSubcovers.{u,u} K A)
    (hMod : ∀ f ∈ A, CutUniformScalarModulus d K f)
    (hUnique : ∀ f ∈ A, UniqueMinOn K f) {ε : Q} (hε : 0 < ε) :
    ∃ δ : Q, 0 < δ ∧ ∀ f ∈ A, ∀ m ∈ cutArgminSet f K, ∀ x ∈ K, ∀ y ∈ K,
      q ε ≤ d.dist x y → f m+f m+q δ ≤ f x+f y := by
  let Gap (f : X → C) (δ : Q) := ∀ m ∈ cutArgminSet f K, ∀ x ∈ K, ∀ y ∈ K,
    q ε ≤ d.dist x y → f m+f m+q δ ≤ f x+f y
  let I := {i : (X → C) × Q × Q // i.1 ∈ A ∧ 0 < i.2.1 ∧ 0 < i.2.2 ∧
    ∀ f ∈ A, ObjectiveCloseOn K f i.1 i.2.1 → Gap f i.2.2}
  let U (i : I) : Set (X → C) := {f | ∃ s < i.val.2.1, ObjectiveCloseOn K f i.val.1 s}
  have hCover : ∀ f ∈ A, ∃ i, f ∈ U i := by
    intro f hf
    obtain ⟨G,hG,hGap⟩ := fixed_pair_gap em d hK (hMod f hf) (hUnique f hf) hε
    obtain ⟨s,hs,hss⟩ := PHI1ACFree.CompactAnalysis.exists_rational_half hG
    obtain ⟨t,ht,htt⟩ := PHI1ACFree.CompactAnalysis.exists_rational_half hs
    obtain ⟨η,hη,hηη⟩ := PHI1ACFree.CompactAnalysis.exists_rational_half ht
    have hBudget : q η+q η+q s+(q η+q η) = q G := by
      rw [← ofBase_add,hηη,← ofBase_add,← ofBase_add]
      rw [show t+s+t = G by rw [add_right_comm,htt,hss]]
    let i : I := ⟨(f,η,s),hf,hη,hs,fun g _ hClose n hn x hx y hy hFar => by
      obtain ⟨m,hm,_⟩ := hUnique f hf
      exact pair_gap_transfer hη hBudget hClose hm hn hx hy (hGap m hm x hx y hy hFar)⟩
    refine ⟨i,0,hη,fun x _ => ?_⟩
    rw [(cutDistanceData.eq_zero_iff (f x) (f x)).mpr rfl]
    exact le_rfl
  obtain ⟨L,hL⟩ := hA I U (fun i => objectiveUniformBall_open K A i.val.1 i.val.2.1) hCover
  obtain ⟨δ,hδ,hLow⟩ := exists_positive_rational_lowerBound_of_list
    (fun i : I => i.val.2.2) (fun i => i.property.2.2.1) L
  refine ⟨δ,hδ,fun f hf m hm x hx y hy hFar => ?_⟩
  obtain ⟨i,hi,r,hr,hNear⟩ := hL f hf
  have hNear' : ObjectiveCloseOn K f i.val.1 i.val.2.1 :=
    fun z hz => (hNear z hz).trans (ofBase_le_iff.mpr hr.le)
  exact (BracketedReal.add_le_add le_rfl (ofBase_le_iff.mpr (hLow i hi))).trans
    (i.property.2.2.2 f hf hNear' m hm x hx y hy hFar)

/-- Article `epi`, expressed as an explicit positive rational lower
bound on the gap outside the neighborhood of every population minimizer.
An empty competitor set is handled by the universal quantifier. -/
theorem epi (em : ∀ P : Prop, P ∨ ¬ P)
    (d : DistanceData C X) {K : Set X} (hK : HasFiniteCutOpenSubcovers.{u,u} d K)
    (A : Set (X → C)) (hA : HasObjectiveUniformSubcovers.{u,u} K A)
    (hMod : ∀ f ∈ A, CutUniformScalarModulus d K f)
    (hUnique : ∀ f ∈ A, UniqueMinOn K f) {ε : Q} (hε : 0 < ε) :
    ∃ δ : Q, 0 < δ ∧ ∀ f ∈ A, ∀ m ∈ cutArgminSet f K, ∀ x ∈ K,
      q ε ≤ d.dist x m → f m+q δ ≤ f x := by
  obtain ⟨δ,hδ,hGap⟩ := epi_pair em d hK A hA hMod hUnique hε
  refine ⟨δ,hδ,fun f hf m hm x hx hFar => ?_⟩
  have H := BracketedReal.add_le_add (hGap f hf m hm x hx m hm.1 hFar)
    (le_rfl : -f m ≤ -f m)
  calc
    f m+q δ = (f m+f m+q δ)+(-f m) := by abel
    _ ≤ (f x+f m)+(-f m) := H
    _ = f x := by abel

end PhiMeans.ChoiceFree.PHI1
