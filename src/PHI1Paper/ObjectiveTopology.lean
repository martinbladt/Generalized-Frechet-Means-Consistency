module

public import PHI1Paper.LossFamilyTopology

@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u w
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
variable {X : Type u}

/-- Uniform convergence topology on restrictions of the members of A to K. -/
@[instance_reducible] def objectiveUniformTopology (K : Set X) (A : Set (X → C)) :
    TopologicalSpace A where
  IsOpen U := ∀ f ∈ U, ∃ r : Q, 0 < r ∧
    ∀ g : A, ObjectiveCloseOn K g.val f.val r → g ∈ U
  isOpen_univ := by
    intro f _
    exact ⟨1,ConstructiveRational.zero_lt_fraction_one,fun _ _ => trivial⟩
  isOpen_inter := by
    intro U V hU hV f hf
    obtain ⟨r,hr,hRU⟩ := hU f hf.1
    obtain ⟨s,hs,hSV⟩ := hV f hf.2
    refine ⟨min r s,lt_min hr hs,fun g hg => ⟨?_,?_⟩⟩
    · exact hRU g (fun x hx => (hg x hx).trans (ofBase_le_iff.mpr (min_le_left r s)))
    · exact hSV g (fun x hx => (hg x hx).trans (ofBase_le_iff.mpr (min_le_right r s)))
  isOpen_sUnion := by
    intro U hU f hf
    obtain ⟨V,hV,hfV⟩ := mem_sUnion.mp hf
    obtain ⟨r,hr,hBall⟩ := hU V hV f hfV
    exact ⟨r,hr,fun g hg => mem_sUnion.mpr ⟨V,hV,hBall g hg⟩⟩

theorem isOpen_objectiveUniformTopology_iff (K : Set X) (A : Set (X → C)) (U : Set A) :
    @IsOpen A (objectiveUniformTopology K A) U ↔
      IsObjectiveUniformOpenIn K A {f | ∃ hf : f ∈ A, (⟨f,hf⟩ : A) ∈ U} := by
  constructor
  · intro h f hf hx
    obtain ⟨_,hx⟩ := hx
    obtain ⟨r,hr,hBall⟩ := h ⟨f,hf⟩ hx
    exact ⟨r,hr,fun g hg hClose => ⟨hg,hBall ⟨g,hg⟩ hClose⟩⟩
  · intro h f hx
    obtain ⟨r,hr,hBall⟩ := h f.val f.property ⟨f.property,hx⟩
    refine ⟨r,hr,fun g hClose => ?_⟩
    obtain ⟨_,hg⟩ := hBall g.val g.property hClose
    exact hg

/-- The native compactness hypothesis is exactly finite-open-subcover
compactness in the declared uniform restriction topology. -/
theorem hasObjectiveUniformSubcovers_iff_topology_covers (K : Set X) (A : Set (X → C)) :
    HasObjectiveUniformSubcovers.{u,w} K A ↔
      ∀ (I : Type w) (U : I → Set A),
        (∀ i, @IsOpen A (objectiveUniformTopology K A) (U i)) →
        (∀ f : A, ∃ i, f ∈ U i) →
        ∃ L : List I, ∀ f : A, ∃ i ∈ L, f ∈ U i := by
  constructor
  · intro h I U hOpen hCover
    let V (i : I) : Set (X → C) := {f | ∃ hf : f ∈ A, (⟨f,hf⟩ : A) ∈ U i}
    obtain ⟨L,hL⟩ := h I V (fun i => (isOpen_objectiveUniformTopology_iff K A (U i)).mp (hOpen i))
      (fun f hf => by
        obtain ⟨i,hi⟩ := hCover ⟨f,hf⟩
        exact ⟨i,hf,hi⟩)
    refine ⟨L,fun f => ?_⟩
    obtain ⟨i,hi,_,hf⟩ := hL f.val f.property
    exact ⟨i,hi,hf⟩
  · intro h I U hOpen hCover
    let V (i : I) : Set A := {f | f.val ∈ U i}
    have hVOpen (i : I) : @IsOpen A (objectiveUniformTopology K A) (V i) := by
      intro f hf
      obtain ⟨r,hr,hBall⟩ := hOpen i f.val f.property hf
      exact ⟨r,hr,fun g hg => hBall g.val g.property hg⟩
    obtain ⟨L,hL⟩ := h I V hVOpen (fun f => hCover f.val f.property)
    exact ⟨L,fun f hf => hL ⟨f,hf⟩⟩

theorem isOpen_objectiveUniformBall (K : Set X) (A : Set (X → C)) (f : A) (r : Q) :
    @IsOpen A (objectiveUniformTopology K A)
      {g | ∃ s : Q, s < r ∧ ObjectiveCloseOn K g.val f.val s} := by
  intro g hg
  obtain ⟨s,hs,hClose⟩ := hg
  obtain ⟨δ,hδ,hδr⟩ := exists_between (sub_pos.mpr hs)
  refine ⟨δ,hδ,fun h hh => ⟨δ+s,lt_sub_iff_add_lt.mp hδr,fun x hx => ?_⟩⟩
  exact ((cutDistanceData.triangle _ (g.val x) _).trans
    (BracketedReal.add_le_add (hh x hx) (hClose x hx))).trans_eq (ofBase_add _ _).symm

/-- Quantified uniform convergence is convergence in every open
neighborhood of the actual uniform restriction topology. -/
theorem uniformConvergence_iff_objective_neighborhoods
    (K : Set X) (A : Set (X → C)) (fn : ℕ → A) (f : A) :
    CutUniformConvergenceOn K (fun n => (fn n).val) f.val ↔
      ∀ U : Set A, @IsOpen A (objectiveUniformTopology K A) U → f ∈ U →
        ∃ N : ℕ, ∀ n ≥ N, fn n ∈ U := by
  constructor
  · intro h U hU hf
    obtain ⟨r,hr,hBall⟩ := hU f hf
    obtain ⟨N,hN⟩ := h r hr
    exact ⟨N,fun n hn => hBall (fn n) (hN n hn)⟩
  · intro h r hr
    let U : Set A := {g | ∃ s : Q, s < r ∧ ObjectiveCloseOn K g.val f.val s}
    have hSelf : f ∈ U := ⟨0,hr,fun x _ => by
      rw [(cutDistanceData.eq_zero_iff _ _).mpr rfl]
      exact le_rfl⟩
    obtain ⟨N,hN⟩ := h U (isOpen_objectiveUniformBall K A f r) hSelf
    refine ⟨N,fun n hn x hx => ?_⟩
    obtain ⟨s,hs,hClose⟩ := hN n hn
    exact (hClose x hx).trans (ofBase_le_iff.mpr hs.le)

/-- Restriction to K removes the irrelevant values outside the domain. -/
def objectiveRestrictions (K : Set X) (A : Set (X → C)) : Set (K → C) :=
  {g | ∃ f ∈ A, g = fun x : K => f x.val}

/-- Finite-open-subcover compactness is preserved and reflected by
restriction. No extension operator or choice of representatives is used. -/
theorem hasObjectiveUniformSubcovers_restrictions_iff (K : Set X) (A : Set (X → C)) :
    HasObjectiveUniformSubcovers.{u,w} (univ : Set K) (objectiveRestrictions K A) ↔
      HasObjectiveUniformSubcovers.{u,w} K A := by
  constructor
  · intro h I U hOpen hCover
    let V (i : I) : Set (K → C) := {g | ∃ f ∈ A, g = (fun x : K => f x.val) ∧ f ∈ U i}
    have hVOpen (i : I) : IsObjectiveUniformOpenIn univ (objectiveRestrictions K A) (V i) := by
      intro g hg hV
      obtain ⟨f,hf,rfl,hfU⟩ := hV
      obtain ⟨r,hr,hBall⟩ := hOpen i f hf hfU
      refine ⟨r,hr,fun v hv hClose => ?_⟩
      obtain ⟨f',hf',rfl⟩ := hv
      exact ⟨f',hf',rfl,hBall f' hf' (fun x hx => hClose ⟨x,hx⟩ trivial)⟩
    obtain ⟨L,hL⟩ := h I V hVOpen (fun g hg => by
      obtain ⟨f,hf,rfl⟩ := hg
      obtain ⟨i,hi⟩ := hCover f hf
      exact ⟨i,f,hf,rfl,hi⟩)
    refine ⟨L,fun f hf => ?_⟩
    obtain ⟨i,hi,f',hf',heq,hf'U⟩ := hL (fun x : K => f x.val) ⟨f,hf,rfl⟩
    obtain ⟨r,hr,hBall⟩ := hOpen i f' hf' hf'U
    refine ⟨i,hi,hBall f hf (fun x hx => ?_)⟩
    have hxEq := congrFun heq ⟨x,hx⟩
    change f x = f' x at hxEq
    rw [hxEq,(cutDistanceData.eq_zero_iff _ _).mpr rfl]
    exact ofBase_le_iff.mpr hr.le
  · intro h I U hOpen hCover
    let V (i : I) : Set (X → C) := {f | (fun x : K => f x.val) ∈ U i}
    have hVOpen (i : I) : IsObjectiveUniformOpenIn K A (V i) := by
      intro f hf hV
      obtain ⟨r,hr,hBall⟩ := hOpen i (fun x : K => f x.val) ⟨f,hf,rfl⟩ hV
      exact ⟨r,hr,fun g hg hClose => hBall (fun x : K => g x.val) ⟨g,hg,rfl⟩
        (fun x _ => hClose x.val x.property)⟩
    obtain ⟨L,hL⟩ := h I V hVOpen (fun f hf => hCover (fun x : K => f x.val) ⟨f,hf,rfl⟩)
    refine ⟨L,fun g hg => ?_⟩
    obtain ⟨f,hf,rfl⟩ := hg
    exact hL f hf

end PhiMeans.ChoiceFree.PHI1
