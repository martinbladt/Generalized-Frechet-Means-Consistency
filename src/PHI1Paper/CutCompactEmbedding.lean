module

public import PHI1Paper.FiniteCutContinuity

@[expose] public section

/-! # Compact injective maps and native topological embeddings

The embedding predicate is the exact open-preimage characterization for the
actual cut metric topologies. It avoids the choice-bearing proof field in
mathlib's generic induced-topology constructor.
-/
namespace PHI1Paper.CutCompactEmbedding

open PhiMeans.ChoiceFree BracketedReal PHI1ACFree.CompactAnalysis Set
open FiniteCoordinateCompactness FiniteCutContinuity
universe u v
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance : IsOrderedRing C := PHI1ACFree.CutScalars.orderedRing

variable {X : Type u} {Y : Type v}

/-- The inverse on the image has a rational local continuity modulus. -/
def InverseModulusAt (dx : DistanceData C X) (dy : DistanceData C Y)
    (K : Set X) (f : X → Y) (x : X) : Prop :=
  ∀ ε : Q, 0<ε → ∃ δ : Q, 0<δ ∧
    ∀ y ∈ K, dy.dist (f x) (f y)≤q δ → dx.dist x y≤q ε

/-- Exact topological embedding, expressed by open sets in the literal native topologies. -/
def IsCutEmbedding (dx : DistanceData C X) (dy : DistanceData C Y) (f : X → Y) : Prop :=
  Function.Injective f ∧ ∀ U : Set X,
    (@IsOpen X (cutDistanceTopology dx) U ↔
      ∃ V : Set Y, @IsOpen Y (cutDistanceTopology dy) V ∧ f ⁻¹' V=U)

theorem compact_injective_inverseModulus (em : ∀ P : Prop, P ∨ ¬P)
    {dx : DistanceData C X} {dy : DistanceData C Y} {K : Set X} {f : X → Y}
    (hK : HasFiniteCutOpenSubcovers.{u,u} dx K)
    (hf : MetricModulus dx dy K f) (hi : Function.Injective f)
    {x : X} (hx : x∈K) : InverseModulusAt dx dy K f x := by
  let F : X → C := fun y => dy.dist (f x) (f y)
  have hMod : CutUniformScalarModulus dx K F := by
    intro ε hε
    obtain ⟨δ,hδ,hh⟩ := hf ε hε
    refine ⟨δ,hδ,fun a ha b hb hab => ?_⟩
    have hb' : dx.dist b a≤q δ := by rw [dx.symmetric b a]; exact hab
    exact (dy.triangle (f x) (f b) (f a)).trans
      (BracketedReal.add_le_add le_rfl (hh b hb a ha hb'))
  have hxMin : x∈cutArgminSet F K := by
    refine ⟨hx,fun y hy => ?_⟩
    change dy.dist (f x) (f x)≤dy.dist (f x) (f y)
    rw [(dy.eq_zero_iff (f x) (f x)).mpr rfl]
    exact dy.nonnegative _ _
  have hOnly (z : X) (hz : z∈cutArgminSet F K) : z=x := by
    apply hi
    apply (dy.eq_zero_iff (f z) (f x)).mp
    apply BracketedReal.le_antisymm ?_ (dy.nonnegative _ _)
    have h := hz.2 x hx
    change dy.dist (f x) (f z)≤dy.dist (f x) (f x) at h
    rw [(dy.eq_zero_iff (f x) (f x)).mpr rfl,dy.symmetric (f x) (f z)] at h
    exact h
  intro ε hε
  obtain ⟨η,hη,hGap⟩ := cutArgmin_uniform_separation_of_compact_of_em
    dx hK ⟨x,hx⟩ hMod em ε hε
  obtain ⟨δ,hδ,hδη⟩ := exists_between hη
  refine ⟨δ,hδ,fun y hy hfy => ?_⟩
  rcases cut_le_total_of_em em (dx.dist x y) (q ε) with hnear | hfar
  · exact hnear
  · rcases em (dx.dist x y≤q ε) with hnear | hnot
    · exact hnear
    · have h := hGap x hxMin y hy (fun z hz => by
        rw [hOnly z hz,dx.symmetric y x]
        exact hfar)
      change dy.dist (f x) (f x)+q η≤dy.dist (f x) (f y) at h
      rw [(dy.eq_zero_iff (f x) (f x)).mpr rfl,_root_.zero_add] at h
      exact False.elim ((not_le_of_gt hδη) (ofBase_le_iff.mp (h.trans hfy)))

/-- Open-preimage characterization from forward and inverse local moduli. -/
theorem isCutEmbedding_of_inverseModulus
    {dx : DistanceData C X} {dy : DistanceData C Y} {f : X → Y}
    (hf : MetricModulus dx dy univ f) (hi : Function.Injective f)
    (hinv : ∀ x, InverseModulusAt dx dy univ f x) : IsCutEmbedding dx dy f := by
  refine ⟨hi,fun U => ⟨?_,?_⟩⟩
  · intro hU
    let V : Set Y := {z | ∃ x∈U, ∃ δ : Q, 0<δ ∧
      (∀ y, dy.dist (f x) (f y)≤q δ → y∈U) ∧ z∈cutOpenBall dy (f x) δ}
    refine ⟨V,?_,?_⟩
    · intro z hz
      obtain ⟨x,hx,δ,hδ,hlocal,hz⟩ := hz
      obtain ⟨γ,hγ,hh⟩ := isOpen_cutOpenBall dy (f x) δ z hz
      exact ⟨γ,hγ,fun w hw => ⟨x,hx,δ,hδ,hlocal,hh w hw⟩⟩
    · apply Set.ext
      intro x
      constructor
      · intro hx
        obtain ⟨z,hz,δ,hδ,hlocal,r,hr,hclose⟩ := hx
        exact hlocal x (hclose.trans (ofBase_le_iff.mpr hr.le))
      · intro hx
        obtain ⟨ε,hε,hlocal⟩ := hU x hx
        obtain ⟨δ,hδ,hinv'⟩ := hinv x ε hε
        exact ⟨x,hx,δ,hδ,fun y hy => hlocal y (hinv' y trivial hy),
          mem_cutOpenBall_self dy (f x) hδ⟩
  · rintro ⟨V,hV,rfl⟩ x hx
    obtain ⟨ε,hε,hlocal⟩ := hV (f x) hx
    obtain ⟨δ,hδ,hmod⟩ := hf ε hε
    exact ⟨δ,hδ,fun y hy => hlocal (f y) (hmod x trivial y trivial hy)⟩

/-- A continuous injective map from an actual compact native metric space is a topological embedding. -/
theorem compact_injective_isCutEmbedding (em : ∀ P : Prop, P ∨ ¬P)
    {dx : DistanceData C X} {dy : DistanceData C Y} {f : X → Y}
    (hK : HasFiniteCutOpenSubcovers.{u,u} dx univ)
    (hf : MetricModulus dx dy univ f) (hi : Function.Injective f) :
    IsCutEmbedding dx dy f :=
  isCutEmbedding_of_inverseModulus hf hi
    (fun x => compact_injective_inverseModulus em hK hf hi (mem_univ x))

end PHI1Paper.CutCompactEmbedding
