module
public import PHI1Paper.LinkHeight

@[expose] public section
namespace PHI1Paper.LinkParity
open PhiMeans.ChoiceFree PHI1ACFree CompactAnalysis
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open ProperTreeCoordinates GeneralTreeGram SharpGramFactor FiniteOrthogonalCongruence
open MaskAlgebra ClusterHeights BranchRestriction
set_option autoImplicit false
local instance : IsOrderedRing CutReal := CutScalars.orderedRing
local notation "C" => CutReal
variable (em : ∀ P : Prop, P ∨ ¬P)

def Boundary (T : V → V → Bool) (i j k l : V) :=
    (T i k ^^ T i l) ^^ (T j k ^^ T j l)

def Law (T : V → V → Bool) (K : V → V → V → Bool) :=
  ∀ i j k l, Edge i j → Edge k l → i≠k → i≠l → j≠k → j≠l →
    ((K i k l ^^ K j k l) ^^ (K k i j ^^ K l i j)) = Boundary T i j k l

variable {v : V → R3} {p : R3} {T : V → V → Bool}
    {K : V → V → V → Bool} {b : V → V → Bool}

structure Marked (v : V → R3) (p : R3) (T : V → V → Bool) (K : V → V → V → Bool)
    (b : V → V → Bool) : Prop where
  hit : ∀ c d, Edge c d → ∀ a, a≠c → a≠d → incident T (b c d) a c d=true →
          ∃ z, Hit p (v a) (v c) (v d) z
  mark : ∀ i k l, K i k l=true ↔ incident T (b k l) i k l=true ∧ Over p (v i) (v k) (v l)

include em in
theorem marked_exists (D : Drawing v) {t s : C} (h : Generic v t s)
    {f : V → Bool} (g : Tags v t s f T) : ∃ K b, Marked v (pole t s) T K b := by
  let Q (c d : V) (z : Bool) := Edge c d → ∀ a, a≠c → a≠d → incident T z a c d=true →
        ∃ y, Hit (pole t s) (v a) (v c) (v d) y
  obtain ⟨b,hb⟩ := finite_choices (fun c (r : V → Bool) => ∀ d, Q c d (r d))
    (fun c => finite_choices (Q c) (correction em D h g c))
  let R (a c d : V) (z : Bool) := z=true ↔
    incident T (b c d) a c d=true ∧ Over (pole t s) (v a) (v c) (v d)
  have hx (a c d : V) : ∃ z, R a c d z := bool_spec em _
  have hy (a c : V) : ∃ r : V → Bool, ∀ d, R a c d (r d) := finite_choices _ (hx a c)
  have hz (a : V) : ∃ r : V → V → Bool, ∀ c d, R a c d (r c d) :=
    finite_choices (fun c (z : V → Bool) => ∀ d, R a c d (z d)) (hy a)
  obtain ⟨K,hK⟩ := finite_choices (fun a (r : V → V → Bool) => ∀ c d, R a c d (r c d)) hz
  exact ⟨K,b,hb,hK⟩

theorem bool_ext {x y : Bool} (h : x=true ↔ y=true) : x=y := by
  cases x <;> cases y <;> first | rfl | exact Bool.noConfusion (h.mp rfl) | exact Bool.noConfusion (h.mpr rfl)

include em in
theorem parity_side (mk : Marked v p T K b) {i j k l : V}
    (d : Apart (v i) (v j) (v k) (v l)) (kl : Edge k l)
    (ik : i≠k) (il : i≠l) (jk : j≠k) (jl : j≠l)
    (no : ¬Above p (v k) (v l) (v i) (v j)) :
    ((K i k l ^^ K j k l) ^^ (K k i j ^^ K l i j)) = Boundary T i j k l := by
  have a : K i k l = incident T (b k l) i k l :=
    bool_ext ((mk.mark _ _ _).trans ⟨And.left,fun h => ⟨h,hit_over em d no (mk.hit k l kl i ik il h)⟩⟩)
  have a' : K j k l = incident T (b k l) j k l :=
    bool_ext ((mk.mark _ _ _).trans ⟨And.left,fun h =>
      ⟨h,hit_over em (apart_switch d) (fun e => no (above_end e)) (mk.hit k l kl j jk jl h)⟩⟩)
  have z : K k i j = false := Bool.eq_false_iff.mpr fun h => no (over_left ((mk.mark _ _ _).mp h).2)
  have z' : K l i j = false := Bool.eq_false_iff.mpr fun h => no (above_switch (over_left ((mk.mark _ _ _).mp h).2))
  rw [a,a',z,z',incident,incident,Boundary]
  exact (by decide : ∀ x y a : Bool, (((x ^^ a) ^^ (y ^^ a)) ^^ (false ^^ false)) = (x ^^ y)) _ _ _

theorem opposite_boundary (ht : ∀ i j, i≠j → T i j = (!(T j i))) {i j k l : V}
    (ik : i≠k) (il : i≠l) (jk : j≠k) (jl : j≠l) : Boundary T i j k l = Boundary T k l i j := by
  rw [Boundary,Boundary,ht i k ik,ht i l il,ht j k jk,ht j l jl]
  exact (by decide : ∀ a b c d : Bool, (((!a) ^^ (!b)) ^^ ((!c) ^^ (!d))) =
    ((a ^^ c) ^^ (b ^^ d))) _ _ _ _

include em in
theorem crossing (D : Drawing v) :
    ∃ (T : V → V → Bool) (K : V → V → V → Bool),
      (∀ i j, i≠j → T i j = (!(T j i))) ∧ Law T K := by
  obtain ⟨t,s,h⟩ := generic_exists em D
  obtain ⟨f,T,g⟩ := tags_exist em h
  obtain ⟨K,b,mk⟩ := marked_exists em D h g
  have ht := tournament em D h g
  refine ⟨T,K,ht,?_⟩
  intro i j k l ij kl ik il jk jl
  have d := D.separate i j k l ij kl ik il jk jl
  rcases em (Above (pole t s) (v k) (v l) (v i) (v j)) with a|a
  · have d' := D.separate k l i j kl ij ik.symm jk.symm il.symm jl.symm
    rw [Bool.xor_comm (K i k l ^^ K j k l),opposite_boundary ht ik il jk jl]
    exact parity_side em mk d' ij ik.symm jk.symm il.symm jl.symm (above_exclusive em d' a)
  · exact parity_side em mk d kl ik il jk jl a

end PHI1Paper.LinkParity
