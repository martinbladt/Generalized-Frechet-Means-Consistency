module

public import PHI1Paper.LossWindowCompletion
public import PHI1Paper.CutUniqueValue

@[expose] public section

/-! # Compact-open closure and canonical bad-cover refinement

A least natural code is specified propositionally. Its function values
are then defined by unique real cuts, not by extracting a choice function.
-/
namespace PhiMeans.ChoiceFree.PHI1
open Set BracketedReal
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (ofBase : Q → C)
local notation "F" => (C → C)
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩

def LossWindowClosure (Ψ : Set F) : Set F :=
  {f | ∀ R : C, 0 ≤ R → ∀ ε : Q, 0 < ε → ∃ φ ∈ Ψ, LossWindowClose φ f R ε}

theorem lossWindowClose_triangle {f g h : F} {R : C} {r s : Q}
    (hfg : LossWindowClose f g R r) (hgh : LossWindowClose g h R s) :
    LossWindowClose f h R (r+s) := by
  intro t ht hR
  exact ((cutDistanceData.triangle (f t) (g t) (h t)).trans
    (BracketedReal.add_le_add (hfg t ht hR) (hgh t ht hR))).trans_eq (ofBase_add r s).symm

theorem lossWindowClose_symmetric {f g : F} {R : C} {r : Q}
    (h : LossWindowClose f g R r) : LossWindowClose g f R r := by
  intro t ht hR
  exact (cutDistanceData.symmetric (g t) (f t)).trans_le (h t ht hR)

theorem lossWindowClose_mono {f g : F} {R S : C} {r s : Q}
    (h : LossWindowClose f g S r) (hRS : R ≤ S) (hrs : r ≤ s) :
    LossWindowClose f g R s :=
  fun t ht hR => (h t ht (hR.trans hRS)).trans (ofBase_le_iff.mpr hrs)

theorem subset_lossWindowClosure (Ψ : Set F) : Ψ ⊆ LossWindowClosure Ψ := by
  intro f hf R hR ε hε
  refine ⟨f,hf,fun t _ _ => ?_⟩
  rw [(cutDistanceData.eq_zero_iff (f t) (f t)).mpr rfl]
  exact ofBase_le_iff.mpr hε.le

theorem lossWindowClosure_idempotent (Ψ : Set F) :
    LossWindowClosure (LossWindowClosure Ψ)=LossWindowClosure Ψ := by
  apply Set.ext
  intro f
  constructor
  · intro hf R hR ε hε
    obtain ⟨δ,hδ,hδδ⟩ := UniformSimpleApproximation.exists_rational_half hε
    obtain ⟨g,hg,hNear⟩ := hf R hR δ hδ
    obtain ⟨φ,hφ,hClose⟩ := hg R hR δ hδ
    exact ⟨φ,hφ,hδδ ▸ lossWindowClose_triangle hClose hNear⟩
  · exact fun hf => subset_lossWindowClosure (LossWindowClosure Ψ) hf

theorem lossWindowClosure_hasFiniteCatalog (Ψ : Set F) (catalog : ℕ → F)
    (hNet : HasFiniteCutLossNets Ψ (fun f => f) catalog) :
    HasFiniteCutLossNets (LossWindowClosure Ψ) (fun f => f) catalog := by
  intro R hR ε hε
  obtain ⟨δ,hδ,hδδ⟩ := UniformSimpleApproximation.exists_rational_half hε
  obtain ⟨codes,hCodes⟩ := hNet R hR δ hδ
  refine ⟨codes,fun f hf => ?_⟩
  obtain ⟨φ,hφ,hNear⟩ := hf R hR δ hδ
  obtain ⟨j,hj,hClose⟩ := hCodes φ hφ
  exact ⟨j,hj,hδδ ▸ lossWindowClose_triangle (lossWindowClose_symmetric hNear) hClose⟩

def LeastNaturalCode (P : ℕ → Prop) (k : ℕ) : Prop := P k ∧ ∀ j, j < k → ¬P j

theorem leastNaturalCode_existsUnique (em : ∀ P : Prop, P ∨ ¬P)
    (P : ℕ → Prop) (hP : ∃ k, P k) : ∃! k, LeastNaturalCode P k := by
  have least : ∀ n : ℕ, P n → ∃ k, LeastNaturalCode P k := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      rcases em (∃ k, k < n ∧ P k) with h | h
      · obtain ⟨k,hkn,hk⟩ := h
        exact ih k hkn hk
      · exact ⟨n,hn,fun k hkn hk => h ⟨k,hkn,hk⟩⟩
  obtain ⟨n,hn⟩ := hP
  obtain ⟨k,hk⟩ := least n hn
  refine ⟨k,hk,fun j hj => ?_⟩
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun h => hj.2 k h hk.1))
    (Nat.le_of_not_gt (fun h => hk.2 j h hj.1))

universe v
variable {I : Type v}

def LossCoverBad (U : I → Set F) (S : Set F) : Prop :=
  ¬ ∃ L : List I, ∀ f ∈ S, ∃ i ∈ L, f ∈ U i

theorem lossCoverBad_nonempty (U : I → Set F) (S : Set F)
    (em : ∀ P : Prop, P ∨ ¬P) (hBad : LossCoverBad U S) : S.Nonempty := by
  rcases em S.Nonempty with h | h
  · exact h
  · exact (hBad ⟨[],fun f hf => (h ⟨f,hf⟩).elim⟩).elim

def lossCatalogPiece (S : Set F) (catalog : ℕ → F) (R : C) (ε : Q) (j : ℕ) : Set F :=
  {f | f ∈ S ∧ LossWindowClose f (catalog j) R ε}

theorem lossCoverBad_exists_piece (em : ∀ P : Prop, P ∨ ¬P)
    (U : I → Set F) (S : Set F) (catalog : ℕ → F) (R : C) (ε : Q)
    (hBad : LossCoverBad U S)
    (hNet : ∃ codes : List ℕ, ∀ f ∈ S, ∃ j ∈ codes, LossWindowClose f (catalog j) R ε) :
    ∃ j, LossCoverBad U (lossCatalogPiece S catalog R ε j) := by
  rcases em (∃ j, LossCoverBad U (lossCatalogPiece S catalog R ε j)) with h | h
  · exact h
  · have hCover (j : ℕ) : ∃ L : List I, ∀ f ∈ lossCatalogPiece S catalog R ε j,
        ∃ i ∈ L, f ∈ U i := by
      rcases em (∃ L : List I, ∀ f ∈ lossCatalogPiece S catalog R ε j,
        ∃ i ∈ L, f ∈ U i) with hYes | hNo
      · exact hYes
      · exact (h ⟨j,hNo⟩).elim
    have finite (codes : List ℕ) : ∃ L : List I,
        ∀ j ∈ codes, ∀ f ∈ lossCatalogPiece S catalog R ε j, ∃ i ∈ L, f ∈ U i := by
      induction codes with
      | nil => exact ⟨[],fun _ h => (List.not_mem_nil h).elim⟩
      | cons j codes ih =>
        obtain ⟨first,hFirst⟩ := hCover j
        obtain ⟨rest,hRest⟩ := ih
        refine ⟨first++rest,fun k hk f hf => ?_⟩
        rcases List.mem_cons.mp hk with rfl | hk
        · obtain ⟨i,hi,hU⟩ := hFirst f hf
          exact ⟨i,List.mem_append_left _ hi,hU⟩
        · obtain ⟨i,hi,hU⟩ := hRest k hk f hf
          exact ⟨i,List.mem_append_right _ hi,hU⟩
    obtain ⟨codes,hCodes⟩ := hNet
    obtain ⟨L,hL⟩ := finite codes
    apply False.elim
    apply hBad
    refine ⟨L,fun f hf => ?_⟩
    obtain ⟨j,hj,hNear⟩ := hCodes f hf
    exact hL j hj f ⟨hf,hNear⟩

def leastBadCatalogProfile (em : ∀ P : Prop, P ∨ ¬P)
    (U : I → Set F) (S : Set F) (catalog : ℕ → F) (R : C) (ε : Q)
    (hBad : LossCoverBad U S)
    (hNet : ∃ codes : List ℕ, ∀ f ∈ S, ∃ j ∈ codes, LossWindowClose f (catalog j) R ε) : F :=
  fun t => PHI1Paper.CutUniqueValue.imageValue
    (LeastNaturalCode (fun j => LossCoverBad U (lossCatalogPiece S catalog R ε j)))
    (leastNaturalCode_existsUnique em _ (lossCoverBad_exists_piece em U S catalog R ε hBad hNet))
    (fun j => catalog j t)

theorem leastBadCatalogProfile_spec (em : ∀ P : Prop, P ∨ ¬P)
    (U : I → Set F) (S : Set F) (catalog : ℕ → F) (R : C) (ε : Q)
    (hBad : LossCoverBad U S)
    (hNet : ∃ codes : List ℕ, ∀ f ∈ S, ∃ j ∈ codes, LossWindowClose f (catalog j) R ε) :
    LossCoverBad U {f | f ∈ S ∧
      LossWindowClose f (leastBadCatalogProfile em U S catalog R ε hBad hNet) R ε} := by
  let P := LeastNaturalCode (fun j => LossCoverBad U (lossCatalogPiece S catalog R ε j))
  have hP : ∃! j, P j :=
    leastNaturalCode_existsUnique em _ (lossCoverBad_exists_piece em U S catalog R ε hBad hNet)
  obtain ⟨j,hj⟩ := hP.exists
  have hEq : leastBadCatalogProfile em U S catalog R ε hBad hNet=catalog j := by
    funext t
    exact PHI1Paper.CutUniqueValue.imageValue_eq P hP (fun k => catalog k t) j hj
  rw [hEq]
  exact hj.1

end PhiMeans.ChoiceFree.PHI1
