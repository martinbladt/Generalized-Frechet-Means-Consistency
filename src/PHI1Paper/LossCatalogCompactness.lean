module

public import PHI1Paper.LossCatalogCompactnessCore

@[expose] public section

/-! # Choice-free compactness from an explicit countable loss catalog

Bad cover pieces are refined using their least catalog code. The selected
profiles are defined pointwise by unique cuts; no sequence of witnesses
or countably many representatives of the original family is selected.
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

def catalogWindow (n : ℕ) : C := q (n : Q)

theorem catalogWindow_nonnegative (n : ℕ) : 0 ≤ catalogWindow n := by
  apply ofBase_le_iff.mpr
  induction n with
  | zero => rw [Nat.cast_zero]
  | succ n ih =>
    rw [Nat.cast_succ]
    exact _root_.add_nonneg ih ConstructiveRational.zero_lt_fraction_one.le

theorem catalogWindow_mono {n m : ℕ} (hnm : n ≤ m) : catalogWindow n ≤ catalogWindow m := by
  apply ofBase_le_iff.mpr
  induction hnm with
  | refl => exact le_rfl
  | @step k _ ih =>
    apply ih.trans
    change (k : Q) ≤ (Nat.succ k : Q)
    rw [Nat.cast_succ]
    exact le_add_of_nonneg_right ConstructiveRational.zero_lt_fraction_one.le

theorem catalogWindow_eventual (R : C) {ε : Q} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, R ≤ catalogWindow n ∧ natReciprocal n ≤ ε := by
  have hBound : ∃ NR : ℕ, R ≤ catalogWindow NR := by
    obtain ⟨b,_,hRb⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge R
    obtain ⟨NR,hNR⟩ := Archimedean.arch b ConstructiveRational.zero_lt_fraction_one
    change b ≤ NR • (1 : Q) at hNR
    exact ⟨NR,hRb.trans (ofBase_le_iff.mpr (by simpa only [nsmul_one] using hNR))⟩
  obtain ⟨NR,hR⟩ := hBound
  obtain ⟨NE,hE⟩ := exists_mul_natReciprocal_lt (1 : Q) hε
  refine ⟨max NR NE,fun n hn => ⟨hR.trans (catalogWindow_mono ((Nat.le_max_left _ _).trans hn)),?_⟩⟩
  simpa only [one_mul] using (hE n ((Nat.le_max_right _ _).trans hn)).le

universe v
variable {I : Type v}

structure BadLossState (U : I → Set F) (A : Set F) where
  carrier : Set F
  bad : LossCoverBad U carrier
  subset : carrier ⊆ A

theorem BadLossState.catalogNet (U : I → Set F) (A : Set F) (catalog : ℕ → F)
    (hNet : HasFiniteCutLossNets A (fun f => f) catalog)
    (s : BadLossState U A) (n : ℕ) :
    ∃ codes : List ℕ, ∀ f ∈ s.carrier, ∃ j ∈ codes,
      LossWindowClose f (catalog j) (catalogWindow n) (natReciprocal n) := by
  obtain ⟨codes,hCodes⟩ := hNet (catalogWindow n) (catalogWindow_nonnegative n)
    (natReciprocal n) (natReciprocal_pos n)
  exact ⟨codes,fun f hf => hCodes f (s.subset hf)⟩

def BadLossState.profile (em : ∀ P : Prop, P ∨ ¬P)
    (U : I → Set F) (A : Set F) (catalog : ℕ → F)
    (hNet : HasFiniteCutLossNets A (fun f => f) catalog)
    (s : BadLossState U A) (n : ℕ) : F :=
  leastBadCatalogProfile em U s.carrier catalog (catalogWindow n) (natReciprocal n)
    s.bad (s.catalogNet U A catalog hNet n)

def BadLossState.refine (em : ∀ P : Prop, P ∨ ¬P)
    (U : I → Set F) (A : Set F) (catalog : ℕ → F)
    (hNet : HasFiniteCutLossNets A (fun f => f) catalog)
    (s : BadLossState U A) (n : ℕ) : BadLossState U A where
  carrier := {f | f ∈ s.carrier ∧
    LossWindowClose f (s.profile em U A catalog hNet n) (catalogWindow n) (natReciprocal n)}
  bad := leastBadCatalogProfile_spec em U s.carrier catalog (catalogWindow n) (natReciprocal n)
    s.bad (s.catalogNet U A catalog hNet n)
  subset := fun _ hf => s.subset hf.1

def badLossStates (em : ∀ P : Prop, P ∨ ¬P)
    (U : I → Set F) (A : Set F) (catalog : ℕ → F)
    (hNet : HasFiniteCutLossNets A (fun f => f) catalog)
    (hBad : LossCoverBad U A) : ℕ → BadLossState U A
  | 0 => ⟨A,hBad,fun _ h => h⟩
  | n+1 => (badLossStates em U A catalog hNet hBad n).refine em U A catalog hNet n

def badLossProfiles (em : ∀ P : Prop, P ∨ ¬P)
    (U : I → Set F) (A : Set F) (catalog : ℕ → F)
    (hNet : HasFiniteCutLossNets A (fun f => f) catalog)
    (hBad : LossCoverBad U A) (n : ℕ) : F :=
  (badLossStates em U A catalog hNet hBad n).profile em U A catalog hNet n

theorem badLossStates_subset (em : ∀ P : Prop, P ∨ ¬P)
    (U : I → Set F) (A : Set F) (catalog : ℕ → F)
    (hNet : HasFiniteCutLossNets A (fun f => f) catalog)
    (hBad : LossCoverBad U A) {k n : ℕ} (hkn : k ≤ n) :
    (badLossStates em U A catalog hNet hBad n).carrier ⊆
      (badLossStates em U A catalog hNet hBad k).carrier := by
  induction hkn with
  | refl => exact fun _ h => h
  | @step n _ ih => exact fun _ h => ih h.1

theorem badLossStates_close (em : ∀ P : Prop, P ∨ ¬P)
    (U : I → Set F) (A : Set F) (catalog : ℕ → F)
    (hNet : HasFiniteCutLossNets A (fun f => f) catalog)
    (hBad : LossCoverBad U A) {k n : ℕ} (hkn : k < n)
    {f : F} (hf : f ∈ (badLossStates em U A catalog hNet hBad n).carrier) :
    LossWindowClose f (badLossProfiles em U A catalog hNet hBad k)
      (catalogWindow k) (natReciprocal k) :=
  (badLossStates_subset em U A catalog hNet hBad (Nat.succ_le_of_lt hkn) hf).2

theorem badLossProfiles_cauchy (em : ∀ P : Prop, P ∨ ¬P)
    (U : I → Set F) (A : Set F) (catalog : ℕ → F)
    (hNet : HasFiniteCutLossNets A (fun f => f) catalog)
    (hBad : LossCoverBad U A) :
    LossWindowCauchy (badLossProfiles em U A catalog hNet hBad) := by
  intro R hR ε hε
  obtain ⟨δ,hδ,hδδ⟩ := UniformSimpleApproximation.exists_rational_half hε
  obtain ⟨N,hN⟩ := catalogWindow_eventual R hδ
  refine ⟨N,fun m hm n hn => ?_⟩
  let k := max m n+1
  obtain ⟨f,hf⟩ := lossCoverBad_nonempty U
    (badLossStates em U A catalog hNet hBad k).carrier em
    (badLossStates em U A catalog hNet hBad k).bad
  have hM := badLossStates_close em U A catalog hNet hBad
    (Nat.lt_succ_of_le (Nat.le_max_left m n)) hf
  have hN' := badLossStates_close em U A catalog hNet hBad
    (Nat.lt_succ_of_le (Nat.le_max_right m n)) hf
  exact hδδ ▸ lossWindowClose_triangle
    (lossWindowClose_symmetric (lossWindowClose_mono hM (hN m hm).1 (hN m hm).2))
    (lossWindowClose_mono hN' (hN n hn).1 (hN n hn).2)

theorem badLossProfiles_limit_in_closure (em : ∀ P : Prop, P ∨ ¬P)
    (U : I → Set F) (A : Set F) (catalog : ℕ → F)
    (hNet : HasFiniteCutLossNets A (fun f => f) catalog)
    (hBad : LossCoverBad U A) :
    lossWindowLimit (badLossProfiles em U A catalog hNet hBad)
      (badLossProfiles_cauchy em U A catalog hNet hBad) ∈ LossWindowClosure A := by
  let u := badLossProfiles em U A catalog hNet hBad
  let hu := badLossProfiles_cauchy em U A catalog hNet hBad
  have hLimit := lossWindowLimit_converges u hu
  intro R hR ε hε
  obtain ⟨δ,hδ,hδδ⟩ := UniformSimpleApproximation.exists_rational_half hε
  obtain ⟨N,hN⟩ := catalogWindow_eventual R hδ
  obtain ⟨M,hM⟩ := hLimit R hR δ hδ
  let n := max N M
  obtain ⟨f,hf⟩ := lossCoverBad_nonempty U
    (badLossStates em U A catalog hNet hBad (n+1)).carrier em
    (badLossStates em U A catalog hNet hBad (n+1)).bad
  have hNear := badLossStates_close em U A catalog hNet hBad (Nat.lt_succ_self n) hf
  refine ⟨f,(badLossStates em U A catalog hNet hBad (n+1)).subset hf,?_⟩
  exact hδδ ▸ lossWindowClose_triangle
    (lossWindowClose_mono hNear (hN n (Nat.le_max_left N M)).1 (hN n (Nat.le_max_left N M)).2)
    (hM n (Nat.le_max_right N M))

/-- A relatively closed family having finite nets in one explicit
countable catalog has actual finite open subcovers. -/
theorem hasLossOpenSubcovers_of_closed_catalog (em : ∀ P : Prop, P ∨ ¬P)
    (A : Set F) (catalog : ℕ → F)
    (hNet : HasFiniteCutLossNets A (fun f => f) catalog)
    (hClosed : LossWindowClosure A ⊆ A) : HasLossOpenSubcovers.{v} A := by
  intro I U hOpen hCover
  rcases em (∃ L : List I, ∀ f ∈ A, ∃ i ∈ L, f ∈ U i) with hYes | hNo
  · exact hYes
  · let u := badLossProfiles em U A catalog hNet hNo
    let hu := badLossProfiles_cauchy em U A catalog hNet hNo
    let f := lossWindowLimit u hu
    have hf : f ∈ A := hClosed (badLossProfiles_limit_in_closure em U A catalog hNet hNo)
    obtain ⟨i,hi⟩ := hCover f hf
    obtain ⟨R,hR,ε,hε,hBall⟩ := hOpen i f hf hi
    obtain ⟨δ,hδ,hδδ⟩ := UniformSimpleApproximation.exists_rational_half hε
    obtain ⟨N,hN⟩ := catalogWindow_eventual R hδ
    obtain ⟨M,hM⟩ := lossWindowLimit_converges u hu R hR δ hδ
    let n := max N M
    have hBad := (badLossStates em U A catalog hNet hNo (n+1)).bad
    apply False.elim
    apply hBad
    refine ⟨[i],fun g hg => ⟨i,List.mem_singleton_self _,?_⟩⟩
    apply hBall g ((badLossStates em U A catalog hNet hNo (n+1)).subset hg)
    have hNear := badLossStates_close em U A catalog hNet hNo (Nat.lt_succ_self n) hg
    exact hδδ ▸ lossWindowClose_triangle
      (lossWindowClose_mono hNear (hN n (Nat.le_max_left N M)).1 (hN n (Nat.le_max_left N M)).2)
      (hM n (Nat.le_max_right N M))

/-- Actual compactness of the entire compact-open closure, from a single
explicit catalog with finite local nets. -/
theorem hasLossOpenSubcovers_lossWindowClosure_of_catalog (em : ∀ P : Prop, P ∨ ¬P)
    (Ψ : Set F) (catalog : ℕ → F)
    (hNet : HasFiniteCutLossNets Ψ (fun f => f) catalog) :
    HasLossOpenSubcovers.{v} (LossWindowClosure Ψ) :=
  hasLossOpenSubcovers_of_closed_catalog em (LossWindowClosure Ψ) catalog
    (lossWindowClosure_hasFiniteCatalog Ψ catalog hNet)
    (fun f hf => lossWindowClosure_idempotent Ψ ▸ hf)

end PhiMeans.ChoiceFree.PHI1
