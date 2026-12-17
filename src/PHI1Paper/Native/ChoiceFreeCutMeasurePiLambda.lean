module

public import PHI1ACFree.Native.ChoiceFreeFiniteMeasure
@[expose] public section

/-! # Finite-measure uniqueness with explicit propositional excluded middle

UNVERIFIED CANDIDATE. Imports the December 6 verified finite-measure API,
not the eighteen subsequent integration candidates. The generated classes
are intersections of all closed predicates, not selected closure schedules.
The measure-uniqueness result is generic over an ordered additive group.
-/
namespace PhiMeans.ChoiceFree.MeasureUniqueness

open Set
set_option autoImplicit false
universe u
variable {X : Type u}

structure NatDynkin (D : Set X → Prop) : Prop where
  whole : D univ
  difference : ∀ E F, D E → D F → F ⊆ E → D (E \ F)
  disjointUnion : ∀ f : ℕ → Set X, (∀ n, D (f n)) →
    Pairwise (fun i j => DisjointEvents (f i) (f j)) → D (⋃ n, f n)

structure NatSigma (D : Set X → Prop) : Prop where
  empty : D ∅
  complement : ∀ E, D E → D Eᶜ
  union : ∀ f : ℕ → Set X, (∀ n, D (f n)) → D (⋃ n, f n)

/-- The smallest Dynkin class, defined without a choice of witnesses. -/
def generatedDynkin (G : Set (Set X)) (E : Set X) : Prop :=
  ∀ D : Set X → Prop, NatDynkin D → (∀ F ∈ G, D F) → D E

/-- The smallest countable-union sigma class. -/
def generatedSigma (G : Set (Set X)) (E : Set X) : Prop :=
  ∀ D : Set X → Prop, NatSigma D → (∀ F ∈ G, D F) → D E

theorem generatedDynkin_closed (G : Set (Set X)) : NatDynkin (generatedDynkin G) where
  whole := fun _ h _ => h.whole
  difference E F hE hF hSub := fun D h hG => h.difference E F (hE D h hG) (hF D h hG) hSub
  disjointUnion f hf hD := fun D h hG => h.disjointUnion f (fun n => hf n D h hG) hD

theorem generatedDynkin_of_mem {G : Set (Set X)} {E : Set X} (hE : E ∈ G) :
    generatedDynkin G E := fun _ _ h => h E hE

theorem generatedSigma_closed (G : Set (Set X)) : NatSigma (generatedSigma G) where
  empty := fun _ h _ => h.empty
  complement E hE := fun D h hG => h.complement E (hE D h hG)
  union f hf := fun D h hG => h.union f (fun n => hf n D h hG)

theorem generatedSigma_of_mem {G : Set (Set X)} {E : Set X} (hE : E ∈ G) :
    generatedSigma G E := fun _ _ h => h E hE

/-- The sigma class is an actual measurable space. -/
def generatedMeasurableSpace (G : Set (Set X)) : MeasurableSpace X where
  MeasurableSet' := generatedSigma G
  measurableSet_empty := (generatedSigma_closed G).empty
  measurableSet_compl := (generatedSigma_closed G).complement
  measurableSet_iUnion := (generatedSigma_closed G).union

private theorem inter_diff (A E F : Set X) :
    (A ∩ E) \ (A ∩ F) = A ∩ (E \ F) := by
  apply Set.ext
  intro x
  exact ⟨fun h => ⟨h.1.1,h.1.2,fun hf => h.2 ⟨h.1.1,hf⟩⟩,
    fun h => ⟨⟨h.1,h.2.1⟩,fun hf => h.2.2 hf.2⟩⟩

private theorem inter_iUnion (A : Set X) (f : ℕ → Set X) :
    (⋃ n, A ∩ f n) = A ∩ (⋃ n, f n) := by
  apply Set.ext
  intro x
  constructor
  · intro h
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h
    exact ⟨hn.1,Set.mem_iUnion.mpr ⟨n,hn.2⟩⟩
  · intro h
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h.2
    exact Set.mem_iUnion.mpr ⟨n,h.1,hn⟩

/-- Intersection with a fixed member defines another Dynkin class. -/
theorem interClass_closed {D : Set X → Prop} (hD : NatDynkin D)
    (A : Set X) (hA : D A) : NatDynkin (fun E => D (A ∩ E)) where
  whole := by
    change D (A ∩ univ)
    have he : A ∩ univ = A := Set.ext (fun _ => ⟨And.left,fun h => ⟨h,trivial⟩⟩)
    rw [he]
    exact hA
  difference E F hE hF hSub := by
    change D (A ∩ (E \ F))
    rw [← inter_diff]
    exact hD.difference _ _ hE hF (fun _ h => ⟨h.1,hSub h.2⟩)
  disjointUnion f hf hd := by
    change D (A ∩ (⋃ n, f n))
    rw [← inter_iUnion]
    exact hD.disjointUnion (fun n => A ∩ f n) hf
      (fun _ _ hij x hx hy => hd hij x hx.2 hy.2)

/-- The two fixed-factor steps in the pi-lambda argument. -/
theorem generatedDynkin_inter {G : Set (Set X)}
    (hPi : ∀ E ∈ G, ∀ F ∈ G, E ∩ F ∈ G)
    {A B : Set X} (hA : generatedDynkin G A) (hB : generatedDynkin G B) :
    generatedDynkin G (A ∩ B) := by
  let D := generatedDynkin G
  have hD := generatedDynkin_closed G
  have hfirst : ∀ E ∈ G, ∀ F, D F → D (E ∩ F) := by
    intro E hE F hF
    exact hF (fun H => D (E ∩ H))
      (interClass_closed hD E (generatedDynkin_of_mem hE))
      (fun H hH => generatedDynkin_of_mem (hPi E hE H hH))
  exact hB (fun H => D (A ∩ H)) (interClass_closed hD A hA) (by
    intro H hH
    have he : H ∩ A = A ∩ H := Set.ext (fun _ => ⟨fun h => ⟨h.2,h.1⟩,fun h => ⟨h.2,h.1⟩⟩)
    exact he ▸ hfirst H hH A hA)

/-- Canonical finite prefixes and disjoint pieces; no membership decisions
are stored in these definitions. -/
def prefixUnion (f : ℕ → Set X) : ℕ → Set X
  | 0 => ∅
  | n+1 => prefixUnion f n ∪ f n

def disjointPiece (f : ℕ → Set X) (n : ℕ) : Set X := f n \ prefixUnion f n

theorem mem_prefixUnion_of_lt (f : ℕ → Set X) {i j : ℕ} (hij : i < j)
    {x : X} (hx : x ∈ f i) : x ∈ prefixUnion f j := by
  induction j with
  | zero => exact (Nat.not_lt_zero i hij).elim
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with h | h
    · exact Or.inl (ih h)
    · subst i
      exact Or.inr hx

theorem disjointPiece_pairwise (f : ℕ → Set X) :
    Pairwise (fun i j => DisjointEvents (disjointPiece f i) (disjointPiece f j)) := by
  intro i j hij x hx hy
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact hy.2 (mem_prefixUnion_of_lt f h hx.1)
  · exact hx.2 (mem_prefixUnion_of_lt f h hy.1)

private theorem prefix_has_piece (em : ∀ P : Prop, P ∨ ¬ P) (f : ℕ → Set X) :
    ∀ n x, x ∈ prefixUnion f n → ∃ j, x ∈ disjointPiece f j := by
  intro n
  induction n with
  | zero => exact fun _ h => h.elim
  | succ n ih =>
    intro x h
    rcases h with h | h
    · exact ih x h
    · rcases em (x ∈ prefixUnion f n) with hp | hp
      · exact ih x hp
      · exact ⟨n,h,hp⟩

theorem iUnion_disjointPiece (em : ∀ P : Prop, P ∨ ¬ P) (f : ℕ → Set X) :
    (⋃ n, disjointPiece f n) = ⋃ n, f n := by
  apply Set.ext
  intro x
  constructor
  · intro h
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion.mpr ⟨n,hn.1⟩
  · intro h
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion.mpr (prefix_has_piece em f (n+1) x (Or.inr hn))

/-- A Dynkin class closed under intersections is a sigma class. -/
theorem sigma_of_dynkin_inter (em : ∀ P : Prop, P ∨ ¬ P) {D : Set X → Prop}
    (hD : NatDynkin D) (hInter : ∀ E F, D E → D F → D (E ∩ F)) : NatSigma D := by
  have hEmpty : D (∅ : Set X) := by
    have he : (univ : Set X) \ univ = ∅ :=
      Set.ext (fun _ => ⟨fun h => h.2 h.1,fun h => h.elim⟩)
    exact he ▸ hD.difference univ univ hD.whole hD.whole (fun _ h => h)
  have hCompl : ∀ E, D E → D Eᶜ := by
    intro E hE
    have he : (univ : Set X) \ E = Eᶜ :=
      Set.ext (fun _ => ⟨And.right,fun h => ⟨trivial,h⟩⟩)
    exact he ▸ hD.difference univ E hD.whole hE (fun _ _ => trivial)
  have hUnion : ∀ E F, D E → D F → D (E ∪ F) := by
    intro E F hE hF
    have he : (Eᶜ ∩ Fᶜ)ᶜ = E ∪ F := by
      apply Set.ext
      intro x
      constructor
      · intro h
        rcases em (x ∈ E) with hE | hE
        · exact Or.inl hE
        · rcases em (x ∈ F) with hF | hF
          · exact Or.inr hF
          · exact (h ⟨hE,hF⟩).elim
      · intro h hn
        exact h.elim hn.1 hn.2
    exact he ▸ hCompl _ (hInter _ _ (hCompl E hE) (hCompl F hF))
  refine ⟨hEmpty,hCompl,?_⟩
  intro f hf
  have hPrefix : ∀ n, D (prefixUnion f n) := by
    intro n
    induction n with
    | zero => exact hEmpty
    | succ n ih => exact hUnion _ _ ih (hf n)
  have hPiece (n : ℕ) : D (disjointPiece f n) :=
    hInter _ _ (hf n) (hCompl _ (hPrefix n))
  exact iUnion_disjointPiece em f ▸ hD.disjointUnion _ hPiece (disjointPiece_pairwise f)

/-- The pi-lambda theorem on explicitly generated countable-union classes. -/
theorem generatedSigma_subset_generatedDynkin (em : ∀ P : Prop, P ∨ ¬ P)
    {G : Set (Set X)} (hPi : ∀ E ∈ G, ∀ F ∈ G, E ∩ F ∈ G)
    {E : Set X} (hE : generatedSigma G E) : generatedDynkin G E :=
  hE (generatedDynkin G)
    (sigma_of_dynkin_inter em (generatedDynkin_closed G)
      (fun _ _ hA hB => generatedDynkin_inter hPi hA hB))
    (fun _ h => generatedDynkin_of_mem h)

/-- Guarded unions make all open sets generated by a supplied countable
network, without choosing a neighborhood for each point. -/
theorem generatedSigma_of_countable_subordinate (em : ∀ P : Prop, P ∨ ¬ P)
    {G : Set (Set X)} (B : ℕ → Set X) (hB : ∀ n, B n ∈ G) {U : Set X}
    (hCover : ∀ x ∈ U, ∃ n, x ∈ B n ∧ B n ⊆ U) : generatedSigma G U := by
  let f (n : ℕ) : Set X := {x | x ∈ B n ∧ B n ⊆ U}
  have hGen (n : ℕ) : generatedSigma G (f n) := by
    rcases em (B n ⊆ U) with h | h
    · have he : f n = B n := Set.ext (fun _ => ⟨And.left,fun hx => ⟨hx,h⟩⟩)
      exact he.symm ▸ generatedSigma_of_mem (hB n)
    · have he : f n = ∅ := Set.ext (fun _ => ⟨fun hx => h hx.2,fun hx => hx.elim⟩)
      exact he.symm ▸ (generatedSigma_closed G).empty
  have he : (⋃ n, f n) = U := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
      exact hn.2 hn.1
    · intro hx
      obtain ⟨n,hn,hsub⟩ := hCover x hx
      exact Set.mem_iUnion.mpr ⟨n,hn,hsub⟩
  exact he ▸ (generatedSigma_closed G).union f hGen

section Measures
variable {R : Type*} [MeasurableSpace X] [AddCommGroup R] [PartialOrder R] [IsOrderedAddMonoid R]

/-- The equality events of two finite measures with equal total are a
Dynkin class. Proof-valued measurability witnesses are never selected as data. -/
def agreement (μ ν : FiniteOrderedMeasure X R) (E : Set X) : Prop :=
  ∃ hE : MeasurableSet E, μ.value E hE = ν.value E hE

theorem agreement_dynkin (em : ∀ P : Prop, P ∨ ¬ P)
    (μ ν : FiniteOrderedMeasure X R) (hTotal : μ.total = ν.total) :
    NatDynkin (agreement μ ν) where
  whole := ⟨measurableSet_univ,hTotal⟩
  difference E F he hf hSub := by
    obtain ⟨hE,e⟩ := he
    obtain ⟨hF,f⟩ := hf
    let hD := measurableSet_diff_of_stable hF hE
      (fun x h => (em (x ∈ E)).elim id (fun hn => (h hn).elim))
    refine ⟨hD,?_⟩
    have hpart : F ∪ (E \ F) = E := by
      apply Set.ext
      intro x
      exact ⟨fun h => h.elim (fun h => hSub h) And.left,
        fun h => (em (x ∈ F)).elim Or.inl (fun hn => Or.inr ⟨h,hn⟩)⟩
    have hdis : DisjointEvents F (E \ F) := fun _ hx hy => hy.2 hx
    have m : μ.value F hF + μ.value (E \ F) hD = μ.value E hE :=
      (μ.value_union_of_disjoint hF hD hdis).symm.trans (μ.value_congr hpart _ _)
    have n : ν.value F hF + ν.value (E \ F) hD = ν.value E hE :=
      (ν.value_union_of_disjoint hF hD hdis).symm.trans (ν.value_congr hpart _ _)
    have hEq : μ.value F hF + μ.value (E \ F) hD =
        μ.value F hF + ν.value (E \ F) hD := by
      calc
        _ = μ.value E hE := m
        _ = ν.value E hE := e
        _ = ν.value F hF + ν.value (E \ F) hD := n.symm
        _ = μ.value F hF + ν.value (E \ F) hD := congrArg (fun t => t + ν.value (E \ F) hD) f.symm
    exact add_left_cancel hEq
  disjointUnion f hf hd := by
    let hM (n : ℕ) : MeasurableSet (f n) := (hf n).elim (fun h _ => h)
    have hEq (n : ℕ) : μ.value (f n) (hM n) = ν.value (f n) (hM n) := by
      obtain ⟨h,e⟩ := hf n
      exact e
    let hU := MeasurableSpace.measurableSet_iUnion _ f hM
    refine ⟨hU,?_⟩
    have hμ := μ.countablyAdditive f hd hM
    have hν := ν.countablyAdditive f hd hM
    have hs : (fun n => μ.value (f n) (hM n)) = fun n => ν.value (f n) (hM n) := funext hEq
    rw [hs] at hμ
    exact le_antisymm (hμ.2 hν.1) (hν.2 hμ.1)

/-- Uniqueness of finite measures on a pi-system, with equal total mass. -/
theorem value_eq_on_generatedSigma (em : ∀ P : Prop, P ∨ ¬ P)
    (μ ν : FiniteOrderedMeasure X R) (hTotal : μ.total = ν.total)
    (G : Set (Set X)) (hPi : ∀ E ∈ G, ∀ F ∈ G, E ∩ F ∈ G)
    (hG : ∀ E ∈ G, agreement μ ν E) {E : Set X}
    (hE : generatedSigma G E) (hm : MeasurableSet E) : μ.value E hm = ν.value E hm := by
  obtain ⟨_,h⟩ := (generatedSigma_subset_generatedDynkin em hPi hE)
    (agreement μ ν) (agreement_dynkin em μ ν hTotal) hG
  exact h

/-- Form useful for two supplied coordinate measures on a bounded box.
The generator property is explicit; equality on the generators is the
remaining analytic task. -/
theorem values_eq_of_piGenerator (em : ∀ P : Prop, P ∨ ¬ P)
    (μ ν : FiniteOrderedMeasure X R) (hTotal : μ.total = ν.total)
    (G : Set (Set X)) (hPi : ∀ E ∈ G, ∀ F ∈ G, E ∩ F ∈ G)
    (hG : ∀ E ∈ G, agreement μ ν E)
    (hGen : ∀ E : Set X, MeasurableSet E → generatedSigma G E) :
    ∀ E (hE : MeasurableSet E), μ.value E hE = ν.value E hE :=
  fun E hE => value_eq_on_generatedSigma em μ ν hTotal G hPi hG (hGen E hE) hE

end Measures
end PhiMeans.ChoiceFree.MeasureUniqueness
