module

public import PHI1ACFree.Native.ChoiceFreeCutDistance
@[expose] public section

/-! # Approximate optimization with cut-valued objectives -/

namespace PhiMeans.ChoiceFree

open BracketedReal

variable {X Q : Type*} [AddCommGroup Q] [LinearOrder Q] [IsOrderedCancelAddMonoid Q]
  [DenselyOrdered Q]

private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h

private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h

private theorem find_smallest_lowerBracket (f : X → BracketedReal Q)
    (first : X) (rest : List X) {ε : Q} (hε : 0 < ε) :
    ∃ x ∈ first :: rest, ∃ l : Q,
      (∀ y ∈ first :: rest, (f y).lower l) ∧ f x ≤ ofBase (l + ε) := by
  have hbracket (x : X) :
      ∃ l : Q, (f x).lower l ∧ f x ≤ ofBase (l + ε) := by
    obtain ⟨l, u, hl, hu, hgap⟩ := (f x).bracket hε
    refine ⟨l, hl, (le_ofBase_of_not_lower hu).trans (ofBase_le_iff.mpr ?_)⟩
    exact ((sub_lt_iff_lt_add).mp hgap).le.trans_eq (_root_.add_comm ε l)
  induction rest generalizing first with
  | nil =>
    obtain ⟨l, hl, hle⟩ := hbracket first
    refine ⟨first, List.mem_cons_self, l, ?_, hle⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hl
    · exact False.elim (List.not_mem_nil hy)
  | cons next rest ih =>
    obtain ⟨x, hx, l, hl, hle⟩ := ih next
    obtain ⟨r, hr, hupper⟩ := hbracket first
    by_cases h : r ≤ l
    · refine ⟨first, List.mem_cons_self, r, ?_, hupper⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hr
      · exact (f y).downward h (hl y hy)
    · refine ⟨x, List.mem_cons_of_mem _ hx, l, ?_, hle⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (f y).downward (le_of_not_ge h) hr
      · exact hl y hy

/-- Every finite nonempty family of cut-valued objectives admits a point
within any prescribed positive tolerance of every competing value. -/
theorem exists_approximateListMinimizer (f : X → BracketedReal Q)
    (first : X) (rest : List X) {ε : Q} (hε : 0 < ε) :
    ∃ x ∈ first :: rest, ∀ y ∈ first :: rest, f x ≤ f y + ofBase ε := by
  obtain ⟨x, hx, l, hl, hupper⟩ := find_smallest_lowerBracket f first rest hε
  refine ⟨x, hx, fun y hy => hupper.trans ?_⟩
  rw [ofBase_add]
  exact BracketedReal.add_le_add (ofBase_le_of_lower (hl y hy)) (BracketedReal.le_refl _)

/-- The usual uniform argmin perturbation bound with an explicit positive
margin. It applies to approximate minimizers and needs only the partial
order on the objective values. -/
theorem approximateMinimizer_mem_of_uniform_gap {A S : Set X} {f g : X → BracketedReal Q}
    {x z : X} [Decidable (x ∈ S)] {ε η δ : Q} (hx : x ∈ A) (hδ : 0 < δ)
    (hgap : ∀ y ∈ A, y ∉ S → f z + ofBase (ε + ε + η + δ) ≤ f y)
    (hbelow : ∀ y ∈ A, f y ≤ g y + ofBase ε)
    (habove : g z ≤ f z + ofBase ε) (hmin : g x ≤ g z + ofBase η) :
    x ∈ S := by
  apply Decidable.byContradiction
  intro hxs
  have h : f z + ofBase (ε + ε + η + δ) ≤ f z + ofBase (ε + ε + η) := calc
    _ ≤ f x := hgap x hx hxs
    _ ≤ g x + ofBase ε := hbelow x hx
    _ ≤ (g z + ofBase η) + ofBase ε :=
      BracketedReal.add_le_add hmin (BracketedReal.le_refl _)
    _ ≤ ((f z + ofBase ε) + ofBase η) + ofBase ε :=
      BracketedReal.add_le_add (BracketedReal.add_le_add habove (BracketedReal.le_refl _))
        (BracketedReal.le_refl _)
    _ = _ := by simp only [ofBase_add]; abel
  have hh := BracketedReal.add_le_add (BracketedReal.le_refl (-f z)) h
  simp only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] at hh
  have hbase := ofBase_le_iff.mp hh
  have hlim : ε + ε + η + δ ≤ ε + ε + η + 0 :=
    hbase.trans_eq (_root_.add_zero _).symm
  exact (not_le_of_gt hδ)
    (IsOrderedCancelAddMonoid.le_of_add_le_add_left (ε + ε + η) δ 0 hlim)

/-- On a nonempty domain with finite distance nets, a uniformly continuous
cut-valued objective has an approximate minimizer at every positive
tolerance. The net and point witnesses are used inside the proof. -/
theorem exists_approximateMinimizer_of_finite_nets
    (d : DistanceData (BracketedReal Q) X) (f : X → BracketedReal Q) {A : Set X}
    (hnonempty : A.Nonempty)
    (hnets : ∀ r > (0 : Q), ∃ N : List X, (∀ x ∈ N, x ∈ A) ∧
      ∀ x ∈ A, ∃ y ∈ N, d.dist x y ≤ ofBase r)
    (hcont : ∀ η > (0 : Q), ∃ r > (0 : Q), ∀ x ∈ A, ∀ y ∈ A,
      d.dist x y ≤ ofBase r → f x ≤ f y + ofBase η)
    {ε : Q} (hε : 0 < ε) :
    ∃ x ∈ A, ∀ y ∈ A, f x ≤ f y + ofBase ε := by
  obtain ⟨a, ha, haε⟩ := exists_between hε
  let η := min a (ε - a)
  have hη : 0 < η := lt_min ha (sub_pos.mpr haε)
  have hηε : η + η ≤ ε := calc
    _ ≤ a + (ε - a) :=
      (IsOrderedAddMonoid.add_le_add_left _ _ (min_le_left a (ε - a)) η).trans
        (IsOrderedAddMonoid.add_le_add_right _ _ (min_le_right a (ε - a)) a)
    _ = _ := by abel
  obtain ⟨r, hr, hmodulus⟩ := hcont η hη
  obtain ⟨N, hN, hcover⟩ := hnets r hr
  cases N with
  | nil =>
    obtain ⟨y, hy⟩ := hnonempty
    obtain ⟨z, hz, _⟩ := hcover y hy
    exact False.elim (List.not_mem_nil hz)
  | cons first rest =>
    obtain ⟨x, hx, hmin⟩ := exists_approximateListMinimizer f first rest hη
    refine ⟨x, hN x hx, fun y hy => ?_⟩
    obtain ⟨z, hz, hdist⟩ := hcover y hy
    have hzy := hmodulus z (hN z hz) y hy ((d.symmetric y z) ▸ hdist)
    calc
      f x ≤ f z + ofBase η := hmin z hz
      _ ≤ (f y + ofBase η) + ofBase η :=
        BracketedReal.add_le_add hzy (BracketedReal.le_refl _)
      _ = f y + ofBase (η + η) := by rw [ofBase_add, BracketedReal.add_assoc]
      _ ≤ f y + ofBase ε :=
        BracketedReal.add_le_add (BracketedReal.le_refl _) (ofBase_le_iff.mpr hηε)

/-- The centered deterministic argmin implication for cut-valued objectives.
Uniform objective convergence and a positive population gap away from the
center imply convergence of approximate minimizers to that center. -/
theorem centered_approximateMinimizers_converge
    (d : DistanceData (BracketedReal Q) X) (f : X → BracketedReal Q)
    {g : ℕ → X → BracketedReal Q} {x : ℕ → X} {A : Set X} {z : X}
    (hz : z ∈ A) (hx : ∀ n, x n ∈ A)
    (hgap : ∀ r > (0 : Q), ∃ δ > (0 : Q), ∀ y ∈ A,
      ofBase r ≤ d.dist z y → f z + ofBase δ ≤ f y)
    (huniform : ∀ η > (0 : Q), ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ A,
      (cutDistanceData (Q := Q)).dist (f y) (g n y) ≤ ofBase η)
    (hmin : ∀ η > (0 : Q), ∃ N : ℕ, ∀ n ≥ N, g n (x n) ≤ g n z + ofBase η) :
    ∀ ε > (0 : Q), ∃ N : ℕ, ∀ n ≥ N, d.dist z (x n) ≤ ofBase ε := by
  intro ε hε
  obtain ⟨r, hr, hrε⟩ := exists_between hε
  obtain ⟨δ, hδ, hδgap⟩ := hgap r hr
  obtain ⟨s, hs, hsδ⟩ := exists_between hδ
  obtain ⟨a, ha, has⟩ := exists_between hs
  obtain ⟨b, hb, hba⟩ := exists_between ha
  let η := min b (min (a - b) (s - a))
  have hη : 0 < η := lt_min hb (lt_min (sub_pos.mpr hba) (sub_pos.mpr has))
  have hsum : η + η + η < δ := by
    have h₁ : η ≤ b := min_le_left _ _
    have h₂ : η ≤ a - b := (min_le_right _ _).trans (min_le_left _ _)
    have h₃ : η ≤ s - a := (min_le_right _ _).trans (min_le_right _ _)
    have h₁₂ : η + η ≤ b + (a - b) :=
      (IsOrderedAddMonoid.add_le_add_left _ _ h₁ η).trans
        (IsOrderedAddMonoid.add_le_add_right _ _ h₂ b)
    calc
      η + η + η ≤ (b + (a - b)) + η := IsOrderedAddMonoid.add_le_add_left _ _ h₁₂ η
      _ ≤ (b + (a - b)) + (s - a) := IsOrderedAddMonoid.add_le_add_right _ _ h₃ _
      _ = s := by abel
      _ < δ := hsδ
  obtain ⟨N₁, hN₁⟩ := huniform η hη
  obtain ⟨N₂, hN₂⟩ := hmin η hη
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  rcases (d.dist z (x n)).located hrε with hlarge | hsmall
  · have hn₁ := (le_max_left N₁ N₂).trans hn
    have hn₂ := (le_max_right N₁ N₂).trans hn
    have hη₀ : (0 : BracketedReal Q) ≤ ofBase η := ofBase_le_iff.mpr hη.le
    have hbelow := (cutDistanceData_dist_le_iff hη₀).mp (hN₁ n hn₁ (x n) (hx n))
    have habove := (cutDistanceData_dist_le_iff hη₀).mp (hN₁ n hn₁ z hz)
    have hobj : f z + ofBase δ ≤ f z + ofBase (η + η + η) := calc
      _ ≤ f (x n) := hδgap (x n) (hx n) (ofBase_le_of_lower hlarge)
      _ ≤ g n (x n) + ofBase η := hbelow.1
      _ ≤ g n z + ofBase η + ofBase η :=
        BracketedReal.add_le_add (hN₂ n hn₂) (BracketedReal.le_refl _)
      _ ≤ f z + ofBase η + ofBase η + ofBase η :=
        BracketedReal.add_le_add (BracketedReal.add_le_add habove.2 (BracketedReal.le_refl _))
          (BracketedReal.le_refl _)
      _ = _ := by simp only [ofBase_add]; abel
    have hc := BracketedReal.add_le_add (BracketedReal.le_refl (-f z)) hobj
    simp only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] at hc
    exact False.elim ((not_le_of_gt hsum) (ofBase_le_iff.mp hc))
  · exact le_ofBase_of_not_lower hsmall

end PhiMeans.ChoiceFree
