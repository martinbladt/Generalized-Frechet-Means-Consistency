module

public import PHI1Paper.Native.ChoiceFreeApproximateMinimizer
public import PHI1ACFree.Native.ChoiceFreeRational
@[expose] public section

/-! # The cut-valued Chebyshev objective on a totally bounded support

Finite distance nets give brackets for the supremum of the distance
functions. The resulting radius is one-Lipschitz on the whole candidate
space. Finite nets of the candidate domain then give a cut-valued infimum
and approximate Chebyshev centers at every positive base tolerance.
-/

open Set

namespace PhiMeans.ChoiceFree.BracketedReal

section Archimedean

variable {Q : Type*} [AddCommGroup Q] [LinearOrder Q] [IsOrderedAddMonoid Q]
  [DenselyOrdered Q] [Archimedean Q]

/-- A witnessed positive base lower bound on a cut is enough for the
additive Archimedean comparison with any other cut. -/
theorem exists_le_nsmul_of_posBase_le {x y : BracketedReal Q} {δ : Q}
    (hδ : 0 < δ) (hy : ofBase δ ≤ y) : ∃ n : ℕ, x ≤ n • y := by
  obtain ⟨_, u, _, hu, _⟩ := x.bracket hδ
  have hscale (n : ℕ) : ofBase (n • δ) = n • ofBase δ := by
    induction n with
    | zero => rw [zero_nsmul, zero_nsmul]; rfl
    | succ n ih => rw [succ_nsmul, ofBase_add, ih, succ_nsmul]
  have hmono (n : ℕ) : n • ofBase δ ≤ n • y := by
    induction n with
    | zero => exact BracketedReal.le_refl _
    | succ n ih =>
      rw [succ_nsmul, succ_nsmul]
      exact BracketedReal.add_le_add ih hy
  obtain ⟨n, hn⟩ := Archimedean.arch u hδ
  refine ⟨n, (le_ofBase_of_not_lower hu).trans ((ofBase_le_iff.mpr hn).trans ?_)⟩
  exact (hscale n).le.trans (hmono n)

end Archimedean

end PhiMeans.ChoiceFree.BracketedReal

namespace PhiMeans.ChoiceFree

open BracketedReal

variable {X Q : Type*} [AddCommGroup Q] [LinearOrder Q] [IsOrderedCancelAddMonoid Q]
  [DenselyOrdered Q]

local notation "C" => BracketedReal Q

private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h

private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h

/-- A finite distance net at each positive base radius, with net points in
the approximated set. The definition does not supply a chosen list of nets. -/
def HasFiniteDistanceNets (d : DistanceData C X) (A : Set X) : Prop :=
  ∀ r > (0 : Q), ∃ N : List X, (∀ x ∈ N, x ∈ A) ∧
    ∀ x ∈ A, ∃ y ∈ N, d.dist x y ≤ ofBase r

private theorem find_largest_lowerBracket (f : X → C) (first : X) (rest : List X)
    {ε : Q} (hε : 0 < ε) :
    ∃ x ∈ first :: rest, ∃ l : Q,
      (f x).lower l ∧ ∀ y ∈ first :: rest, f y ≤ ofBase (l + ε) := by
  have hbracket (x : X) :
      ∃ l : Q, (f x).lower l ∧ f x ≤ ofBase (l + ε) := by
    obtain ⟨l, u, hl, hu, hg⟩ := (f x).bracket hε
    refine ⟨l, hl, (le_ofBase_of_not_lower hu).trans (ofBase_le_iff.mpr ?_)⟩
    exact ((sub_lt_iff_lt_add).mp hg).le.trans_eq (_root_.add_comm ε l)
  induction rest generalizing first with
  | nil =>
    obtain ⟨l, hl, hle⟩ := hbracket first
    refine ⟨first, List.mem_cons_self, l, hl, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hle
    · exact (List.not_mem_nil hy).elim
  | cons next rest ih =>
    obtain ⟨x, hx, l, hl, hle⟩ := ih next
    obtain ⟨r, hr, hupper⟩ := hbracket first
    by_cases h : r ≤ l
    · refine ⟨x, List.mem_cons_of_mem _ hx, l, hl, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hupper.trans (ofBase_le_iff.mpr
          (IsOrderedAddMonoid.add_le_add_left _ _ h ε))
      · exact hle y hy
    · refine ⟨first, List.mem_cons_self, r, hr, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hupper
      · exact (hle y hy).trans (ofBase_le_iff.mpr
          (IsOrderedAddMonoid.add_le_add_left _ _ (le_of_not_ge h) ε))

private theorem exists_small_pair {ε : Q} (hε : 0 < ε) :
    ∃ η > 0, η + η < ε := by
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  obtain ⟨a, ha, haδ⟩ := exists_between hδ
  let η := min a (δ - a)
  refine ⟨η, lt_min ha (sub_pos.mpr haδ), ?_⟩
  calc
    η + η ≤ a + (δ - a) :=
      (IsOrderedAddMonoid.add_le_add_left _ _ (min_le_left a (δ - a)) η).trans
        (IsOrderedAddMonoid.add_le_add_right _ _ (min_le_right a (δ - a)) a)
    _ = δ := by abel
    _ < ε := hδε

theorem cutImage_hasBrackets (d : DistanceData C X) {A : Set X} (f : X → C)
    (hne : A.Nonempty) (hnet : HasFiniteDistanceNets d A)
    (hLip : ∀ x ∈ A, ∀ y ∈ A, f x ≤ f y + d.dist x y)
    (ε : Q) (hε : 0 < ε) :
    ∃ l u : Q, ∃ v : C, v ∈ f '' A ∧ v.lower l ∧
      (∀ w ∈ f '' A, ¬ w.lower u) ∧ u - l < ε := by
  obtain ⟨η, hη, hηε⟩ := exists_small_pair hε
  obtain ⟨N, hN, hcover⟩ := hnet η hη
  cases N with
  | nil =>
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hy, _⟩ := hcover x hx
    exact (List.not_mem_nil hy).elim
  | cons first rest =>
    obtain ⟨z, hz, l, hl, hupper⟩ := find_largest_lowerBracket f first rest hη
    let u := l + η + η
    refine ⟨l, u, f z, ⟨z, hN z hz, rfl⟩, hl, ?_, ?_⟩
    · rintro w ⟨y, hy, rfl⟩ huw
      obtain ⟨v, hv, hdist⟩ := hcover y hy
      have h : f y ≤ ofBase u := calc
        _ ≤ f v + d.dist y v := hLip y hy v (hN v hv)
        _ ≤ ofBase (l + η) + ofBase η := BracketedReal.add_le_add (hupper v hv) hdist
        _ = _ := (ofBase_add (l + η) η).symm
      exact (lt_irrefl u) (h u huw)
    · rw [show u - l = η + η by dsimp [u]; abel]
      exact hηε

/-- The supremum cut of a one-Lipschitz objective on a nonempty domain
equipped with finite distance nets. -/
def cutSupOnFiniteNets (d : DistanceData C X) {A : Set X} (f : X → C)
    (hne : A.Nonempty) (hnet : HasFiniteDistanceNets d A)
    (hLip : ∀ x ∈ A, ∀ y ∈ A, f x ≤ f y + d.dist x y) : C :=
  supOfBrackets (· ∈ f '' A) (cutImage_hasBrackets d f hne hnet hLip)

theorem cutSupOnFiniteNets_isLUB (d : DistanceData C X) {A : Set X} (f : X → C)
    (hne : A.Nonempty) (hnet : HasFiniteDistanceNets d A)
    (hLip : ∀ x ∈ A, ∀ y ∈ A, f x ≤ f y + d.dist x y) :
    IsLUB (f '' A) (cutSupOnFiniteNets d f hne hnet hLip) :=
  supOfBrackets_isLeastUpperBound (cutImage_hasBrackets d f hne hnet hLip)

private theorem cut_neg_le_neg {a b : C} (h : a ≤ b) : -b ≤ -a := by
  rintro q ⟨v, hv, hq⟩
  exact ⟨v, fun ha => hv (h v ha), hq⟩

theorem neg_lip (d : DistanceData C X) {A : Set X} (f : X → C)
    (hLip : ∀ x ∈ A, ∀ y ∈ A, f x ≤ f y + d.dist x y)
    (x : X) (hx : x ∈ A) (y : X) (hy : y ∈ A) :
    -f x ≤ -f y + d.dist x y := by
  have h := hLip y hy x hx
  rw [d.symmetric y x] at h
  calc
    -f x = (-f x + -f y) + f y := by abel
    _ ≤ (-f x + -f y) + (f x + d.dist x y) :=
      BracketedReal.add_le_add (BracketedReal.le_refl _) h
    _ = _ := by abel

/-- The infimum cut of a one-Lipschitz objective on a nonempty domain
equipped with finite distance nets. -/
def cutInfOnFiniteNets (d : DistanceData C X) {A : Set X} (f : X → C)
    (hne : A.Nonempty) (hnet : HasFiniteDistanceNets d A)
    (hLip : ∀ x ∈ A, ∀ y ∈ A, f x ≤ f y + d.dist x y) : C :=
  -cutSupOnFiniteNets d (fun x => -f x) hne hnet (neg_lip d f hLip)

theorem cutInfOnFiniteNets_isGLB (d : DistanceData C X) {A : Set X} (f : X → C)
    (hne : A.Nonempty) (hnet : HasFiniteDistanceNets d A)
    (hLip : ∀ x ∈ A, ∀ y ∈ A, f x ≤ f y + d.dist x y) :
    IsGLB (f '' A) (cutInfOnFiniteNets d f hne hnet hLip) := by
  have h := cutSupOnFiniteNets_isLUB d (fun x => -f x) hne hnet (neg_lip d f hLip)
  constructor
  · rintro v ⟨x, hx, rfl⟩
    have h' := cut_neg_le_neg (h.1 (show -f x ∈ (fun x => -f x) '' A from ⟨x, hx, rfl⟩))
    simpa only [cutInfOnFiniteNets, neg_neg] using h'
  · intro l hl
    have h' := h.2 (show -l ∈ upperBounds ((fun x => -f x) '' A) from by
      rintro v ⟨x, hx, rfl⟩
      exact cut_neg_le_neg (hl ⟨x, hx, rfl⟩))
    simpa only [cutInfOnFiniteNets, neg_neg] using cut_neg_le_neg h'

/-- An approximate minimizer can be taken within any positive base
tolerance of the actual infimum cut. -/
theorem exists_le_cutInfOnFiniteNets_add (d : DistanceData C X) {A : Set X} (f : X → C)
    (hne : A.Nonempty) (hnet : HasFiniteDistanceNets d A)
    (hLip : ∀ x ∈ A, ∀ y ∈ A, f x ≤ f y + d.dist x y) {ε : Q} (hε : 0 < ε) :
    ∃ x ∈ A, f x ≤ cutInfOnFiniteNets d f hne hnet hLip + ofBase ε := by
  let s := cutSupOnFiniteNets d (fun x => -f x) hne hnet (neg_lip d f hLip)
  obtain ⟨l, u, hl, hu, hg⟩ := s.bracket hε
  change ∃ v : C, v ∈ (fun x => -f x) '' A ∧ v.lower l at hl
  obtain ⟨_, ⟨x, hx, rfl⟩, hxlow⟩ := hl
  have hxl : f x ≤ ofBase (-l) := by
    have h := cut_neg_le_neg (ofBase_le_of_lower hxlow)
    simpa only [neg_neg, ← ofBase_neg] using h
  have hus : ofBase (-u) ≤ -s := by
    simpa only [← ofBase_neg] using cut_neg_le_neg (le_ofBase_of_not_lower hu)
  have hlu : -l ≤ -u + ε := by
    apply (sub_le_iff_le_add').mp
    rw [show -l - -u = u - l by abel]
    exact hg.le
  refine ⟨x, hx, hxl.trans ((ofBase_le_iff.mpr hlu).trans ?_)⟩
  rw [ofBase_add]
  exact BracketedReal.add_le_add hus (BracketedReal.le_refl _)

/-- The Chebyshev population objective as the exact supremum of distances
to the support. A nonempty support with finite distance nets suffices. -/
def supportRadius (d : DistanceData C X) {K : Set X} (hK : K.Nonempty)
    (hnet : HasFiniteDistanceNets d K) (x : X) : C :=
  cutSupOnFiniteNets d (d.dist x) hK hnet
    (fun y _ z _ => d.symmetric z y ▸ d.triangle x z y)

theorem supportRadius_isLUB (d : DistanceData C X) {K : Set X} (hK : K.Nonempty)
    (hnet : HasFiniteDistanceNets d K) (x : X) :
    IsLUB (d.dist x '' K) (supportRadius d hK hnet x) :=
  cutSupOnFiniteNets_isLUB d (d.dist x) hK hnet
    (fun y _ z _ => d.symmetric z y ▸ d.triangle x z y)

theorem supportRadius_lower_iff (d : DistanceData C X) {K : Set X} (hK : K.Nonempty)
    (hnet : HasFiniteDistanceNets d K) (x : X) (q : Q) :
    (supportRadius d hK hnet x).lower q ↔ ∃ y ∈ K, (d.dist x y).lower q := by
  change (∃ v : C, v ∈ d.dist x '' K ∧ v.lower q) ↔ _
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, h⟩
    exact ⟨y, hy, h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨d.dist x y, ⟨y, hy, rfl⟩, h⟩

theorem supportRadius_le_add_dist (d : DistanceData C X) {K : Set X} (hK : K.Nonempty)
    (hnet : HasFiniteDistanceNets d K) (x z : X) :
    supportRadius d hK hnet x ≤ supportRadius d hK hnet z + d.dist x z := by
  apply (supportRadius_isLUB d hK hnet x).2
  rintro v ⟨y, hy, rfl⟩
  calc
    d.dist x y ≤ d.dist x z + d.dist z y := d.triangle x z y
    _ ≤ d.dist x z + supportRadius d hK hnet z :=
      BracketedReal.add_le_add (BracketedReal.le_refl _)
        ((supportRadius_isLUB d hK hnet z).1 ⟨y, hy, rfl⟩)
    _ = _ := BracketedReal.add_comm _ _

/-- Take the supremum of distances to a finite list using the binary cut
supremum. The construction does not compare the distances. -/
def finiteCutSupportRadius (d : DistanceData C X) (N : List X) (x : X) : C :=
  N.foldr (fun y r => d.dist x y ⊔ r) 0

private theorem dist_le_finiteCutSupportRadius (d : DistanceData C X) (x : X)
    {N : List X} {y : X} (hy : y ∈ N) : d.dist x y ≤ finiteCutSupportRadius d N x := by
  induction N with
  | nil => exact (List.not_mem_nil hy).elim
  | cons z N ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_sup_left
    · exact (ih hy).trans le_sup_right

private theorem finiteCutSupportRadius_le (d : DistanceData C X) (x : X) (N : List X)
    {u : C} (hu : 0 ≤ u) (hN : ∀ y ∈ N, d.dist x y ≤ u) :
    finiteCutSupportRadius d N x ≤ u := by
  induction N with
  | nil => exact hu
  | cons z N ih =>
    exact sup_le (hN z List.mem_cons_self)
      (ih fun y hy => hN y (List.mem_cons_of_mem _ hy))

/-- Every finite support net approximates the full support radius from
below, with error at most the net radius at every candidate. -/
theorem finiteNet_supportRadius_bounds (d : DistanceData C X) {K : Set X} (hK : K.Nonempty)
    (hnet : HasFiniteDistanceNets d K) {N : List X} (hN : ∀ y ∈ N, y ∈ K) {ε : Q}
    (hcover : ∀ y ∈ K, ∃ z ∈ N, d.dist y z ≤ ofBase ε) (x : X) :
    finiteCutSupportRadius d N x ≤ supportRadius d hK hnet x ∧
      supportRadius d hK hnet x ≤ finiteCutSupportRadius d N x + ofBase ε := by
  have hR := supportRadius_isLUB d hK hnet x
  constructor
  · obtain ⟨y, hy⟩ := hK
    exact finiteCutSupportRadius_le d x N ((d.nonnegative x y).trans (hR.1 ⟨y, hy, rfl⟩))
      (fun z hz => hR.1 ⟨z, hN z hz, rfl⟩)
  · apply hR.2
    rintro u ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hdist⟩ := hcover y hy
    have hzy : d.dist z y ≤ ofBase ε := (d.symmetric y z) ▸ hdist
    exact (d.triangle x z y).trans
      (BracketedReal.add_le_add (dist_le_finiteCutSupportRadius d x hz) hzy)

/-- The radius objective admits uniform finite-support approximations at
every positive base tolerance. -/
theorem exists_uniform_finiteCutSupportRadius (d : DistanceData C X) {K : Set X}
    (hK : K.Nonempty) (hnet : HasFiniteDistanceNets d K) {ε : Q} (hε : 0 < ε) :
    ∃ N : List X, (∀ y ∈ N, y ∈ K) ∧ ∀ x,
      (cutDistanceData (Q := Q)).dist (supportRadius d hK hnet x) (finiteCutSupportRadius d N x) ≤
        ofBase ε := by
  obtain ⟨N, hN, hcover⟩ := hnet ε hε
  have hε₀ : (0 : C) ≤ ofBase ε := ofBase_le_iff.mpr hε.le
  refine ⟨N, hN, fun x => (cutDistanceData_dist_le_iff hε₀).mpr ?_⟩
  obtain ⟨hbelow, habove⟩ := finiteNet_supportRadius_bounds d hK hnet hN hcover x
  refine ⟨habove, hbelow.trans ?_⟩
  have h := BracketedReal.add_le_add (BracketedReal.le_refl (supportRadius d hK hnet x)) hε₀
  rwa [BracketedReal.add_zero] at h

/-- The exact optimal Chebyshev radius on a domain given by finite nets.
The value is defined without choosing a center. -/
def chebyshevOptimalRadius (d : DistanceData C X) {K A : Set X} (hK : K.Nonempty)
    (hKnet : HasFiniteDistanceNets d K) (hA : A.Nonempty)
    (hAnet : HasFiniteDistanceNets d A) : C :=
  cutInfOnFiniteNets d (supportRadius d hK hKnet) hA hAnet
    (fun x _ y _ => supportRadius_le_add_dist d hK hKnet x y)

theorem chebyshevOptimalRadius_isGLB (d : DistanceData C X) {K A : Set X} (hK : K.Nonempty)
    (hKnet : HasFiniteDistanceNets d K) (hA : A.Nonempty)
    (hAnet : HasFiniteDistanceNets d A) :
    IsGLB (supportRadius d hK hKnet '' A) (chebyshevOptimalRadius d hK hKnet hA hAnet) :=
  cutInfOnFiniteNets_isGLB d (supportRadius d hK hKnet) hA hAnet
    (fun x _ y _ => supportRadius_le_add_dist d hK hKnet x y)

theorem exists_approximateChebyshevCenter (d : DistanceData C X) {K A : Set X}
    (hK : K.Nonempty) (hKnet : HasFiniteDistanceNets d K) (hA : A.Nonempty)
    (hAnet : HasFiniteDistanceNets d A) {ε : Q} (hε : 0 < ε) :
    ∃ x ∈ A, supportRadius d hK hKnet x ≤ chebyshevOptimalRadius d hK hKnet hA hAnet + ofBase ε :=
  exists_le_cutInfOnFiniteNets_add d (supportRadius d hK hKnet) hA hAnet
    (fun x _ y _ => supportRadius_le_add_dist d hK hKnet x y) hε

private theorem cut_le_of_positive_tolerances {a b : C}
    (h : ∀ δ > (0 : Q), a ≤ b + ofBase δ) : a ≤ b := by
  intro q hq
  obtain ⟨r, hqr, hr⟩ := a.rounded hq
  obtain ⟨δ, hδ, hδq⟩ := exists_between (sub_pos.mpr hqr)
  have hlow : ∃ v w : Q, b.lower v ∧ w < δ ∧ r < v + w := h δ hδ r hr
  obtain ⟨v, w, hv, hw, hr'⟩ := hlow
  have hq' : q + δ < r := (lt_sub_iff_add_lt').mp hδq
  have hr'' : r < v + δ := hr'.trans (add_lt_add_right hw v)
  exact b.downward
    (IsOrderedCancelAddMonoid.le_of_add_le_add_right δ q v (hq'.trans hr'').le) hv

/-- An approximate minimizer for a finite support net is an approximate
Chebyshev center for the full support. The error is at most the sum of
the net radius and the optimization tolerance. -/
theorem approximateChebyshevCenter_of_finiteSupportNet (d : DistanceData C X) {K A : Set X}
    (hK : K.Nonempty) (hKnet : HasFiniteDistanceNets d K) (hA : A.Nonempty)
    (hAnet : HasFiniteDistanceNets d A) {N : List X} (hN : ∀ y ∈ N, y ∈ K) {ε η : Q}
    (hcover : ∀ y ∈ K, ∃ z ∈ N, d.dist y z ≤ ofBase ε) {x : X}
    (hmin : ∀ y ∈ A, finiteCutSupportRadius d N x ≤ finiteCutSupportRadius d N y + ofBase η) :
    supportRadius d hK hKnet x ≤ chebyshevOptimalRadius d hK hKnet hA hAnet + ofBase (ε + η) := by
  let R := supportRadius d hK hKnet
  let m := chebyshevOptimalRadius d hK hKnet hA hAnet
  apply cut_le_of_positive_tolerances
  intro δ hδ
  obtain ⟨z, hz, hzapprox⟩ := exists_approximateChebyshevCenter d hK hKnet hA hAnet hδ
  calc
    R x ≤ finiteCutSupportRadius d N x + ofBase ε :=
      (finiteNet_supportRadius_bounds d hK hKnet hN hcover x).2
    _ ≤ (finiteCutSupportRadius d N z + ofBase η) + ofBase ε :=
      BracketedReal.add_le_add (hmin z hz) (BracketedReal.le_refl _)
    _ ≤ (R z + ofBase η) + ofBase ε :=
      BracketedReal.add_le_add
        (BracketedReal.add_le_add (finiteNet_supportRadius_bounds d hK hKnet hN hcover z).1
          (BracketedReal.le_refl _)) (BracketedReal.le_refl _)
    _ ≤ ((m + ofBase δ) + ofBase η) + ofBase ε :=
      BracketedReal.add_le_add (BracketedReal.add_le_add hzapprox (BracketedReal.le_refl _))
        (BracketedReal.le_refl _)
    _ = _ := by rw [ofBase_add ε η]; abel

end PhiMeans.ChoiceFree
