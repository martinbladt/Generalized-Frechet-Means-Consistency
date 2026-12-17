module

public import PHI1ACFree.Native.ChoiceFreeUniformIntegral
public import PHI1ACFree.Native.ChoiceFreeSummableBounds
public import PHI1ACFree.Native.ChoiceFreeCutPowerRigidity
public import PHI1Paper.Native.ChoiceFreeCutScaleBalance
@[expose] public section

/-! # Quantitative capture of minimizing shooting velocities

Finite rationally enclosed samples give an explicit approximate-minimizing
sequence and a located infimum. A positive lower bound on the infimum of
the shooting residual plus the neighborhood penalty forces all nearby
minimizing shots into the prescribed balls. Compact attainment is one way
to obtain such a bound.
-/

namespace PhiMeans.ChoiceFree

open Set BracketedReal

local notation "C" => CutReal
local notation "Q" => ConstructiveRational

private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left {a _ _} h := by
    have h' := IsOrderedAddMonoid.add_le_add_right _ _ h (-a)
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using h'

variable {V X : Type*}

/-- Sequential convergence in an actual cut-valued metric. -/
def CutMetricConvergesTo (d : DistanceData C V) (x : ℕ → V) (p : V) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, d.dist (x n) p ≤ ofBase ε

/-- A supplied subsequence compactness property for the bounded family. -/
def CutSequentiallyCompact (d : DistanceData C V) (K : Set V) : Prop :=
  ∀ x : ℕ → V, (∀ n, x n ∈ K) →
    ∃ p ∈ K, ∃ s : ℕ → ℕ, StrictMono s ∧ CutMetricConvergesTo d (x ∘ s) p

/-- One-sided uniform variation bound for a scalar cut objective. Reversing
the two arguments gives the other side. -/
def CutUniformScalarModulus (d : DistanceData C V) (K : Set V) (f : V → C) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ δ : Q, 0 < δ ∧
    ∀ x ∈ K, ∀ y ∈ K, d.dist x y ≤ ofBase δ → f x ≤ f y + ofBase ε

/-- Finite nets with rational lower enclosures for the objective at their
points and one reciprocal of oscillation on each net scale. The lists
and rational enclosures are data indexed by the requested accuracy. -/
structure CutObjectiveNets (d : DistanceData C V) (K : Set V) (f : V → C) where
  head : ℕ → V × Q
  tail : ℕ → List (V × Q)
  mesh : ℕ → Q
  mem_family : ∀ n z, z ∈ head n :: tail n → z.1 ∈ K
  cover : ∀ n x, x ∈ K → ∃ z ∈ head n :: tail n, d.dist x z.1 ≤ ofBase (mesh n)
  enclosure : ∀ n z, z ∈ head n :: tail n →
    ofBase z.2 ≤ f z.1 ∧ f z.1 ≤ ofBase (z.2 + natReciprocal n)
  oscillation : ∀ n x, x ∈ K → ∀ y, y ∈ K →
    d.dist x y ≤ ofBase (mesh n) → f x ≤ f y + ofBase (natReciprocal n)

private def leastEnclosure (first : V × Q) : List (V × Q) → V × Q
  | [] => first
  | next :: rest =>
    let z := leastEnclosure next rest
    if first.2 ≤ z.2 then first else z

private theorem leastEnclosure_spec (first : V × Q) (rest : List (V × Q)) :
    leastEnclosure first rest ∈ first :: rest ∧
      ∀ z ∈ first :: rest, (leastEnclosure first rest).2 ≤ z.2 := by
  induction rest generalizing first with
  | nil =>
    refine ⟨List.mem_cons_self, fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact le_rfl
    · exact False.elim (List.not_mem_nil hz)
  | cons next rest ih =>
    obtain ⟨hm, hle⟩ := ih next
    by_cases h : first.2 ≤ (leastEnclosure next rest).2
    · rw [leastEnclosure, if_pos h]
      refine ⟨List.mem_cons_self, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact le_rfl
      · exact h.trans (hle z hz)
    · rw [leastEnclosure, if_neg h]
      refine ⟨List.mem_cons_of_mem _ hm, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact le_of_not_ge h
      · exact hle z hz

namespace CutObjectiveNets

variable {d : DistanceData C V} {K : Set V} {f : V → C} (N : CutObjectiveNets d K f)

/-- The explicitly selected approximate minimizer at each net scale. -/
def candidate (n : ℕ) : V := (leastEnclosure (N.head n) (N.tail n)).1

theorem candidate_mem (n : ℕ) : N.candidate n ∈ K :=
  N.mem_family n _ (leastEnclosure_spec (N.head n) (N.tail n)).1

theorem candidate_le (n : ℕ) (x : V) (hx : x ∈ K) :
    f (N.candidate n) ≤ f x + ofBase ((2 : Q) * natReciprocal n) := by
  obtain ⟨z, hz, hdist⟩ := N.cover n x hx
  let y := leastEnclosure (N.head n) (N.tail n)
  have hy := (leastEnclosure_spec (N.head n) (N.tail n)).1
  have hmin := (leastEnclosure_spec (N.head n) (N.tail n)).2 z hz
  calc
    _ ≤ ofBase (y.2 + natReciprocal n) := (N.enclosure n y hy).2
    _ = ofBase y.2 + ofBase (natReciprocal n) := ofBase_add _ _
    _ ≤ ofBase z.2 + ofBase (natReciprocal n) :=
      BracketedReal.add_le_add (ofBase_le_iff.mpr hmin) (BracketedReal.le_refl _)
    _ ≤ f z.1 + ofBase (natReciprocal n) :=
      BracketedReal.add_le_add (N.enclosure n z hz).1 (BracketedReal.le_refl _)
    _ ≤ f x + ofBase (natReciprocal n) + ofBase (natReciprocal n) :=
      BracketedReal.add_le_add
        (N.oscillation n z.1 (N.mem_family n z hz) x hx ((d.symmetric _ _).trans_le hdist))
        (BracketedReal.le_refl _)
    _ = _ := by rw [_root_.add_assoc, ← ofBase_add, two_mul]

theorem isCutCauchy_candidate_values : IsCutCauchy (fun n => f (N.candidate n)) := by
  intro ε hε
  obtain ⟨M, hM⟩ := exists_mul_natReciprocal_lt 2 hε
  exact ⟨M, fun m hm n _ => (N.candidate_le m (N.candidate n) (N.candidate_mem n)).trans
    (BracketedReal.add_le_add (BracketedReal.le_refl _) (ofBase_le_iff.mpr (hM m hm).le))⟩

/-- The located infimum computed from the values of the explicit samples. -/
def infimum : C :=
  limitOfCutCauchy _ N.isCutCauchy_candidate_values

theorem candidate_values_converge :
    CutConvergesTo (fun n => f (N.candidate n)) N.infimum :=
  limitOfCutCauchy_converges N.isCutCauchy_candidate_values

theorem infimum_le (x : V) (hx : x ∈ K) : N.infimum ≤ f x := by
  apply le_of_forall_le_add_ofBase
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := UniformSimpleApproximation.exists_rational_half hε
  obtain ⟨L, hL⟩ := N.candidate_values_converge η hη
  obtain ⟨M, hM⟩ := exists_mul_natReciprocal_lt 2 hη
  let n := max L M
  calc
    N.infimum ≤ f (N.candidate n) + ofBase η := (hL n (le_max_left _ _)).2
    _ ≤ (f x + ofBase ((2 : Q) * natReciprocal n)) + ofBase η :=
      BracketedReal.add_le_add (N.candidate_le n x hx) (BracketedReal.le_refl _)
    _ ≤ (f x + ofBase η) + ofBase η := BracketedReal.add_le_add
      (BracketedReal.add_le_add (BracketedReal.le_refl _)
        (ofBase_le_iff.mpr (hM n (le_max_right _ _)).le)) (BracketedReal.le_refl _)
    _ = _ := by rw [_root_.add_assoc, ← ofBase_add, hηε]

theorem le_infimum {a : C} (ha : ∀ x ∈ K, a ≤ f x) : a ≤ N.infimum := by
  apply le_of_forall_le_add_ofBase
  intro ε hε
  obtain ⟨L, hL⟩ := N.candidate_values_converge ε hε
  exact (ha _ (N.candidate_mem L)).trans ((hL L (Nat.le_refl L)).1)

theorem isGLB_infimum : IsGLB (f '' K) N.infimum := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact N.infimum_le x hx
  · intro a ha
    exact N.le_infimum fun x hx => ha ⟨x, hx, rfl⟩

end CutObjectiveNets

private theorem cutNeg_le_cutNeg {a b : C} (h : a ≤ b) : -b ≤ -a := by
  have h' := BracketedReal.add_le_add (BracketedReal.le_refl (-b))
    (BracketedReal.add_le_add h (BracketedReal.le_refl (-a)))
  simpa only [add_neg_cancel, _root_.add_zero, ← _root_.add_assoc, neg_add_cancel,
    _root_.zero_add] using h'

theorem cutInfimum_brackets {K : Set V} {f : V → C}
    (happrox : ∀ ε : Q, 0 < ε → ∃ z ∈ K, ∀ x ∈ K, f z ≤ f x + ofBase ε) :
    ∀ ε : Q, 0 < ε → ∃ (l u : Q) (z : C), (∃ x ∈ K, z = -f x) ∧ z.lower l ∧
      (∀ y : C, (∃ x ∈ K, y = -f x) → ¬ y.lower u) ∧ u - l < ε := by
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := UniformSimpleApproximation.exists_rational_half hε
  obtain ⟨z, hz, hap⟩ := happrox η hη
  obtain ⟨l, u, hl, hu, hg⟩ := (-f z).bracket hη
  refine ⟨l, u + η, -f z, ⟨z, hz, rfl⟩, hl, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have h := cutNeg_le_cutNeg (hap x hx)
    rw [_root_.neg_add, _root_.add_comm (-f x)] at h
    have h' := BracketedReal.add_le_add (BracketedReal.le_refl (ofBase η)) h
    rw [← _root_.add_assoc, add_neg_cancel, _root_.zero_add] at h'
    have hup : -f x ≤ ofBase (u + η) := h'.trans (by
      rw [ofBase_add, _root_.add_comm (ofBase u)]
      exact BracketedReal.add_le_add (BracketedReal.le_refl _) (le_ofBase_of_not_lower hu))
    intro hlow
    exact lt_irrefl _ (hup (u + η) hlow)
  · calc
      u + η - l = (u - l) + η := by abel
      _ < η + η := add_lt_add_left hg η
      _ = ε := hηε

/-- A located infimum from scale-wise existence of approximate minimizers.
Each accuracy is handled inside a proposition. No sequence of choices of
sample points or rational enclosures is needed to define the cut. -/
def cutInfimumOfApproximateMinima {K : Set V} {f : V → C}
    (happrox : ∀ ε : Q, 0 < ε → ∃ z ∈ K, ∀ x ∈ K, f z ≤ f x + ofBase ε) : C :=
  -supOfBrackets (fun y => ∃ x ∈ K, y = -f x) (cutInfimum_brackets happrox)

theorem isGLB_cutInfimumOfApproximateMinima {K : Set V} {f : V → C}
    (happrox : ∀ ε : Q, 0 < ε → ∃ z ∈ K, ∀ x ∈ K, f z ≤ f x + ofBase ε) :
    IsGLB (f '' K) (cutInfimumOfApproximateMinima happrox) := by
  obtain ⟨hbelow, hleast⟩ := supOfBrackets_isLeastUpperBound (cutInfimum_brackets happrox)
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    have h := cutNeg_le_cutNeg (hbelow (-f x) ⟨x, hx, rfl⟩)
    rw [neg_neg] at h
    exact h
  · intro a ha
    have h := hleast (-a) (by
      rintro _ ⟨x, hx, rfl⟩
      exact cutNeg_le_cutNeg (ha ⟨x, hx, rfl⟩))
    have h' := cutNeg_le_cutNeg h
    rw [neg_neg] at h'
    exact h'

/-- Every accuracy used to define the located infimum is also witnessed
by an objective value within that accuracy of the infimum. -/
theorem exists_le_add_cutInfimumOfApproximateMinima {K : Set V} {f : V → C}
    (happrox : ∀ ε : Q, 0 < ε → ∃ z ∈ K, ∀ x ∈ K, f z ≤ f x + ofBase ε)
    {ε : Q} (hε : 0 < ε) :
    ∃ z ∈ K, f z ≤ cutInfimumOfApproximateMinima happrox + ofBase ε := by
  obtain ⟨z, hz, hmin⟩ := happrox ε hε
  have hlower : f z - ofBase ε ≤ cutInfimumOfApproximateMinima happrox := by
    apply (isGLB_cutInfimumOfApproximateMinima happrox).2
    rintro _ ⟨x, hx, rfl⟩
    have h := BracketedReal.add_le_add (hmin x hx) (BracketedReal.le_refl (-ofBase ε))
    rw [← sub_eq_add_neg, ← sub_eq_add_neg, add_sub_cancel_right] at h
    exact h
  exact ⟨z, hz, (sub_add_cancel _ _).symm.trans_le
    (BracketedReal.add_le_add hlower (BracketedReal.le_refl _))⟩

namespace CutObjectiveNets

variable {d : DistanceData C V} {K : Set V} {f : V → C} (N : CutObjectiveNets d K f)

/-- Attainment from a supplied minimizing sequence and sequential
compactness. No countable choice is used to find the sequence. -/
theorem exists_minimum_of_approximate_sequence (d : DistanceData C V) {K : Set V} {f : V → C}
    (hK : CutSequentiallyCompact d K) (hmod : CutUniformScalarModulus d K f)
    (u : ℕ → V) (hu : ∀ n, u n ∈ K)
    (hmin : ∀ ε : Q, 0 < ε → ∃ M : ℕ, ∀ n ≥ M, ∀ x ∈ K, f (u n) ≤ f x + ofBase ε) :
    ∃ p ∈ K, ∀ x ∈ K, f p ≤ f x := by
  obtain ⟨p, hp, s, hs, hconv⟩ := hK u hu
  refine ⟨p, hp, fun x hx => le_of_forall_le_add_ofBase fun ε hε => ?_⟩
  have hsn (n : ℕ) : n ≤ s n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (hs (Nat.lt_succ_self n)))
  obtain ⟨η, hη, hηε⟩ := UniformSimpleApproximation.exists_rational_half hε
  obtain ⟨δ, hδ, hmodδ⟩ := hmod η hη
  obtain ⟨M, hM⟩ := hmin η hη
  obtain ⟨N, hN⟩ := hconv δ hδ
  let n := max M N
  have hclose : d.dist p (u (s n)) ≤ ofBase δ :=
    (d.symmetric _ _).trans_le (hN n (le_max_right _ _))
  calc
    f p ≤ f (u (s n)) + ofBase η := hmodδ p hp (u (s n)) (hu _) hclose
    _ ≤ f x + ofBase η + ofBase η :=
      BracketedReal.add_le_add (hM (s n) ((le_max_left _ _).trans (hsn n)) x hx) (BracketedReal.le_refl _)
    _ = f x + ofBase ε := by rw [_root_.add_assoc, ← ofBase_add, hηε]

include N in
/-- Compact attainment from explicit rationally enclosed finite samples. -/
theorem exists_minimum (hK : CutSequentiallyCompact d K) (hmod : CutUniformScalarModulus d K f) :
    ∃ p ∈ K, ∀ x ∈ K, f p ≤ f x := by
  apply exists_minimum_of_approximate_sequence d hK hmod N.candidate N.candidate_mem
  intro ε hε
  obtain ⟨M, hM⟩ := exists_mul_natReciprocal_lt 2 hε
  exact ⟨M, fun n hn x hx => (N.candidate_le n x hx).trans
    (BracketedReal.add_le_add (BracketedReal.le_refl _) (ofBase_le_iff.mpr (hM n hn).le))⟩

end CutObjectiveNets

/-- Endpoint mismatch and the mismatch between the shooting speed and
the true distance from the base to the reference endpoint. -/
def cutShootingResidual (d : DistanceData C X) (p q : X)
    (endpoint : V → X) (speed : V → C) (v : V) : C :=
  d.dist (endpoint v) q + cutAbs (speed v - d.dist p q)

theorem cutShootingResidual_nonnegative (d : DistanceData C X) (p q : X)
    (endpoint : V → X) (speed : V → C) (v : V) : 0 ≤ cutShootingResidual d p q endpoint speed v :=
  BracketedReal.add_nonneg (d.nonnegative _ _) (cutAbs_nonneg _)

theorem endpoint_distance_le_cutShootingResidual (d : DistanceData C X) (p q : X)
    (endpoint : V → X) (speed : V → C) (v : V) :
    d.dist (endpoint v) q ≤ cutShootingResidual d p q endpoint speed v := by
  unfold cutShootingResidual
  conv_lhs => rw [← _root_.add_zero (d.dist (endpoint v) q)]
  exact BracketedReal.add_le_add (BracketedReal.le_refl _) (cutAbs_nonneg _)

theorem speed_distance_le_cutShootingResidual (d : DistanceData C X) (p q : X)
    (endpoint : V → X) (speed : V → C) (v : V) :
    cutDistanceData.dist (speed v) (d.dist p q) ≤ cutShootingResidual d p q endpoint speed v := by
  change cutAbs (speed v - d.dist p q) ≤
    d.dist (endpoint v) q + cutAbs (speed v - d.dist p q)
  conv_lhs => rw [← _root_.zero_add (cutAbs (speed v - d.dist p q))]
  exact BracketedReal.add_le_add (d.nonnegative _ _) (BracketedReal.le_refl _)

/-- Changing the candidate target changes the shooting residual by at most
twice the displacement, even for an approximate shot. -/
theorem cutShootingResidual_le_change_target (d : DistanceData C X) (p q y : X)
    (endpoint : V → X) (speed : V → C) (v : V) :
    cutShootingResidual d p q endpoint speed v ≤ cutShootingResidual d p y endpoint speed v +
      (d.dist y q + d.dist y q) := by
  have h₁ := d.triangle p q y
  rw [d.symmetric q y] at h₁
  have hd := (cutDistanceData_dist_le_iff (d.nonnegative y q)).mpr ⟨h₁, d.triangle p y q⟩
  change d.dist (endpoint v) q + cutDistanceData.dist (speed v) (d.dist p q) ≤ _
  calc
    _ ≤ (d.dist (endpoint v) y + d.dist y q) +
        (cutDistanceData.dist (speed v) (d.dist p y) + cutDistanceData.dist (d.dist p y) (d.dist p q)) :=
      BracketedReal.add_le_add (d.triangle _ _ _) (cutDistanceData.triangle _ _ _)
    _ ≤ (d.dist (endpoint v) y + d.dist y q) +
        (cutDistanceData.dist (speed v) (d.dist p y) + d.dist y q) :=
      BracketedReal.add_le_add (BracketedReal.le_refl _) (BracketedReal.add_le_add (BracketedReal.le_refl _) hd)
    _ = _ := by
      change _ = (d.dist (endpoint v) y + cutDistanceData.dist (speed v) (d.dist p y)) + _
      abel

/-- A minimizing shot to a nearby endpoint has residual at most twice
the displacement of that endpoint. -/
theorem cutShootingResidual_le_of_minimizing (d : DistanceData C X) (p q : X)
    (endpoint : V → X) (speed : V → C) {y : X} {v : V}
    (hy : endpoint v = y) (hs : speed v = d.dist p y) :
    cutShootingResidual d p q endpoint speed v ≤ d.dist y q + d.dist y q := by
  unfold cutShootingResidual
  rw [hy, hs]
  apply BracketedReal.add_le_add (BracketedReal.le_refl _)
  have h₁ := d.triangle p q y
  rw [d.symmetric q y] at h₁
  have h₂ := d.triangle p y q
  exact ((cutDistanceData_dist_le_iff (d.nonnegative y q)).mpr ⟨h₁, h₂⟩ :
    cutDistanceData.dist (d.dist p y) (d.dist p q) ≤ d.dist y q)


/-- Exact vanishing means precisely that the shot realizes the reference
endpoint at its actual minimizing distance. -/
theorem cutShootingResidual_zero_iff (d : DistanceData C X) (p q : X)
    (endpoint : V → X) (speed : V → C) (v : V) :
    cutShootingResidual d p q endpoint speed v = 0 ↔
      endpoint v = q ∧ speed v = d.dist p q := by
  constructor
  · intro h
    let a := d.dist (endpoint v) q
    let b := cutAbs (speed v - d.dist p q)
    have ha : 0 ≤ a := d.nonnegative _ _
    have hb : 0 ≤ b := cutAbs_nonneg _
    have h₁ : a ≤ a + b := by
      conv_lhs => rw [← _root_.add_zero a]
      exact BracketedReal.add_le_add (BracketedReal.le_refl _) hb
    have h₂ : b ≤ a + b := by
      conv_lhs => rw [← _root_.zero_add b]
      exact BracketedReal.add_le_add ha (BracketedReal.le_refl _)
    change a + b = 0 at h
    exact ⟨(d.eq_zero_iff _ _).mp (BracketedReal.le_antisymm (h₁.trans_eq h) ha),
      sub_eq_zero.mp ((cutAbs_eq_zero_iff _).mp (BracketedReal.le_antisymm (h₂.trans_eq h) hb))⟩
  · rintro ⟨h₁, h₂⟩
    rw [cutShootingResidual, h₁, h₂, (d.eq_zero_iff q q).mpr rfl, sub_self,
      (cutAbs_eq_zero_iff _).mpr rfl, _root_.add_zero]

/-- Joint variation of the endpoint and speed controls the residual. -/
theorem cutShootingResidual_le_add (d : DistanceData C X) (p q : X)
    (endpoint : V → X) (speed : V → C) (u v : V) :
    cutShootingResidual d p q endpoint speed u ≤ cutShootingResidual d p q endpoint speed v +
      (d.dist (endpoint u) (endpoint v) + cutDistanceData.dist (speed u) (speed v)) := by
  have h := d.triangle (endpoint u) (endpoint v) q
  have hspeed : cutAbs (speed u - d.dist p q) ≤
      cutAbs (speed u - speed v) + cutAbs (speed v - d.dist p q) := by
    rw [show speed u - d.dist p q = (speed u - speed v) + (speed v - d.dist p q) by abel]
    exact cutAbs_add_le _ _
  unfold cutShootingResidual
  exact (BracketedReal.add_le_add h hspeed).trans_eq (by
    change _ = _ + (d.dist (endpoint u) (endpoint v) + cutAbs (speed u - speed v))
    abel)

/-- A finite collection of balls, with a witnessed strict inclusion in a
ball expressed by a positive lower bound on its margin. -/
def HasWitnessedCapture (d : DistanceData C V) (balls : List (V × Q)) (v : V) : Prop :=
  ∃ z ∈ balls, HasPositiveLowerBound (ofBase z.2 - d.dist v z.1)

/-- The sum of positive parts of the ball margins. -/
def cutCaptureBump (d : DistanceData C V) (balls : List (V × Q)) (v : V) : C :=
  (balls.map fun z => posPart (ofBase z.2 - d.dist v z.1)).sum

theorem cutCaptureBump_nonnegative (d : DistanceData C V) (balls : List (V × Q)) (v : V) :
    0 ≤ cutCaptureBump d balls v := by
  induction balls with
  | nil => exact BracketedReal.le_refl _
  | cons z zs ih =>
    exact BracketedReal.add_nonneg (posPart_nonneg (ofBase z.2 - d.dist v z.1)) ih

private theorem posPart_positive_iff (x : C) :
    HasPositiveLowerBound (posPart x) ↔ HasPositiveLowerBound x := by
  constructor
  · rintro ⟨q, hq, hl⟩
    exact ⟨q, hq, (posPart_lower x q).mp hl |>.resolve_right (not_lt_of_ge hq.le)⟩
  · exact fun h => h.mono (le_posPart x)

theorem cutCaptureBump_positive_iff (d : DistanceData C V) (balls : List (V × Q)) (v : V) :
    HasPositiveLowerBound (cutCaptureBump d balls v) ↔ HasWitnessedCapture d balls v := by
  induction balls with
  | nil =>
    constructor
    · rintro ⟨q, hq, hl⟩
      exact False.elim (not_lt_of_ge hq.le (show q < 0 from hl))
    · rintro ⟨_, hmem, _⟩
      exact False.elim (List.not_mem_nil hmem)
  | cons z zs ih =>
    constructor
    · intro h
      change HasPositiveLowerBound (posPart (ofBase z.2 - d.dist v z.1) + cutCaptureBump d zs v) at h
      rcases h.add_cases with hz | hzs
      · exact ⟨z, List.mem_cons_self, (posPart_positive_iff _).mp hz⟩
      · obtain ⟨y, hy, hp⟩ := ih.mp hzs
        exact ⟨y, List.mem_cons_of_mem _ hy, hp⟩
    · rintro ⟨y, hy, hp⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · apply ((posPart_positive_iff _).mpr hp).mono
        change _ ≤ posPart (ofBase y.2 - d.dist v y.1) + cutCaptureBump d zs v
        conv_lhs => rw [← _root_.add_zero (posPart (ofBase y.2 - d.dist v y.1))]
        exact BracketedReal.add_le_add (BracketedReal.le_refl _) (cutCaptureBump_nonnegative d zs v)
      · apply (ih.mpr ⟨y, hy, hp⟩).mono
        change _ ≤ posPart (ofBase z.2 - d.dist v z.1) + cutCaptureBump d zs v
        conv_lhs => rw [← _root_.zero_add (cutCaptureBump d zs v)]
        exact BracketedReal.add_le_add (posPart_nonneg _) (BracketedReal.le_refl _)


/-- A captured shot belongs to a closed ball of the displayed family. -/
theorem HasWitnessedCapture.mem_closed_ball {d : DistanceData C V}
    {balls : List (V × Q)} {v : V} (h : HasWitnessedCapture d balls v) :
    ∃ z ∈ balls, d.dist v z.1 ≤ ofBase z.2 := by
  obtain ⟨z, hz, hp⟩ := h
  refine ⟨z, hz, ?_⟩
  calc
    d.dist v z.1 = 0 + d.dist v z.1 := (_root_.zero_add _).symm
    _ ≤ (ofBase z.2 - d.dist v z.1) + d.dist v z.1 :=
      BracketedReal.add_le_add hp.nonneg (BracketedReal.le_refl _)
    _ = _ := sub_add_cancel _ _

private theorem captureMargin_le_add (d : DistanceData C V) (z : V × Q) (u v : V) :
    posPart (ofBase z.2 - d.dist u z.1) ≤ posPart (ofBase z.2 - d.dist v z.1) + d.dist u v := by
  apply posPart_le_iff.mpr
  refine ⟨?_, BracketedReal.add_nonneg (posPart_nonneg _) (d.nonnegative _ _)⟩
  let c := ofBase z.2 - d.dist u z.1 - d.dist v z.1
  have h := d.triangle v u z.1
  rw [d.symmetric v u] at h
  calc
    ofBase z.2 - d.dist u z.1 = d.dist v z.1 + c := by unfold c; abel
    _ ≤ (d.dist u v + d.dist u z.1) + c := BracketedReal.add_le_add h (BracketedReal.le_refl _)
    _ = (ofBase z.2 - d.dist v z.1) + d.dist u v := by unfold c; abel
    _ ≤ _ := BracketedReal.add_le_add (le_posPart _) (BracketedReal.le_refl _)

/-- The finite neighborhood penalty has Lipschitz bound equal to the
number of balls. -/
theorem cutCaptureBump_le_add (d : DistanceData C V) (balls : List (V × Q)) (u v : V) :
    cutCaptureBump d balls u ≤ cutCaptureBump d balls v + (balls.length : C) * d.dist u v := by
  induction balls with
  | nil =>
    change (0 : C) ≤ 0 + 0 * d.dist u v
    rw [zero_mul, _root_.add_zero]
  | cons z zs ih =>
    change posPart (ofBase z.2 - d.dist u z.1) + cutCaptureBump d zs u ≤
      (posPart (ofBase z.2 - d.dist v z.1) + cutCaptureBump d zs v) +
        ((zs.length + 1 : ℕ) : C) * d.dist u v
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (BracketedReal.add_le_add (captureMargin_le_add d z u v) ih).trans_eq (by abel)

/-- The combined shooting residual and neighborhood penalty. -/
def cutCapturedShootingObjective (dV : DistanceData C V) (d : DistanceData C X) (p q : X)
    (endpoint : V → X) (speed : V → C) (balls : List (V × Q)) (v : V) : C :=
  cutShootingResidual d p q endpoint speed v + cutCaptureBump dV balls v


/-- Uniform continuity from a shooting domain to an actual cut metric,
expressed by rational moduli. -/
def CutUniformMetricModulus (dV : DistanceData C V) (d : DistanceData C X) (K : Set V)
    (endpoint : V → X) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ δ : Q, 0 < δ ∧
    ∀ x ∈ K, ∀ y ∈ K, dV.dist x y ≤ ofBase δ → d.dist (endpoint x) (endpoint y) ≤ ofBase ε

/-- Only the endpoint and speed moduli need to be supplied. The residual
and the neighborhood penalty inherit a uniform modulus. -/
theorem cutCapturedShootingObjective_hasUniformModulus
    (dV : DistanceData C V) (d : DistanceData C X) (p q : X)
    (endpoint : V → X) (speed : V → C) (balls : List (V × Q)) {K : Set V}
    (hEndpoint : CutUniformMetricModulus dV d K endpoint)
    (hSpeed : CutUniformMetricModulus dV cutDistanceData K speed) :
    CutUniformScalarModulus dV K (cutCapturedShootingObjective dV d p q endpoint speed balls) := by
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := UniformSimpleApproximation.exists_rational_half hε
  obtain ⟨σ, hσ, hση⟩ := UniformSimpleApproximation.exists_rational_half hη
  obtain ⟨δ₁, hδ₁, hE⟩ := hEndpoint σ hσ
  obtain ⟨δ₂, hδ₂, hS⟩ := hSpeed σ hσ
  let k := (balls.length : C)
  have hk : 0 ≤ k := by
    have h : ∀ m : ℕ, (0 : C) ≤ (m : C) := by
      intro m
      induction m with
      | zero => exact BracketedReal.le_refl _
      | succ m ih =>
        rw [Nat.cast_succ]
        exact BracketedReal.add_nonneg ih (ofBase_le_iff.mpr (by decide : (0 : Q) ≤ 1))
    exact h _
  obtain ⟨δ₃, hδ₃, hB⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance k hη
  let δ := min δ₁ (min δ₂ δ₃)
  refine ⟨δ, lt_min hδ₁ (lt_min hδ₂ hδ₃), fun u hu v hv huv => ?_⟩
  have h₁ : dV.dist u v ≤ ofBase δ₁ := huv.trans (ofBase_le_iff.mpr (min_le_left _ _))
  have h₂ : dV.dist u v ≤ ofBase δ₂ := huv.trans
    (ofBase_le_iff.mpr ((min_le_right _ _).trans (min_le_left _ _)))
  have h₃ : dV.dist u v ≤ ofBase δ₃ := huv.trans
    (ofBase_le_iff.mpr ((min_le_right _ _).trans (min_le_right _ _)))
  have hboundRes : cutShootingResidual d p q endpoint speed u ≤
      cutShootingResidual d p q endpoint speed v + ofBase η := by
    apply (cutShootingResidual_le_add d p q endpoint speed u v).trans
    rw [← hση, ofBase_add]
    exact BracketedReal.add_le_add (BracketedReal.le_refl _)
      (BracketedReal.add_le_add (hE u hu v hv h₁) (hS u hu v hv h₂))
  have hboundB : cutCaptureBump dV balls u ≤ cutCaptureBump dV balls v + ofBase η :=
    (cutCaptureBump_le_add dV balls u v).trans (BracketedReal.add_le_add (BracketedReal.le_refl _)
      ((cut_mul_le_mul_left h₃ hk).trans ((cut_mul_le_mul_right (le_cutAbs k)
        (ofBase_le_iff.mpr hδ₃.le)).trans hB)))
  unfold cutCapturedShootingObjective
  refine (BracketedReal.add_le_add hboundRes hboundB).trans_eq ?_
  rw [← hηε, ofBase_add]
  abel


private theorem exists_capture_tolerance_of_objective_floor
    (dV : DistanceData C V) (d : DistanceData C X) (p q : X)
    (endpoint : V → X) (speed : V → C) (balls : List (V × Q)) {K : Set V} {a : C}
    (hfloor : ∀ v ∈ K, a ≤ cutCapturedShootingObjective dV d p q endpoint speed balls v)
    (hpositive : HasPositiveLowerBound a) :
    ∃ η : Q, 0 < η ∧ ∀ v ∈ K, cutShootingResidual d p q endpoint speed v ≤ ofBase η →
      HasWitnessedCapture dV balls v := by
  obtain ⟨δ, hδ, hδw⟩ := hpositive
  obtain ⟨η, hη, hηδ⟩ := UniformSimpleApproximation.exists_rational_half hδ
  refine ⟨η, hη, fun v hv hres => ?_⟩
  have hgap : ofBase η + ofBase η ≤ ofBase η + cutCaptureBump dV balls v := by
    rw [← ofBase_add, hηδ]
    exact ((ofBase_le_of_lower hδw).trans (hfloor v hv)).trans
      (BracketedReal.add_le_add hres (BracketedReal.le_refl _))
  have hb : ofBase η ≤ cutCaptureBump dV balls v := by
    have hh := BracketedReal.add_le_add (BracketedReal.le_refl (-ofBase η)) hgap
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using hh
  exact (cutCaptureBump_positive_iff _ _ _).mp ((ofBase_hasPositiveLowerBound hη).mono hb)

private theorem exists_capture_radius_of_objective_floor
    (dV : DistanceData C V) (d : DistanceData C X) (p q : X)
    (endpoint : V → X) (speed : V → C) (balls : List (V × Q)) {K : Set V} {a : C}
    (hfloor : ∀ v ∈ K, a ≤ cutCapturedShootingObjective dV d p q endpoint speed balls v)
    (hpositive : HasPositiveLowerBound a) :
    ∃ ρ : Q, 0 < ρ ∧ ∀ y : X, d.dist y q ≤ ofBase ρ → ∀ v ∈ K,
      endpoint v = y → speed v = d.dist p y → HasWitnessedCapture dV balls v := by
  obtain ⟨η, hη, hcap⟩ :=
    exists_capture_tolerance_of_objective_floor dV d p q endpoint speed balls hfloor hpositive
  obtain ⟨ρ, hρ, hρη⟩ := UniformSimpleApproximation.exists_rational_half hη
  refine ⟨ρ, hρ, fun y hy v hv he hs => hcap v hv ?_⟩
  apply (cutShootingResidual_le_of_minimizing d p q endpoint speed he hs).trans
  rw [← hρη, ofBase_add]
  exact BracketedReal.add_le_add hy hy


/-- An attained minimum and a pointwise witnessed cover give a positive
capture radius. Every nearby minimizing shot in the shooting family
then lies inside one of the designated balls. -/
theorem exists_capture_radius_of_minimum
    (dV : DistanceData C V) (d : DistanceData C X) (p q : X)
    (endpoint : V → X) (speed : V → C) (balls : List (V × Q)) {K : Set V}
    (hminimum : ∃ w ∈ K, ∀ v ∈ K,
      cutCapturedShootingObjective dV d p q endpoint speed balls w ≤
        cutCapturedShootingObjective dV d p q endpoint speed balls v)
    (hcover : ∀ v ∈ K, HasPositiveLowerBound (cutShootingResidual d p q endpoint speed v) ∨
      HasWitnessedCapture dV balls v) :
    ∃ ρ : Q, 0 < ρ ∧ ∀ y : X, d.dist y q ≤ ofBase ρ → ∀ v ∈ K,
      endpoint v = y → speed v = d.dist p y → HasWitnessedCapture dV balls v := by
  let f := cutCapturedShootingObjective dV d p q endpoint speed balls
  obtain ⟨w, hw, hmin⟩ := hminimum
  have hpositive : HasPositiveLowerBound (f w) := by
    rcases hcover w hw with h | h
    · apply h.mono
      change cutShootingResidual d p q endpoint speed w ≤ _
      conv_lhs => rw [← _root_.add_zero (cutShootingResidual d p q endpoint speed w)]
      exact BracketedReal.add_le_add (BracketedReal.le_refl _) (cutCaptureBump_nonnegative _ _ _)
    · apply ((cutCaptureBump_positive_iff dV balls w).mpr h).mono
      change cutCaptureBump dV balls w ≤ _
      conv_lhs => rw [← _root_.zero_add (cutCaptureBump dV balls w)]
      exact BracketedReal.add_le_add (cutShootingResidual_nonnegative _ _ _ _ _ _) (BracketedReal.le_refl _)
  exact exists_capture_radius_of_objective_floor dV d p q endpoint speed balls hmin hpositive


private theorem nonnegative_eq_zero_of_not_positive {x : C} (h₀ : 0 ≤ x)
    (hn : ¬ HasPositiveLowerBound x) : x = 0 := by
  apply BracketedReal.le_antisymm _ h₀
  intro q hq
  change q < 0
  by_cases h : q < 0
  · exact h
  · obtain ⟨r, hqr, hr⟩ := x.rounded hq
    exact (hn ⟨r, (le_of_not_gt h).trans_lt hqr, hr⟩).elim

/-- A zero of the combined objective is an exact minimizing shot
missed by all the prescribed neighborhoods. -/
theorem cutCapturedShootingObjective_ne_zero_of_exact_cover
    (dV : DistanceData C V) (d : DistanceData C X) (p q : X)
    (endpoint : V → X) (speed : V → C) (balls : List (V × Q)) (w : V)
    (hexact : endpoint w = q → speed w = d.dist p q → HasWitnessedCapture dV balls w) :
    cutCapturedShootingObjective dV d p q endpoint speed balls w ≠ 0 := by
  intro hz
  let R := cutShootingResidual d p q endpoint speed w
  let P := cutCaptureBump dV balls w
  change R + P = 0 at hz
  have hR : 0 ≤ R := cutShootingResidual_nonnegative _ _ _ _ _ _
  have hP : 0 ≤ P := cutCaptureBump_nonnegative _ _ _
  have hres : R ≤ R + P := by
    conv_lhs => rw [← _root_.add_zero R]
    exact BracketedReal.add_le_add (BracketedReal.le_refl _) hP
  obtain ⟨he, hs⟩ := (cutShootingResidual_zero_iff d p q endpoint speed w).mp
    (BracketedReal.le_antisymm (hres.trans_eq hz) hR)
  have hb : P ≤ R + P := by
    conv_lhs => rw [← _root_.zero_add P]
    exact BracketedReal.add_le_add hR (BracketedReal.le_refl _)
  obtain ⟨r, hr, hrl⟩ := ((cutCaptureBump_positive_iff dV balls w).mpr (hexact he hs)).mono
    (hb.trans_eq hz)
  exact (not_lt_of_ge hr.le) hrl

/-- Quantitative capture only uses a positive located infimum. -/
theorem exists_capture_radius_of_positive_infimum
    (dV : DistanceData C V) (d : DistanceData C X) (p q : X)
    (endpoint : V → X) (speed : V → C) (balls : List (V × Q)) {K : Set V} {a : C}
    (ha : IsGLB ((cutCapturedShootingObjective dV d p q endpoint speed balls) '' K) a)
    (hpositive : HasPositiveLowerBound a) :
    ∃ ρ : Q, 0 < ρ ∧ ∀ y : X, d.dist y q ≤ ofBase ρ → ∀ v ∈ K,
      endpoint v = y → speed v = d.dist p y → HasWitnessedCapture dV balls v :=
  exists_capture_radius_of_objective_floor dV d p q endpoint speed balls
    (fun x hx => ha.1 ⟨x, hx, rfl⟩) hpositive

/-- A double-negated zero witness for an infimum of zero suffices
to capture approximate shots with small residual at the reference endpoint. -/
theorem not_not_exists_capture_tolerance_of_zero_witness
    (dV : DistanceData C V) (d : DistanceData C X) (p q : X)
    (endpoint : V → X) (speed : V → C) (balls : List (V × Q)) {K : Set V} {a : C}
    (ha : IsGLB ((cutCapturedShootingObjective dV d p q endpoint speed balls) '' K) a)
    (hzero : a = 0 → ¬¬ (∃ w ∈ K,
      cutCapturedShootingObjective dV d p q endpoint speed balls w = 0))
    (hexact : ∀ v ∈ K, endpoint v = q → speed v = d.dist p q → HasWitnessedCapture dV balls v) :
    ¬¬ (∃ η : Q, 0 < η ∧ ∀ v ∈ K, cutShootingResidual d p q endpoint speed v ≤ ofBase η →
      HasWitnessedCapture dV balls v) := by
  intro hn
  have h₀ : 0 ≤ a := ha.2 (by
    rintro _ ⟨x, _, rfl⟩
    exact BracketedReal.add_nonneg (cutShootingResidual_nonnegative d p q endpoint speed x)
      (cutCaptureBump_nonnegative dV balls x))
  have hnot : ¬ HasPositiveLowerBound a := fun hp =>
    hn (exists_capture_tolerance_of_objective_floor dV d p q endpoint speed balls
      (fun x hx => ha.1 ⟨x, hx, rfl⟩) hp)
  apply hzero (nonnegative_eq_zero_of_not_positive h₀ hnot)
  rintro ⟨w, hw, hfw⟩
  exact cutCapturedShootingObjective_ne_zero_of_exact_cover dV d p q endpoint speed balls w
    (hexact w hw) hfw

/-- For cut-time exclusions, a double-negated zero witness for an
infimum of zero suffices in place of compact minimum attainment. -/
theorem not_not_exists_capture_radius_of_zero_witness
    (dV : DistanceData C V) (d : DistanceData C X) (p q : X)
    (endpoint : V → X) (speed : V → C) (balls : List (V × Q)) {K : Set V} {a : C}
    (ha : IsGLB ((cutCapturedShootingObjective dV d p q endpoint speed balls) '' K) a)
    (hzero : a = 0 → ¬¬ (∃ w ∈ K,
      cutCapturedShootingObjective dV d p q endpoint speed balls w = 0))
    (hexact : ∀ v ∈ K, endpoint v = q → speed v = d.dist p q → HasWitnessedCapture dV balls v) :
    ¬¬ (∃ ρ : Q, 0 < ρ ∧ ∀ y : X, d.dist y q ≤ ofBase ρ → ∀ v ∈ K,
      endpoint v = y → speed v = d.dist p y → HasWitnessedCapture dV balls v) := by
  intro hn
  apply not_not_exists_capture_tolerance_of_zero_witness dV d p q endpoint speed balls ha hzero hexact
  rintro ⟨η, hη, hcap⟩
  apply hn
  obtain ⟨ρ, hρ, hρη⟩ := UniformSimpleApproximation.exists_rational_half hη
  refine ⟨ρ, hρ, fun y hy v hv he hs => hcap v hv ?_⟩
  apply (cutShootingResidual_le_of_minimizing d p q endpoint speed he hs).trans
  rw [← hρη, ofBase_add]
  exact BracketedReal.add_le_add hy hy

/-- If all exact minimizing shots to the reference endpoint are captured,
compact attainment yields double-negated existence of a positive capture
radius. This is enough for consequences that refute the absence of a
local minimizing continuation. -/
theorem not_not_exists_capture_radius_of_exact_cover
    (dV : DistanceData C V) (d : DistanceData C X) (p q : X)
    (endpoint : V → X) (speed : V → C) (balls : List (V × Q)) {K : Set V}
    (hminimum : ∃ w ∈ K, ∀ v ∈ K,
      cutCapturedShootingObjective dV d p q endpoint speed balls w ≤
        cutCapturedShootingObjective dV d p q endpoint speed balls v)
    (hexact : ∀ v ∈ K, endpoint v = q → speed v = d.dist p q → HasWitnessedCapture dV balls v) :
    ¬¬ (∃ ρ : Q, 0 < ρ ∧ ∀ y : X, d.dist y q ≤ ofBase ρ → ∀ v ∈ K,
      endpoint v = y → speed v = d.dist p y → HasWitnessedCapture dV balls v) := by
  intro hn
  obtain ⟨w, hw, hmin⟩ := hminimum
  apply cutCapturedShootingObjective_ne_zero_of_exact_cover dV d p q endpoint speed balls w (hexact w hw)
  apply nonnegative_eq_zero_of_not_positive
  · exact BracketedReal.add_nonneg (cutShootingResidual_nonnegative d p q endpoint speed w)
      (cutCaptureBump_nonnegative dV balls w)
  · exact fun hp => hn (exists_capture_radius_of_objective_floor dV d p q endpoint speed balls hmin hp)

/-- Capture from a sequentially compact shooting family and explicit finite
rational samples of the combined residual and neighborhood objective. -/
theorem exists_capture_radius_of_sequentiallyCompact
    (dV : DistanceData C V) (d : DistanceData C X) (p q : X)
    (endpoint : V → X) (speed : V → C) (balls : List (V × Q)) {K : Set V}
    (hK : CutSequentiallyCompact dV K)
    (N : CutObjectiveNets dV K (cutCapturedShootingObjective dV d p q endpoint speed balls))
    (hmod : CutUniformScalarModulus dV K (cutCapturedShootingObjective dV d p q endpoint speed balls))
    (hcover : ∀ v ∈ K, HasPositiveLowerBound (cutShootingResidual d p q endpoint speed v) ∨
      HasWitnessedCapture dV balls v) :
    ∃ ρ : Q, 0 < ρ ∧ ∀ y : X, d.dist y q ≤ ofBase ρ → ∀ v ∈ K,
      endpoint v = y → speed v = d.dist p y → HasWitnessedCapture dV balls v :=
  exists_capture_radius_of_minimum dV d p q endpoint speed balls (N.exists_minimum hK hmod) hcover

/-- The capture radius applies to every nearby minimizing shot if the
shooting family contains the corresponding bounded speed sublevel. -/
theorem exists_capture_radius_of_bounded_shooting_family
    (dV : DistanceData C V) (d : DistanceData C X) (p q : X)
    (endpoint : V → X) (speed : V → C) (balls : List (V × Q)) {K : Set V}
    (hfamily : ∀ v, speed v ≤ d.dist p q + 1 → v ∈ K)
    (hK : CutSequentiallyCompact dV K)
    (N : CutObjectiveNets dV K (cutCapturedShootingObjective dV d p q endpoint speed balls))
    (hEndpoint : CutUniformMetricModulus dV d K endpoint)
    (hSpeed : CutUniformMetricModulus dV cutDistanceData K speed)
    (hcover : ∀ v ∈ K, HasPositiveLowerBound (cutShootingResidual d p q endpoint speed v) ∨
      HasWitnessedCapture dV balls v) :
    ∃ ρ : Q, 0 < ρ ∧ ∀ y : X, d.dist y q ≤ ofBase ρ → ∀ v,
      endpoint v = y → speed v = d.dist p y → HasWitnessedCapture dV balls v := by
  obtain ⟨ρ, hρ, hcap⟩ := exists_capture_radius_of_sequentiallyCompact dV d p q endpoint speed balls
    hK N (cutCapturedShootingObjective_hasUniformModulus dV d p q endpoint speed balls hEndpoint hSpeed) hcover
  have hone : (0 : Q) < 1 := by decide
  refine ⟨min ρ 1, lt_min hρ hone, fun y hy v he hs => ?_⟩
  have hv : v ∈ K := by
    apply hfamily
    have h := d.triangle p q y
    rw [hs]
    rw [d.symmetric q y] at h
    exact h.trans (BracketedReal.add_le_add (BracketedReal.le_refl _)
      (hy.trans (ofBase_le_iff.mpr (min_le_right _ _))))
  exact hcap y (hy.trans (ofBase_le_iff.mpr (min_le_left _ _))) v hv he hs


end PhiMeans.ChoiceFree
