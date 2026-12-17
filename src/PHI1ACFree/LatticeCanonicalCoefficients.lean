module

public import PHI1ACFree.LatticeUltrametricSource

@[expose] public section

/-! # Canonical source coefficients over native lattice-ordered scalars

The coefficients are actual finite expressions in lattice suprema and ring
operations. Explicit propositional excluded middle is used in proofs, never
to define a global scalar comparison procedure or a coefficient selector.
-/

namespace PHI1ACFree.LatticeSource

open MaskAlgebra ClusterHeights

private instance maskEquality {n : ℕ} : DecidableEq (Mask n) := maskDecidableEq n
private instance memberDecision {n : ℕ} (i : Fin n) (A : Mask n) :
    Decidable (Member i A) := inferInstanceAs (Decidable (bit A i = true))

variable {K : Type*} [CommRing K] [SemilatticeSup K] [IsOrderedRing K]

theorem ultrametric_exists_nonnegative_drops (em : ∀ P : Prop, P ∨ ¬ P)
    {n k : ℕ}
    (F : Fin k → Mask n) (hF : IsHierarchy F) (d : Fin n → Fin n → K)
    (hd : IsUltrametric d) (hcell : ThresholdSupported F d) :
    ∃ w : Fin k → K, (∀ a, 0 ≤ w a) ∧ d = dropPoint F (height d (full n)) w := by
  obtain ⟨Q⟩ := exists_inputBlocks em d
  exact exists_dropPoint_of_heightWitness F hF d (height d (full n))
    (fun a => height d (F a)) (heightWitness_of_ultrametric hd Q F hcell)

theorem zeta_le_pairSum {n : ℕ} {a : Mask n → K} (ha : ValidCoefficients a)
    {A : Mask n} {i j : Fin n} (hi : Member i A) (hj : Member j A) :
    zeta a A ≤ pairSum a i j := by
  apply mask_sum_mono
  intro B
  by_cases hAB : Below A B
  · rw [if_pos hAB, if_pos ⟨member_of_below hAB hi, member_of_below hAB hj⟩]
  · rw [if_neg hAB]
    by_cases hpair : Member i B ∧ Member j B
    · rw [if_pos hpair]; exact ha.nonnegative B
    · rw [if_neg hpair]

theorem pairSum_le_strictZeta (em : ∀ P : Prop, P ∨ ¬ P)
    {n : ℕ} {a : Mask n → K} (ha : ValidCoefficients a)
    {A : Mask n} (hA : a A ≠ 0) {i j : Fin n} (hi : Member i A)
    (hj : ¬ Member j A) : pairSum a i j ≤ strictZeta a A := by
  apply mask_sum_mono
  intro B
  by_cases hpair : Member i B ∧ Member j B
  · rw [if_pos hpair]
    rcases em (a B = 0) with hB | hB
    · rw [hB]
      split <;> exact le_rfl
    · have hAB : Below A B := by
        rcases ha.laminar A B hA hB with hdis | hAB | hBA
        · exact False.elim (hdis i hi hpair.1)
        · exact hAB
        · exact False.elim (hj (member_of_below hBA hpair.2))
      have hne : B ≠ A := fun he => hj (he ▸ hpair.2)
      rw [if_pos ⟨hAB, hne⟩]
  · rw [if_neg hpair]
    by_cases h : Below A B ∧ B ≠ A
    · rw [if_pos h]; exact ha.nonnegative B
    · rw [if_neg h]

/-- Every nonzero nonnegative cluster drop identifies an intrinsic threshold
block of the represented matrix. No ultrametric assumption is needed here. -/
theorem supported_cluster_is_threshold (em : ∀ P : Prop, P ∨ ¬ P)
    {n : ℕ} {a : Mask n → K}
    (ha : ValidCoefficients a) (H : K) (d : Fin n → Fin n → K)
    (hform : d = coefficientPoint H a) (hpos : ∀ i j, 0 ≤ d i j)
    {A : Mask n} (hA : a A ≠ 0) :
    ∃ t i, 0 ≤ t ∧ ThresholdAt d t i A := by
  let t := H - zeta a A
  obtain ⟨i, j, hij, hi, hj⟩ := two_members_of_proper (ha.proper A hA)
  have hentry {u v : Fin n} (huv : u ≠ v) : d u v = H - pairSum a u v := by
    rw [hform]
    exact if_neg huv
  have hinside {u v : Fin n} (huv : u ≠ v)
      (hu : Member u A) (hv : Member v A) : d u v ≤ t := by
    rw [hentry huv]
    exact sub_le_sub_left (zeta_le_pairSum ha hu hv) H
  have ht : 0 ≤ t := (hpos i j).trans (hinside hij hi hj)
  have houtside {v : Fin n} (hv : ¬ Member v A) : ¬ d i v ≤ t := by
    have hiv : i ≠ v := fun he => hv (he ▸ hi)
    have hbound : H - strictZeta a A ≤ d i v := by
      rw [hentry hiv]
      exact sub_le_sub_left (pairSum_le_strictZeta em ha hA hi hv) H
    have he : H - strictZeta a A = t + a A := by
      dsimp only [t]
      rw [zeta_eq_self_add_strict]
      ring
    rw [he] at hbound
    intro hle
    have hh := IsOrderedAddMonoid.add_le_add_right _ _ (hbound.trans hle) (-t)
    have hnonpos : a A ≤ 0 := by
      simpa only [add_assoc, add_comm, add_left_comm, add_neg_cancel, add_zero] using hh
    exact hA (le_antisymm hnonpos (ha.nonnegative A))
  refine ⟨t, i, ht, ?_⟩
  intro v
  constructor
  · intro hv
    by_cases hiv : i = v
    · subst v
      rw [hform]
      change (if i = i then (0 : K) else H - pairSum a i i) ≤ t
      rw [if_pos rfl]
      exact ht
    · exact hinside hiv hi hv
  · intro hv
    by_cases hm : Member v A
    · exact hm
    · exact False.elim (houtside hm hv)

theorem height_zero_or_attained (total : ∀ x y : K, x ≤ y ∨ y ≤ x)
    {n : ℕ} (d : Fin n → Fin n → K) (A : Mask n) :
    height d A = 0 ∨ ∃ i j, Member i A ∧ Member j A ∧ height d A = d i j := by
  rcases supFin_eq_zero_or_attained total
      (fun i => supFin (fun j => if Member i A ∧ Member j A then d i j else 0)) with
      hz | ⟨i, hi⟩
  · exact Or.inl hz
  · rcases supFin_eq_zero_or_attained total
        (fun j => if Member i A ∧ Member j A then d i j else 0) with hz | ⟨j, hj⟩
    · exact Or.inl (hi.trans hz)
    · by_cases hm : Member i A ∧ Member j A
      · exact Or.inr ⟨i, j, hm.1, hm.2, hi.trans (hj.trans (if_pos hm))⟩
      · exact Or.inl (hi.trans (hj.trans (if_neg hm)))

theorem height_attained_distinct (total : ∀ x y : K, x ≤ y ∨ y ≤ x)
    {n : ℕ} {d : Fin n → Fin n → K}
    (hd : IsUltrametric d) {A : Mask n} (hA : 2 ≤ card A) :
    ∃ i j, i ≠ j ∧ Member i A ∧ Member j A ∧ height d A = d i j := by
  have hzero (hz : height d A = 0) :
      ∃ i j, i ≠ j ∧ Member i A ∧ Member j A ∧ height d A = d i j := by
    obtain ⟨i, j, hij, hi, hj⟩ := two_members_of_card hA
    refine ⟨i, j, hij, hi, hj, le_antisymm ?_ (pair_le_height d hi hj)⟩
    rw [hz]
    exact hd.nonnegative i j
  rcases height_zero_or_attained total d A with hz | ⟨i, j, hi, hj, he⟩
  · exact hzero hz
  · by_cases hij : i = j
    · subst j
      exact hzero (he.trans (hd.diagonal i))
    · exact ⟨i, j, hij, hi, hj, he⟩

/-- A diameter-attaining pair detects containment in every threshold cluster. -/
theorem attaining_pair_thresholdAt_iff {n : ℕ} {d : Fin n → Fin n → K}
    (hd : IsUltrametric d) {A : Mask n} {i j : Fin n}
    (hi : Member i A) (hj : Member j A) (he : height d A = d i j)
    {t : K} {r : Fin n} {B : Mask n} (hB : ThresholdAt d t r B) :
    (Member i B ∧ Member j B) ↔ Below A B := by
  constructor
  · rintro ⟨hri, hrj⟩
    apply (below_iff_bits _ _).mpr
    intro v hv
    apply (hB v).mpr
    have hrij : d i j ≤ t := thresholdAt_inner hd hB hri hrj
    have hiv : d i v ≤ d i j := by
      rw [← he]
      exact pair_le_height d hi hv
    have hvi : d v i ≤ t := by rw [hd.symmetric v i]; exact hiv.trans hrij
    have hri' := (hB i).mp hri
    exact (hd.triangle r v i).trans (sup_le hri' hvi)
  · intro h
    exact ⟨member_of_below h hi, member_of_below h hj⟩

theorem pairSum_eq_zeta_at_height (em : ∀ P : Prop, P ∨ ¬ P)
    {n : ℕ} {a : Mask n → K}
    (ha : ValidCoefficients a) (H : K) {d : Fin n → Fin n → K}
    (hd : IsUltrametric d) (hform : d = coefficientPoint H a)
    {A : Mask n} {i j : Fin n} (hi : Member i A) (hj : Member j A)
    (he : height d A = d i j) : pairSum a i j = zeta a A := by
  apply congrArg sum
  funext B
  rcases em (a B = 0) with hB | hB
  · simp only [hB, ite_self]
  · obtain ⟨t, r, _, hthreshold⟩ :=
      supported_cluster_is_threshold em ha H d hform hd.nonnegative hB
    have hiff : (Member i B ∧ Member j B) ↔ Below A B := by
      exact attaining_pair_thresholdAt_iff hd hi hj he hthreshold
    by_cases hp : Member i B ∧ Member j B
    · rw [if_pos hp, if_pos (hiff.mp hp)]
    · rw [if_neg hp, if_neg (fun h => hp (hiff.mpr h))]

theorem zeta_eq_root_sub_height (em : ∀ P : Prop, P ∨ ¬ P)
    (total : ∀ x y : K, x ≤ y ∨ y ≤ x) {n : ℕ} {a : Mask n → K}
    (ha : ValidCoefficients a) (H : K) {d : Fin n → Fin n → K}
    (hd : IsUltrametric d) (hform : d = coefficientPoint H a)
    {A : Mask n} (hA : 2 ≤ card A) : zeta a A = H - height d A := by
  obtain ⟨i, j, hij, hi, hj, he⟩ := height_attained_distinct total hd hA
  have hsum := pairSum_eq_zeta_at_height em ha H hd hform hi hj he
  have hentry : d i j = H - pairSum a i j := by
    rw [hform]
    exact if_neg hij
  rw [hsum, ← he] at hentry
  rw [hentry]
  ring

theorem represented_root_eq_height (em : ∀ P : Prop, P ∨ ¬ P)
    (total : ∀ x y : K, x ≤ y ∨ y ≤ x) {n : ℕ} (hn : 2 ≤ n)
    {a : Mask n → K} (ha : ValidCoefficients a) (H : K)
    {d : Fin n → Fin n → K} (hd : IsUltrametric d)
    (hform : d = coefficientPoint H a) : H = height d (full n) := by
  have hz : a (full n) = 0 := by
    rcases em (a (full n) = 0) with he | he
    · exact he
    · have hh := (ha.proper (full n) he).2
      rw [card_full] at hh
      exact False.elim (Nat.lt_irrefl n hh)
  have h := zeta_eq_root_sub_height em total ha H hd hform
    (A := full n) (by rw [card_full]; exact hn)
  rw [zeta_full, hz] at h
  exact sub_eq_zero.mp h.symm

/-- Explicit coefficients from finite maxima and Boolean Möbius inversion. -/
def canonicalCoefficients {n : ℕ} (d : Fin n → Fin n → K) (A : Mask n) : K :=
  if Proper A then mobius (fun B => height d (full n) - height d B) A else 0

theorem canonicalCoefficients_eq_of_representation (em : ∀ P : Prop, P ∨ ¬ P)
    (total : ∀ x y : K, x ≤ y ∨ y ≤ x) {n : ℕ} (hn : 2 ≤ n)
    {a : Mask n → K} (ha : ValidCoefficients a) (H : K)
    {d : Fin n → Fin n → K} (hd : IsUltrametric d)
    (hform : d = coefficientPoint H a) : canonicalCoefficients d = a := by
  have hH := represented_root_eq_height em total hn ha H hd hform
  funext A
  unfold canonicalCoefficients
  by_cases hA : Proper A
  · rw [if_pos hA]
    have hm : mobius (fun B => height d (full n) - height d B) A = mobius (zeta a) A := by
      apply mobius_eq_of_above
      intro B hAB
      obtain ⟨i, j, hij, hi, hj⟩ := two_members_of_proper hA
      have hB : 2 ≤ card B := two_le_card_of_members hij
        (member_of_below hAB hi) (member_of_below hAB hj)
      rw [← hH]
      exact (zeta_eq_root_sub_height em total ha H hd hform hB).symm
    rw [hm, mobius_zeta]
  · rw [if_neg hA]
    rcases em (a A = 0) with haA | haA
    · exact haA.symm
    · exact False.elim (hA (ha.proper A haA))

/-- The actual source common-face theorem: any two valid nonnegative
hierarchy representations of the same ultrametric have identical coefficients
on the fixed set of all proper clusters. -/
theorem valid_coefficients_unique (em : ∀ P : Prop, P ∨ ¬ P)
    (total : ∀ x y : K, x ≤ y ∨ y ≤ x) {n : ℕ} (hn : 2 ≤ n)
    {a b : Mask n → K} (ha : ValidCoefficients a) (hb : ValidCoefficients b)
    (H G : K) {d : Fin n → Fin n → K} (hd : IsUltrametric d)
    (hda : d = coefficientPoint H a) (hdb : d = coefficientPoint G b) : a = b :=
  (canonicalCoefficients_eq_of_representation em total hn ha H hd hda).symm.trans
    (canonicalCoefficients_eq_of_representation em total hn hb G hd hdb)

/-- Every actual ultrametric has its explicitly defined nonnegative canonical
cluster coefficients, and these reconstruct the complete original matrix. -/
theorem canonical_coefficients_reconstruct (em : ∀ P : Prop, P ∨ ¬ P)
    (total : ∀ x y : K, x ≤ y ∨ y ≤ x) {n : ℕ} (hn : 2 ≤ n)
    (d : Fin n → Fin n → K) (hd : IsUltrametric d) :
    ValidCoefficients (canonicalCoefficients d) ∧
      d = coefficientPoint (height d (full n)) (canonicalCoefficients d) := by
  obtain ⟨a, ha, hform⟩ := every_ultrametric_has_valid_coefficients em total d hd
  have he := canonicalCoefficients_eq_of_representation em total hn ha (height d (full n)) hd hform
  rw [he]
  exact ⟨ha, hform⟩

/-- Canonical coefficients of a point of an actual topology cell are supported
on that cell's listed clusters, with no selected decomposition. -/
theorem canonical_coefficients_supported (em : ∀ P : Prop, P ∨ ¬ P)
    (total : ∀ x y : K, x ≤ y ∨ y ≤ x) {n k : ℕ} (hn : 2 ≤ n)
    (F : Fin k → Mask n) (hF : IsHierarchy F) (d : Fin n → Fin n → K)
    (hd : IsUltrametric d) (hcell : ThresholdSupported F d)
    {A : Mask n} (hA : canonicalCoefficients d A ≠ 0) : ∃ a, F a = A := by
  obtain ⟨w, hw, hform⟩ := ultrametric_exists_nonnegative_drops em F hF d hd hcell
  have hform' : d = coefficientPoint (height d (full n)) (aggregate F w) := by
    rw [coefficientPoint_aggregate]
    exact hform
  have he := canonicalCoefficients_eq_of_representation em total hn (aggregate_valid F hF w hw)
    (height d (full n)) hd hform'
  rw [he] at hA
  exact aggregate_nonzero_has_index F w hA

/-- A point shared by two actual topology cells has one canonical coefficient
vector supported on their common clusters. -/
theorem common_face_coefficients_supported (em : ∀ P : Prop, P ∨ ¬ P)
    (total : ∀ x y : K, x ≤ y ∨ y ≤ x) {n k l : ℕ} (hn : 2 ≤ n)
    (F : Fin k → Mask n) (G : Fin l → Mask n)
    (hF : IsHierarchy F) (hG : IsHierarchy G)
    (d : Fin n → Fin n → K) (hd : IsUltrametric d)
    (hcellF : ThresholdSupported F d) (hcellG : ThresholdSupported G d)
    {A : Mask n} (hA : canonicalCoefficients d A ≠ 0) :
    (∃ a, F a = A) ∧ (∃ b, G b = A) :=
  ⟨canonical_coefficients_supported em total hn F hF d hd hcellF hA,
    canonical_coefficients_supported em total hn G hG d hd hcellG hA⟩


end PHI1ACFree.LatticeSource
