module

public import PHI1ACFree.Native.ChoiceFreeMonotoneCutExtension
@[expose] public section

/-! # Inverting strictly increasing maps on their bracketed range

The inverse cut records which base arguments have image strictly below
the target. A finite ordered grid produces arbitrarily narrow brackets.
-/

namespace PhiMeans.ChoiceFree.BracketedReal

variable {Q : Type*} [Field Q] [LinearOrder Q] [IsStrictOrderedRing Q] [DenselyOrdered Q]

attribute [local instance 2000] orderedRingOfStrictLinearOrder

private local instance (priority := 2000) : Nontrivial Q := IsStrictOrderedRing.toNontrivial

private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h

private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right {a b c} h := by
    rw [_root_.add_comm b a, _root_.add_comm c a] at h
    exact IsOrderedCancelAddMonoid.le_of_add_le_add_left a b c h

/-- Two cuts are strictly ordered if a base scalar separates their lower cuts. -/
def Separated (x y : BracketedReal Q) : Prop :=
  ∃ q : Q, ¬ x.lower q ∧ y.lower q

omit [IsStrictOrderedRing Q] [DenselyOrdered Q] in
theorem Separated.mono_left {x y z : BracketedReal Q} (h : Separated y z) (hxy : x ≤ y) :
    Separated x z := by
  obtain ⟨q, hq, hz⟩ := h
  exact ⟨q, fun hx => hq (hxy _ hx), hz⟩

omit [IsStrictOrderedRing Q] [DenselyOrdered Q] in
theorem Separated.mono_right {x y z : BracketedReal Q} (h : Separated x y) (hyz : y ≤ z) :
    Separated x z := by
  obtain ⟨q, hq, hy⟩ := h
  exact ⟨q, hq, hyz _ hy⟩

omit [IsStrictOrderedRing Q] [DenselyOrdered Q] in
theorem Separated.not_ge {x y : BracketedReal Q} (h : Separated x y) : ¬ y ≤ x := by
  rintro hle
  obtain ⟨q, hq, hh⟩ := h
  exact hq (hle _ hh)

theorem Separated.le {x y : BracketedReal Q} (h : Separated x y) : x ≤ y := by
  obtain ⟨q, hq, hy⟩ := h
  intro r hr
  exact y.downward (x.lt_of_lower_of_not_lower hr hq).le hy

/-- From separated cuts and any intermediate test cut, at least one of the
two directed separations is witnessed. -/
theorem Separated.split {x z : BracketedReal Q} (h : Separated x z) (y : BracketedReal Q) :
    Separated x y ∨ Separated y z := by
  obtain ⟨q, hq, hz⟩ := h
  obtain ⟨r, hqr, hr⟩ := z.rounded hz
  exact (y.located hqr).elim (fun hy => Or.inl ⟨q, hq, hy⟩) (fun hy => Or.inr ⟨r, hy, hr⟩)

theorem separated_of_ofBase_le {x y : BracketedReal Q} {a b : Q} (h : a < b)
    (hx : x ≤ ofBase a) (hy : ofBase b ≤ y) : Separated x y :=
  ⟨a, fun ha => (lt_irrefl a) (hx a ha), hy a ((ofBase_lower b a).mpr h)⟩

/-- Values bracketed on both sides by images of base arguments. -/
def IsBracketedByImage (f : Q → BracketedReal Q) (y : BracketedReal Q) : Prop :=
  ∃ a b : Q, Separated (f a) y ∧ Separated y (f b)

section Inverse

private theorem inverse_bracket_grid {f : Q → BracketedReal Q}
    (hstrict : ∀ {a b}, a < b → Separated (f a) (f b))
    (y : BracketedReal Q) {s : Q} (hs : 0 < s) (n : ℕ) {a : Q}
    (ha : Separated (f a) y) (hb : Separated y (f (a + (n + 1) • s))) :
    ∃ l u : Q, Separated (f l) y ∧ Separated y (f u) ∧ u - l ≤ s + s := by
  induction n generalizing a with
  | zero =>
    rw [one_nsmul] at hb
    refine ⟨a, a + s, ha, hb, ?_⟩
    rw [add_sub_cancel_left]
    exact le_add_of_nonneg_right hs.le
  | succ n ih =>
    have hgap : a + s < a + s + s := lt_add_of_pos_right _ hs
    rcases (hstrict hgap).split y with hmid | hmid
    · apply ih hmid
      have h : a + (n + 1 + 1) • s = a + s + (n + 1) • s := by
        rw [succ_nsmul]
        abel
      rwa [h] at hb
    · refine ⟨a, a + s + s, ha, hmid, ?_⟩
      exact le_of_eq (by abel)

private theorem inverse_bracket [Archimedean Q] {f : Q → BracketedReal Q} (hm : Monotone f)
    (hstrict : ∀ {a b}, a < b → Separated (f a) (f b))
    {y : BracketedReal Q} (hy : IsBracketedByImage f y) {ε : Q} (hε : 0 < ε) :
    ∃ a b : Q, Separated (f a) y ∧ Separated y (f b) ∧ b - a < ε := by
  obtain ⟨a, b, ha, hb⟩ := hy
  let three := (1 + 1 + 1 : Q)
  have ho : (0 : Q) < 1 := zero_lt_one
  have hthree : 0 < three := add_pos (add_pos ho ho) ho
  let s := fieldRatio ε three
  have hs : 0 < s := fieldRatio_pos hε hthree
  have hs₃ : (s + s) + s = ε := by
    simpa only [s, three, mul_add, mul_one] using fieldRatio_mul_cancel ε three hthree.ne'
  obtain ⟨n, hn⟩ := exists_lt_nsmul hs (b - a)
  have hb' : b ≤ a + (n + 1) • s := by
    have h := _root_.add_le_add (show a ≤ a from le_rfl) hn.le
    rw [show a + (b - a) = b by abel] at h
    exact h.trans (_root_.add_le_add le_rfl (by
      rw [succ_nsmul]
      exact le_add_of_nonneg_right hs.le))
  obtain ⟨l, u, hl, hu, hw⟩ := inverse_bracket_grid hstrict y hs n ha (hb.mono_right (hm hb'))
  exact ⟨l, u, hl, hu, hw.trans_lt ((lt_add_of_pos_right (s + s) hs).trans_eq hs₃)⟩

theorem inverse_rounded {f : Q → BracketedReal Q}
    (hu : HasSmallBaseOscillation f) {y : BracketedReal Q} {a : Q}
    (ha : Separated (f a) y) : ∃ b : Q, a < b ∧ Separated (f b) y := by
  obtain ⟨q, hq, hy⟩ := ha
  obtain ⟨r, hqr, hr⟩ := y.rounded hy
  obtain ⟨δ, hδ, hosc⟩ := hu a (a + 1) (r - q) (sub_pos.mpr hqr)
  obtain ⟨b, hab, hb⟩ := exists_between (lt_min (lt_add_of_pos_right a zero_lt_one)
    (lt_add_of_pos_right a hδ))
  have hw : b - a < δ := sub_lt_iff_lt_add'.mpr (hb.trans_le (min_le_right _ _))
  have hf : f b ≤ ofBase r := calc
    f b ≤ f a + ofBase (r - q) := hosc le_rfl (hb.le.trans (min_le_left _ _)) hab.le hw
    _ ≤ ofBase q + ofBase (r - q) :=
      BracketedReal.add_le_add (le_ofBase_of_not_lower hq) (BracketedReal.le_refl _)
    _ = _ := by rw [← ofBase_add, show q + (r - q) = r by abel]
  exact ⟨b, hab, r, fun hh => lt_irrefl r (hf _ hh), hr⟩

/-- The inverse cut, constructed for every value bracketed by the base image. -/
def inverseMonotone [Archimedean Q] (f : Q → BracketedReal Q)
    (hm : Monotone f) (hu : HasSmallBaseOscillation f)
    (hstrict : ∀ {a b}, a < b → Separated (f a) (f b))
    (y : BracketedReal Q) (hy : IsBracketedByImage f y) : BracketedReal Q where
  lower a := Separated (f a) y
  downward hab h := h.mono_left (hm hab)
  rounded := inverse_rounded hu
  bracket hε := by
    obtain ⟨a, b, ha, hb, hw⟩ := inverse_bracket hm hstrict hy hε
    exact ⟨a, b, ha, fun hn => hb.not_ge hn.le, hw⟩

theorem inverseMonotone_mono [Archimedean Q] (f : Q → BracketedReal Q) (hm : Monotone f)
    (hu : HasSmallBaseOscillation f) (hstrict : ∀ {a b}, a < b → Separated (f a) (f b))
    {y z : BracketedReal Q} (hy : IsBracketedByImage f y) (hz : IsBracketedByImage f z)
    (hyz : y ≤ z) :
    inverseMonotone f hm hu hstrict y hy ≤ inverseMonotone f hm hu hstrict z hz :=
  fun _ ha => ha.mono_right hyz

theorem isBracketedByImage_extendMonotone (f : Q → BracketedReal Q) (hm : Monotone f)
    (hu : HasSmallBaseOscillation f) (hstrict : ∀ {a b}, a < b → Separated (f a) (f b))
    (x : BracketedReal Q) : IsBracketedByImage f (extendMonotone f hm hu x) := by
  obtain ⟨a, b, ha, hb, _⟩ := x.bracket (show (0 : Q) < 1 from zero_lt_one)
  refine ⟨a - 1, b + 1, ?_, ?_⟩
  · exact (hstrict (sub_lt_self a zero_lt_one)).mono_right (le_extendMonotone_of_lower f hm hu ha)
  · exact (hstrict (lt_add_of_pos_right b zero_lt_one)).mono_left
      (extendMonotone_le_of_not_lower f hm hu hb)

theorem inverseMonotone_extendMonotone [Archimedean Q] (f : Q → BracketedReal Q) (hm : Monotone f)
    (hu : HasSmallBaseOscillation f) (hstrict : ∀ {a b}, a < b → Separated (f a) (f b))
    (x : BracketedReal Q) (hx : IsBracketedByImage f (extendMonotone f hm hu x)) :
    inverseMonotone f hm hu hstrict (extendMonotone f hm hu x) hx = x := by
  apply BracketedReal.ext
  intro a
  change Separated (f a) (extendMonotone f hm hu x) ↔ x.lower a
  constructor
  · rintro ⟨q, hq, h⟩
    obtain ⟨b, hb, hfb⟩ := (extendMonotone_lower_iff f hm hu x q).mp h
    have hab : a < b := lt_of_not_ge (fun hba => hq (hm hba _ hfb))
    exact x.downward hab.le hb
  · intro ha
    obtain ⟨b, hab, hb⟩ := x.rounded ha
    exact (hstrict hab).mono_right (le_extendMonotone_of_lower f hm hu hb)

theorem extendMonotone_inverseMonotone [Archimedean Q] (f : Q → BracketedReal Q) (hm : Monotone f)
    (hu : HasSmallBaseOscillation f) (hstrict : ∀ {a b}, a < b → Separated (f a) (f b))
    (y : BracketedReal Q) (hy : IsBracketedByImage f y) :
    extendMonotone f hm hu (inverseMonotone f hm hu hstrict y hy) = y := by
  let x := inverseMonotone f hm hu hstrict y hy
  apply BracketedReal.le_antisymm
  · intro q hq
    obtain ⟨a, ha, hfa⟩ := (extendMonotone_lower_iff f hm hu x q).mp hq
    exact (show Separated (f a) y from ha).le _ hfa
  · intro q hq
    obtain ⟨r, hqr, hr⟩ := y.rounded hq
    obtain ⟨A, B, hA, hB⟩ := hy
    obtain ⟨δ, hδ, hosc⟩ := hu A B (r - q) (sub_pos.mpr hqr)
    obtain ⟨a, b, haA, hbB, ha, hb, hw⟩ := x.exists_bracket_between (show x.lower A from hA)
      (fun hh => hB.not_ge (show Separated (f B) y from hh).le) hδ
    have hyb : y ≤ f b := by
      intro t ht
      obtain ⟨v, htv, hv⟩ := y.rounded ht
      exact ((f b).located htv).elim id (fun hn => (hb ⟨v, hn, hv⟩).elim)
    have hfa := hosc haA hbB (x.lt_of_lower_of_not_lower ha hb).le hw
    have hh := add_ofBase_lower.mp (hfa _ (hyb _ hr))
    rw [sub_sub_cancel] at hh
    exact (extendMonotone_lower_iff f hm hu x q).mpr ⟨a, ha, hh⟩

end Inverse

end PhiMeans.ChoiceFree.BracketedReal
