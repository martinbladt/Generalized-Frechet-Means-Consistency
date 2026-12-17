module

public import PHI1Paper.ExponentialDerivative
public import PHI1Paper.Native.ChoiceFreeCutScaleBalance
public import PHI1ACFree.Native.ChoiceFreeSummableBounds

@[expose] public section

namespace PhiMeans.ChoiceFree
open BracketedReal Set
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
private local instance (priority := 2000) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

private theorem rationalNat_le {m n : ℕ} (hmn : m ≤ n) : (m : Q) ≤ n := by
  induction hmn with
  | refl => exact le_rfl
  | @step n _ ih =>
    apply ih.trans
    rw [Nat.cast_succ]
    exact le_add_of_nonneg_right (by decide : (0 : Q) ≤ 1)

private theorem rationalNat_pos {n : ℕ} (hn : 0 < n) : (0 : Q) < n := by
  have h : (0 : Q) < 1 := by decide
  have h' := rationalNat_le (Nat.succ_le_of_lt hn)
  exact h.trans_le h'

private theorem ofBase_natCast (n : ℕ) : (ofBase (n : Q) : CutReal) = n :=
  map_natCast (ofBaseRingHom : Q →+* CutReal) n

private theorem cutNat_le {m n : ℕ} (h : m ≤ n) : (m : CutReal) ≤ n := by
  rw [← ofBase_natCast m, ← ofBase_natCast n]
  exact ofBase_le_iff.mpr (rationalNat_le h)

private theorem cutNat_nonneg (m : ℕ) : (0 : CutReal) ≤ m := cutNat_le (Nat.zero_le m)

private theorem cutNeg_mono {a b : CutReal} (h : a ≤ b) : -b ≤ -a := by
  have hp := BracketedReal.add_le_add h (BracketedReal.le_refl (-a + -b))
  have he₁ : a + (-a + -b) = -b := by abel
  have he₂ : b + (-a + -b) = -a := by abel
  rwa [he₁, he₂] at hp

private theorem cutSub_nonneg_of_le {a b : CutReal} (hab : a ≤ b) : 0 ≤ b - a := by
  have h := BracketedReal.add_le_add hab (BracketedReal.le_refl (-a))
  rwa [add_neg_cancel, ← sub_eq_add_neg] at h

private theorem cutAbs_nonnegative_eq {x : CutReal} (hx : 0 ≤ x) : cutAbs x = x := by
  have hn := cutNeg_mono hx
  rw [neg_zero] at hn
  rw [cutAbs, posPart_of_nonneg hx, posPart_of_nonpos hn, _root_.add_zero]

private theorem cutInv_pos {n : ℕ} (hn : 0 < n) : 0 < fieldInverse (n : Q) := by
  have h : (0 : Q) < 1 := by decide
  simpa only [fieldRatio, one_mul] using fieldRatio_pos h (rationalNat_pos hn)

private theorem cutInv_mul_cast {n : ℕ} (hn : 0 < n) :
    (ofBase (fieldInverse (n : Q)) : CutReal) * (n : CutReal) = 1 := by
  have h : fieldInverse (n : Q) * (n : Q) = 1 := by
    simpa only [fieldRatio, one_mul] using fieldRatio_mul_cancel (1 : Q) n (rationalNat_pos hn).ne'
  rw [← ofBase_natCast n, ← ofBase_mul, h]
  rfl

private theorem cutInv_eq_natReciprocal {n : ℕ} (hn : 0 < n) :
    fieldInverse (n : Q) = natReciprocal (n - 1) := by
  rw [natReciprocal, Nat.sub_add_cancel (Nat.one_le_of_lt hn)]

/-- The uniform mesh width `(b-a)/n`. The positive divisions are over constructive rationals. -/
def cutRiemannWidth (a b : CutReal) (n : ℕ) : CutReal :=
  ofBase (fieldInverse (n : Q)) * (b - a)

/-- A node of the uniform subdivision into `n` pieces. -/
def cutRiemannNode (a b : CutReal) (n i : ℕ) : CutReal := a + (i : CutReal) * cutRiemannWidth a b n

private theorem cutRiemannWidth_nonneg {a b : CutReal} (hab : a ≤ b) {n : ℕ} (hn : 0 < n) :
    0 ≤ cutRiemannWidth a b n := mul_nonneg (ofBase_le_iff.mpr (cutInv_pos hn).le) (cutSub_nonneg_of_le hab)

private theorem cutRiemannWidth_mul_count (a b : CutReal) {n : ℕ} (hn : 0 < n) :
    cutRiemannWidth a b n * n = b - a := by
  change (ofBase (fieldInverse (n : Q)) * (b - a)) * (n : CutReal) = _
  calc
    _ = (ofBase (fieldInverse (n : Q)) * (n : CutReal)) * (b - a) := by ring
    _ = _ := by rw [cutInv_mul_cast hn, one_mul]

/-- A node of the subdivision lies in the original closed interval, including its endpoint. -/
theorem cutRiemannNode_mem {a b : CutReal} (hab : a ≤ b) {n i : ℕ}
    (hn : 0 < n) (hi : i ≤ n) : a ≤ cutRiemannNode a b n i ∧ cutRiemannNode a b n i ≤ b := by
  have hw := cutRiemannWidth_nonneg hab hn
  constructor
  · have h : a + 0 ≤ a + (i : CutReal) * cutRiemannWidth a b n :=
      BracketedReal.add_le_add (BracketedReal.le_refl _) (mul_nonneg (cutNat_nonneg i) hw)
    rwa [_root_.add_zero] at h
  · calc
      _ ≤ a + (n : CutReal) * cutRiemannWidth a b n :=
        BracketedReal.add_le_add (BracketedReal.le_refl _) (mul_le_mul_of_nonneg_right (cutNat_le hi) hw)
      _ = a + (b - a) := by rw [mul_comm (n : CutReal), cutRiemannWidth_mul_count a b hn]
      _ = _ := by abel

/-- A derivative with one rational tolerance for the entire closed interval.
Only forward increments are used in the definition. -/
def HasUniformCutDerivativeOnInterval (f f' : CutReal → CutReal) (a b : CutReal) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ δ : Q, 0 < δ ∧
    ∀ x y, a ≤ x → x ≤ y → y ≤ b → cutDistanceData.dist y x ≤ ofBase δ →
      cutAbs (f y - f x - f' x * (y - x)) ≤ ofBase ε * cutDistanceData.dist y x

/-- Uniform interval derivatives add pointwise. -/
theorem HasUniformCutDerivativeOnInterval.add {f f' g g' : CutReal → CutReal} {a b : CutReal}
    (hf : HasUniformCutDerivativeOnInterval f f' a b) (hg : HasUniformCutDerivativeOnInterval g g' a b) :
    HasUniformCutDerivativeOnInterval (fun x => f x + g x) (fun x => f' x + g' x) a b := by
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := UniformSimpleApproximation.exists_rational_half hε
  obtain ⟨δf, hδf, hf⟩ := hf η hη
  obtain ⟨δg, hδg, hg⟩ := hg η hη
  refine ⟨min δf δg, lt_min hδf hδg, fun x y hxa hxy hyb hd => ?_⟩
  let d := cutDistanceData.dist y x
  let Rf := f y - f x - f' x * (y - x)
  let Rg := g y - g x - g' x * (y - x)
  have hfR : cutAbs Rf ≤ ofBase η * d := hf x y hxa hxy hyb (hd.trans (ofBase_le_iff.mpr (min_le_left ..)))
  have hgR : cutAbs Rg ≤ ofBase η * d := hg x y hxa hxy hyb (hd.trans (ofBase_le_iff.mpr (min_le_right ..)))
  change cutAbs ((f y + g y) - (f x + g x) - (f' x + g' x) * (y - x)) ≤ ofBase ε * d
  rw [show (f y + g y) - (f x + g x) - (f' x + g' x) * (y - x) = Rf + Rg by dsimp [Rf, Rg]; ring]
  calc
    _ ≤ cutAbs Rf + cutAbs Rg := cutAbs_add_le _ _
    _ ≤ ofBase η * d + ofBase η * d := BracketedReal.add_le_add hfR hgR
    _ = _ := by rw [← add_mul, ← ofBase_add, hηε]

/-- Negating the path also negates its uniform derivative. -/
theorem HasUniformCutDerivativeOnInterval.negate {f df : C → C} {a b : C}
    (hf : HasUniformCutDerivativeOnInterval f df a b) :
    HasUniformCutDerivativeOnInterval (fun t => -f t) (fun t => -df t) a b := by
  intro ε hε
  obtain ⟨δ,hδ,hrem⟩ := hf ε hε
  refine ⟨δ,hδ,fun x y hxa hxy hyb hd => ?_⟩
  change cutAbs (-f y- -f x- -df x*(y-x)) ≤ _
  rw [show -f y- -f x- -df x*(y-x) = -(f y-f x-df x*(y-x)) by ring, cutAbs_neg]
  exact hrem x y hxa hxy hyb hd

/-- Uniform interval differentiation rules for a difference. -/
theorem HasUniformCutDerivativeOnInterval.subPaths {f df g dg : C → C} {a b : C}
    (hf : HasUniformCutDerivativeOnInterval f df a b) (hg : HasUniformCutDerivativeOnInterval g dg a b) :
    HasUniformCutDerivativeOnInterval (fun t => f t-g t) (fun t => df t-dg t) a b := by
  simpa only [sub_eq_add_neg] using hf.add hg.negate


namespace CutEuclidean
private theorem mesh_mul_succ (a b : C) (n : ℕ) :
    cutRiemannWidth a b (n + 1) * ((n + 1 : ℕ) : C) = b - a := by
  change ofBase (natReciprocal n) * (b - a) * ((n + 1 : ℕ) : C) = _
  rw [mul_right_comm, ← map_natCast (ofBaseRingHom : Q →+* C)]
  change ofBase (natReciprocal n) * ofBase ((n + 1 : ℕ) : Q) * (b - a) = _
  rw [← ofBase_mul, natReciprocal_mul_cast]
  exact one_mul _

/-- Forward propagation over a cut interval from a fixed positive
rational time cap. The equal subdivision uses a finite number of steps. -/
theorem cut_interval_induction_of_uniform_step {a b : C} (hab : a ≤ b) {δ : Q} (hδ : 0 < δ)
    {P : Icc a b → Prop} (hStart : P ⟨a,BracketedReal.le_refl _,hab⟩)
    (hStep : ∀ s t : Icc a b, s.1 ≤ t.1 → t.1-s.1 ≤ ofBase δ → P s → P t) :
    P ⟨b,hab,BracketedReal.le_refl _⟩ := by
  obtain ⟨D,_,hD⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge (b-a)
  obtain ⟨m,hm⟩ := exists_mul_natReciprocal_lt D hδ
  let w := cutRiemannWidth a b (m+1)
  have hInv : (0 : C) ≤ ofBase (natReciprocal m) := ofBase_le_iff.mpr (natReciprocal_pos m).le
  have hw : 0 ≤ w := mul_nonneg hInv (sub_nonneg.mpr hab)
  have hSmall : w ≤ ofBase δ := calc
    _ ≤ ofBase (natReciprocal m)*ofBase D := cut_mul_le_mul_left hD hInv
    _ = ofBase (D*natReciprocal m) := by rw [_root_.mul_comm,← ofBase_mul]
    _ ≤ _ := ofBase_le_iff.mpr (hm m le_rfl).le
  let time (i : Fin (m+2)) : Icc a b :=
    ⟨cutRiemannNode a b (m+1) i,cutRiemannNode_mem hab (Nat.succ_pos m) (Nat.le_of_lt_succ i.isLt)⟩
  have hFirst : time 0 = ⟨a,BracketedReal.le_refl _,hab⟩ := by
    apply Subtype.ext
    change a+0*w = a
    rw [zero_mul,_root_.add_zero]
  have hLast : time (Fin.last (m+1)) = ⟨b,hab,BracketedReal.le_refl _⟩ := by
    apply Subtype.ext
    change a+((m+1 : ℕ) : C)*w = b
    rw [mul_comm ((m+1 : ℕ) : C),mesh_mul_succ,add_sub_cancel]
  have hNodes (i : Fin (m+2)) : P (time i) := by
    induction i using Fin.induction with
    | zero => exact hFirst.symm ▸ hStart
    | succ i ih =>
      have hDiff : (time i.succ).1-(time i.castSucc).1 = w := by
        change (a+((i.1+1 : ℕ) : C)*w)-(a+(i.1 : C)*w) = w
        rw [Nat.cast_succ]
        ring
      exact hStep _ _ (sub_nonneg.mp (hDiff.symm ▸ hw)) (hDiff.trans_le hSmall) ih
  exact hLast ▸ hNodes (Fin.last (m+1))

/-- Two cut times are comparable under double negation. -/
theorem cut_le_total_not_not (x y : C) : ¬¬ (x ≤ y ∨ y ≤ x) := by
  intro h
  exact h (.inl (FiniteMeasurablePartition.cut_le_of_not_ge (fun hyx => h (.inr hyx))))


end CutEuclidean
end PhiMeans.ChoiceFree
