module

public import PHI1ACFree.Native.ChoiceFreeFiniteMeasure
public import PHI1ACFree.Native.ChoiceFreeCutRing
@[expose] public section

/-! # Simple integrals on finite measurable partitions

An integral of a simple function is the sum of the coefficient on each cell times the cell's
mass. An explicit finite index type avoids choosing a listing of the cells. Independence of a
presentation follows by summing the intersection masses in either order.
-/

open Set

namespace PhiMeans.ChoiceFree

variable {X Y R : Type*}

/-- Sum a function on a finite ordinal in index order. -/
def sumFin [Zero R] [Add R] : ∀ {n : ℕ}, (Fin n → R) → R
  | 0, _ => 0
  | n + 1, f => f 0 + sumFin (fun i : Fin n => f i.succ)

theorem sumFin_congr [Zero R] [Add R] {n : ℕ} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := congrArg sumFin (funext h)

theorem sumFin_zero [AddMonoid R] (n : ℕ) : sumFin (fun _ : Fin n => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => change 0 + sumFin (fun _ : Fin n => (0 : R)) = 0; rw [ih, add_zero]

theorem sumFin_add [AddCommMonoid R] {n : ℕ} (f g : Fin n → R) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => exact (add_zero _).symm
  | succ n ih =>
    change f 0 + g 0 + sumFin (fun i : Fin n => f i.succ + g i.succ) =
      (f 0 + sumFin (fun i : Fin n => f i.succ)) + (g 0 + sumFin (fun i : Fin n => g i.succ))
    rw [ih]
    ac_rfl

theorem sumFin_mul_left [Semiring R] {n : ℕ} (c : R) (f : Fin n → R) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero => exact (mul_zero _).symm
  | succ n ih =>
    change c * f 0 + sumFin (fun i : Fin n => c * f i.succ) =
      c * (f 0 + sumFin (fun i : Fin n => f i.succ))
    rw [ih, mul_add]

theorem sumFin_swap [AddCommMonoid R] {n m : ℕ} (f : Fin n → Fin m → R) :
    sumFin (fun i => sumFin (f i)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  induction n with
  | zero => exact (sumFin_zero m).symm
  | succ n ih =>
    change sumFin (f 0) + sumFin (fun i : Fin n => sumFin (f i.succ)) =
      sumFin (fun j => f 0 j + sumFin (fun i : Fin n => f i.succ j))
    rw [sumFin_add, ih]

theorem sumFin_le_sumFin [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    {n : ℕ} {f g : Fin n → R} (h : ∀ i, f i ≤ g i) : sumFin f ≤ sumFin g := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact add_le_add (h 0) (ih (fun i => h i.succ))

private theorem iUnion_fin_zero (f : Fin 0 → Set X) : (⋃ i, f i) = ∅ := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    obtain ⟨i, _⟩ := Set.mem_iUnion.mp hx
    exact Fin.elim0 i
  · exact False.elim

private theorem iUnion_fin_succ {n : ℕ} (f : Fin (n + 1) → Set X) :
    (⋃ i, f i) = f 0 ∪ ⋃ i : Fin n, f i.succ := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    revert hi
    refine Fin.cases ?_ (fun j hj => Or.inr (Set.mem_iUnion.mpr ⟨j, hj⟩)) i
    exact Or.inl
  · rintro (h0 | ht)
    · exact Set.mem_iUnion.mpr ⟨0, h0⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
      exact Set.mem_iUnion.mpr ⟨i.succ, hi⟩

/-- A finite union of measurable events is measurable, with no countability witness to choose. -/
theorem measurableSet_iUnion_fin [MeasurableSpace X] {n : ℕ} (f : Fin n → Set X)
    (hf : ∀ i, MeasurableSet (f i)) : MeasurableSet (⋃ i, f i) := by
  induction n with
  | zero => rw [iUnion_fin_zero]; exact MeasurableSet.empty
  | succ n ih =>
    rw [iUnion_fin_succ]
    exact measurableSet_union (hf 0) (ih (fun i => f i.succ) (fun i => hf i.succ))

namespace FiniteOrderedMeasure

variable [MeasurableSpace X] [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]

/-- The measure of a finite disjoint union is the sum of the event masses. -/
theorem value_iUnion_fin_of_disjoint (μ : FiniteOrderedMeasure X R) {n : ℕ} (f : Fin n → Set X)
    (hf : ∀ i, MeasurableSet (f i)) (hd : Pairwise (fun i j => DisjointEvents (f i) (f j))) :
    μ.value (⋃ i, f i) (measurableSet_iUnion_fin f hf) =
      sumFin (fun i => μ.value (f i) (hf i)) := by
  induction n with
  | zero =>
    exact (μ.value_congr (iUnion_fin_zero f) _ MeasurableSet.empty).trans μ.value_empty
  | succ n ih =>
    let g (i : Fin n) := f i.succ
    have hg (i : Fin n) : MeasurableSet (g i) := hf i.succ
    have htail : Pairwise (fun i j => DisjointEvents (g i) (g j)) :=
      fun _ _ h => hd (fun he => h (Fin.succ_inj.mp he))
    have hhead : DisjointEvents (f 0) (⋃ i, g i) := by
      intro x hx ht
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
      exact hd (fun he => Fin.succ_ne_zero i he.symm) x hx hi
    calc
      _ = μ.value (f 0 ∪ ⋃ i, g i)
          (measurableSet_union (hf 0) (measurableSet_iUnion_fin g hg)) :=
        μ.value_congr (iUnion_fin_succ f) _ _
      _ = μ.value (f 0) (hf 0) + μ.value (⋃ i, g i) (measurableSet_iUnion_fin g hg) :=
        μ.value_union_of_disjoint (hf 0) (measurableSet_iUnion_fin g hg) hhead
      _ = _ := congrArg (μ.value (f 0) (hf 0) + ·) (ih g hg htail)

end FiniteOrderedMeasure

/-- A finite measurable partition. Cells may be empty, which allows refinements to keep all
intersections without deciding which ones are empty. -/
structure FiniteMeasurablePartition (X : Type*) [MeasurableSpace X] (n : ℕ) where
  cell : Fin n → Set X
  measurable_cell : ∀ i, MeasurableSet (cell i)
  disjoint_cells : Pairwise (fun i j => DisjointEvents (cell i) (cell j))
  covers : ∀ x : X, ∃ i, x ∈ cell i

namespace FiniteMeasurablePartition

variable [MeasurableSpace X] {n m : ℕ}

/-- The coefficients represent a function if they give its value on each cell. -/
def Represents (P : FiniteMeasurablePartition X n) (a : Fin n → R) (f : X → R) : Prop :=
  ∀ i x, x ∈ P.cell i → f x = a i

/-- Pull a finite measurable partition back along a measurable function. -/
def pullback [MeasurableSpace Y] (P : FiniteMeasurablePartition Y n) (f : X → Y) (hf : Measurable f) :
    FiniteMeasurablePartition X n where
  cell i := f ⁻¹' P.cell i
  measurable_cell i := hf (P.measurable_cell i)
  disjoint_cells _ _ h x hx hy := P.disjoint_cells h (f x) hx hy
  covers x := P.covers (f x)

theorem Represents.pullback [MeasurableSpace Y] {P : FiniteMeasurablePartition Y n}
    {a : Fin n → R} {g : Y → R} (h : P.Represents a g) (f : X → Y) (hf : Measurable f) :
    (P.pullback f hf).Represents a (g ∘ f) :=
  fun i x hx => h i (f x) hx

/-- Integrate a coefficient assigned to every cell of a finite measurable partition. -/
def integral [Semiring R] [PartialOrder R] (μ : FiniteOrderedMeasure X R)
    (P : FiniteMeasurablePartition X n) (a : Fin n → R) : R :=
  sumFin (fun i => a i * μ.value (P.cell i) (P.measurable_cell i))

theorem integral_zero [Semiring R] [PartialOrder R] (μ : FiniteOrderedMeasure X R)
    (P : FiniteMeasurablePartition X n) : P.integral μ (fun _ => 0) = 0 := by
  simp only [integral, zero_mul, sumFin_zero]

theorem integral_add [Semiring R] [PartialOrder R] (μ : FiniteOrderedMeasure X R)
    (P : FiniteMeasurablePartition X n) (a b : Fin n → R) :
    P.integral μ (fun i => a i + b i) = P.integral μ a + P.integral μ b := by
  simp only [integral, add_mul, sumFin_add]

theorem integral_mul_left [Semiring R] [PartialOrder R] (μ : FiniteOrderedMeasure X R)
    (P : FiniteMeasurablePartition X n) (c : R) (a : Fin n → R) :
    P.integral μ (fun i => c * a i) = c * P.integral μ a := by
  simp only [integral, mul_assoc, sumFin_mul_left]

theorem integral_const [Semiring R] [PartialOrder R] [IsOrderedAddMonoid R]
    (μ : FiniteOrderedMeasure X R) (P : FiniteMeasurablePartition X n) (c : R) :
    P.integral μ (fun _ => c) = c * μ.total := by
  have he : (⋃ i, P.cell i) = univ :=
    Set.ext (fun x => ⟨fun _ => trivial, fun _ => Set.mem_iUnion.mpr (P.covers x)⟩)
  rw [integral, sumFin_mul_left,
    ← μ.value_iUnion_fin_of_disjoint P.cell P.measurable_cell P.disjoint_cells,
    μ.value_congr he _ measurableSet_univ]
  rfl

theorem integral_neg [Ring R] [PartialOrder R] (μ : FiniteOrderedMeasure X R)
    (P : FiniteMeasurablePartition X n) (a : Fin n → R) :
    P.integral μ (fun i => -a i) = -P.integral μ a := by
  simpa only [neg_one_mul] using P.integral_mul_left μ (-1) a

theorem integral_sub [Ring R] [PartialOrder R] (μ : FiniteOrderedMeasure X R)
    (P : FiniteMeasurablePartition X n) (a b : Fin n → R) :
    P.integral μ (fun i => a i - b i) = P.integral μ a - P.integral μ b := by
  simp only [sub_eq_add_neg, integral_add, integral_neg]

/-- Intersection measurability for two events with stable membership. -/
theorem measurableSet_inter_of_stable {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hss : ∀ x : X, ¬¬ (x ∈ s) → x ∈ s) (hst : ∀ x : X, ¬¬ (x ∈ t) → x ∈ t) :
    MeasurableSet (s ∩ t) := by
  have he : s ∩ t = (sᶜ ∪ tᶜ)ᶜ := by
    apply Set.ext
    intro x
    exact ⟨fun ⟨h₁, h₂⟩ h => h.elim (fun hs' => hs' h₁) (fun ht' => ht' h₂),
      fun h => ⟨hss x (fun hn => h (Or.inl hn)), hst x (fun hn => h (Or.inr hn))⟩⟩
  exact he.symm ▸ (measurableSet_union hs.compl ht.compl).compl

/-- Integrating along the pushforward is the same as integrating on the pullback partition. -/
theorem integral_map [MeasurableSpace Y] [Semiring R] [PartialOrder R] (μ : FiniteOrderedMeasure X R)
    (P : FiniteMeasurablePartition Y n) (a : Fin n → R) (f : X → Y) (hf : Measurable f) :
    P.integral (μ.map f hf) a = (P.pullback f hf).integral μ a := rfl

private theorem iUnion_inter_partition (P : FiniteMeasurablePartition X n) (s : Set X) :
    (⋃ i, s ∩ P.cell i) = s := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact hi.1
  · intro hx
    obtain ⟨i, hi⟩ := P.covers x
    exact Set.mem_iUnion.mpr ⟨i, ⟨hx, hi⟩⟩

private theorem value_eq_sum_intersections [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    (μ : FiniteOrderedMeasure X R) (P : FiniteMeasurablePartition X n)
    (s : Set X) (hs : MeasurableSet s) (hm : ∀ i, MeasurableSet (s ∩ P.cell i)) :
    μ.value s hs = sumFin (fun i => μ.value (s ∩ P.cell i) (hm i)) := by
  have hd : Pairwise (fun i j => DisjointEvents (s ∩ P.cell i) (s ∩ P.cell j)) :=
    fun _ _ h x hx hy => P.disjoint_cells h x hx.2 hy.2
  exact (μ.value_congr (iUnion_inter_partition P s).symm _ _).trans
    (μ.value_iUnion_fin_of_disjoint (fun i => s ∩ P.cell i) hm hd)

/-- The integral is preserved by two assignments that agree on all measurable cross cells.
Equality of scalar values must be stable under double negation. -/
theorem integral_eq_of_agree_on_cross [Semiring R] [PartialOrder R] [IsOrderedAddMonoid R]
    (μ : FiniteOrderedMeasure X R) {P : FiniteMeasurablePartition X n}
    {Q : FiniteMeasurablePartition X m} {a : Fin n → R} {b : Fin m → R}
    (agree : ∀ i j x, x ∈ P.cell i → x ∈ Q.cell j → a i = b j)
    (cross : ∀ i j, MeasurableSet (P.cell i ∩ Q.cell j))
    (stableEq : ∀ x y : R, ¬¬ (x = y) → x = y) :
    P.integral μ a = Q.integral μ b := by
  let w (i : Fin n) (j : Fin m) := μ.value (P.cell i ∩ Q.cell j) (cross i j)
  have hrow (i : Fin n) : μ.value (P.cell i) (P.measurable_cell i) = sumFin (w i) :=
    value_eq_sum_intersections μ Q (P.cell i) (P.measurable_cell i) (cross i)
  have hcol (j : Fin m) : μ.value (Q.cell j) (Q.measurable_cell j) = sumFin (fun i => w i j) := by
    have hm (i : Fin n) : MeasurableSet (Q.cell j ∩ P.cell i) :=
      (Set.inter_comm _ _) ▸ cross i j
    refine (value_eq_sum_intersections μ P (Q.cell j) (Q.measurable_cell j) hm).trans ?_
    exact sumFin_congr (fun i => μ.value_congr (Set.inter_comm _ _) _ _)
  have hcoeff (i : Fin n) (j : Fin m) : a i * w i j = b j * w i j := by
    apply stableEq _ _
    intro hne
    have he : P.cell i ∩ Q.cell j = ∅ := by
      apply Set.ext
      intro x
      exact ⟨fun hx => hne (congrArg (· * w i j) (agree i j x hx.1 hx.2)),
        False.elim⟩
    have hz : w i j = 0 := (μ.value_congr he _ _).trans μ.value_empty
    exact hne (by rw [hz, mul_zero, mul_zero])
  calc
    _ = sumFin (fun i => a i * sumFin (w i)) :=
      sumFin_congr (fun i => congrArg (a i * ·) (hrow i))
    _ = sumFin (fun i => sumFin (fun j => a i * w i j)) :=
      sumFin_congr (fun i => (sumFin_mul_left (a i) (w i)).symm)
    _ = sumFin (fun j => sumFin (fun i => a i * w i j)) := sumFin_swap _
    _ = sumFin (fun j => sumFin (fun i => b j * w i j)) :=
      sumFin_congr (fun j => sumFin_congr (fun i => hcoeff i j))
    _ = sumFin (fun j => b j * sumFin (fun i => w i j)) :=
      sumFin_congr (fun j => sumFin_mul_left (b j) (fun i => w i j))
    _ = _ := sumFin_congr (fun j => congrArg (b j * ·) (hcol j).symm)

/-- The integral of a simple function is independent of its finite presentation when the cross
cells are measurable and scalar equality is stable under double negation. -/
theorem integral_eq_of_represents [Semiring R] [PartialOrder R] [IsOrderedAddMonoid R]
    (μ : FiniteOrderedMeasure X R) {P : FiniteMeasurablePartition X n}
    {Q : FiniteMeasurablePartition X m} {a : Fin n → R} {b : Fin m → R}
    {f : X → R} (hP : P.Represents a f) (hQ : Q.Represents b f)
    (cross : ∀ i j, MeasurableSet (P.cell i ∩ Q.cell j))
    (stableEq : ∀ x y : R, ¬¬ (x = y) → x = y) :
    P.integral μ a = Q.integral μ b :=
  integral_eq_of_agree_on_cross μ (fun i j x hi hj => (hP i x hi).symm.trans (hQ j x hj))
    cross stableEq

end FiniteMeasurablePartition

/-- Natural-number division and remainder enumerate pairs of finite indices. -/
def finProductEquiv (n m : ℕ) : Fin n × Fin m ≃ Fin (n * m) where
  toFun p := ⟨p.2.1 + m * p.1.1, by
    calc
      p.2.1 + m * p.1.1 + 1 = p.1.1 * m + p.2.1 + 1 := by ac_rfl
      _ ≤ p.1.1 * m + m := Nat.add_le_add_left p.2.isLt _
      _ = (p.1.1 + 1) * m := (Nat.succ_mul _ _).symm
      _ ≤ n * m := Nat.mul_le_mul_right _ p.1.isLt⟩
  invFun z :=
    have hm : 0 < m := Nat.pos_of_ne_zero (fun h =>
      (Nat.not_lt_zero z.1) (by simpa only [h, Nat.mul_zero] using z.isLt))
    (⟨z.1 / m, by
      apply Nat.lt_of_not_ge
      intro hz
      have hh : m * (z.1 / m) ≤ z.1 := by
        calc
          _ ≤ z.1 % m + m * (z.1 / m) := Nat.le_add_left _ _
          _ = z.1 := Nat.mod_add_div _ _
      have hlt : z.1 < m * n := z.isLt.trans_le (Nat.le_of_eq (Nat.mul_comm n m))
      exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_left m hz).trans hh)) hlt⟩, ⟨z.1 % m, Nat.mod_lt _ hm⟩)
  left_inv := fun ⟨i, j⟩ => by
    have hm : 0 < m := Nat.zero_lt_of_lt j.isLt
    refine Prod.ext (Fin.eq_of_val_eq ?_) (Fin.eq_of_val_eq ?_)
    · change (j.1 + m * i.1) / m = i.1
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
    · change (j.1 + m * i.1) % m = j.1
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  right_inv z := Fin.eq_of_val_eq (Nat.mod_add_div _ _)

namespace FiniteMeasurablePartition

variable [MeasurableSpace X] {n m : ℕ}

/-- The common refinement containing all pairs of intersected cells. -/
def joint (P : FiniteMeasurablePartition X n) (Q : FiniteMeasurablePartition X m)
    (cross : ∀ i j, MeasurableSet (P.cell i ∩ Q.cell j)) : FiniteMeasurablePartition X (n * m) where
  cell k := P.cell ((finProductEquiv n m).symm k).1 ∩ Q.cell ((finProductEquiv n m).symm k).2
  measurable_cell k := cross _ _
  disjoint_cells := by
    intro i j hij x hx hy
    let a := (finProductEquiv n m).symm i
    let b := (finProductEquiv n m).symm j
    by_cases h : a.1 = b.1
    · have h' : a.2 ≠ b.2 := fun hs =>
        hij ((finProductEquiv n m).symm.injective (Prod.ext h hs))
      exact Q.disjoint_cells h' x hx.2 hy.2
    · exact P.disjoint_cells h x hx.1 hy.1
  covers x := by
    obtain ⟨i, hi⟩ := P.covers x
    obtain ⟨j, hj⟩ := Q.covers x
    refine ⟨(finProductEquiv n m) (i, j), ?_⟩
    rw [Equiv.symm_apply_apply]
    exact ⟨hi, hj⟩

theorem eq_index_of_mem_both (P : FiniteMeasurablePartition X n)
    {i j : Fin n} {x : X} (hi : x ∈ P.cell i) (hj : x ∈ P.cell j) : i = j := by
  by_cases h : i = j
  · exact h
  · exact (P.disjoint_cells h x hi hj).elim

theorem measurableSet_inter_subcell (P : FiniteMeasurablePartition X n)
    {s : Set X} (hs : MeasurableSet s) {j : Fin n} (hsub : s ⊆ P.cell j) (i : Fin n) :
    MeasurableSet (P.cell i ∩ s) := by
  by_cases h : i = j
  · subst i
    have he : P.cell j ∩ s = s := Set.ext (fun x => ⟨fun hx => hx.2, fun hx => ⟨hsub hx, hx⟩⟩)
    exact he.symm ▸ hs
  · have he : P.cell i ∩ s = ∅ :=
      Set.ext (fun x => ⟨fun hx => P.disjoint_cells h x hx.1 (hsub hx.2), False.elim⟩)
    exact he.symm ▸ MeasurableSet.empty

/-- Extending the left partition's coefficients to the joint partition preserves its integral. -/
theorem integral_joint_left [Semiring R] [PartialOrder R] [IsOrderedAddMonoid R]
    (μ : FiniteOrderedMeasure X R) (P : FiniteMeasurablePartition X n)
    (Q : FiniteMeasurablePartition X m) (cross : ∀ i j, MeasurableSet (P.cell i ∩ Q.cell j))
    (a : Fin n → R) (stableEq : ∀ x y : R, ¬¬ (x = y) → x = y) :
    (P.joint Q cross).integral μ (fun k => a ((finProductEquiv n m).symm k).1) =
      P.integral μ a := by
  apply Eq.symm
  apply integral_eq_of_agree_on_cross μ ?_ ?_ stableEq
  · intro i k x hx hk
    exact congrArg a (P.eq_index_of_mem_both hx hk.1)
  · intro i k
    exact P.measurableSet_inter_subcell ((P.joint Q cross).measurable_cell k)
      (fun _ hx => hx.1) i

/-- Extending the right partition's coefficients to the joint partition preserves its integral. -/
theorem integral_joint_right [Semiring R] [PartialOrder R] [IsOrderedAddMonoid R]
    (μ : FiniteOrderedMeasure X R) (P : FiniteMeasurablePartition X n)
    (Q : FiniteMeasurablePartition X m) (cross : ∀ i j, MeasurableSet (P.cell i ∩ Q.cell j))
    (b : Fin m → R) (stableEq : ∀ x y : R, ¬¬ (x = y) → x = y) :
    (P.joint Q cross).integral μ (fun k => b ((finProductEquiv n m).symm k).2) =
      Q.integral μ b := by
  apply Eq.symm
  apply integral_eq_of_agree_on_cross μ ?_ ?_ stableEq
  · intro j k x hx hk
    exact congrArg b (Q.eq_index_of_mem_both hx hk.2)
  · intro j k
    exact Q.measurableSet_inter_subcell ((P.joint Q cross).measurable_cell k)
      (fun _ hx => hx.2) j

/-- Addition of simple functions initially presented on different partitions. -/
theorem integral_joint_add [Semiring R] [PartialOrder R] [IsOrderedAddMonoid R]
    (μ : FiniteOrderedMeasure X R) (P : FiniteMeasurablePartition X n)
    (Q : FiniteMeasurablePartition X m) (cross : ∀ i j, MeasurableSet (P.cell i ∩ Q.cell j))
    (a : Fin n → R) (b : Fin m → R) (stableEq : ∀ x y : R, ¬¬ (x = y) → x = y) :
    (P.joint Q cross).integral μ
      (fun k => a ((finProductEquiv n m).symm k).1 + b ((finProductEquiv n m).symm k).2) =
      P.integral μ a + Q.integral μ b := by
  rw [integral_add, integral_joint_left μ P Q cross a stableEq,
    integral_joint_right μ P Q cross b stableEq]

end FiniteMeasurablePartition

end PhiMeans.ChoiceFree
