module

public import PHI1Paper.RationalIntervalGrid
public import PHI1Paper.Native.Geometry.ChoiceFreeCutCompetitorCapture
public import PHI1Paper.Native.Geometry.ChoiceFreeCutLinearInverse
public import PHI1Paper.Native.ChoiceFreeApproximateMinimizer
@[expose] public section

/-! # Rational grids in cut-coordinate cubes

The grid is an explicitly enumerated product of equally spaced rational
nodes. Locatedness covers each cut coordinate, and finite induction
combines the witnesses. The grid depth is found by decidable search over
the rational mesh bound. A supplied modulus and rational objective
enclosures then provide the sampling data used in competitor capture.
-/

namespace PhiMeans.ChoiceFree.CutEuclidean

open Set BracketedReal

local notation "C" => CutReal
local notation "Q" => ConstructiveRational

attribute [local instance 2000] BracketedReal.orderedRingOfStrictLinearOrder

private local instance (priority := 2000) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h

private local instance (priority := 2000) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h

private theorem rational_natCast_mono_grid {i j : ℕ} (h : i ≤ j) : (i : Q) ≤ (j : Q) := by
  induction h with
  | refl => exact le_rfl
  | step h ih =>
    rw [Nat.cast_succ]
    exact ih.trans (le_add_of_nonneg_right (by decide : (0 : Q) ≤ 1))

private theorem cut_natCast_mono_grid {i j : ℕ} (h : i ≤ j) : (i : C) ≤ (j : C) := by
  have hc (k : ℕ) : ofBase (k : Q) = (k : C) := map_natCast (ofBaseRingHom : Q →+* C) k
  rw [← hc i, ← hc j]
  exact ofBase_le_iff.mpr (rational_natCast_mono_grid h)

/-- The closed coordinate cube with rational lower and upper endpoints. -/
def cutRationalCube (n : ℕ) (a b : Q) : Set (Point ConstructiveRational n) :=
  {x | ∀ i, ofBase a ≤ x i ∧ x i ≤ ofBase b}

def allFinFunctions (k : ℕ) : (n : ℕ) → List (Fin n → Fin k)
  | 0 => [Fin.elim0]
  | n + 1 => (List.finRange k).flatMap fun i => (allFinFunctions k n).map (Fin.cons i)

private theorem mem_allFinFunctions (k n : ℕ) (x : Fin n → Fin k) : x ∈ allFinFunctions k n := by
  induction n with
  | zero =>
    have he : x = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [he, allFinFunctions]
    exact List.mem_cons_self
  | succ n ih =>
    rw [allFinFunctions, List.mem_flatMap]
    exact ⟨x 0, List.mem_finRange _, List.mem_map.mpr ⟨Fin.tail x, ih _, Fin.cons_self_tail x⟩⟩

private theorem exists_finFunction_of_forall (n k : ℕ) (P : Fin n → Fin k → Prop)
    (h : ∀ i, ∃ j, P i j) : ∃ f : Fin n → Fin k, ∀ i, P i (f i) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨j, hj⟩ := h 0
    obtain ⟨f, hf⟩ := ih (fun i j' => P i.succ j') (fun i => h i.succ)
    exact ⟨Fin.cons j f, fun i => Fin.cases hj hf i⟩

/-- All rational coordinate tuples in the product grid, in a fixed order. -/
def rationalCubeGrid (n : ℕ) (a b : Q) (m : ℕ) : List (Fin n → Q) :=
  (allFinFunctions (m + 2) n).map fun q i => rationalIntervalGridNode a b m (q i)

private theorem length_allFinFunctions (k n : ℕ) : (allFinFunctions k n).length = k ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [allFinFunctions, List.length_flatMap, List.map_congr_left (g := fun _ => k ^ n)
      (fun i _ => by rw [List.length_map, ih]), List.map_const', List.sum_replicate_nat,
      List.length_finRange, pow_succ, Nat.mul_comm]

/-- The product grid uses exactly `(m + 2)^n` points, counted with
multiplicity when some interval lengths are zero. -/
theorem rationalCubeGrid_length (n : ℕ) (a b : Q) (m : ℕ) :
    (rationalCubeGrid n a b m).length = (m + 2) ^ n := by
  rw [rationalCubeGrid, List.length_map, length_allFinFunctions]

/-- Embed rational coordinate data into the cut coordinate space. -/
def cutOfRationalCoordinates {n : ℕ} (x : Fin n → Q) : Point ConstructiveRational n :=
  fun i => ofBase (x i)

theorem rationalCubeGrid_mem_cube {n m : ℕ} {a b : Q} (hab : a ≤ b)
    {q : Fin n → Q} (hq : q ∈ rationalCubeGrid n a b m) :
    cutOfRationalCoordinates q ∈ cutRationalCube n a b := by
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hq
  intro i
  have h := rationalIntervalGridNode_mem hab (z i)
  exact ⟨ofBase_le_iff.mpr h.1, ofBase_le_iff.mpr h.2⟩

/-- Any cut point in the cube is covered by one grid node simultaneously
in every coordinate. -/
theorem exists_rationalCubeGrid_uniform_near {n : ℕ} {a b : Q} (hab : a ≤ b) (m : ℕ)
    {x : Point ConstructiveRational n} (hx : x ∈ cutRationalCube n a b) :
    ∃ q ∈ rationalCubeGrid n a b m,
      ∀ i, cutDistanceData.dist (x i) (ofBase (q i)) ≤ ofBase (rationalIntervalGridStep a b m) := by
  obtain ⟨z, hz⟩ := exists_finFunction_of_forall n (m + 2)
    (fun i j => cutDistanceData.dist (x i) (ofBase (rationalIntervalGridNode a b m j)) ≤
      ofBase (rationalIntervalGridStep a b m))
    (fun i => exists_rationalIntervalGridNode_near hab m _ (hx i).1 (hx i).2)
  exact ⟨_, List.mem_map.mpr ⟨z, mem_allFinFunctions _ _ z, rfl⟩, hz⟩

private theorem sum_squares_le_grid {n : ℕ} (x : Point ConstructiveRational n) {r : C}
    (hx : ∀ i, cutAbs (x i) ≤ r) (s : List (Fin n)) :
    (s.map fun i => x i * x i).sum ≤ (s.length : C) * (r * r) := by
  induction s with
  | nil => change (0 : C) ≤ 0 * (r * r); rw [zero_mul]
  | cons i t ih =>
    have hi : x i * x i ≤ r * r := by
      rw [← cutAbs_mul_self]
      exact mul_le_mul_of_nonnegative (cutAbs_nonneg _) (cutAbs_nonneg _) (hx i) (hx i)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (BracketedReal.add_le_add hi ih).trans_eq (_root_.add_comm _ _)

/-- The coordinate bound controls the Euclidean norm with the explicit
dimension factor `n+1`. -/
theorem norm_le_coord_bound {n : ℕ} (x : Point ConstructiveRational n) {r : C}
    (hr : 0 ≤ r) (hx : ∀ i, cutAbs (x i) ≤ r) :
    norm x ≤ ((n + 1 : ℕ) : C) * r := by
  have hn : (0 : C) ≤ ((n + 1 : ℕ) : C) := cut_natCast_mono_grid (Nat.zero_le _)
  have hn₂ : (n : C) ≤ ((n + 1 : ℕ) : C) * ((n + 1 : ℕ) : C) := by
    rw [← Nat.cast_mul]
    apply cut_natCast_mono_grid
    exact (Nat.le_succ n).trans (Nat.le_mul_of_pos_right (n + 1) (Nat.succ_pos n))
  have hr₂ : (0 : C) ≤ r * r := cutMul_self_nonneg _
  have h := sum_squares_le_grid x hx (List.finRange n)
  rw [List.length_finRange] at h
  apply le_of_cutMul_self_le_cutMul_self
    ((signedMul_eq_mulNonneg hn hr).symm ▸ mulNonneg_nonneg _ _ hn hr)
  rw [norm_mul_self]
  calc
    _ ≤ (n : C) * (r * r) := h
    _ ≤ (((n + 1 : ℕ) : C) * ((n + 1 : ℕ) : C)) * (r * r) := cut_mul_le_mul_right hn₂ hr₂
    _ = _ := by ring

/-- Euclidean mesh bound for the product grid. -/
def rationalCubeGridMesh (n : ℕ) (a b : Q) (m : ℕ) : Q :=
  ((n + 1 : ℕ) : Q) * rationalIntervalGridStep a b m

theorem exists_rationalCubeGrid_near {n : ℕ} {a b : Q} (hab : a ≤ b) (m : ℕ)
    {x : Point ConstructiveRational n} (hx : x ∈ cutRationalCube n a b) :
    ∃ q ∈ rationalCubeGrid n a b m,
      distanceData.dist x (cutOfRationalCoordinates q) ≤ ofBase (rationalCubeGridMesh n a b m) := by
  obtain ⟨q, hq, hclose⟩ := exists_rationalCubeGrid_uniform_near hab m hx
  refine ⟨q, hq, ?_⟩
  change norm (x - cutOfRationalCoordinates q) ≤ _
  have hcast : ofBase (((n + 1 : ℕ) : Q)) = ((n + 1 : ℕ) : C) :=
    map_natCast (ofBaseRingHom : Q →+* C) _
  rw [rationalCubeGridMesh, ofBase_mul, hcast]
  exact norm_le_coord_bound _ (ofBase_le_iff.mpr (rationalIntervalGridStep_nonnegative hab m)) hclose

theorem exists_small_rationalCubeGridMesh (n : ℕ) (a b : Q) {ε : Q} (hε : 0 < ε) :
    ∃ m : ℕ, rationalCubeGridMesh n a b m < ε := by
  obtain ⟨m, hm⟩ := exists_mul_natReciprocal_lt (((n + 1 : ℕ) : Q) * (b - a)) hε
  refine ⟨m, ?_⟩
  simpa only [rationalCubeGridMesh, rationalIntervalGridStep, _root_.mul_assoc] using hm m le_rfl

/-- The least grid depth with a small enough rational Euclidean mesh.
Search only decides comparisons of rational numbers. -/
def rationalCubeGridDepth (n : ℕ) (a b : Q) (ε : Q) (hε : 0 < ε) : ℕ :=
  Nat.find (exists_small_rationalCubeGridMesh n a b hε)

theorem rationalCubeGridDepth_spec (n : ℕ) (a b : Q) (ε : Q) (hε : 0 < ε) :
    rationalCubeGridMesh n a b (rationalCubeGridDepth n a b ε hε) < ε :=
  Nat.find_spec (exists_small_rationalCubeGridMesh n a b hε)

/-- A deterministic finite Euclidean net of any prescribed positive
rational radius. The points are returned with rational coordinates. -/
def cutRationalCubeNet (n : ℕ) (a b : Q) (ε : Q) (hε : 0 < ε) : List (Fin n → Q) :=
  rationalCubeGrid n a b (rationalCubeGridDepth n a b ε hε)

theorem cutRationalCubeNet_mem_cube {n : ℕ} {a b ε : Q} (hab : a ≤ b) (hε : 0 < ε)
    {q : Fin n → Q} (hq : q ∈ cutRationalCubeNet n a b ε hε) :
    cutOfRationalCoordinates q ∈ cutRationalCube n a b :=
  rationalCubeGrid_mem_cube hab hq

theorem exists_cutRationalCubeNet_near {n : ℕ} {a b ε : Q} (hab : a ≤ b) (hε : 0 < ε)
    {x : Point ConstructiveRational n} (hx : x ∈ cutRationalCube n a b) :
    ∃ q ∈ cutRationalCubeNet n a b ε hε,
      distanceData.dist x (cutOfRationalCoordinates q) ≤ ofBase ε := by
  obtain ⟨q, hq, hn⟩ := exists_rationalCubeGrid_near hab (rationalCubeGridDepth n a b ε hε) hx
  exact ⟨q, hq, hn.trans (ofBase_le_iff.mpr (rationalCubeGridDepth_spec n a b ε hε).le)⟩

variable {n : ℕ}
local notation "V" => Point ConstructiveRational n


/-- A Euclidean speed sublevel is contained in the centered rational cube
with the same radius. -/
theorem mem_cutRationalCube_of_norm_le {R : Q} {x : V} (hx : norm x ≤ ofBase R) :
    x ∈ cutRationalCube n (-R) R := by
  intro i
  have hi := (cutAbs_coordinate_le_norm x i).trans hx
  have hUp := (le_cutAbs (x i)).trans hi
  have hLo := (le_cutAbs (-x i)).trans ((cutAbs_neg (x i)).trans_le hi)
  rw [ofBase_neg]
  refine ⟨?_, hUp⟩
  have hh := BracketedReal.add_le_add hLo (BracketedReal.le_refl (x i - ofBase R))
  refine (le_of_eq ?_).trans (hh.trans_eq ?_) <;> abel

/-- A cut-valued speed bound admits a positive rational coordinate cube
containing its entire Euclidean sublevel. -/
theorem exists_cutRationalCube_containing_norm_sublevel (bound : C) :
    ∃ R : Q, 0 < R ∧ ∀ x : V, norm x ≤ bound → x ∈ cutRationalCube n (-R) R := by
  obtain ⟨R, hR, hbound⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge bound
  exact ⟨R, hR, fun _ hx => mem_cutRationalCube_of_norm_le (hx.trans hbound)⟩


/-- Approximate minimization at any rational tolerance needs only the
propositional uniform modulus. Rational objective enclosures are used
finitely inside the proof at the requested precision. -/
theorem exists_cutRationalCube_approximateMinimizer (f : V → C) {a b : Q} (hab : a ≤ b)
    (hmod : CutUniformScalarModulus distanceData (cutRationalCube n a b) f) {ε : Q} (hε : 0 < ε) :
    ∃ z ∈ cutRationalCube n a b, ∀ x ∈ cutRationalCube n a b, f z ≤ f x + ofBase ε := by
  have hnonempty : (cutRationalCube n a b).Nonempty :=
    ⟨cutOfRationalCoordinates (fun _ => a), fun _ => ⟨BracketedReal.le_refl _, ofBase_le_iff.mpr hab⟩⟩
  unfold CutUniformScalarModulus at hmod
  refine @exists_approximateMinimizer_of_finite_nets V Q _ _ _ _ distanceData f _
    hnonempty (fun r hr => ?_) hmod ε hε
  refine ⟨(cutRationalCubeNet n a b r hr).map cutOfRationalCoordinates, ?_, ?_⟩
  · intro y hy
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
    exact cutRationalCubeNet_mem_cube hab hr hq
  · intro x hx
    obtain ⟨q, hq, hdist⟩ := exists_cutRationalCubeNet_near hab hr hx
    exact ⟨cutOfRationalCoordinates q, List.mem_map.mpr ⟨q, hq, rfl⟩, hdist⟩

/-- Rational enclosures for evaluation at rational coordinate tuples. The
data specify their rational lower endpoints at each requested tolerance. -/
structure CutRationalObjectiveEnclosure (f : V → C) (a b : Q) where
  lowerBound : ℕ → (Fin n → Q) → Q
  spec : ∀ k (q : Fin n → Q), cutOfRationalCoordinates q ∈ cutRationalCube n a b →
    ofBase (lowerBound k q) ≤ f (cutOfRationalCoordinates q) ∧
      f (cutOfRationalCoordinates q) ≤ ofBase (lowerBound k q + natReciprocal k)

/-- Build actual objective nets from the supplied coordinate modulus and
rational sample enclosures. There is no separate finite-net hypothesis. -/
def cutObjectiveNetsOfRationalCube (f : V → C) {a b : Q} (hab : a ≤ b)
    (δ : ℕ → Q) (hδ : ∀ k, 0 < δ k)
    (hmod : ∀ k, ∀ x ∈ cutRationalCube n a b, ∀ y ∈ cutRationalCube n a b,
      distanceData.dist x y ≤ ofBase (δ k) → f x ≤ f y + ofBase (natReciprocal k))
    (E : CutRationalObjectiveEnclosure f a b) : CutObjectiveNets distanceData (cutRationalCube n a b) f := by
  let sample (k : ℕ) (q : Fin n → Q) := (cutOfRationalCoordinates q, E.lowerBound k q)
  let qa : Fin n → Q := fun _ => a
  let tail (k : ℕ) := (cutRationalCubeNet n a b (δ k) (hδ k)).map (sample k)
  have hqa : cutOfRationalCoordinates qa ∈ cutRationalCube n a b :=
    fun _ => ⟨BracketedReal.le_refl _, ofBase_le_iff.mpr hab⟩
  have hsample (k : ℕ) (z : V × Q) (hz : z ∈ sample k qa :: tail k) :
      ∃ q : Fin n → Q, cutOfRationalCoordinates q ∈ cutRationalCube n a b ∧ sample k q = z := by
    rcases List.mem_cons.mp hz with he | ht
    · exact ⟨qa, hqa, he.symm⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
      exact ⟨q, cutRationalCubeNet_mem_cube hab (hδ k) hq, rfl⟩
  refine ⟨fun k => sample k qa, tail, δ, ?_, ?_, ?_, hmod⟩
  · intro k z hz
    obtain ⟨q, hq, rfl⟩ := hsample k z hz
    exact hq
  · intro k x hx
    obtain ⟨q, hq, hn⟩ := exists_cutRationalCubeNet_near hab (hδ k) hx
    exact ⟨sample k q, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q, hq, rfl⟩), hn⟩
  · intro k z hz
    obtain ⟨q, hq, rfl⟩ := hsample k z hz
    exact E.spec k q hq

/-- A rational upper bound on the objective's Lipschitz coefficient gives
the modulus in the objective-net construction. -/
def cutObjectiveNetsOfRationalCube_lipschitz (f : V → C) {a b : Q} (hab : a ≤ b)
    {L : C} (hL : 0 ≤ L) {B : Q} (hB : 0 < B) (hLB : L ≤ ofBase B)
    (hLip : ∀ x ∈ cutRationalCube n a b, ∀ y ∈ cutRationalCube n a b,
      f x ≤ f y + L * distanceData.dist x y)
    (E : CutRationalObjectiveEnclosure f a b) : CutObjectiveNets distanceData (cutRationalCube n a b) f := by
  let δ (k : ℕ) := fieldRatio (natReciprocal k) B
  have hδ (k : ℕ) : 0 < δ k := fieldRatio_pos (natReciprocal_pos k) hB
  refine cutObjectiveNetsOfRationalCube f hab δ hδ (fun k x hx y hy hxy => ?_) E
  refine (hLip x hx y hy).trans (BracketedReal.add_le_add (BracketedReal.le_refl _) ?_)
  calc
    _ ≤ L * ofBase (δ k) := cut_mul_le_mul_left hxy hL
    _ ≤ ofBase B * ofBase (δ k) := cut_mul_le_mul_right hLB (ofBase_le_iff.mpr (hδ k).le)
    _ = ofBase (natReciprocal k) := by
      rw [mul_comm, ← ofBase_mul]
      exact congrArg ofBase (fieldRatio_mul_cancel _ _ hB.ne')


end PhiMeans.ChoiceFree.CutEuclidean
