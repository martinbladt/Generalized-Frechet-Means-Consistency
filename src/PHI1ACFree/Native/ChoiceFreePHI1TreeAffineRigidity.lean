module

public import PHI1ACFree.Native.ChoiceFreeSimpleIntegral
public import PHI1ACFree.Native.ChoiceFreeSummableBounds
public import PHI1ACFree.Native.ChoiceFreeTreeClusterRelabeling
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

@[expose] public section

/-! # The general-dimensional affine rigidity step in PHI1 Appendix E

The pair-cluster points are `(1-e_i)/(N-1)`.  We construct the actual affine
slice `sum x_i = 1`, over any commutative ring with an explicitly supplied
inverse of `N-1`, and prove its barycentric coordinate formula and affine
rigidity.  The cut-real inverse is supplied by a constructive rational.

The last theorem connects this affine result to the already checked finite
cluster relabeling theorem.  It remains conditional on the geometric steps
which recover the cluster action from a cellular isometry; it does not assert
the complete ultrametric symmetry proposition.
-/

namespace PhiMeans.ChoiceFree.TreeAffine

variable {K : Type*} [CommRing K] {N : ℕ}

private theorem sumFin_sub {R : Type*} [AddCommGroup R] {n : ℕ}
    (f g : Fin n → R) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  induction n with
  | zero => exact (sub_self 0).symm
  | succ n ih =>
    change (f 0 - g 0) + sumFin (fun i : Fin n => f i.succ - g i.succ) =
      (f 0 + sumFin (fun i : Fin n => f i.succ)) -
        (g 0 + sumFin (fun i : Fin n => g i.succ))
    rw [ih]
    abel

private theorem sumFin_const (n : ℕ) (a : K) :
    sumFin (fun _ : Fin n => a) = (n : K) * a := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact (zero_mul a).symm
  | succ n ih =>
    change a + sumFin (fun _ : Fin n => a) = (↑(n+1) : K) * a
    rw [ih, Nat.cast_add, Nat.cast_one]
    ring

private theorem sumFin_mul_right {n : ℕ} (f : Fin n → K) (a : K) :
    sumFin (fun i => f i * a) = sumFin f * a := by
  calc
    _ = sumFin (fun i => a * f i) := sumFin_congr (fun _ => mul_comm _ _)
    _ = a * sumFin f := sumFin_mul_left a f
    _ = _ := mul_comm _ _

theorem sumFin_single {R : Type*} [AddCommMonoid R]
    {n : ℕ} (i : Fin n) (a : R) :
    sumFin (fun j => if j = i then a else 0) = a := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · change (if (0 : Fin (n+1)) = 0 then a else 0) +
        sumFin (fun j : Fin n => if j.succ = 0 then a else 0) = a
      rw [if_pos rfl]
      have h : (fun j : Fin n => if j.succ = 0 then a else 0) = fun _ => 0 :=
        funext (fun j => if_neg (Fin.succ_ne_zero j))
      rw [h, sumFin_zero, add_zero]
    · change (if (0 : Fin (n+1)) = k.succ then a else 0) +
        sumFin (fun j : Fin n => if j.succ = k.succ then a else 0) = a
      rw [if_neg (Ne.symm (Fin.succ_ne_zero k)), zero_add]
      have h : (fun j : Fin n => if j.succ = k.succ then a else 0) =
          fun j => if j = k then a else 0 := by
        funext j
        simp only [Fin.succ_inj]
      rw [h, ih]

/-- The point with zero in coordinate `i` and the common value `c` elsewhere.
For `c = 1/(N-1)` this is exactly the article's pair-cluster vertex. -/
def pairVertex (c : K) (i : Fin N) : Fin N → K :=
  fun j => c - if j = i then c else 0

theorem pairVertex_self (c : K) (i : Fin N) : pairVertex c i i = 0 := by
  unfold pairVertex
  rw [if_pos rfl, sub_self]

theorem pairVertex_other (c : K) (i j : Fin N) (h : j ≠ i) :
    pairVertex c i j = c := by
  unfold pairVertex
  rw [if_neg h, sub_zero]

theorem pairVertex_sum (c : K) (i : Fin N) :
    sumFin (pairVertex c i) = ((N : K)-1)*c := by
  unfold pairVertex
  rw [sumFin_sub, sumFin_const, sumFin_single]
  ring

/-- Evaluation of an arbitrary linear combination of the pair vertices. -/
theorem pairVertex_combination_apply (c : K) (w : Fin N → K) (j : Fin N) :
    sumFin (fun i => w i * pairVertex c i j) = c * (sumFin w - w j) := by
  have hsingle : (fun i => w i * (if j = i then c else 0)) =
      fun i => if i = j then w j * c else 0 := by
    funext i
    by_cases h : i = j
    · subst i
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg (Ne.symm h), if_neg h, mul_zero]
  calc
    _ = sumFin (fun i => w i*c - w i*(if j=i then c else 0)) :=
      sumFin_congr (fun _ => mul_sub _ _ _)
    _ = sumFin w*c - w j*c := by
      rw [sumFin_sub, sumFin_mul_right, hsingle, sumFin_single]
    _ = _ := by ring

/-- The explicit affine coordinates of a point in the sum-one slice. -/
def barycentric (x : Fin N → K) : Fin N → K :=
  fun i => 1 - ((N : K)-1)*x i

theorem barycentric_sum {x : Fin N → K} (hx : sumFin x = 1) :
    sumFin (barycentric x) = 1 := by
  unfold barycentric
  rw [sumFin_sub, sumFin_const, sumFin_mul_left, hx]
  ring

/-- Every point of the actual slice has the stated affine representation. -/
theorem pairVertex_reconstruction (c : K) (hc : ((N : K)-1)*c = 1)
    {x : Fin N → K} (hx : sumFin x = 1) (j : Fin N) :
    sumFin (fun i => barycentric x i * pairVertex c i j) = x j := by
  rw [pairVertex_combination_apply, barycentric_sum hx]
  unfold barycentric
  calc
    c * (1-(1-((N : K)-1)*x j)) = (((N : K)-1)*c)*x j := by ring
    _ = x j := by rw [hc, one_mul]

/-- Equality of combinations with equal total weight forces equal coefficients.
This is the affine independence assertion, for arbitrary finite dimension. -/
theorem pairVertex_coefficients_unique (c : K) (hc : ((N : K)-1)*c = 1)
    {w u : Fin N → K} (hsum : sumFin w = sumFin u)
    (heq : ∀ j, sumFin (fun i => w i * pairVertex c i j) =
      sumFin (fun i => u i * pairVertex c i j)) : w = u := by
  funext j
  have h := congrArg (fun z : K => ((N : K)-1)*z) (heq j)
  rw [pairVertex_combination_apply, pairVertex_combination_apply,
    ← mul_assoc, hc, one_mul, ← mul_assoc, hc, one_mul, hsum] at h
  have h' := congrArg (fun z : K => sumFin u-z) h
  simpa only [sub_sub_cancel] using h'

/-- The genuine direction module of the sum-one hyperplane. -/
def zeroSum (K : Type*) [CommRing K] (N : ℕ) : Submodule K (Fin N → K) where
  carrier := {x : Fin N → K | sumFin x = 0}
  zero_mem' := sumFin_zero N
  add_mem' := by
    intro x y hx hy
    change sumFin (fun i => x i+y i) = 0
    rw [sumFin_add, hx, hy, add_zero]
  smul_mem' := by
    intro a x hx
    change sumFin (fun i => a*x i) = 0
    rw [sumFin_mul_left, hx, mul_zero]

/-- The actual hyperplane, rather than a predicate supplied to an ambient map. -/
abbrev Slice (K : Type*) [CommRing K] (N : ℕ) := {x : Fin N → K // sumFin x = 1}

instance [NeZero N] : Nonempty (Slice K N) :=
  ⟨⟨fun i => if i = 0 then 1 else 0, sumFin_single (0 : Fin N) 1⟩⟩

/-- Translation and subtraction are pointwise on the concrete sum-one slice. -/
instance [NeZero N] : AddTorsor (zeroSum K N) (Slice K N) where
  vadd v p := ⟨fun j => v.1 j+p.1 j, by
    have hv : sumFin v.1 = 0 := v.2
    rw [sumFin_add, hv, p.2, zero_add]⟩
  zero_vadd p := Subtype.ext (funext (fun _ => zero_add _))
  add_vadd a b p := Subtype.ext (funext (fun _ => add_assoc _ _ _))
  vsub p q := ⟨fun j => p.1 j-q.1 j, by
    change sumFin (fun j => p.1 j-q.1 j) = 0
    rw [sumFin_sub, p.2, q.2, sub_self]⟩
  vsub_vadd' p q := Subtype.ext (funext (fun _ => sub_add_cancel _ _))
  vadd_vsub' v p := Subtype.ext (funext (fun _ => add_sub_cancel_right _ _))
  nonempty := inferInstance

/-- A pair-cluster point, as a point of the actual hyperplane. -/
def sliceVertex (c : K) (hc : ((N : K)-1)*c = 1) (i : Fin N) : Slice K N :=
  ⟨pairVertex c i, (pairVertex_sum c i).trans hc⟩

section AffineCombinations

variable {V W P Q : Type*}
  [AddCommGroup V] [Module K V] [AddTorsor V P]
  [AddCommGroup W] [Module K W] [AddTorsor W Q]

/-- A finite affine combination with a specified base point.  No point is chosen. -/
def combination (a : P) (p : Fin N → P) (w : Fin N → K) : P :=
  (sumFin (fun i => w i • (p i -ᵥ a))) +ᵥ a

private theorem linear_sumFin (L : V →ₗ[K] W) {n : ℕ} (f : Fin n → V) :
    L (sumFin f) = sumFin (fun i => L (f i)) := by
  induction n with
  | zero => exact L.map_zero
  | succ n ih =>
    change L (f 0+sumFin (fun i : Fin n => f i.succ)) =
      L (f 0)+sumFin (fun i : Fin n => L (f i.succ))
    rw [L.map_add, ih]

/-- A standard `AffineMap` preserves the explicit finite combination. -/
theorem map_combination (T : P →ᵃ[K] Q) (a : P) (p : Fin N → P) (w : Fin N → K) :
    T (combination a p w) = combination (T a) (fun i => T (p i)) w := by
  unfold combination
  rw [T.map_vadd, linear_sumFin]
  apply congrArg (fun v => v +ᵥ T a)
  apply sumFin_congr
  intro i
  rw [T.linear.map_smul, T.linearMap_vsub]

end AffineCombinations

private theorem sumFin_zeroSum_apply {n : ℕ} (f : Fin n → zeroSum K N) (j : Fin N) :
    (sumFin f).1 j = sumFin (fun i => (f i).1 j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (f 0).1 j+(sumFin (fun i : Fin n => f i.succ)).1 j =
      (f 0).1 j+sumFin (fun i : Fin n => (f i.succ).1 j)
    rw [ih]

private theorem combination_apply [NeZero N] (a : Slice K N)
    (p : Fin N → Slice K N) (w : Fin N → K) (j : Fin N) :
    (combination a p w).1 j =
      sumFin (fun i => w i*((p i).1 j-a.1 j))+a.1 j := by
  change (sumFin (fun i => w i • (p i -ᵥ a : zeroSum K N))).1 j + a.1 j = _
  rw [sumFin_zeroSum_apply]
  rfl

/-- Reconstruction inside the actual affine torsor, from any specified base point. -/
theorem sliceVertex_reconstruction [NeZero N] (c : K) (hc : ((N : K)-1)*c = 1)
    (x a : Slice K N) :
    combination a (sliceVertex c hc) (barycentric x.1) = x := by
  apply Subtype.ext
  funext j
  rw [combination_apply]
  change sumFin (fun i => barycentric x.1 i*(pairVertex c i j-a.1 j))+a.1 j = x.1 j
  have h := sumFin_congr (fun i : Fin N => mul_sub (barycentric x.1 i)
    (pairVertex c i j) (a.1 j))
  rw [h, sumFin_sub, sumFin_mul_right, pairVertex_reconstruction c hc x.2,
    barycentric_sum x.2, one_mul, sub_add_cancel]

/-- An affine map defined only on the hyperplane is determined by the pair
vertices.  No affine extension to the ambient vector space is assumed. -/
theorem affineMaps_ext_pairVertices [NeZero N]
    {W Q : Type*} [AddCommGroup W] [Module K W] [AddTorsor W Q]
    (c : K) (hc : ((N : K)-1)*c = 1)
    (T U : Slice K N →ᵃ[K] Q)
    (h : ∀ i, T (sliceVertex c hc i) = U (sliceVertex c hc i)) : T = U := by
  apply AffineMap.ext
  intro x
  let a := sliceVertex c hc (0 : Fin N)
  have hbase : T a = U a := h 0
  calc
    T x = T (combination a (sliceVertex c hc) (barycentric x.1)) :=
      congrArg T (sliceVertex_reconstruction c hc x a).symm
    _ = combination (T a) (fun i => T (sliceVertex c hc i)) (barycentric x.1) :=
      map_combination T a _ _
    _ = combination (U a) (fun i => U (sliceVertex c hc i)) (barycentric x.1) := by
      rw [hbase, funext h]
    _ = U (combination a (sliceVertex c hc) (barycentric x.1)) :=
      (map_combination U a _ _).symm
    _ = U x := congrArg U (sliceVertex_reconstruction c hc x a)

/-- The standard basis points belong to the sum-one slice. -/
def basisPoint (i : Fin N) : Slice K N :=
  ⟨fun j => if j = i then 1 else 0, sumFin_single i 1⟩

private theorem sumFin_function_apply {n : ℕ} (f : Fin n → (Fin N → K)) (j : Fin N) :
    sumFin f j = sumFin (fun i => f i j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f 0 j+sumFin (fun i : Fin n => f i.succ) j =
      f 0 j+sumFin (fun i : Fin n => f i.succ j)
    rw [ih]

/-- The slice linearly spans the ambient coordinate space, constructively. -/
theorem basisPoint_linear_reconstruction (x : Fin N → K) :
    sumFin (fun i => x i • (basisPoint i : Slice K N).1) = x := by
  funext j
  rw [sumFin_function_apply]
  have h : (fun i => x i * (if j = i then 1 else 0)) =
      fun i => if i = j then x j else 0 := by
    funext i
    by_cases he : i = j
    · subst i
      rw [if_pos rfl, if_pos rfl, mul_one]
    · rw [if_neg (Ne.symm he), if_neg he, mul_zero]
  change sumFin (fun i => x i * (if j = i then 1 else 0)) = x j
  rw [h, sumFin_single]

/-- The final linear-span step for the conical symmetry statement: agreement
on the sum-one slice forces agreement on the entire ambient space. -/
theorem linearMaps_ext_slice {W : Type*} [AddCommGroup W] [Module K W]
    (L M : (Fin N → K) →ₗ[K] W)
    (h : ∀ x : Slice K N, L x.1 = M x.1) : L = M := by
  apply LinearMap.ext
  intro x
  calc
    L x = L (sumFin (fun i => x i • (basisPoint i : Slice K N).1)) :=
      congrArg L (basisPoint_linear_reconstruction x).symm
    _ = sumFin (fun i => x i • L (basisPoint i : Slice K N).1) := by
      rw [linear_sumFin]
      apply sumFin_congr
      intro i
      exact L.map_smul _ _
    _ = sumFin (fun i => x i • M (basisPoint i : Slice K N).1) :=
      sumFin_congr (fun i => congrArg (fun z => x i • z) (h (basisPoint i)))
    _ = M (sumFin (fun i => x i • (basisPoint i : Slice K N).1)) := by
      rw [linear_sumFin]
      apply sumFin_congr
      intro i
      exact (M.map_smul _ _).symm
    _ = M x := congrArg M (basisPoint_linear_reconstruction x)

/-- A native cut-real reciprocal for every dimension at least two. -/
def cutVertexScale (m : ℕ) : CutReal := BracketedReal.ofBase (natReciprocal m)

theorem cutVertexScale_inverse (m : ℕ) :
    ((((m+2 : ℕ) : CutReal)-1)*cutVertexScale m) = 1 := by
  have hcast : (((m+2 : ℕ) : CutReal)-1) =
      BracketedReal.ofBase (((m+1 : ℕ) : ConstructiveRational)) := by
    rw [← BracketedReal.ofBaseRingHom_apply,
      map_natCast, Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  rw [hcast, cutVertexScale, ← BracketedReal.ofBase_mul, mul_comm,
    natReciprocal_mul_cast]
  rfl

/-- Native cut-real affine rigidity in every dimension `m+2`. -/
theorem cut_affineMaps_ext_pairVertices (m : ℕ)
    (T U : Slice CutReal (m+2) →ᵃ[CutReal] Slice CutReal (m+2))
    (h : ∀ i, T (sliceVertex (cutVertexScale m) (cutVertexScale_inverse m) i) =
      U (sliceVertex (cutVertexScale m) (cutVertexScale_inverse m) i)) : T = U :=
  affineMaps_ext_pairVertices _ _ T U h

open TreeClusters

/-- The arbitrary-leaf combinatorial reconstruction and the affine rigidity
step compose.  The coordinate pairs are explicitly enumerated, and the natural
leaf action is supplied as affine maps with its cluster-vertex equivariance.

The assumptions on `π` are exactly the geometric information still to be
derived from the cellular isometry in the complete proposition.  No finite
bound on the number of leaves is used. -/
theorem clusterRelabeling_determines_affineMap [NeZero N] {n : ℕ} (hn : 3 ≤ n)
    (c : K) (hc : ((N : K)-1)*c = 1)
    (pairs : Fin N ≃ {A : Finset (Fin n) // A.card = 2})
    (vertex : Finset (Fin n) → Slice K N)
    (hpair : ∀ i, vertex (pairs i).1 = sliceVertex c hc i)
    (action : Equiv.Perm (Fin n) → (Slice K N →ᵃ[K] Slice K N))
    (haction : ∀ σ A, IsCl A →
      action σ (vertex A) = vertex (A.map σ.toEmbedding))
    (T : Slice K N →ᵃ[K] Slice K N)
    (π : Finset (Fin n) → Finset (Fin n))
    (hcl : ∀ A, IsCl A → IsCl (π A))
    (hcard : ∀ A, IsCl A → (π A).card = A.card)
    (hinj : ∀ A B, IsCl A → IsCl B → π A = π B → A = B)
    (hcomp : ∀ A, IsCl A → ∀ i : Fin n,
      Compat (π A) (π (coSingleton i)) ↔ Compat A (coSingleton i))
    (hT : ∀ A, IsCl A → T (vertex A) = vertex (π A)) :
    ∃! σ : Equiv.Perm (Fin n),
      (∀ A, IsCl A → π A = A.map σ.toEmbedding) ∧ T = action σ := by
  obtain ⟨σ, hσ⟩ := relabeling_of_compat hn π hcl hcard hinj hcomp
  have hmap : T = action σ := by
    apply affineMaps_ext_pairVertices c hc
    intro i
    have hvalid : IsCl (pairs i).1 := by
      constructor
      · exact le_of_eq (pairs i).2.symm
      · rw [(pairs i).2]
        omega
    rw [← hpair i, hT _ hvalid, hσ _ hvalid, haction σ _ hvalid]
  refine ⟨σ, ⟨hσ, hmap⟩, ?_⟩
  intro τ hτ
  exact relabeling_unique hn π τ σ hτ.1 hσ

end PhiMeans.ChoiceFree.TreeAffine
