module

public import PHI1ACFree.Native.ChoiceFreePHI1TreeAffineRigidity
@[expose] public section

/-! # The actual coordinate action of leaf relabelings

Finite sums are invariant under a supplied finite permutation, proved by
interchanging two explicit Kronecker sums.  This constructs the actual affine
coordinate action on the sum-one slice, with an explicit inverse and preservation
of the Euclidean quadratic form.  Relabeling unordered leaf pairs then supplies
the leaf action without an assumed action or an assumed equivariance law.

A coordinate enumeration of the two-element leaf sets is explicit data.  The
final reconstruction theorem still assumes the cluster map extracted from a
cellular symmetry; it does not assert that this geometric extraction is done.
-/

namespace PhiMeans.ChoiceFree.TreeLeafAction

open TreeAffine TreeClusters

variable {N n : ℕ}

/-- Finite permutation invariance without a chosen enumeration or a generic
`Finset.univ` sum. The two index orders are interchanged directly. -/
theorem sumFin_permutation {R : Type*} [AddCommMonoid R]
    (e : Equiv.Perm (Fin N)) (f : Fin N → R) :
    sumFin (fun i => f (e i)) = sumFin f := by
  have hcolumn (j : Fin N) :
      (fun i => if j = e i then f (e i) else 0) =
        fun i => if i = e.symm j then f j else 0 := by
    funext i
    by_cases h : i = e.symm j
    · subst i
      rw [Equiv.apply_symm_apply, if_pos rfl, if_pos rfl]
    · have hje : j ≠ e i := by
        intro he
        apply h
        calc
          i = e.symm (e i) := (e.symm_apply_apply i).symm
          _ = e.symm j := congrArg e.symm he.symm
      rw [if_neg hje, if_neg h]
  calc
    _ = sumFin (fun i => sumFin (fun j => if j = e i then f (e i) else 0)) :=
      sumFin_congr (fun i => (TreeAffine.sumFin_single (e i) (f (e i))).symm)
    _ = sumFin (fun j => sumFin (fun i => if j = e i then f (e i) else 0)) :=
      sumFin_swap _
    _ = sumFin f := by
      apply sumFin_congr
      intro j
      rw [hcolumn, TreeAffine.sumFin_single]

variable {K : Type*} [CommRing K]

/-- The coordinate permutation uses the inverse permutation on indices. -/
def coordinateLinear (e : Equiv.Perm (Fin N)) : (Fin N → K) →ₗ[K] (Fin N → K) where
  toFun x := fun i => x (e.symm i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coordinateLinear_sum (e : Equiv.Perm (Fin N)) (x : Fin N → K) :
    sumFin (coordinateLinear e x) = sumFin x :=
  sumFin_permutation e.symm x

/-- Restriction of the coordinate permutation to zero-sum directions. -/
def coordinateDirection (e : Equiv.Perm (Fin N)) : zeroSum K N →ₗ[K] zeroSum K N where
  toFun v := ⟨coordinateLinear e v.1, by
    change sumFin (coordinateLinear e v.1) = 0
    exact (coordinateLinear_sum e v.1).trans v.2⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- The actual affine coordinate permutation on the sum-one hyperplane. -/
def coordinateAffine [NeZero N] (e : Equiv.Perm (Fin N)) :
    Slice K N →ᵃ[K] Slice K N where
  toFun x := ⟨coordinateLinear e x.1, (coordinateLinear_sum e x.1).trans x.2⟩
  linear := coordinateDirection e
  map_vadd' _ _ := Subtype.ext rfl

theorem coordinateAffine_apply [NeZero N] (e : Equiv.Perm (Fin N))
    (x : Slice K N) (i : Fin N) :
    (coordinateAffine (K := K) e x).1 i = x.1 (e.symm i) := rfl

theorem coordinateAffine_refl [NeZero N] :
    coordinateAffine (K := K) (Equiv.refl (Fin N)) = AffineMap.id K (Slice K N) := by
  apply AffineMap.ext
  intro x
  exact Subtype.ext rfl

theorem coordinateAffine_trans [NeZero N] (e f : Equiv.Perm (Fin N)) :
    coordinateAffine (K := K) (e.trans f) =
      (coordinateAffine (K := K) f).comp (coordinateAffine (K := K) e) := by
  apply AffineMap.ext
  intro x
  exact Subtype.ext rfl

theorem coordinateAffine_left_inverse [NeZero N] (e : Equiv.Perm (Fin N))
    (x : Slice K N) :
    coordinateAffine (K := K) e.symm (coordinateAffine (K := K) e x) = x := by
  apply Subtype.ext
  funext i
  change x.1 (e.symm (e i)) = x.1 i
  rw [Equiv.symm_apply_apply]

/-- Bijectivity comes with its inverse; no inverse is selected. -/
def coordinateEquiv [NeZero N] (e : Equiv.Perm (Fin N)) : Slice K N ≃ Slice K N where
  toFun := coordinateAffine (K := K) e
  invFun := coordinateAffine (K := K) e.symm
  left_inv := coordinateAffine_left_inverse (K := K) e
  right_inv := coordinateAffine_left_inverse (K := K) e.symm

/-- Coordinate form of the Euclidean inner product. -/
def dot (x y : Fin N → K) : K := sumFin (fun i => x i*y i)

/-- Coordinate form of the squared Euclidean distance. -/
def squaredDistance (x y : Fin N → K) : K := sumFin (fun i => (x i-y i)^2)

theorem coordinateLinear_dot (e : Equiv.Perm (Fin N)) (x y : Fin N → K) :
    dot (coordinateLinear e x) (coordinateLinear e y) = dot x y :=
  sumFin_permutation e.symm (fun i => x i*y i)

theorem coordinateLinear_squaredDistance (e : Equiv.Perm (Fin N)) (x y : Fin N → K) :
    squaredDistance (coordinateLinear e x) (coordinateLinear e y) = squaredDistance x y :=
  sumFin_permutation e.symm (fun i => (x i-y i)^2)

/-- Equivariance of the actual pair vertices under coordinate permutations. -/
theorem coordinateAffine_pairVertex [NeZero N] (e : Equiv.Perm (Fin N))
    (c : K) (hc : ((N : K)-1)*c = 1) (i : Fin N) :
    coordinateAffine (K := K) e (sliceVertex c hc i) = sliceVertex c hc (e i) := by
  apply Subtype.ext
  funext j
  change (c - if e.symm j = i then c else 0) =
    c - if j = e i then c else 0
  by_cases h : j = e i
  · subst j
    rw [Equiv.symm_apply_apply, if_pos rfl, if_pos rfl]
  · have hi : e.symm j ≠ i := by
      intro he
      apply h
      calc
        j = e (e.symm j) := (e.apply_symm_apply j).symm
        _ = e i := congrArg e he
    rw [if_neg hi, if_neg h]

/-- Unordered pairs are the actual two-element leaf sets. -/
abbrev LeafPair (n : ℕ) := {A : Finset (Fin n) // A.card = 2}

theorem native_map_card (A : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    (A.map σ.toEmbedding).card = A.card := Multiset.card_map σ A.val

theorem native_map_roundTrip (A : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    (A.map σ.toEmbedding).map σ.symm.toEmbedding = A := by
  apply Finset.eq_of_veq
  change Multiset.map σ.symm (Multiset.map σ A.val) = A.val
  rw [Multiset.map_map]
  have h : (σ.symm ∘ σ) = id := funext (fun i => σ.symm_apply_apply i)
  rw [h, Multiset.map_id]

theorem native_map_refl (A : Finset (Fin n)) :
    A.map (Equiv.refl (Fin n)).toEmbedding = A :=
  Finset.eq_of_veq (Multiset.map_id A.val)

theorem native_map_trans (A : Finset (Fin n)) (σ τ : Equiv.Perm (Fin n)) :
    (A.map σ.toEmbedding).map τ.toEmbedding = A.map (σ.trans τ).toEmbedding :=
  Finset.eq_of_veq (Multiset.map_map τ σ A.val)

/-- The permutation of unordered pairs induced by an actual leaf permutation. -/
def pairPermutation (σ : Equiv.Perm (Fin n)) : Equiv.Perm (LeafPair n) where
  toFun A := ⟨A.1.map σ.toEmbedding, (native_map_card A.1 σ).trans A.2⟩
  invFun A := ⟨A.1.map σ.symm.toEmbedding, (native_map_card A.1 σ.symm).trans A.2⟩
  left_inv A := Subtype.ext (native_map_roundTrip A.1 σ)
  right_inv A := Subtype.ext (native_map_roundTrip A.1 σ.symm)

/-- Transport the leaf-pair permutation to the supplied coordinate enumeration. -/
def leafCoordinatePermutation (pairs : Fin N ≃ LeafPair n) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin N) :=
  (pairs.trans (pairPermutation σ)).trans pairs.symm

theorem leafCoordinatePermutation_pair (pairs : Fin N ≃ LeafPair n)
    (σ : Equiv.Perm (Fin n)) (i : Fin N) :
    (pairs (leafCoordinatePermutation pairs σ i)).1 = (pairs i).1.map σ.toEmbedding := by
  change (pairs (pairs.symm (pairPermutation σ (pairs i)))).1 = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem leafCoordinatePermutation_refl (pairs : Fin N ≃ LeafPair n) :
    leafCoordinatePermutation pairs (Equiv.refl (Fin n)) = Equiv.refl (Fin N) := by
  apply Equiv.ext
  intro i
  apply pairs.injective
  apply Subtype.ext
  rw [leafCoordinatePermutation_pair, native_map_refl]
  rfl

theorem leafCoordinatePermutation_trans (pairs : Fin N ≃ LeafPair n)
    (σ τ : Equiv.Perm (Fin n)) :
    leafCoordinatePermutation pairs (σ.trans τ) =
      (leafCoordinatePermutation pairs σ).trans (leafCoordinatePermutation pairs τ) := by
  apply Equiv.ext
  intro i
  apply pairs.injective
  apply Subtype.ext
  change (pairs (leafCoordinatePermutation pairs (σ.trans τ) i)).1 =
    (pairs (leafCoordinatePermutation pairs τ (leafCoordinatePermutation pairs σ i))).1
  rw [leafCoordinatePermutation_pair, leafCoordinatePermutation_pair,
    leafCoordinatePermutation_pair, native_map_trans]

/-- The actual leaf relabeling as an affine map of the sum-one hyperplane. -/
def leafAffine [NeZero N] (pairs : Fin N ≃ LeafPair n) (σ : Equiv.Perm (Fin n)) :
    Slice K N →ᵃ[K] Slice K N := coordinateAffine (K := K) (leafCoordinatePermutation pairs σ)

/-- The same leaf action with its explicit inverse on points. -/
def leafEquiv [NeZero N] (pairs : Fin N ≃ LeafPair n) (σ : Equiv.Perm (Fin n)) :
    Slice K N ≃ Slice K N := coordinateEquiv (K := K) (leafCoordinatePermutation pairs σ)

theorem leafAffine_refl [NeZero N] (pairs : Fin N ≃ LeafPair n) :
    leafAffine (K := K) pairs (Equiv.refl (Fin n)) = AffineMap.id K (Slice K N) := by
  rw [leafAffine, leafCoordinatePermutation_refl, coordinateAffine_refl]

theorem leafAffine_trans [NeZero N] (pairs : Fin N ≃ LeafPair n)
    (σ τ : Equiv.Perm (Fin n)) :
    leafAffine (K := K) pairs (σ.trans τ) =
      (leafAffine (K := K) pairs τ).comp (leafAffine (K := K) pairs σ) := by
  rw [leafAffine, leafCoordinatePermutation_trans, coordinateAffine_trans]
  rfl

theorem leafAffine_squaredDistance [NeZero N] (pairs : Fin N ≃ LeafPair n)
    (σ : Equiv.Perm (Fin n)) (x y : Slice K N) :
    squaredDistance (leafAffine (K := K) pairs σ x).1 (leafAffine (K := K) pairs σ y).1 =
      squaredDistance x.1 y.1 :=
  coordinateLinear_squaredDistance (leafCoordinatePermutation pairs σ) x.1 y.1

theorem leafAffine_pairVertex [NeZero N] (pairs : Fin N ≃ LeafPair n)
    (σ : Equiv.Perm (Fin n)) (c : K) (hc : ((N : K)-1)*c = 1) (i : Fin N) :
    leafAffine (K := K) pairs σ (sliceVertex c hc i) =
      sliceVertex c hc (leafCoordinatePermutation pairs σ i) :=
  coordinateAffine_pairVertex (K := K) _ c hc i

theorem indexedPair_isCl (hn : 3 ≤ n) (pairs : Fin N ≃ LeafPair n) (i : Fin N) :
    IsCl (pairs i).1 := by
  constructor
  · exact le_of_eq (pairs i).2.symm
  · rw [(pairs i).2]
    omega

/-- The actual pair index of the image cluster. The proof of cardinality
preservation certifies that the image is again a two-element leaf set. -/
def clusterMapIndex (hn : 3 ≤ n) (pairs : Fin N ≃ LeafPair n)
    (π : Finset (Fin n) → Finset (Fin n))
    (hcard : ∀ A, IsCl A → (π A).card = A.card) (i : Fin N) : Fin N :=
  pairs.symm ⟨π (pairs i).1, (hcard _ (indexedPair_isCl hn pairs i)).trans (pairs i).2⟩

theorem clusterMapIndex_of_relabeling (hn : 3 ≤ n) (pairs : Fin N ≃ LeafPair n)
    (π : Finset (Fin n) → Finset (Fin n))
    (hcard : ∀ A, IsCl A → (π A).card = A.card)
    (σ : Equiv.Perm (Fin n))
    (hσ : ∀ A, IsCl A → π A = A.map σ.toEmbedding) (i : Fin N) :
    clusterMapIndex hn pairs π hcard i = leafCoordinatePermutation pairs σ i := by
  apply pairs.injective
  apply Subtype.ext
  change (pairs (pairs.symm ⟨π (pairs i).1,
    (hcard _ (indexedPair_isCl hn pairs i)).trans (pairs i).2⟩)).1 = _
  rw [Equiv.apply_symm_apply, leafCoordinatePermutation_pair]
  exact hσ _ (indexedPair_isCl hn pairs i)

/-- The remaining geometric cluster hypotheses now determine the actual leaf
coordinate action. No action family, cluster-vertex family, or equivariance
oracle is supplied to this theorem. The point-image hypothesis refers directly
to the explicit pair vertices and their actual image pair indices. -/
theorem clusterAction_forces_leafAffine [NeZero N] (hn : 3 ≤ n)
    (c : K) (hc : ((N : K)-1)*c = 1) (pairs : Fin N ≃ LeafPair n)
    (T : Slice K N →ᵃ[K] Slice K N)
    (π : Finset (Fin n) → Finset (Fin n))
    (hcl : ∀ A, IsCl A → IsCl (π A))
    (hcard : ∀ A, IsCl A → (π A).card = A.card)
    (hinj : ∀ A B, IsCl A → IsCl B → π A = π B → A = B)
    (hcomp : ∀ A, IsCl A → ∀ i : Fin n,
      Compat (π A) (π (coSingleton i)) ↔ Compat A (coSingleton i))
    (hTpair : ∀ i, T (sliceVertex c hc i) =
      sliceVertex c hc (clusterMapIndex hn pairs π hcard i)) :
    ∃! σ : Equiv.Perm (Fin n),
      (∀ A, IsCl A → π A = A.map σ.toEmbedding) ∧ T = leafAffine pairs σ := by
  obtain ⟨σ, hσ⟩ := relabeling_of_compat hn π hcl hcard hinj hcomp
  have hmap : T = leafAffine pairs σ := by
    apply affineMaps_ext_pairVertices c hc
    intro i
    rw [hTpair i, clusterMapIndex_of_relabeling hn pairs π hcard σ hσ]
    exact (leafAffine_pairVertex (K := K) pairs σ c hc i).symm
  refine ⟨σ, ⟨hσ, hmap⟩, ?_⟩
  intro τ hτ
  exact relabeling_unique hn π τ σ hτ.1 hσ

end PhiMeans.ChoiceFree.TreeLeafAction
