module

public import PHI1ACFree.Native.ChoiceFreePHI1TreeCellAction
public import PHI1ACFree.Native.ChoiceFreeCutSqrt
@[expose] public section

/-! # Orthogonal symmetries of the actual cones restrict to the slice

The cone over a cell contains precisely its nonnegative scalar multiples.
Orthogonality and preservation of these concrete cones force the equidistant
vector to be fixed, hence force the coordinate sum to be preserved. The
restriction is constructed as an actual affine map and its cell and distance
preservation are proved.
-/

namespace PhiMeans.ChoiceFree.TreeConeAction

open TreeClusters TreeAffine TreeLeafAction TreeClusterGeometry
  TreeHierarchyCells TreeMatrixBridge TreeCellAction

variable {n N : ℕ} [NeZero N]

private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

private theorem one_nonnegative : (0 : C) ≤ 1 :=
  BracketedReal.ofBase_le_iff.mpr (show (0 : ConstructiveRational) ≤ 1 from zero_le_one)

/-- The full closed cone over a concrete topology cell. -/
def topologyCone (pairs : Fin N ≃ LeafPair n) {k : ℕ}
    (F : Fin k → Finset (Fin n)) : Set (Fin N → C) :=
  {v | ∃ s : C, 0 ≤ s ∧ ∃ x : Slice C N, x ∈ sliceCell pairs F ∧ v=s • x.1}

/-- Exact cone preservation, without a supplied cluster or ray action. -/
def PreservesCones (pairs : Fin N ≃ LeafPair n)
    (L : (Fin N → C) →ₗ[C] (Fin N → C)) : Prop :=
  ∀ (k : ℕ) (F : Fin k → Finset (Fin n)), IsHierarchy F →
    ∃ (l : ℕ) (G : Fin l → Finset (Fin n)), IsHierarchy G ∧
      ∀ v, (∃ u, u ∈ topologyCone pairs F ∧ L u=v) ↔ v ∈ topologyCone pairs G

/-- Orthogonality in the literal unordered-pair Euclidean coordinates. -/
def Orthogonal (L : (Fin N → C) →ₗ[C] (Fin N → C)) : Prop :=
  ∀ x y, dot (L x) (L y)=dot x y

private theorem dot_basis (x : Fin N → C) (i : Fin N) :
    dot x (fun j => if j=i then 1 else 0)=x i := by
  have h : (fun j => x j*(if j=i then (1 : C) else 0))=
      fun j => if j=i then x i else 0 := by
    funext j
    by_cases hj : j=i
    · subst j
      rw [if_pos rfl,if_pos rfl,mul_one]
    · rw [if_neg hj,if_neg hj,mul_zero]
  unfold dot
  rw [h,sumFin_single]

/-- Inner-product preservation implies injectivity by testing each explicit
coordinate basis vector; no inverse is selected. -/
theorem orthogonal_injective (L : (Fin N → C) →ₗ[C] (Fin N → C))
    (hL : Orthogonal L) : Function.Injective L := by
  intro x y he
  funext i
  have hx := hL x (fun j => if j=i then 1 else 0)
  have hy := hL y (fun j => if j=i then 1 else 0)
  rw [he] at hx
  exact (dot_basis x i).symm.trans (hx.symm.trans (hy.trans (dot_basis y i)))

private theorem dot_const_right (x : Fin N → C) (a : C) :
    dot x (fun _ => a)=a*sumFin x := by
  unfold dot
  rw [sumFin_congr (fun _ => mul_comm _ _),sumFin_mul_left]

private theorem center_mem (pairs : Fin N ≃ LeafPair n) (hn : 2 ≤ n)
    {k : ℕ} (F : Fin k → Finset (Fin n)) :
    normalizedEquidistantPoint pairs hn ∈ sliceCell pairs F := by
  change matrixPoint pairs _ ∈ hierarchyCell F
  rw [matrixPoint_center]
  exact equidistant_mem F

private theorem cluster_mem (pairs : Fin N ≃ LeafPair n)
    {k : ℕ} (F : Fin k → Finset (Fin n)) (hF : ∀ a, IsCl (F a)) (a : Fin k) :
    normalizedClusterPoint pairs (hF a) ∈ sliceCell pairs F := by
  change matrixPoint pairs _ ∈ hierarchyCell F
  rw [matrixPoint_cluster]
  exact TreeHierarchyCells.cluster_mem F hF a

private theorem empty_sliceCell (pairs : Fin N ≃ LeafPair n) (hn : 2 ≤ n)
    (F : Fin 0 → Finset (Fin n)) {x : Slice C N} (hx : x ∈ sliceCell pairs F) :
    x=normalizedEquidistantPoint pairs hn := by
  change matrixPoint pairs x ∈ hierarchyCell F at hx
  rw [empty_cell] at hx
  apply matrixPoint_injective pairs
  exact hx.trans (matrixPoint_center pairs hn).symm

private theorem cone_mem (pairs : Fin N ≃ LeafPair n)
    {k : ℕ} (F : Fin k → Finset (Fin n)) {x : Slice C N} (hx : x ∈ sliceCell pairs F) :
    x.1 ∈ topologyCone pairs F :=
  ⟨1,one_nonnegative,x,hx,(one_smul C x.1).symm⟩

private theorem empty_cone (pairs : Fin N ≃ LeafPair n) (hn : 2 ≤ n)
    (F : Fin 0 → Finset (Fin n)) {v : Fin N → C} (hv : v ∈ topologyCone pairs F) :
    ∃ s : C, 0 ≤ s ∧ v=s • (normalizedEquidistantPoint pairs hn).1 := by
  obtain ⟨s,hs,x,hx,hv⟩ := hv
  rw [empty_sliceCell pairs hn F hx] at hv
  exact ⟨s,hs,hv⟩

private theorem scalar_uniqueness {a b c : C} (ha : a*c=1) (hb : b*c=1) : a=b := by
  calc
    a = a*(b*c) := by rw [hb,mul_one]
    _ = b*(a*c) := by ring
    _ = b := by rw [ha,mul_one]

private theorem sum_scalar (s : C) (x : Fin N → C) : sumFin (s • x)=s*sumFin x :=
  sumFin_mul_left s x

/-- Cone preservation and orthogonality fix the equidistant vector, rather
than merely assuming that its ray has been identified. -/
theorem conical_fixes_center (pairs : Fin N ≃ LeafPair n) (hn : 2 ≤ n)
    (L : (Fin N → C) →ₗ[C] (Fin N → C)) (horth : Orthogonal L)
    (hcone : PreservesCones pairs L) :
    L (normalizedEquidistantPoint pairs hn).1=(normalizedEquidistantPoint pairs hn).1 := by
  let F : Fin 0 → Finset (Fin n) := fun i => Fin.elim0 i
  have hF : IsHierarchy F := ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  obtain ⟨l,G,hG,himage⟩ := hcone 0 F hF
  have hcenter := cone_mem pairs G (center_mem pairs hn G)
  obtain ⟨u,hu,hLu⟩ := (himage _).mpr hcenter
  obtain ⟨a,ha,hu⟩ := empty_cone pairs hn F hu
  rw [hu,L.map_smul] at hLu
  have hsumA : a*sumFin (L (normalizedEquidistantPoint pairs hn).1)=1 := by
    have h := congrArg sumFin hLu
    rw [sum_scalar] at h
    exact h.trans (normalizedEquidistantPoint pairs hn).2
  have hlf : L (normalizedEquidistantPoint pairs hn).1 ∈ topologyCone pairs G :=
    (himage _).mp ⟨_,cone_mem pairs F (center_mem pairs hn F),rfl⟩
  cases l with
  | succ l =>
    obtain ⟨v,hv,hLv⟩ := (himage _).mpr (cone_mem pairs G (cluster_mem pairs G hG.1 0))
    obtain ⟨b,hb,hv⟩ := empty_cone pairs hn F hv
    rw [hv,L.map_smul] at hLv
    have hsumB : b*sumFin (L (normalizedEquidistantPoint pairs hn).1)=1 := by
      have h := congrArg sumFin hLv
      rw [sum_scalar] at h
      exact h.trans (normalizedClusterPoint pairs (hG.1 0)).2
    have hab := scalar_uniqueness hsumA hsumB
    rw [hab] at hLu
    have he : normalizedEquidistantPoint pairs hn=normalizedClusterPoint pairs (hG.1 0) :=
      Subtype.ext (hLu.symm.trans hLv)
    apply False.elim
    apply clusterDirection_nonzero (hG.1 0)
    funext i j
    have h := congrArg (fun x => matrixPoint pairs x i j) he
    rw [matrixPoint_center,matrixPoint_cluster] at h
    change normalizedCluster (G 0) i j-normalizedEquidistant n i j=0
    exact sub_eq_zero.mpr h.symm
  | zero =>
    obtain ⟨s,hs,hLs⟩ := empty_cone pairs hn G hlf
    have hninv := reciprocalNat_inverse (n.choose 2) (Nat.choose_pos hn)
    have hsq : s*s=1 := by
      have h := horth (normalizedEquidistantPoint pairs hn).1 (normalizedEquidistantPoint pairs hn).1
      rw [hLs] at h
      have hleft : dot (s • (normalizedEquidistantPoint pairs hn).1)
          (s • (normalizedEquidistantPoint pairs hn).1)=
          (s*s)*reciprocalNat (n.choose 2) := by
        unfold dot
        calc
          _ = (s*s)*sumFin (fun i => (normalizedEquidistantPoint pairs hn).1 i*
              (normalizedEquidistantPoint pairs hn).1 i) := by
            rw [← sumFin_mul_left]
            apply sumFin_congr
            intro i
            change (s*_)*(s*_)=_
            ring
          _ = (s*s)*(reciprocalNat (n.choose 2)*sumFin (normalizedEquidistantPoint pairs hn).1) := by
            congr 1
            exact dot_const_right _ _
          _ = _ := by rw [(normalizedEquidistantPoint pairs hn).2,mul_one]
      rw [hleft] at h
      change (s*s)*reciprocalNat (n.choose 2)=
        dot (normalizedEquidistantPoint pairs hn).1 (fun _ => reciprocalNat (n.choose 2)) at h
      rw [dot_const_right,(normalizedEquidistantPoint pairs hn).2,mul_one] at h
      have hh := congrArg (fun z : C => (n.choose 2 : C)*z) h
      have he : (n.choose 2 : C)*((s*s)*reciprocalNat (n.choose 2))=s*s := by
        calc
          _ = (s*s)*((n.choose 2 : C)*reciprocalNat (n.choose 2)) := by ring
          _ = _ := by rw [hninv,mul_one]
      rw [he,hninv] at hh
      exact hh
    have hsone : s=1 := by
      apply le_antisymm
      · apply BracketedReal.le_of_cutMul_self_le_cutMul_self one_nonnegative
        rw [hsq,one_mul]
      · apply BracketedReal.le_of_cutMul_self_le_cutMul_self hs
        rw [hsq,one_mul]
    rw [hLs,hsone,one_smul]

/-- The fixed equidistant vector converts orthogonality into preservation of
the actual coordinate sum on the entire ambient vector space. -/
theorem conical_preserves_sum (pairs : Fin N ≃ LeafPair n) (hn : 2 ≤ n)
    (L : (Fin N → C) →ₗ[C] (Fin N → C)) (horth : Orthogonal L)
    (hcone : PreservesCones pairs L) (x : Fin N → C) : sumFin (L x)=sumFin x := by
  have h := horth x (normalizedEquidistantPoint pairs hn).1
  rw [conical_fixes_center pairs hn L horth hcone] at h
  change dot (L x) (fun _ => reciprocalNat (n.choose 2))=
    dot x (fun _ => reciprocalNat (n.choose 2)) at h
  rw [dot_const_right,dot_const_right] at h
  have hh := congrArg (fun z : C => (n.choose 2 : C)*z) h
  rw [← mul_assoc,← mul_assoc,reciprocalNat_inverse _ (Nat.choose_pos hn),one_mul,one_mul] at hh
  exact hh

/-- Restriction of a sum-preserving linear map to zero-sum directions. -/
def sliceDirection (L : (Fin N → C) →ₗ[C] (Fin N → C))
    (hsum : ∀ x, sumFin (L x)=sumFin x) : zeroSum C N →ₗ[C] zeroSum C N where
  toFun x := ⟨L x.1,(hsum x.1).trans x.2⟩
  map_add' x y := Subtype.ext (L.map_add x.1 y.1)
  map_smul' s x := Subtype.ext (L.map_smul s x.1)

/-- The actual affine restriction; its linear part is explicitly supplied. -/
def sliceRestriction (L : (Fin N → C) →ₗ[C] (Fin N → C))
    (hsum : ∀ x, sumFin (L x)=sumFin x) : Slice C N →ᵃ[C] Slice C N where
  toFun x := ⟨L x.1,(hsum x.1).trans x.2⟩
  linear := sliceDirection L hsum
  map_vadd' x v := Subtype.ext (L.map_add v.1 x.1)

theorem sliceRestriction_injective (L : (Fin N → C) →ₗ[C] (Fin N → C))
    (hsum : ∀ x, sumFin (L x)=sumFin x) (horth : Orthogonal L) :
    Function.Injective (sliceRestriction L hsum) := by
  intro x y h
  exact Subtype.ext (orthogonal_injective L horth (congrArg Subtype.val h))

theorem sliceRestriction_preserves_squaredDistance
    (L : (Fin N → C) →ₗ[C] (Fin N → C))
    (hsum : ∀ x, sumFin (L x)=sumFin x) (horth : Orthogonal L) :
    PreservesSquaredDistance (sliceRestriction L hsum) := by
  intro x y
  have h := horth (x.1-y.1) (x.1-y.1)
  have hsub : L (x.1-y.1)=L x.1-L y.1 := by
    have he : (x.1-y.1)+y.1=x.1 := funext (fun i => sub_add_cancel (x.1 i) (y.1 i))
    have ha := L.map_add (x.1-y.1) y.1
    rw [he] at ha
    funext i
    have hi := congrArg (fun z : Fin N → C => z i) ha
    change (L x.1) i=(L (x.1-y.1)) i+(L y.1) i at hi
    change (L (x.1-y.1)) i=(L x.1) i-(L y.1) i
    calc
      _ = ((L (x.1-y.1)) i+(L y.1) i)-(L y.1) i := by ring
      _ = _ := congrArg (fun z : C => z-(L y.1) i) hi.symm
  rw [hsub] at h
  change sumFin (fun i => ((L x.1) i-(L y.1) i)^2)=sumFin (fun i => (x.1 i-y.1 i)^2)
  simpa only [dot,Pi.sub_apply,pow_two] using h

private theorem cone_slice (pairs : Fin N ≃ LeafPair n)
    {k : ℕ} (F : Fin k → Finset (Fin n)) {x : Slice C N}
    (h : x.1 ∈ topologyCone pairs F) : x ∈ sliceCell pairs F := by
  obtain ⟨s,hs,y,hy,he⟩ := h
  have hsum := congrArg sumFin he
  rw [x.2,sum_scalar,y.2,mul_one] at hsum
  rw [← hsum,one_smul] at he
  exact (Subtype.ext he) ▸ hy

/-- An exact image of a full cone induces an exact image of its sum-one cell. -/
theorem sliceRestriction_preserves_cells (pairs : Fin N ≃ LeafPair n)
    (L : (Fin N → C) →ₗ[C] (Fin N → C))
    (hsum : ∀ x, sumFin (L x)=sumFin x) (hcone : PreservesCones pairs L) :
    PreservesCells pairs (sliceRestriction L hsum) := by
  intro k F hF
  obtain ⟨l,G,hG,himage⟩ := hcone k F hF
  refine ⟨l,G,hG,?_⟩
  intro y
  constructor
  · rintro ⟨x,hx,rfl⟩
    apply cone_slice pairs G
    exact (himage _).mp ⟨x.1,cone_mem pairs F hx,rfl⟩
  · intro hy
    obtain ⟨u,hu,hLu⟩ := (himage _).mpr (cone_mem pairs G hy)
    obtain ⟨s,hs,x,hx,he⟩ := hu
    have h := congrArg sumFin hLu
    rw [hsum,he,sum_scalar,x.2,mul_one,y.2] at h
    rw [he,h,one_smul] at hLu
    exact ⟨x,hx,Subtype.ext hLu⟩

end PhiMeans.ChoiceFree.TreeConeAction
