module

public import PHI1Paper.ProjectiveAmbientClassification
public import PHI1Paper.ConeFiniteGram

@[expose] public section

/-! # Actual full-cone ambient congruence and leaf actions

The apex-fixed cone map is controlled by its star vector and centered
proper-cluster vectors. Adding the fixed height index gives the canonical
ambient action on every coordinate target, simultaneously for all leaf
permutations preserving the centered ray Gram matrix.
-/

namespace PHI1Paper.ConeAmbientClassification

open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Choice.FiniteGram PSDGram
open PHI1Equivariance.PermutationAction
open SourceCentering SourceMetric SourceConeMetric
open ProperTreeCoordinates GeneralTreeGram TreeRayPoints ProjectiveGramClassification
open ProperTreeSymmetry FiniteOrthogonalCongruence CanonicalAmbientAction
open GeneralConeGram ConeAxis ConeGramClassification ConeFiniteGram ProjectiveAmbientClassification

def coneRelabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : ConeTree n) : ConeTree n :=
  ⟨TreeClusterGeometry.relabel σ x.val,TreeClusterGeometry.relabel_isUltrametric σ x.property⟩

theorem coneRelabel_includeProjective {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : ProjectiveTree n) :
    coneRelabel σ (includeProjective x)=includeProjective (NormalizedTreeSymmetry.projectiveRelabel σ x) := rfl

theorem projectiveRelabel_star (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) : NormalizedTreeSymmetry.projectiveRelabel σ (star em hn)=star em hn := by
  apply coordinates_injective em hn
  change coordinates (NormalizedTreeSymmetry.projectiveRelabel σ (star em hn)).val=
    coordinates (star em hn).val
  rw [coordinates_relabel em hn σ,coordinates_star]
  rfl

theorem cone_coordinates_relabel (em : ∀ P : Prop, P ∨ ¬P) {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) (x : ConeTree n) :
    coordinates (coneRelabel σ x).val=permute (indexPermutation σ) (coordinates x.val) := by
  funext i
  change beta (TreeClusterGeometry.relabel σ x.val) (cluster i)=
    beta x.val (cluster ((indexPermutation σ).symm i))
  rw [NormalizedTreeSymmetry.beta_action em hn σ x.val x.property,cluster_inverse_indexPermutation]
  rfl

theorem cone_mass_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : ConeTree n) :
    mass (coneRelabel σ x).val=mass x.val := NormalizedTreeSymmetry.mass_relabel σ x.val

def adjoinPermutation {r : ℕ} (σ : Equiv.Perm (Fin r)) : Equiv.Perm (Fin (r+1)) where
  toFun := Fin.cases 0 (fun i => (σ i).succ)
  invFun := Fin.cases 0 (fun i => (σ.symm i).succ)
  left_inv := by
    intro i
    refine Fin.cases rfl (fun i => ?_) i
    change (σ.symm (σ i)).succ=i.succ
    rw [σ.symm_apply_apply]
  right_inv := by
    intro i
    refine Fin.cases rfl (fun i => ?_) i
    change (σ (σ.symm i)).succ=i.succ
    rw [σ.apply_symm_apply]

theorem adjoinPermutation_identity {r : ℕ} :
    adjoinPermutation (Equiv.refl (Fin r))=Equiv.refl _ := by
  apply Equiv.ext
  intro i
  exact Fin.cases rfl (fun _ => rfl) i

theorem adjoinPermutation_composition {r : ℕ} (σ τ : Equiv.Perm (Fin r)) :
    adjoinPermutation (τ.trans σ)=(adjoinPermutation τ).trans (adjoinPermutation σ) := by
  apply Equiv.ext
  intro i
  exact Fin.cases rfl (fun _ => rfl) i

theorem augmented_invariant {n : ℕ} (M : ProperMatrix n)
    (σ : Equiv.Perm (Fin (ProperClusterIndex.size n))) (hσ : PSDPermutations.Invariant M σ) :
    PSDPermutations.Invariant (augmented M) (adjoinPermutation σ) := by
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i
  · exact Fin.cases rfl (fun _ => rfl) j
  · exact Fin.cases rfl (fun j => hσ i j) j

def axisFamily (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (J : ConeTree n → Coordinates q) : Fin (ProperClusterIndex.size n+1) → Coordinates q :=
  Fin.cases (axisVector em hn J) (coneRayImages em hn J)

theorem linearEquiv_axisMap {n q : ℕ}
    (T : Coordinates q ≃ₗ[CutReal] Coordinates q) (c : Coordinates q)
    (v : Fin (ProperClusterIndex.size n) → Coordinates q) (x : ConeTree n) :
    T (axisMap c v x)=axisMap (T c) (fun i => T (v i)) x := by
  change T (mass x.val • c+combine v (coordinates x.val))=
    mass x.val • T c+combine (fun i => T (v i)) (coordinates x.val)
  rw [T.map_add,T.map_smul,linearEquiv_combine]

theorem linearEquiv_subtract {q : ℕ}
    (T : Coordinates q ≃ₗ[CutReal] Coordinates q) (x y : Coordinates q) :
    T (x-y)=T x-T y := linearEquiv_subtract_native T x y

theorem cone_ambient_congruence_iff_gram
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (J K : ConeTree n → Coordinates q)
    (hJ : PreservesFullConeCells J) (hK : PreservesFullConeCells K)
    (hJ0 : J (origin n)=0) (hK0 : K (origin n)=0) :
    (∃ T : Coordinates q ≃ₗ[CutReal] Coordinates q,
      PreservesPairing T ∧ ∀ x, T (J x)=K x) ↔
    (∀ i j, gram (coneRayImages em hn J) i j=gram (coneRayImages em hn K) i j) := by
  constructor
  · rintro ⟨T,hT,hJK⟩
    have hRay (i : Fin (ProperClusterIndex.size n)) :
        T (coneRayImages em hn J i)=coneRayImages em hn K i := by
      change T (J (includeProjective (clusterPoint em hn i))-J (includeProjective (star em hn)))=
        K (includeProjective (clusterPoint em hn i))-K (includeProjective (star em hn))
      rw [linearEquiv_subtract,hJK,hJK]
    intro i j
    change dot (coneRayImages em hn J i) (coneRayImages em hn J j)=
      dot (coneRayImages em hn K i) (coneRayImages em hn K j)
    rw [← hRay i,← hRay j]
    exact (hT _ _).symm
  · intro hGram
    have hcJ := cone_map_axis_conditions em hn J hJ hJ0
    have hcK := cone_map_axis_conditions em hn K hK hK0
    let M := gram (coneRayImages em hn J)
    have hGJ := gram_axis_family hn M _ _ hcJ (fun _ _ => rfl)
    have hGK := gram_axis_family hn M _ _ hcK (fun i j => (hGram i j).symm)
    obtain ⟨T,hT,hTv,_⟩ := exists_orthogonal_congruence em (axisFamily em hn J) (axisFamily em hn K)
      (fun i j => (hGJ i j).trans (hGK i j).symm)
    have haxis : T (axisVector em hn J)=axisVector em hn K := hTv 0
    have hray : (fun i => T (coneRayImages em hn J i))=coneRayImages em hn K :=
      funext (fun i => hTv i.succ)
    refine ⟨T,hT,?_⟩
    intro x
    have hJe := full_cone_map_reconstruction em hn J hJ hJ0
    have hKe := full_cone_map_reconstruction em hn K hK hK0
    calc
      T (J x)=T (axisMap (axisVector em hn J) (coneRayImages em hn J) x) := by rw [← hJe]
      _ = axisMap (axisVector em hn K) (coneRayImages em hn K) x := by
        rw [linearEquiv_axisMap,haxis,hray]
      _ = K x := by rw [← hKe]

theorem axisFamily_invariant
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (J : ConeTree n → Coordinates q) (hJ : PreservesFullConeCells J) (hJ0 : J (origin n)=0)
    (σ : Equiv.Perm (Fin n))
    (hσ : PSDPermutations.Invariant (gram (coneRayImages em hn J)) (indexPermutation σ)) :
    PSDPermutations.Invariant (gram (axisFamily em hn J)) (adjoinPermutation (indexPermutation σ)) := by
  have hc := cone_map_axis_conditions em hn J hJ hJ0
  have hGram := gram_axis_family hn (gram (coneRayImages em hn J)) _ _ hc (fun _ _ => rfl)
  intro i j
  rw [show gram (axisFamily em hn J)=augmented (gram (coneRayImages em hn J)) from
    funext (fun i => funext (hGram i))]
  exact augmented_invariant _ _ hσ i j

def coneLeafAction (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (J : ConeTree n → Coordinates q) (hJ : PreservesFullConeCells J) (hJ0 : J (origin n)=0)
    (σ : Equiv.Perm (Fin n))
    (hσ : PSDPermutations.Invariant (gram (coneRayImages em hn J)) (indexPermutation σ)) :
    Coordinates q ≃ₗ[CutReal] Coordinates q :=
  ambientAction em (axisFamily em hn J) (adjoinPermutation (indexPermutation σ))
    (axisFamily_invariant em hn J hJ hJ0 σ hσ)

theorem axisMap_equivariant_of_axis_ray_action
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (c : Coordinates q) (v : Fin (ProperClusterIndex.size n) → Coordinates q)
    (σ : Equiv.Perm (Fin n)) (T : Coordinates q ≃ₗ[CutReal] Coordinates q)
    (hc : T c=c) (hv : ∀ i, T (v i)=v (indexPermutation σ i)) (x : ConeTree n) :
    T (axisMap c v x)=axisMap c v (coneRelabel σ x) := by
  rw [linearEquiv_axisMap,hc]
  change mass x.val • c+combine (fun i => T (v i)) (coordinates x.val)=
    mass (coneRelabel σ x).val • c+combine v (coordinates (coneRelabel σ x).val)
  rw [cone_mass_relabel,cone_coordinates_relabel em hn σ x,combine_permute]
  rw [funext hv]

theorem coneLeafAction_equivariant
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (J : ConeTree n → Coordinates q) (hJ : PreservesFullConeCells J) (hJ0 : J (origin n)=0)
    (σ : Equiv.Perm (Fin n))
    (hσ : PSDPermutations.Invariant (gram (coneRayImages em hn J)) (indexPermutation σ))
    (x : ConeTree n) : coneLeafAction em hn J hJ hJ0 σ hσ (J x)=J (coneRelabel σ x) := by
  have hT := (ambientAction_spec em (axisFamily em hn J) _
    (axisFamily_invariant em hn J hJ hJ0 σ hσ)).2.1
  have hc : coneLeafAction em hn J hJ hJ0 σ hσ (axisVector em hn J)=axisVector em hn J := hT 0
  have hv (i : Fin (ProperClusterIndex.size n)) :
      coneLeafAction em hn J hJ hJ0 σ hσ (coneRayImages em hn J i)=
        coneRayImages em hn J (indexPermutation σ i) := hT i.succ
  have hJe := full_cone_map_reconstruction em hn J hJ hJ0
  calc
    _ = coneLeafAction em hn J hJ hJ0 σ hσ
        (axisMap (axisVector em hn J) (coneRayImages em hn J) x) := by rw [← hJe]
    _ = axisMap (axisVector em hn J) (coneRayImages em hn J) (coneRelabel σ x) :=
      axisMap_equivariant_of_axis_ray_action em hn _ _ σ _ hc hv x
    _ = _ := by rw [← hJe]

theorem cone_ambient_leaf_equivariance_iff
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (J : ConeTree n → Coordinates q) (hJ : PreservesFullConeCells J) (hJ0 : J (origin n)=0)
    (σ : Equiv.Perm (Fin n)) :
    (∃ T : Coordinates q ≃ₗ[CutReal] Coordinates q,
      PreservesPairing T ∧ ∀ x, T (J x)=J (coneRelabel σ x)) ↔
    PSDPermutations.Invariant (gram (coneRayImages em hn J)) (indexPermutation σ) := by
  constructor
  · rintro ⟨T,hT,hsource⟩
    have hRay (i : Fin (ProperClusterIndex.size n)) :
        T (coneRayImages em hn J i)=coneRayImages em hn J (indexPermutation σ i) := by
      change T (J (includeProjective (clusterPoint em hn i))-J (includeProjective (star em hn)))=
        J (includeProjective (clusterPoint em hn (indexPermutation σ i)))-J (includeProjective (star em hn))
      rw [linearEquiv_subtract,hsource,hsource,coneRelabel_includeProjective,coneRelabel_includeProjective,
        ProperTreeSymmetry.relabel_clusterPoint em hn σ i,projectiveRelabel_star em hn σ]
    intro i j
    change dot (coneRayImages em hn J (indexPermutation σ i)) (coneRayImages em hn J (indexPermutation σ j))=
      dot (coneRayImages em hn J i) (coneRayImages em hn J j)
    rw [← hRay i,← hRay j]
    exact hT _ _
  · intro hσ
    exact ⟨coneLeafAction em hn J hJ hJ0 σ hσ,
      (ambientAction_spec em _ _ _).1,coneLeafAction_equivariant em hn J hJ hJ0 σ hσ⟩

theorem coneLeafAction_identity
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (J : ConeTree n → Coordinates q) (hJ : PreservesFullConeCells J) (hJ0 : J (origin n)=0)
    (h : PSDPermutations.Invariant (gram (coneRayImages em hn J)) (indexPermutation (Equiv.refl _))) :
    coneLeafAction em hn J hJ hJ0 (Equiv.refl _) h=LinearEquiv.refl CutReal (Coordinates q) := by
  unfold coneLeafAction
  simp only [indexPermutation_identity,adjoinPermutation_identity]
  exact ambientAction_identity em _

theorem coneLeafAction_composition
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (J : ConeTree n → Coordinates q) (hJ : PreservesFullConeCells J) (hJ0 : J (origin n)=0)
    (σ τ : Equiv.Perm (Fin n))
    (hσ : PSDPermutations.Invariant (gram (coneRayImages em hn J)) (indexPermutation σ))
    (hτ : PSDPermutations.Invariant (gram (coneRayImages em hn J)) (indexPermutation τ))
    (hστ : PSDPermutations.Invariant (gram (coneRayImages em hn J)) (indexPermutation (τ.trans σ))) :
    coneLeafAction em hn J hJ hJ0 (τ.trans σ) hστ=
      (coneLeafAction em hn J hJ hJ0 τ hτ).trans (coneLeafAction em hn J hJ hJ0 σ hσ) := by
  unfold coneLeafAction
  simp only [indexPermutation_composition,adjoinPermutation_composition]
  exact ambientAction_composition em _ _ _ _ _

theorem coneLeafAction_fixes_orthogonal_complement
    (em : ∀ P : Prop, P ∨ ¬P) {n q : ℕ} (hn : 2 ≤ n)
    (J : ConeTree n → Coordinates q) (hJ : PreservesFullConeCells J) (hJ0 : J (origin n)=0)
    (σ : Equiv.Perm (Fin n))
    (hσ : PSDPermutations.Invariant (gram (coneRayImages em hn J)) (indexPermutation σ))
    (x : Coordinates q) (hc : dot (axisVector em hn J) x=0)
    (hv : ∀ i, dot (coneRayImages em hn J i) x=0) : coneLeafAction em hn J hJ hJ0 σ hσ x=x := by
  apply ambientAction_fixes_orthogonal_complement
  intro i
  exact Fin.cases hc hv i

end PHI1Paper.ConeAmbientClassification
