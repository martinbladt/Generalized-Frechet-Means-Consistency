module

public import PHI1Paper.MaximalHierarchyCriterion

@[expose] public section

/-! # Common faces and linear independence of hierarchy directions

The directions are the literal centered normalized cluster matrices.
Equality of two nonnegative compatible combinations is tested by one common
contraction into actual projective trees. Uniqueness of canonical coordinates
then proves the common-face statement. Splitting signed coefficients into
their lattice positive and negative parts proves linear independence on every
hierarchy, without selecting a basis or assuming binary maximality.
-/

namespace PHI1Paper.TreeHierarchyFaces

open PhiMeans.ChoiceFree PhiMeans.ChoiceFree.BracketedReal PHI1ACFree
open MaskAlgebra ClusterHeights SourceCentering SourceMetric
open PHI1Choice.FiniteGram
open ProperTreeCoordinates ProjectiveCoefficientRealization
open TreeGramCollisionCriterion MaximalHierarchyCriterion

local instance : IsOrderedRing CutReal := CutScalars.orderedRing

def direction {n : ℕ} (a : Fin (ProperClusterIndex.size n) → CutReal) :
    Matrix CutReal n := fun i j => finSum (fun k => a k*ray (cluster k) i j)

theorem direction_zero (n : ℕ) :
    direction (0 : Fin (ProperClusterIndex.size n) → CutReal)=0 := by
  funext i j
  change finSum (fun k : Fin (ProperClusterIndex.size n) => 0*ray (cluster k) i j)=0
  simp only [zero_mul,finSum_zero]

theorem direction_sub {n : ℕ} (a b : Fin (ProperClusterIndex.size n) → CutReal) :
    direction (a-b)=direction a-direction b := by
  funext i j
  change finSum (fun k => (a k-b k)*ray (cluster k) i j)=_
  simp only [sub_mul,MaskAlgebra.finSum_sub]
  rfl

theorem direction_scale {n : ℕ} (a : Fin (ProperClusterIndex.size n) → CutReal)
    (c : CutReal) : direction (fun k => c*a k)=fun i j => c*direction a i j := by
  funext i j
  change finSum (fun k => (c*a k)*ray (cluster k) i j)=_
  simp only [mul_assoc,finSum_mul_left]
  rfl

theorem center_eq_direction (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2≤n) (d : Matrix CutReal n)
    (hd : TreeClusterGeometry.IsUltrametric d) :
    center d=direction (coordinates d) := by
  rw [center_reconstruct em hn d hd]
  funext i j
  exact (sum_proper (fun A => beta d A*ray A i j) (by
    intro A hA
    rw [beta_proper_support em hn d hd A hA,zero_mul])).symm

theorem projective_center_injective {n : ℕ} :
    Function.Injective (fun x : ProjectiveTree n => center x.val) := by
  intro x y h
  have hm : mean x.val=mean y.val := by
    rw [mean,mean,(mass_eq_one_iff_projectiveSlice _).mpr x.property.2,
      (mass_eq_one_iff_projectiveSlice _).mpr y.property.2]
  apply Subtype.ext
  funext i j
  have hh := congrFun (congrFun h i) j
  change x.val i j-equi (mean x.val) i j=y.val i j-equi (mean y.val) i j at hh
  rw [hm] at hh
  have hhh := congrArg (fun z : CutReal => z+equi (mean y.val) i j) hh
  simpa only [sub_add_cancel] using hhh

/-- Canonical coefficients distinguish all nonnegative compatible direction
combinations, even when their coefficient sums exceed one. -/
theorem admissible_direction_injective (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2≤n) (a b : Fin (ProperClusterIndex.size n) → CutReal)
    (ha : Admissible a) (hb : Admissible b) (he : direction a=direction b) : a=b := by
  obtain ⟨c,L,hc,hcL,hca,hcb⟩ := exists_common_contraction em a b ha hb
  obtain ⟨x,hx⟩ := exists_projectiveTree_of_small_coefficients em hn
    (fun i => c*a i) (admissible_scale a ha c hc) hca
  obtain ⟨y,hy⟩ := exists_projectiveTree_of_small_coefficients em hn
    (fun i => c*b i) (admissible_scale b hb c hc) hcb
  have hcent : center x.val=center y.val := by
    rw [center_eq_direction em hn x.val x.property.1,
      center_eq_direction em hn y.val y.property.1,hx,hy,direction_scale,direction_scale,he]
  have hxy := projective_center_injective hcent
  have hs : (fun i => c*a i)=(fun i => c*b i) :=
    hx.symm.trans ((congrArg (fun z : ProjectiveTree n => coordinates z.val) hxy).trans hy)
  funext i
  have hh := congrArg (fun z : CutReal => L*z) (congrFun hs i)
  have hLc : L*c=1 := (mul_comm L c).trans hcL
  simpa only [← mul_assoc,hLc,one_mul] using hh

def InPositiveCone {n : ℕ} (H : Fin (ProperClusterIndex.size n) → Prop)
    (v : Matrix CutReal n) : Prop :=
  ∃ a, SupportedNonnegative H a ∧ direction a=v

/-- Literal intersection identity for the positive cones of any two
hierarchies, including all boundary faces and nonmaximal hierarchies. -/
theorem positive_cones_common_face (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2≤n) (H L : Fin (ProperClusterIndex.size n) → Prop)
    (hH : HierarchySet H) (hL : HierarchySet L) (v : Matrix CutReal n) :
    (InPositiveCone H v ∧ InPositiveCone L v) ↔
      InPositiveCone (fun i => H i ∧ L i) v := by
  constructor
  · rintro ⟨⟨a,ha,hav⟩,⟨b,hb,hbv⟩⟩
    have hab := admissible_direction_injective em hn a b
      (supported_admissible hH ha) (supported_admissible hL hb) (hav.trans hbv.symm)
    subst b
    exact ⟨a,⟨ha.1,fun i hi => ⟨ha.2 i hi,hb.2 i hi⟩⟩,hav⟩
  · rintro ⟨a,ha,hav⟩
    exact ⟨⟨a,⟨ha.1,fun i hi => (ha.2 i hi).1⟩,hav⟩,
      ⟨a,⟨ha.1,fun i hi => (ha.2 i hi).2⟩,hav⟩⟩

theorem posPart_nonzero_of_source_nonzero {x : CutReal} (h : posPart x≠0) : x≠0 := by
  intro hx
  rw [hx,posPart_of_nonpos (le_refl 0)] at h
  exact h rfl

/-- Every hierarchy's distinct proper-cluster directions are linearly
independent, stated in finite zero-extended coefficient coordinates. -/
theorem hierarchy_directions_independent (em : ∀ P : Prop, P ∨ ¬P)
    {n : ℕ} (hn : 2≤n) (H : Fin (ProperClusterIndex.size n) → Prop)
    (hH : HierarchySet H) (a : Fin (ProperClusterIndex.size n) → CutReal)
    (hsupp : ∀ i, a i≠0 → H i) (hzero : direction a=0) : a=0 := by
  let p : Fin (ProperClusterIndex.size n) → CutReal := fun i => posPart (a i)
  let q : Fin (ProperClusterIndex.size n) → CutReal := fun i => posPart (-a i)
  have hp : SupportedNonnegative H p :=
    ⟨fun i => posPart_nonneg _,fun i hi => hsupp i (posPart_nonzero_of_source_nonzero hi)⟩
  have hq : SupportedNonnegative H q := by
    refine ⟨fun i => posPart_nonneg _,?_⟩
    intro i hi
    apply hsupp i
    intro ha
    have hneg : -a i≠0 := posPart_nonzero_of_source_nonzero hi
    exact hneg (by rw [ha,neg_zero])
  have hpq : p-q=a := by
    funext i
    change posPart (a i)-posPart (-a i)=a i
    exact posPart_add_neg_posPart_neg (a i)
  have hd : direction p=direction q := by
    apply sub_eq_zero.mp
    rw [← direction_sub,hpq,hzero]
  have he := admissible_direction_injective em hn p q
    (supported_admissible hH hp) (supported_admissible hH hq) hd
  rw [← hpq,he,sub_self]

end PHI1Paper.TreeHierarchyFaces
