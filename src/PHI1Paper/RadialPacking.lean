module
public import PHI1Paper.TangentClosed

@[expose] public section
namespace PhiMeans.ChoiceFree.PHI1.Hausdorff
open PHI1ACFree.CompactAnalysis
open Set BracketedReal ExtendedCutIntegral
set_option autoImplicit false
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2500) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2500) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H
universe u
variable {X : Type u}

open PHI1ACFree CutEuclidean
variable {n : ℕ} {d : DistanceData C X} {p q : X}
variable (em : ∀ P : Prop, P ∨ ¬P)

/-- Equidistant backward extensions of the same nontrivial minimizing
segment have the same initial point. No volume assumption enters. -/
def Nonbranching (d : DistanceData C X) : Prop :=
  ∀ a b x y, 0<d.dist x y → d.dist a x=d.dist b x →
    d.dist a y=d.dist a x+d.dist x y → d.dist b y=d.dist b x+d.dist x y → a=b

/-- The exponential map in orthonormal tangent coordinates. The three
properties describe minimizing lifts, radial speed, and bounded-ball
Lipschitz regularity. None concerns bisectors or null sets. -/
structure Radial (d : DistanceData C X) (p : X) (f : Tangent n → X) : Prop where
  reach : ∀ x, ∃ v, f v=x ∧ norm v=d.dist p x
  ray : ∀ v, ∀ s t : C, 0≤s → s≤t →
    d.dist (f (s • v)) (f (t • v)) ≤ (t-s)*norm v
  lip : ∀ R : C, 0≤R → ∃ L, 0<L ∧ LipBall d f R L

variable {f : Tangent n → X} {R : C}
include em in
theorem disjoint_ordered (nb : Nonbranching d) (rad : Radial d p f) (ne : p≠q)
    {i j : ℕ} (h : stretch i < stretch j) :
    DisjointEvents (site d p q f R i) (site d p q f R j) := by
  intro v a b
  obtain ⟨_,ai,bi⟩ := a
  obtain ⟨_,aj,bj⟩ := b
  rw [scaled_norm (stretch_pos i).le] at ai bi
  rw [scaled_norm (stretch_pos j).le] at aj bj
  let x := f (stretch i • v)
  let y := f (stretch j • v)
  have hv : 0<norm v := by
    apply lt_of_le_of_ne (norm_nonnegative v)
    intro t
    rw [←t,mul_zero] at ai bi
    exact ne (((d.eq_zero_iff _ _).mp ai).trans ((d.eq_zero_iff _ _).mp bi).symm)
  have step : d.dist x y=(stretch j-stretch i)*norm v := by
    apply BracketedReal.le_antisymm (rad.ray v _ _ (stretch_pos i).le h.le)
    rw [sub_mul,sub_le_iff_le_add']
    exact (aj.symm.trans_le ((d.triangle p x y).trans (BracketedReal.add_le_add ai.le le_rfl)))
  have pos : 0<d.dist x y := by
    rw [step]
    exact CutScalars.product_positive em _ _ (sub_pos.mpr h) hv
  apply ne
  apply nb p q x y pos (ai.trans bi.symm)
  · rw [step]
    exact aj.trans (by rw [ai,sub_mul];ring)
  · rw [step]
    exact bj.trans (by rw [bi,sub_mul];ring)

include em in
theorem disjoint_sites (nb : Nonbranching d) (rad : Radial d p f) (ne : p≠q) (R : C) :
    Pairwise (fun i j => DisjointEvents (site d p q f R i) (site d p q f R j)) := by
  intro i j e
  have u : stretch i≠stretch j := fun t => e (stretch_inj t)
  rcases cut_le_total_of_em em (stretch i) (stretch j) with h|h
  · exact disjoint_ordered em nb rad ne (lt_of_le_of_ne h u)
  · exact fun v a b => disjoint_ordered em nb rad ne (lt_of_le_of_ne h (Ne.symm u)) v b a

def boundedBisector (d : DistanceData C X) (p q : X) (R : C) :=
  {x | d.dist p x ≤ R ∧ d.dist p x=d.dist q x}

include em in
theorem bounded_null [MeasurableSpace (Tangent n)]
    (borel : CutBorelMeasurable (euclid n)) {c : C} (V : Volume (euclid n) 0 n c)
    (nb : Nonbranching d) (rad : Radial d p f) (ne : p≠q)
    (R : C) (hr : 0≤R) : ¬Lower d n c (boundedBisector d p q R) 0 := by
  obtain ⟨L,hL,hf⟩ := rad.lip R hr
  let K : Set (Tangent n) := {v | norm v≤R}
  have hK : K ∈ cutMetricWindowSets (euclid n) 0 := by
    constructor
    · apply near_measurable em _ borel
      intro x near
      apply close_le em CutAtomCompletion.one_positive
      intro r h
      obtain ⟨y,hy,g⟩ := near r h
      rw [one_mul]
      exact (norm_le x y).trans (BracketedReal.add_le_add hy g)
    · exact ⟨R,hr,fun x hx => (rad_eq x).trans_le hx⟩
  apply packing_null em V hK (site d p q f R) (site_measurable em borel hL hf p q)
    (fun i x hx => (expand_norm (stretch_ge i) x).trans hx.1) (disjoint_sites em nb rad ne R)
    (CutScalars.product_positive em _ _ hL (add_pos CutAtomCompletion.one_positive
      CutAtomCompletion.one_positive)) _ (fun i v => f (stretch i • v))
  · intro i x hx
    obtain ⟨v,hv,u⟩ := rad.reach x
    obtain ⟨y,hy⟩ := stretch_onto em i v
    refine ⟨y,?_,by rw [hy,hv]⟩
    change norm (stretch i • y)≤R ∧ _ ∧ _
    rw [hy,hv,u]
    exact ⟨hx.1,rfl,hx.2.symm⟩
  · intro i y hy z hz
    apply (hf _ hy.1 _ hz.1).trans
    rw [scaled_dist (stretch_pos i).le,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (stretch_le i) ((euclid n).nonnegative _ _)) hL.le

end PhiMeans.ChoiceFree.PHI1.Hausdorff
