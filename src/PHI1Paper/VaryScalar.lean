module
public import PHI1Paper.AlgebraicSelection
public import PHI1Paper.ScalarIntermediateValue

@[expose] public section
namespace PHI1Paper.Specialize
open PhiMeans.ChoiceFree PHI1ACFree CompactAnalysis
open AlgebraicSelection
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
local notation "C" => CutReal
local notation "Q" => ConstructiveRational
local notation "q" => (BracketedReal.ofBase : Q → C)
private local instance : IsOrderedRing C := CutScalars.orderedRing
private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
variable (em : ∀ P : Prop, P ∨ ¬P)
variable {I : Type} {s : I → Prop}

open BracketedReal
variable {X : Type}
structure Nearby (X : Type) where
  holds : (X → Prop) → Prop
  all : ∀ {P}, (∀ x, P x) → holds P
  both : ∀ {P R}, holds P → holds R → holds (fun v => P v ∧ R v)
  imp : ∀ {P R}, holds P → (∀ v, P v → R v) → holds R

def localAt (x : X) (d : X → X → C) : Nearby X where
  holds P := ∃ ε : Q, 0<ε ∧ ∀ y, d x y ≤ q ε → P y
  all h := ⟨1,ConstructiveRational.zero_lt_fraction_one,fun y _ => h y⟩
  both := by
    rintro _ _ ⟨a,p,h⟩ ⟨b,r,k⟩
    exact ⟨min a b,lt_min p r,fun v t =>
      ⟨h v (t.trans (ofBase_le_iff.mpr (min_le_left _ _))),
       k v (t.trans (ofBase_le_iff.mpr (min_le_right _ _)))⟩⟩
  imp := by
    rintro _ _ ⟨a,p,h⟩ k
    exact ⟨a,p,fun v t => k v (h v t)⟩

abbrev gap (x y : C) : C := cutDistanceData.dist x y
def scalarAt (x : C) := localAt x gap
def box (u v : I → C) (ε : Q) := ∀ i, gap (u i) (v i)≤q ε
def atVec (u : I → C) : Nearby (I → C) where
  holds P := ∃ ε : Q, 0<ε ∧ ∀ v, box u v ε → P v
  all h := ⟨1,ConstructiveRational.zero_lt_fraction_one,fun v _ => h v⟩
  both := by
    rintro _ _ ⟨a,p,h⟩ ⟨b,r,k⟩
    exact ⟨min a b,lt_min p r,fun v t =>
      ⟨h v (fun i => (t i).trans (ofBase_le_iff.mpr (min_le_left _ _))),
       k v (fun i => (t i).trans (ofBase_le_iff.mpr (min_le_right _ _)))⟩⟩
  imp := by
    rintro _ _ ⟨a,p,h⟩ k
    exact ⟨a,p,fun v t => k v (h v t)⟩

def Varies (U : Nearby X) (f : X → C) (a : C) : Prop :=
  ∀ ε : Q, 0<ε → U.holds (fun v => gap a (f v)≤q ε)
variable {U : Nearby X} {f g : X → C} {a b : C}
theorem fixed (U : Nearby X) (a : C) : Varies U (fun _ => a) a := by
  intro ε hε
  apply U.all
  intro x
  change gap a a ≤ q ε
  rw [show gap a a=0 from (cutDistanceData.eq_zero_iff _ _).mpr rfl]
  exact ofBase_le_iff.mpr hε.le

theorem scalar (x : C) : Varies (scalarAt x) (fun y => y) x :=
  fun ε h => ⟨ε,h,fun _ e => e⟩
theorem component (u : I → C) (i : I) : Varies (atVec u) (fun v => v i) (u i) :=
  fun ε h => ⟨ε,h,fun _ e => e i⟩

theorem Varies.add (h : Varies U f a) (k : Varies U g b) :
    Varies U (fun t => f t+g t) (a+b) := by
  intro ε hε
  obtain ⟨η,p,r⟩ := exists_rational_half hε
  refine U.imp (U.both (h η p) (k η p)) ?_
  rintro v ⟨hf,hg⟩
  change cutAbs (a+b-(f v+g v)) ≤ q ε
  rw [show a+b-(f v+g v)=a-f v+(b-g v) by ring]
  exact (cutAbs_add_le _ _).trans ((BracketedReal.add_le_add hf hg).trans
    (by rw [←ofBase_add,r]))

theorem Varies.neg (h : Varies U f a) : Varies U (fun v => -f v) (-a) := by
  intro ε hε
  refine U.imp (h ε hε) ?_
  intro v t
  change cutAbs (-a-(-f v)) ≤ q ε
  rw [show -a-(-f v)= -(a-f v) by ring,cutAbs_neg]
  exact t

theorem Varies.sub (h : Varies U f a) (k : Varies U g b) :
    Varies U (fun v => f v-g v) (a-b) := by simpa only [sub_eq_add_neg] using h.add k.neg

theorem Varies.mul (h : Varies U f a) (k : Varies U g b) :
    Varies U (fun t => f t*g t) (a*b) := by
  intro ε hε
  obtain ⟨η,p,r⟩ := exists_rational_half hε
  obtain ⟨δ,pd,hd⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance a p
  obtain ⟨γ,pg,hg⟩ := UniformSimpleApproximation.exists_scalar_mul_tolerance (cutAbs b+1) p
  refine U.imp (U.both (h γ pg) (U.both (k δ pd) (k 1 ConstructiveRational.zero_lt_fraction_one))) ?_
  rintro v ⟨vf,vg,vg1⟩
  have bnd : cutAbs (g v) ≤ cutAbs (cutAbs b+1) := by
    rw [show g v=b+ -(b-g v) by ring]
    apply (cutAbs_add_le _ _).trans
    rw [cutAbs_neg]
    exact (BracketedReal.add_le_add (le_refl _) vg1).trans (le_cutAbs _)
  change cutAbs (a*b-f v*g v) ≤ q ε
  rw [show a*b-f v*g v=a*(b-g v)+g v*(a-f v) by ring]
  refine (cutAbs_add_le _ _).trans ((BracketedReal.add_le_add ?_ ?_).trans
    (show q η+q η ≤ q ε by rw [←ofBase_add,r]))
  · exact (cutAbs_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_left vg (cutAbs_nonneg a)).trans hd)
  · exact (cutAbs_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_right bnd (cutAbs_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left vf (cutAbs_nonneg _)).trans hg))

theorem Varies.pow (h : Varies U f a) (n : ℕ) :
    Varies U (fun t => f t^n) (a^n) := by
  induction n with
  | zero => simp only [pow_zero];exact fixed _ _
  | succ n ih => simp only [pow_succ];exact ih.mul h

end PHI1Paper.Specialize

