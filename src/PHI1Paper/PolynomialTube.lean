module
public import PHI1Paper.VaryPolynomial
public import PHI1Paper.FiniteCoordinateCompactness
public import PHI1Paper.QuadraticCoordinates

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

open FiniteCoordinateCompactness
variable {X : Type}
def joint (u : I → C) (d : DistanceData C X) (x : X) : Nearby ((I → C) × X) where
  holds P := ∃ ε : Q, 0<ε ∧ ∀ v y, box u v ε → d.dist x y≤q ε → P (v,y)
  all h := ⟨1,ConstructiveRational.zero_lt_fraction_one,fun v y _ _ => h (v,y)⟩
  both := by
    rintro _ _ ⟨a,p,h⟩ ⟨b,r,k⟩
    exact ⟨min a b,lt_min p r,fun v y t z =>
      ⟨h v y (fun i => (t i).trans (BracketedReal.ofBase_le_iff.mpr (min_le_left _ _)))
        (z.trans (BracketedReal.ofBase_le_iff.mpr (min_le_left _ _))),
       k v y (fun i => (t i).trans (BracketedReal.ofBase_le_iff.mpr (min_le_right _ _)))
        (z.trans (BracketedReal.ofBase_le_iff.mpr (min_le_right _ _)))⟩⟩
  imp := by
    rintro _ _ ⟨a,p,h⟩ k
    exact ⟨a,p,fun v y t z => k _ (h v y t z)⟩

theorem tube {u : I → C} {P : (I → C) → X → Prop}
    {d : DistanceData C X} {K : Set X} (k : HasFiniteCutOpenSubcovers.{0,0} d K)
    (h : ∀ x ∈ K, (joint u d x).holds (fun z => P z.1 z.2)) :
    (atVec u).holds (fun v => ∀ y ∈ K, P v y) := by
  let J := {a : X × Q // 0<a.2 ∧ ∀ v y, box u v a.2 → d.dist a.1 y≤q a.2 → P v y}
  let U := fun i : J => cutRationalOpenBall d i.val.1 i.val.2
  have cover : ∀ x ∈ K, ∃ i : J, x ∈ U i := by
    intro x hx
    obtain ⟨ε,t,w⟩ := h x hx
    exact ⟨⟨(x,ε),t,w⟩,0,t,((d.eq_zero_iff x x).mpr rfl).le⟩
  obtain ⟨L,hl⟩ := k J U (fun i => isCutOpenIn_cutRationalOpenBall _ _ _ _) cover
  obtain ⟨δ,p,c⟩ := exists_positive_rational_lowerBound_of_list (fun i : J => i.val.2)
    (fun i => i.property.1) L
  refine ⟨δ,p,?_⟩
  intro v hv y hy
  obtain ⟨i,hi,s,a,b⟩ := hl y hy
  exact i.property.2 v y (fun j => (hv j).trans (BracketedReal.ofBase_le_iff.mpr (c i hi)))
    (b.trans (BracketedReal.ofBase_le_iff.mpr a.le))

open PHI1Choice.FiniteGram PSDGram
theorem varieDot {m : ℕ} {U : Nearby X} {a b : Fin m → C} {f g : X → Fin m → C}
    (h : ∀ i, Varies U (fun x => f x i) (a i)) (k : ∀ i, Varies U (fun x => g x i) (b i)) :
    Varies U (fun x => dot (f x) (g x)) (dot a b) := by
  induction m with
  | zero => exact fixed U 0
  | succ m ih =>
    exact ((h 0).mul (k 0)).add (ih (a:=fun i => a i.succ) (b:=fun i => b i.succ)
      (f:=fun t i => f t i.succ) (g:=fun t i => g t i.succ)
      (fun i => h i.succ) (fun i => k i.succ))

theorem varieForm {m : ℕ} {U : Nearby X} {a : Fin m → C} {f : X → Fin m → C}
    {M : Fin m → Fin m → C} {N : X → Fin m → Fin m → C}
    (h : ∀ i, Varies U (fun x => f x i) (a i))
    (k : ∀ i j, Varies U (fun x => N x i j) (M i j)) :
    Varies U (fun x => form (N x) (f x) (f x)) (form M a a) := by
  simp only [form_nested]
  exact varieDot (f:=f) (g:=fun t i => dot (N t i) (f t)) h
    (fun i => varieDot (f:=fun t => N t i) (g:=f) (k i) h)

open CutEuclidean in
theorem norm_cont {m : ℕ} (u : I → C) (x : Point Q m) :
    Varies (joint u distanceData x) (fun z => norm z.2) (norm x) := by
  intro ε p
  refine ⟨ε,p,?_⟩
  intro v y _ h
  apply (BracketedReal.cutDistanceData_dist_le_iff (positive_gap p).le).mpr
  change norm (x-y)≤q ε at h
  constructor
  · have a := norm_add_le y (x-y)
    rw [add_sub_cancel] at a
    exact a.trans (BracketedReal.add_le_add (le_refl _) h)
  · have a := norm_add_le x (y-x)
    rw [add_sub_cancel,←norm_neg (y-x),neg_sub] at a
    exact a.trans (BracketedReal.add_le_add (le_refl _) h)

open CutEuclidean in
theorem coord_cont {m : ℕ} (u : I → C) (x : Point Q m) (i : Fin m) :
    Varies (joint u distanceData x) (fun z => z.2 i) (x i) :=
  fun ε p => ⟨ε,p,fun _ y _ h => (cutAbs_coordinate_le_norm (x-y) i).trans h⟩

end PHI1Paper.Specialize

