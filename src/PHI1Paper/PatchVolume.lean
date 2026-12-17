module
public import PHI1Paper.HomogeneousProper
@[expose] public section

namespace PhiMeans.ChoiceFree.PHI1.Hausdorff
open Set BracketedReal ExtendedCutIntegral
open PHI1ACFree.CompactAnalysis
set_option autoImplicit false
universe u
local notation "C" => CutReal
local notation "Q" => ConstructiveRational

private local instance (priority := 2500) : IsOrderedRing Q :=
  BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2500) : NoMaxOrder Q :=
  ⟨fun a => ⟨a+1,lt_add_of_pos_right a ConstructiveRational.zero_lt_fraction_one⟩⟩
private local instance (priority := 2500) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2500) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2500) : AddLeftReflectLE C where
  le_of_add_le_add_left {a _ _} h := by
    have H := BracketedReal.add_le_add (le_rfl : -a ≤ -a) h
    simpa only [← _root_.add_assoc, neg_add_cancel, _root_.zero_add] using H
private local instance (priority := 2500) : AddRightReflectLE C where
  le_of_add_le_add_right {a _ _} h := by
    have H := BracketedReal.add_le_add h (le_rfl : -a ≤ -a)
    simpa only [_root_.add_assoc, add_neg_cancel, _root_.add_zero] using H
open PHI1ACFree PHI1Paper.Specialize
set_option maxHeartbeats 1300000
variable (em : ∀ P : Prop, P ∨ ¬P)
variable {X : Type} {d : DistanceData C X} {a b x y z w : X}

open CutEuclidean PHI1Paper.FiniteCoordinateCompactness
variable {n : ℕ} {p : X} {f : Tangent n → X}



/-- A single local Lipschitz parametrization of the reference space.
No other charts and no globally regular extension are required. -/
def Patch (d : DistanceData C X) (p : X) (n : ℕ) :=
  ∃ (f : Tangent n → X) (R L : C) (r : Q), 0≤R ∧ 0<L ∧ 0<r ∧ LipBall d f R L ∧
    ∀ x, d.dist p x≤ofBase r → ∃ u, norm u≤R ∧ f u=x

def motion (d : DistanceData C X) :=
  {T : X ≃ X // ∀ a b, d.dist (T a) (T b)=d.dist a b}

def pieces (d : DistanceData C X) (f : Tangent n → X) (R : C) (A : List (motion d))
    (U : List (Set (Tangent n))) :=
  A.flatMap fun i => U.map fun V => (fun t => i.val (f t)) '' (V ∩ {t | norm t≤R})

theorem pieces_length (R : C) (A : List (motion d)) (U : List (Set (Tangent n))) :
    (pieces d f R A U).length=A.length*U.length := by
  induction A with
  | nil => rw [pieces,List.flatMap_nil,List.length_nil,List.length_nil,Nat.zero_mul]
  | cons i A ih =>
    unfold pieces at ih ⊢
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

variable {R L r c : C}

theorem pieces_cells (hf : LipBall d f R L) (hl : 0≤L) (A : List (motion d))
    {U : List (Set (Tangent n))} (cells : Cells (euclid n) r U) :
    Cells d (L*r) (pieces d f R A U) := by
  intro W w
  obtain ⟨i,_,u⟩ := List.mem_flatMap.mp w
  obtain ⟨V,hV,rfl⟩ := List.mem_map.mp u
  rintro _ ⟨x,⟨hx,nx⟩,rfl⟩ _ ⟨y,⟨hy,ny⟩,rfl⟩
  exact (i.property _ _).trans_le ((hf x nx y ny).trans
    (mul_le_mul_of_nonneg_left (cells V hV _ hx _ hy) hl))

theorem pieces_cover {A : List (motion d)} {U : List (Set (Tangent n))} {E : Set X}
    (sur : ∀ x∈E, ∃ i∈A, ∃ u, norm u≤R ∧ i.val (f u)=x)
    (cov : Covers {u | norm u≤R} U) : Covers E (pieces d f R A U) := by
  intro x hx
  obtain ⟨i,hi,u,hu,e⟩ := sur x hx
  obtain ⟨V,hv,b⟩ := cov u hu
  refine ⟨_,List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨V,hv,rfl⟩⟩,?_⟩
  exact ⟨u,⟨b,hu⟩,e⟩

include em in
theorem finite_pieces [MeasurableSpace X] (H : Supplied d n c) (hc : 0≤c)
    (hl : 0<L) (hf : LipBall d f R L)
    {A : List (motion d)} {E : Set X} (m : MeasurableSet E)
    (sur : ∀ x∈E, ∃ i∈A, ∃ u, norm u≤R ∧ i.val (f u)=x) : H.mass E≠none := by
  intro no
  obtain ⟨B,hB⟩ := finite_grid_cost em n R c hc
  obtain ⟨_,v,_,big,_⟩ := ((A.length:C)*(L^n*B)).bracket ConstructiveRational.zero_lt_fraction_one
  have l := H.spec E m v
  rw [no] at l
  obtain ⟨δ,w,a,h,neg⟩ := l.mp trivial
  obtain ⟨s,hs,g⟩ := divide_pos em hl a
  obtain ⟨r,U,pos,rs,cell,cov,bound⟩ := hB s hs
  have dlt := (mul_le_mul_of_nonneg_left rs hl.le).trans_eq g
  obtain ⟨W,t,o,i,j,k,cost⟩ := finite_budget (n:=n) (pieces_cover sur cov)
    (pieces_cells hf hl.le A cell) (mul_nonneg hl.le pos) dlt hc
  have len : 0≤(A.length:C) := by
    simpa only [Nat.cast_zero] using scalar_mono (Nat.zero_le A.length)
  apply neg
  refine ⟨W,t,o,i,j,k,fun m => (cost m).trans ?_⟩
  rw [pieces_length,Nat.cast_mul,mul_pow]
  calc
    _ = (A.length:C)*(L^n*((U.length:C)*(c*r^n))) := by ring
    _ ≤ (A.length:C)*(L^n*B) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound (cost_pos em n hl).le) len
    _ ≤ _ := (le_ofBase_of_not_lower big).trans h.le

include em in
theorem patch_windows [MeasurableSpace X] (H : Supplied d n c) (hc : 0≤c)
    (hom : Homogeneous d) (proper : BallCompact d) (patch : Patch d p n) :
    FiniteWindows H p := by
  intro E hE
  obtain ⟨K,k,sub⟩ := cutMetricWindowSets_boundedFrom d p hE p
  obtain ⟨f,R,L,t,_,pl,pt,hf,reach⟩ := patch
  let B (i : motion d) := cutRationalOpenBall d (i.val p) t
  have cov : ∀ x∈{x | d.dist p x≤K}, ∃ i, x∈B i := by
    intro x _
    obtain ⟨T,iso,e⟩ := hom p x
    exact ⟨⟨T,iso⟩,0,pt,by change d.dist (T p) x≤ofBase (0:Q);rw [e,(d.eq_zero_iff _ _).mpr rfl];exact le_rfl⟩
  obtain ⟨A,u⟩ := proper p K k _ B (fun i => isCutOpenIn_cutRationalOpenBall _ _ _ _) cov
  refine finite_pieces em H hc pl hf (A:=A) hE.1 ?_
  intro x hx
  obtain ⟨i,hi,s,st,v⟩ := u x ((d.symmetric _ _).trans_le (sub x hx))
  have j : d.dist p (i.val.symm x)≤ofBase t := by
    rw [←i.property,i.val.apply_symm_apply]
    exact v.trans (ofBase_le_iff.mpr st.le)
  obtain ⟨y,b,fy⟩ := reach (i.val.symm x) j
  exact ⟨i,hi,y,b,by rw [fy,i.val.apply_symm_apply]⟩


end PhiMeans.ChoiceFree.PHI1.Hausdorff
