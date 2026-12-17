module
public import PHI1Paper.RawTensor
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




namespace AtlasConstruction
open CoordinateAtlas Energy CutEuclidean Track LocalFlow LengthConverse
set_option maxHeartbeats 4900000
set_option maxRecDepth 8200
variable {n : ℕ} {p q : X} {r s t u h l k δ σ τ ε : C}
local notation "E" => Tangent n

variable {F B : LocalChart X n} {O : Set X → Prop}
  {S : X → X} {x₀ y₀ : Tangent n} {T U : Tangent n ≃ₗ[C] Tangent n} {R r₁ : C}

variable {J : Set (LocalChart X n)} {v z : Tangent n}

include em in
theorem Adaptation.patch (a : Adaptation F x₀ T R) (h : OpenChart F O) :
    PatchData O (adapted F x₀ T R) := by
  refine ⟨a.positive,?_,?_,?_⟩
  · intro x hx
    change unshift x₀ T (F.get (F.put (shift x₀ T x)))=x
    rw [h.inverse _ (a.inside _ hx),unshift_shift]
  · intro V o x hx u
    obtain ⟨q,p,k⟩ := h.continuous _ o _ (a.inside _ hx) u
    obtain ⟨δ,d,c⟩ := little em T (positive_gap p)
    obtain ⟨r,pr,e⟩ := CutScalars.positive_lower_of_pos em d
    refine ⟨r,pr,?_⟩
    intro y hy l
    apply k _ (a.inside y hy)
    change norm (shift x₀ T x-shift x₀ T y)≤_
    rw [shift_sub]
    exact c _ (l.trans (ofBase_le_of_lower e))
  intro x i ε p
  have j : norm x<R := i
  obtain ⟨b,l,g,k,_⟩ := smaller em (sub_pos.mpr j) p p
  obtain ⟨δ,m,q⟩ := little em T.symm l
  obtain ⟨V,o,xv,w⟩ := h.interior _ (a.inside _ j.le) δ m
  refine ⟨V,o,xv,?_⟩
  intro y hy
  obtain ⟨z,_,d,e⟩ := w _ hy
  have r : norm (unshift x₀ T z-x)≤b := by
    have u := unshift_sub x₀ T z (shift x₀ T x)
    rw [unshift_shift] at u
    rw [u]
    exact q _ d
  have t := (norm_add_le (unshift x₀ T z-x) x).trans (join (r.trans g) le_rfl)
  rw [sub_add_cancel,sub_add_cancel] at t
  refine ⟨unshift x₀ T z,t,r.trans k,?_⟩
  change F.put (shift x₀ T (unshift x₀ T z))=y
  rw [shift_unshift,e]

/-- Metric transformation law and differential restricted to the
actual overlap. The maps may be arbitrary off their patches. -/
def Preserves (S : X → X) (F B : LocalChart X n) :=
  ∀ x∈F.region, ∀ y∈B.region, S (F.put x)=B.put y →
    ∃ L : Tangent n →ₗ[C] Tangent n,
      (∀ v, B.metric y (L v) (L v)=F.metric x v v) ∧
      ∀ ε : C, 0<ε → ∃ δ : C, 0<δ ∧ ∀ z∈F.region, norm (z-x)≤δ →
        ∀ w∈B.region, S (F.put z)=B.put w → norm (w-y-L (z-x))≤ε*norm (z-x)

def ContinuousIn (O : Set X → Prop) (S : X → X) := ∀ V, O V → O (S ⁻¹' V)

theorem near (a : OpenChart F O) (b : OpenChart B O) (c : ContinuousIn O S)
    (v : x₀∈F.region) (i : y₀∈B.region) (e : S (F.put x₀)=B.put y₀) :
    ∃ δ : C, 0<δ ∧ ∀ z∈F.region, norm (z-x₀)≤δ → ∃ w∈B.region, S (F.put z)=B.put w := by
  obtain ⟨V,o,y,l⟩ := b.interior y₀ i 1 CutAtomCompletion.one_positive
  rw [←e] at y
  obtain ⟨r,p,k⟩ := a.continuous _ (c _ o) _ v y
  refine ⟨_,positive_gap p,?_⟩
  intro z iz j
  obtain ⟨w,q,_,g⟩ := l _ (k _ iz (((euclid n).symmetric _ _).trans_le j))
  exact ⟨w,q,g.symm⟩

include em in
theorem sandwich (T U : Tangent n ≃ₗ[C] Tangent n) (p : 0<ε) :
    ∃ η : C, 0<η ∧ ∀ v w, norm w≤η*norm (T v) → norm (U.symm w)≤ε*norm v := by
  obtain ⟨K,i,k⟩ := bound T
  obtain ⟨A,j,a⟩ := bound U.symm
  obtain ⟨η,h,e⟩ := divide_pos em (CutScalars.product_positive em _ _ j i) p
  refine ⟨η,h,?_⟩
  intro v w l
  exact (a _).trans ((mul_le_mul_of_nonneg_left
    (l.trans (mul_le_mul_of_nonneg_left (k _) h.le)) j.le).trans_eq (by rw [←e];ring))

include em in
theorem Preserves.transition (k : Preserves S F B) (a : OpenChart F O)
    (b : OpenChart B O) (c : ContinuousIn O S)
    (g : Adaptation F x₀ T R) (h : Adaptation B y₀ U r₁) :
    Transition (push S (adapted F x₀ T R)) (adapted B y₀ U r₁) := by
  intro x y i j e
  have l := g.inside x i
  have m := h.inside y j.le
  obtain ⟨L,law,d⟩ := k _ l _ m e
  let M := U.symm.toLinearMap.comp (L.comp T.toLinearMap)
  refine ⟨M,?_,?_⟩
  · intro v
    change B.speed (shift y₀ U y) (U (U.symm (L (T v))))=F.speed (shift x₀ T x) (T v)
    rw [U.apply_symm_apply]
    apply sqrt_unique (cutSqrt_nonnegative (B.nn _ _)) (cutSqrt_nonnegative (F.nn _ _))
    rw [cutSqrt_mul_self,cutSqrt_mul_self,law]
  intro ε p
  obtain ⟨η,t,f⟩ := sandwich em T U p
  obtain ⟨δ,w,r⟩ := d _ t
  obtain ⟨β,u,s⟩ := near a b c l m e
  obtain ⟨γ,q,g₁,g₂,_⟩ := smaller em w u w
  obtain ⟨α,o,a₀⟩ := little em T q
  refine ⟨α,o,?_⟩
  intro z iz hz
  have u₀ : norm (shift x₀ T z-shift x₀ T x)≤γ := by rw [shift_sub];exact a₀ _ hz
  obtain ⟨w,iw,eq⟩ := s _ (g.inside _ iz) (u₀.trans g₂)
  have D := r _ (g.inside _ iz) (u₀.trans g₁) w iw eq
  rw [shift_sub] at D
  have P := f _ _ D
  rw [equ_sub U.symm,equ_sub U.symm] at P
  change norm (unshift y₀ U (B.get (S (F.put (shift x₀ T z))))-y-U.symm (L (T (z-x))))≤_
  rw [eq,b.inverse _ iw]
  have E₀ := unshift_sub y₀ U w (shift y₀ U y)
  rw [unshift_shift,equ_sub] at E₀
  rw [E₀]
  exact P

def orthogonalCharts (J : Set (LocalChart X n)) : Set (Frame X n) :=
  {f | ∃ F∈J, ∃ x T R, Adaptation F x T R ∧ adapted F x T R=f}

structure Atlas (J : Set (LocalChart X n)) (O : Set X → Prop) : Prop where
  separated : ∀ x y, x≠y → ∃ U V, O U ∧ O V ∧ x∈U ∧ y∈V ∧ ∀ z, z∈U → z∈V → False
  covers : ∀ p, ∃ F∈J, ∃ x∈F.region, F.put x=p
  patch : ∀ F∈J, OpenChart F O
  regular : ∀ F∈J, ∃ D H, SmoothTensor F D H
  overlaps : ∀ F∈J, ∀ B∈J, Preserves id F B

include em in
theorem Atlas.normal (a : Atlas J O) : MetricCharts (orthogonalCharts J) O := by
  refine ⟨a.separated,?_,?_,?_,?_⟩
  · intro p
    obtain ⟨F,j,x,h,e⟩ := a.covers p
    obtain ⟨T,R,k⟩ := adapt em (a.patch F j) h
    refine ⟨_,⟨F,j,x,T,R,k,rfl⟩,?_⟩
    change F.put (shift x T 0)=p
    rw [shift_zero,e]
  · rintro _ ⟨F,j,x,T,R,k,rfl⟩
    exact k.patch em (a.patch F j)
  · rintro _ ⟨F,j,x,T,R,k,rfl⟩
    obtain ⟨_,_,v⟩ := a.regular F j
    exact k.field em v
  rintro _ ⟨F,j,x,T,R,k,rfl⟩ _ ⟨B,l,y,U,r,m,rfl⟩
  exact (a.overlaps F j B l).transition em (a.patch _ j) (a.patch _ l) (fun _ h => h) k m

end AtlasConstruction
end PhiMeans.ChoiceFree.PHI1.Hausdorff
