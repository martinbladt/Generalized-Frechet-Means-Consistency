module
public import PHI1Paper.AtlasJoin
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




namespace CoordinateAtlas
open Energy CutEuclidean Track LocalFlow LengthConverse
set_option maxHeartbeats 4900000
set_option maxRecDepth 8200
variable {n : ℕ} {p q : X} {r s t u h l k δ σ τ ε : C}
local notation "E" => Tangent n

variable {J : Set (Frame X n)} {O : Set X → Prop}
  {f g : Frame X n} {γ η : C → X}

/-- The ambient topology and the actual domain and image conditions
of an invertible coordinate patch. -/
structure PatchData (O : Set X → Prop) (f : Frame X n) : Prop where
  size : 0<f.radius
  inverse : ∀ x, norm x≤f.radius → f.get (f.put x)=x
  continuous : ∀ U, O U → IsCutOpenIn (euclid n) {x | norm x≤f.radius} (f.put ⁻¹' U)
  interior : ∀ x, norm x<f.radius → ∀ ε : C, 0<ε →
    ∃ U, O U ∧ f.put x∈U ∧ ∀ y∈U, ∃ z, norm z≤f.radius ∧ norm (z-x)≤ε ∧ f.put z=y

/-- Fréchet differentiability on the source ball of a coordinate change.
The tangent map preserves the metric norm at the overlap point. -/
def Transition (f g : Frame X n) :=
  ∀ x y, norm x≤f.radius → norm y<g.radius → f.put x=g.put y →
    ∃ L : Tangent n →ₗ[C] Tangent n, (∀ v, g.speed y (L v)=f.speed x v) ∧
    ∀ e : C, 0<e → ∃ δ : C, 0<δ ∧
    ∀ z, norm z≤f.radius → norm (z-x)≤δ →
      norm (g.get (f.put z)-y-L (z-x))≤e*norm (z-x)

structure Charts (J : Set (Frame X n)) (O : Set X → Prop) : Prop where
  separated : ∀ x y, x≠y → ∃ U V, O U ∧ O V ∧ x∈U ∧ y∈V ∧ ∀ z, z∈U → z∈V → False
  covers : ∀ p, ∃ f∈J, f.put 0=p
  patch : ∀ f∈J, PatchData O f
  norms : ∀ f∈J, NormLaws f
  overlaps : ∀ f∈J, ∀ g∈J, Transition f g

theorem Charts.supply (c : Charts J O) : Supply J := by
  intro p
  obtain ⟨f,j,h⟩ := c.covers p
  exact ⟨f,j,h,(c.patch f j).size⟩

theorem displacement (x v : E) (p : 0≤h) : norm (x+h • v-x)=h*norm v := by
  rw [add_sub_cancel_left,scaled_norm p]

include em in
theorem shrink_time (v : E) (pe : 0<ε) : ∃ δ : C, 0<δ ∧ ∀ h, h≤δ → h*norm v≤ε := by
  obtain ⟨d,p,e⟩ := divide_pos em (add_pos_of_pos_of_nonneg CutAtomCompletion.one_positive
    (norm_nonnegative v)) pe
  refine ⟨d,p,?_⟩
  intro h hd
  rw [←e]
  exact calc_le (join (mul_le_mul_of_nonneg_right hd (norm_nonnegative v)) p.le) (by ring)

include em in
theorem Side.open_at (c : Charts J O) (a : Side J γ l t σ)
    {U : Set X} (o : O U) (v : γ t∈U) :
    ∃ δ : C, 0<δ ∧ ∀ h, 0≤h → h≤δ → UnitTime (t+σ*h) → γ (t+σ*h)∈U := by
  obtain ⟨f,j,x,w,i,z,_,d,p,m⟩ := a
  have u : f.put x∈U := z.symm ▸ v
  obtain ⟨r,pr,g⟩ := (c.patch f j).continuous U o x i u
  obtain ⟨b,pb,k⟩ := shrink_time em w (positive_gap pr)
  obtain ⟨δ,q,δd,δb,_⟩ := smaller em p pb pb
  refine ⟨δ,q,?_⟩
  intro h ph hδ s
  obtain ⟨l,e⟩ := m h ph (hδ.trans δd) s
  rw [←e]
  apply g _ l
  rw [(euclid n).symmetric]
  exact (displacement x w ph).trans_le (k h (hδ.trans δb))

include em in
theorem Paths.open_preimage (c : Charts J O) (a : Paths J γ l) {U : Set X} (o : O U) :
    IsCutOpenIn cutDistanceData (Icc 0 1) (γ ⁻¹' U) := by
  intro t u i
  obtain ⟨d,p,b⟩ := Side.open_at em c (a.2.2 _ u _ left) o i
  obtain ⟨e,q,h⟩ := Side.open_at em c (a.2.2 _ u _ right) o i
  obtain ⟨δ,pd,db,dh,_⟩ := smaller em p q p
  obtain ⟨r,pr,j⟩ := CutScalars.positive_lower_of_pos em pd
  refine ⟨r,pr,?_⟩
  intro s hs z
  have g := (cutDistanceData_dist_le_iff pd.le).mp (z.trans (ofBase_le_of_lower j))
  rcases cut_le_total_of_em em s t with l|l
  · have k : t-s≤d := (show t-s≤δ from calc_le g.1 (by ring)).trans db
    have eq : t+(-1:C)*(t-s)=s := by ring
    have v := b _ (sub_nonneg.mpr l) k (by rw [eq];exact hs)
    rw [eq] at v
    exact v
  have k : s-t≤e := (show s-t≤δ from calc_le g.2 (by ring)).trans dh
  have eq : t+1*(s-t)=s := by ring
  have v := h _ (sub_nonneg.mpr l) k (by rw [eq];exact hs)
  rw [eq] at v
  exact v

/- In another chart the one-sided slope is the transition differential
applied to the actual coordinate velocity. -/
include em in
theorem Side.slope (c : Charts J O) (a : Side J γ l t σ) (j : g∈J)
    {y : E} (i : norm y<g.radius) (z : g.put y=γ t) :
    ∃ w, g.speed y w≤l ∧ ∀ ε : C, 0<ε → ∃ δ : C, 0<δ ∧
      ∀ h, 0≤h → h≤δ → UnitTime (t+σ*h) →
        g.put (g.get (γ (t+σ*h)))=γ (t+σ*h) ∧ norm (g.get (γ (t+σ*h))-y)≤ε ∧
        norm (g.get (γ (t+σ*h))-y-h • w)≤h*ε := by
  obtain ⟨f,jf,x,v,ix,ex,s,d,p,b⟩ := a
  obtain ⟨L,hL,df⟩ := c.overlaps f jf g j x y ix i (ex.trans z.symm)
  refine ⟨L v,(hL v).trans_le s,?_⟩
  intro ε pe
  obtain ⟨U,o,u,k⟩ := (c.patch _ j).interior y i ε pe
  rw [z] at u
  obtain ⟨r,pr,h⟩ := Side.open_at em (σ:=σ) (l:=l) c ⟨f,jf,x,v,ix,ex,s,d,p,b⟩ o u
  obtain ⟨e,q,w⟩ := shrink_time em v pe
  obtain ⟨δ,pd,approx⟩ := df e q
  obtain ⟨s₀,ps,h₀⟩ := shrink_time em v pd
  obtain ⟨β,pβ,br,bs,bd⟩ := smaller em pr ps p
  refine ⟨β,pβ,?_⟩
  intro a pa ha ta
  obtain ⟨m,g₀,g₁,g₂⟩ := k _ (h a pa (ha.trans br) ta)
  have eq : g.get (γ (t+σ*a))=m := by rw [←g₂,(c.patch _ j).inverse _ g₀]
  refine ⟨by rw [eq,g₂],by rw [eq];exact g₁,?_⟩
  obtain ⟨a₀,a₁⟩ := b a pa (ha.trans bd) ta
  have app := approx _ a₀ ((displacement x v pa).trans_le (h₀ a (ha.trans bs)))
  rw [a₁,add_sub_cancel_left,map_smul,scaled_norm pa] at app
  exact app.trans (calc_le (mul_le_mul_of_nonneg_left (w _ le_rfl) pa) (by ring))

include em in
theorem velocities (c : Charts J O) (j : g∈J) (a : Paths J γ l) :
    Velocities g.put g.get g.speed g.radius γ l := by
  intro t pt t1 y i z
  obtain ⟨v,e,u⟩ := Side.slope em c (a.2.2 t ⟨pt,t1⟩ _ left) j i z
  obtain ⟨w,b,k⟩ := Side.slope em c (a.2.2 t ⟨pt,t1⟩ _ right) j i z
  refine ⟨-v,w,((c.norms _ j).neg _ _ i.le).trans_le e,b,?_⟩
  intro ε pe
  obtain ⟨d,p,L⟩ := u ε pe
  obtain ⟨r,q,R⟩ := k ε pe
  obtain ⟨δ,h,hd,hr,_⟩ := smaller em p q p
  refine ⟨δ,h,?_⟩
  intro s a₀ a₁ us tu
  have lt (o : s≤t) := L (t-s) (sub_nonneg.mpr o) (tu.trans hd)
    (by rw [show t+(-1:C)*(t-s)=s by ring];exact ⟨a₀,a₁⟩)
  have rt (o : t≤s) := R (s-t) (sub_nonneg.mpr o) (us.trans hr)
    (by rw [one_mul,add_sub_cancel];exact ⟨a₀,a₁⟩)
  rw [show t+(-1:C)*(t-s)=s by ring] at lt
  rw [one_mul,add_sub_cancel] at rt
  have first : g.put (g.get (γ s))=γ s ∧ norm (g.get (γ s)-y)≤ε := by
    rcases cut_le_total_of_em em s t with o|o
    · exact ⟨(lt o).1,(lt o).2.1⟩
    exact ⟨(rt o).1,(rt o).2.1⟩
  refine ⟨first.1,first.2,?_,fun o => (rt o).2.2⟩
  intro o
  rw [show y-g.get (γ s)-(t-s) • (-v)= -(g.get (γ s)-y-(t-s) • v) by module,norm_neg]
  exact (lt o).2.2

include em in
theorem coordinates (c : Charts J O) (j : f∈J) :
    Coordinates (Paths J) f.put f.get f.speed f.radius :=
  ⟨(c.patch _ j).inverse,fun _ _ _ => straight c.norms j,fun _ _ => velocities em c j⟩

end CoordinateAtlas
end PhiMeans.ChoiceFree.PHI1.Hausdorff
