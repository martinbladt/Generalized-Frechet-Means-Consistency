module
public import PHI1Paper.AtlasLegs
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

variable {α β : C}

structure Timing (l k t α β : C) : Prop where
  mid : 0<t
  endtime : t<1
  pos₁ : 0<α
  pos₂ : 0<β
  hit₁ : α*t=1
  hit₂ : β*(1-t)=1
  rate₁ : α*l=l+k
  rate₂ : β*k=l+k

include em in
theorem timing (p : 0<l) (q : 0<k) : ∃ t α β, Timing l k t α β := by
  have h := add_pos_of_pos_of_nonneg p q.le
  obtain ⟨t,a,b⟩ := divide_pos em h p
  have c : (l+k)*(1-t)=k := by rw [mul_sub,mul_one,b,add_sub_cancel_left]
  have d : 0<1-t := by
    rcases cut_le_total_of_em em 0 (1-t) with i|i
    · exact lt_of_le_of_ne i (fun e => q.ne' (c.symm.trans (by rw [←e,mul_zero])))
    have v := mul_le_mul_of_nonneg_left i h.le
    rw [c,mul_zero] at v
    exact (not_le_of_gt q v).elim
  obtain ⟨α,pa,ea⟩ := divide_pos em a CutAtomCompletion.one_positive
  obtain ⟨β,pb,eb⟩ := divide_pos em d CutAtomCompletion.one_positive
  refine ⟨t,α,β,a,sub_pos.mp d,pa,pb,(_root_.mul_comm _ _).trans ea,
    (_root_.mul_comm _ _).trans eb,?_,?_⟩
  · calc
      α*l = α*((l+k)*t) := by rw [b]
      _ = (l+k)*(t*α) := by ring
      _ = l+k := by rw [ea,mul_one]
  calc
    β*k = β*((l+k)*(1-t)) := by rw [c]
    _ = (l+k)*((1-t)*β) := by ring
    _ = l+k := by rw [eb,mul_one]

def Match (γ η ζ : C → X) (t α β : C) :=
  ∀ s, (s≤t → γ (α*s)=ζ s) ∧ (t≤s → η (β*(s-t))=ζ s)

include em in
theorem glue (spec : HasDescriptions X) (a : Timing l k t α β) (e : γ 1=η 0) :
    ∃ ζ, Match γ η ζ t α β := by
  obtain ⟨val,w⟩ := spec
  let P (s : C) (x : X) := (s≤t → γ (α*s)=x) ∧ (t≤s → η (β*(s-t))=x)
  have d : γ (α*t)=η (β*(t-t)) := by rw [a.hit₁,sub_self,mul_zero,e]
  have h (s : C) : ∃! x, P s x := by
    rcases cut_le_total_of_em em s t with i|i
    · refine ⟨γ (α*s),⟨fun _ => rfl,?_⟩,fun _ j => (j.1 i).symm⟩
      intro j
      rw [BracketedReal.le_antisymm i j]
      exact d.symm
    refine ⟨η (β*(s-t)),⟨?_,fun _ => rfl⟩,fun _ j => (j.2 i).symm⟩
    intro j
    rw [BracketedReal.le_antisymm j i]
    exact d
  exact ⟨fun s => val (P s) (h s),fun s => w (P s) (h s)⟩

theorem signed_step (p : Dir σ) (i : 0≤h) : σ*h≤h ∧ -h≤σ*h := by
  rcases p with rfl|rfl
  · rw [one_mul]
    exact ⟨le_rfl,(neg_nonpos.mpr i).trans i⟩
  rw [show (-1:C)*h= -h by ring]
  exact ⟨(neg_nonpos.mpr i).trans i,le_rfl⟩

include em in
theorem branch (s t : C) (p : Dir σ) :
    (∃ δ : C, 0<δ ∧ s≤t ∧ ∀ u, 0≤u → u≤δ → s+σ*u≤t) ∨
    (∃ δ : C, 0<δ ∧ t≤s ∧ ∀ u, 0≤u → u≤δ → t≤s+σ*u) := by
  rcases em (s=t) with rfl|ne
  · rcases p with rfl|rfl
    · right
      refine ⟨1,CutAtomCompletion.one_positive,le_rfl,?_⟩
      intro u hu _
      rw [one_mul]
      exact le_add_of_nonneg_right hu
    left
    refine ⟨1,CutAtomCompletion.one_positive,le_rfl,?_⟩
    intro u hu _
    rw [show s+(-1:C)*u=s-u by ring]
    exact sub_le_self _ hu
  rcases cut_le_total_of_em em s t with a|a
  · exact .inl ⟨_,sub_pos.mpr (lt_of_le_of_ne a ne),a,fun _ i j =>
      calc_le ((signed_step p i).1.trans j) (by ring)⟩
  exact .inr ⟨_,sub_pos.mpr (lt_of_le_of_ne a (Ne.symm ne)),a,fun _ i j =>
    calc_le (join (signed_step p i).2 j) (by ring)⟩

include em in
theorem matched (m : ∀ f∈J, NormLaws f) (p : 0<l) (q : 0<k) (a : Timing l k t α β)
    (c : Paths J γ l) (d : Paths J η k) {ζ : C → X} (w : Match γ η ζ t α β) :
    Paths J ζ (l+k) := by
  have h := add_pos_of_pos_of_nonneg p q.le
  have first (r : C) (u : UnitTime r) (i : r≤t) : UnitTime (α*r) :=
    ⟨mul_nonneg a.pos₁.le u.1,(mul_le_mul_of_nonneg_left i a.pos₁.le).trans_eq a.hit₁⟩
  have second (r : C) (u : UnitTime r) (i : t≤r) : UnitTime (β*(r-t)) :=
    ⟨mul_nonneg a.pos₂.le (sub_nonneg.mpr i),
      (mul_le_mul_of_nonneg_left (sub_le_sub_right u.2 t) a.pos₂.le).trans_eq a.hit₂⟩
  refine ⟨h.le,fun e => (h.ne' e).elim,?_⟩
  intro r u σ dir
  rcases branch em r t dir with ⟨δ,pd,i,j⟩|⟨δ,pd,i,j⟩
  · rw [←a.rate₁]
    apply Side.retime em (τ:=σ) m (c.2.2 _ (first r u i) σ dir) a.pos₁ ((w _).1 i) pd
    intro z z₁ z₂ z₃
    rw [show α*r+σ*(α*z)=α*(r+σ*z) by ring]
    exact ⟨first _ z₃ (j z z₁ z₂),(w _).1 (j z z₁ z₂)⟩
  rw [←a.rate₂]
  apply Side.retime em (τ:=σ) m (d.2.2 _ (second r u i) σ dir) a.pos₂ ((w _).2 i) pd
  intro z z₁ z₂ z₃
  rw [show β*(r-t)+σ*(β*z)=β*(r+σ*z-t) by ring]
  exact ⟨second _ z₃ (j z z₁ z₂),(w _).2 (j z z₁ z₂)⟩

include em in
theorem append_trip (spec : HasDescriptions X) (m : ∀ f∈J, NormLaws f)
    (a : Trip (Paths J) x y l) (b : Trip (Paths J) y z k) : Trip (Paths J) x z (l+k) := by
  obtain ⟨γ,c,u,v⟩ := a
  obtain ⟨η,d,g,j⟩ := b
  rcases em (l=0) with e|e
  · have f := v.symm.trans ((c.2.1 e _ finish).trans u)
    rw [e,_root_.zero_add]
    exact ⟨η,d,g.trans f,j⟩
  rcases em (k=0) with h|h
  · have f := j.symm.trans ((d.2.1 h _ finish).trans g)
    rw [h,_root_.add_zero]
    exact ⟨γ,c,u,v.trans f.symm⟩
  have p := lt_of_le_of_ne c.1 (Ne.symm e)
  have q := lt_of_le_of_ne d.1 (Ne.symm h)
  obtain ⟨t,α,β,f⟩ := timing em p q
  obtain ⟨ζ,w⟩ := glue em spec f (v.trans g.symm)
  have a₀ := (w _).1 f.mid.le
  have b₁ := (w _).2 f.endtime.le
  rw [mul_zero] at a₀
  rw [f.hit₂] at b₁
  exact ⟨ζ,matched em m p q f c d w,a₀.symm.trans u,b₁.symm.trans j⟩

include em in
theorem pieces (spec : HasDescriptions X) (s : Supply J) (m : ∀ f∈J, NormLaws f) :
    Pieces (Paths J) where
  positive _ _ h := h.1
  constant x := stationary s m x le_rfl
  back := by
    rintro x y l ⟨γ,a,i,j⟩
    exact ⟨_,reverse_path em m a,by rw [sub_zero,j],by rw [sub_self,i]⟩
  append _ _ _ _ _ a b := append_trip em spec m a b
  restrict _ _ h _ _ p q t := restrict_trip em s m h p q t

end CoordinateAtlas
end PhiMeans.ChoiceFree.PHI1.Hausdorff
