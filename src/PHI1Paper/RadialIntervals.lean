module
public import PHI1Paper.DirectMean
public import PHI1Paper.BasisGrowth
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


namespace Track
open CountableCharts
variable {p : X} {K : Set X} {T : Set C} {U : ℕ → Set X} {t : C}

/-- Two points comparable in the radial order from p. -/
def Comparable (d : DistanceData C X) (p x y : X) :=
  Between d p x y ∨ Between d p y x

theorem precedes_self (d : DistanceData C X) (p x : X) : Between d p x x := by
  rw [Between,(d.eq_zero_iff _ _).mpr rfl,_root_.add_zero]
theorem starts (d : DistanceData C X) (p x : X) : Between d p p x := by
  rw [Between,(d.eq_zero_iff _ _).mpr rfl,_root_.zero_add]

theorem precedes_trans (a : Between d p x y) (b : Between d p y z) : Between d p x z :=
  (b.pre a).1

theorem precedes_distance (a : Between d p x y) : d.dist x y=d.dist p y-d.dist p x := by
  rw [show d.dist p y=_ from a,add_sub_cancel_left]

theorem orient (a : Comparable d p x y) (b : d.dist p x≤d.dist p y) :
    Between d p x y := by
  rcases a with h|h
  · exact h
  have v := BracketedReal.le_antisymm b h.fst
  have u := precedes_distance h
  rw [v,sub_self] at u
  rw [(d.eq_zero_iff _ _).mp u]
  exact precedes_self d _ _

include em in
theorem comparable_closed (d : DistanceData C X) (p a : X) :
    StaysClosed d (fun x => Comparable d p a x) := by
  have u := (distance_scalar d p).closed em ((Scalar.const d (d.dist p a)).plus (distance_scalar d a))
  have v := (Scalar.const d (d.dist p a)).closed em ((distance_scalar d p).plus (scalar_distance d a))
  intro x h
  exact (localAt x d.dist).imp ((localAt x d.dist).both (u x (fun y => h (.inl y)))
    (v x (fun y => h (.inr y)))) (fun _ z w => w.elim z.1 z.2)

include em in
theorem between_closed (d : DistanceData C X) (p a : X) :
    StaysClosed d (fun x => Between d p x a) :=
  (Scalar.const d (d.dist p a)).closed em ((distance_scalar d p).plus (scalar_distance d a))

theorem interpolate (div : Divisible d) (a : Between d p x y) (u : d.dist p x≤t)
    (v : t≤d.dist p y) : ∃ z, Between d p x z ∧ Between d p z y ∧ d.dist p z=t := by
  have w : t-d.dist p x≤d.dist x y := by
    rw [precedes_distance a]; exact sub_le_sub v le_rfl
  obtain ⟨z,e,h⟩ := div x y _ (sub_nonneg.mpr u) w
  obtain ⟨b,c⟩ := a.extend h
  exact ⟨z,c,b,by rw [show d.dist p z=_ from c,e,add_sub_cancel]⟩

/-- At each step all surviving radial intervals still admit interpolation,
and each point extends as far as the prescribed set of radii requires. -/
structure Family (d : DistanceData C X) (p : X) (T : Set C) (K : Set X) : Prop where
  start : p∈K
  closed : StaysClosed d (fun x => x∈K)
  middle : ∀ {x y t}, x∈K → y∈K → Between d p x y → d.dist p x≤t → t≤d.dist p y →
    ∃ z∈K, Between d p x z ∧ Between d p z y ∧ d.dist p z=t
  forward : ∀ {x t}, x∈K → t∈T → d.dist p x≤t → ∃ z∈K, Between d p x z ∧ d.dist p z=t

include em in
theorem interval (div : Divisible d) (p y : X) :
    Family d p {t | t≤d.dist p y} {x | Between d p x y} := by
  refine ⟨starts d p y,between_closed em _ _ _,?_,?_⟩
  · intro a b r _ hb h u v
    obtain ⟨c,f,g,e⟩ := interpolate div h u v
    exact ⟨c,precedes_trans g hb,f,g,e⟩
  intro a t ha ht h
  obtain ⟨c,f,g,e⟩ := interpolate div ha h ht
  exact ⟨c,g,f,e⟩

def narrow (d : DistanceData C X) (p a : X) (K : Set X) :=
  {x | x∈K ∧ Comparable d p a x}

include em in
theorem Family.narrowing (h : Family d p T K) (m : a∈K) :
    Family d p T (narrow d p a K) := by
  refine ⟨⟨h.start,.inr (starts _ _ _)⟩,h.closed.both em (comparable_closed em _ _ _),?_,?_⟩
  · rintro x y t ⟨hx,u⟩ ⟨hy,v⟩ xy l r
    obtain ⟨z,hz,g,k,e⟩ := h.middle hx hy xy l r
    rcases u with ax|xa
    · exact ⟨z,⟨hz,.inl (precedes_trans ax g)⟩,g,k,e⟩
    rcases v with ay|ya
    · rcases cut_le_total_of_em em t (d.dist p a) with b|b
      · obtain ⟨w,j,f,s,q⟩ := h.middle hx m xa l b
        exact ⟨w,⟨j,.inr s⟩,f,precedes_trans s ay,q⟩
      obtain ⟨w,j,f,s,q⟩ := h.middle m hy ay b r
      exact ⟨w,⟨j,.inl f⟩,precedes_trans xa f,s,q⟩
    exact ⟨z,⟨hz,.inr (precedes_trans k ya)⟩,g,k,e⟩
  rintro x t ⟨hx,u⟩ ht l
  rcases u with ax|xa
  · obtain ⟨z,hz,g,e⟩ := h.forward hx ht l
    exact ⟨z,⟨hz,.inl (precedes_trans ax g)⟩,g,e⟩
  rcases cut_le_total_of_em em t (d.dist p a) with b|b
  · obtain ⟨w,j,f,s,q⟩ := h.middle hx m xa l b
    exact ⟨w,⟨j,.inr s⟩,f,q⟩
  obtain ⟨w,j,f,q⟩ := h.forward m ht b
  exact ⟨w,⟨j,.inl f⟩,precedes_trans xa f,q⟩

end Track

end PhiMeans.ChoiceFree.PHI1.Hausdorff
