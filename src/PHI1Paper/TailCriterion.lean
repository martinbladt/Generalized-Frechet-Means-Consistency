module
public import PHI1Paper.TailCounting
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




namespace TailSelection
open CoordinateAtlas Energy CutEuclidean Track LocalFlow LengthConverse
set_option maxHeartbeats 4900000
set_option maxRecDepth 8200
variable {n : ℕ} {p q : X} {r s t u h l k δ σ τ ε : C}

open MeasureBoundary Spread
variable {Y : Type} {A : Y → Set X}

/-- The finite sets are specified simultaneously. Their covering lists
are existential separately at each index. Empty sets are permitted between
hits. No measure or sequence of points occurs in this condition. -/
def FiniteHits (d : DistanceData C X) (a : ℕ → C) :=
  ∃ p : X, ∃ s : Q, 0<s ∧ Room d p (ofBase s) ∧
    ∃ T : ℕ → Set X, (∀ n, ListBound (T n) ∧ T n ⊆ Annuli.band d p (a n) (ofBase s)) ∧
      ∀ N, ∃ n, N≤n ∧ (T n).Nonempty

variable {a₀ : ℕ → C}

include em in
theorem of_finite_hits (h : FiniteHits d a₀) : Annuli.LocalHits d a₀ := by
  letI : MeasurableSpace X := cutBorelSpace d
  obtain ⟨p,s,q,g,T,b,r⟩ := h
  have sing := cutBorel_measurable_singleton d em
  obtain ⟨μ,u⟩ := simultaneous em sing p T (fun n => (b n).1)
  refine ⟨p,s,q,g,μ,?_⟩
  intro E e z N
  obtain ⟨n,j,x,k⟩ := r N
  refine ⟨n,j,x,?_,(b n).2 k⟩
  intro l
  have i : ({x} : Set X) ⊆ E := fun y t => (show y=x from t).symm ▸ l
  exact not_le_of_gt (u _ _ k) ((CutMeasure.value_le_subset_of_em em μ (sing x) e i).trans_eq z)

include em in
theorem of_layers [MeasurableSpace X] (s : ∀ x : X, MeasurableSet ({x} : Set X))
    (c : Layered X) (μ : CutMeasure X) (B : Set X) (e : MeasurableSet B) :
    let T := {x | x∈B ∧ 0<μ.value _ (s x) ∧ ∀ y∈B, μ.value _ (s y)≤μ.value _ (s x)}
    ListBound T ∧ (0<μ.value B e → T.Nonempty) := by
  let T := {x | x∈B ∧ 0<μ.value _ (s x) ∧ ∀ y∈B, μ.value _ (s y)≤μ.value _ (s x)}
  let A (x : X) := ({x} : Set X) ∩ B
  have m (x) : MeasurableSet (A x) := measurableSet_inter_of_em em (s x) e
  have j : Pairwise (fun x y => DisjointEvents (A x) (A y)) :=
    fun _ _ u _ r t => u ((Eq.symm r.1).trans t.1)
  have exact_in (x) (h : x∈B) : μ.value _ (m x)=μ.value _ (s x) :=
    μ.value_congr (Set.ext (fun y => ⟨And.left,fun i => ⟨i,(show y=x from i).symm ▸ h⟩⟩)) _ _
  rcases em (0<μ.value B e) with p|p
  · have hit : ∃ x, 0<μ.value _ (m x) := by
      rcases em (∃ x, 0<μ.value _ (m x)) with ok|no
      · exact ok
      have z (x) : μ.value _ (m x)=0 := by
        rcases em (μ.value _ (m x)=0) with k|k
        · exact k
        exact (no ⟨x,lt_of_le_of_ne (μ.nonnegative _ _) (Ne.symm k)⟩).elim
      obtain ⟨S,i,r,l⟩ := null_layers em c m z
      exact (not_le_of_gt p ((CutMeasure.value_le_subset_of_em em μ e i
        (fun x h => l x ⟨rfl,h⟩)).trans_eq r)).elim
    obtain ⟨⟨x,h⟩,_⟩ := heaviest em μ m j hit
    obtain ⟨y,v⟩ := hit
    have k := v.trans_le (h y)
    have a : x∈B := by
      rcases em (x∈B) with i|i
      · exact i
      have g : A x=∅ := Set.ext fun z =>
        ⟨fun w => (i ((show z=x from w.1) ▸ w.2)).elim,fun w => w.elim⟩
      exact (not_le_of_gt k ((μ.value_congr g _ _).trans μ.value_empty).le).elim
    obtain ⟨L,b⟩ := finitely_many em μ m j k
    refine ⟨⟨L,fun t ht => b t ?_⟩,fun _ => ⟨x,a,k.trans_eq (exact_in x a),?_⟩⟩
    · rw [exact_in x a,exact_in t ht.1]
      exact ht.2.2 x a
    intro t ht
    rw [←exact_in t ht,←exact_in x a]
    exact h t
  refine ⟨⟨[],?_⟩,fun h => (p h).elim⟩
  intro x h
  exact (p (h.2.1.trans_le (CutMeasure.value_le_subset_of_em em μ (s x) e
    (fun y u => (show y=x from u).symm ▸ h.1)))).elim

include em in
theorem finite_hits (c : Layered X) (h : Annuli.Charged d a₀) : FiniteHits d a₀ := by
  letI : MeasurableSpace X := cutBorelSpace d
  obtain ⟨p,s,q,g,μ,u⟩ := h
  have sing := cutBorel_measurable_singleton d em
  let B (n) := Annuli.band d p (a₀ n) (ofBase s)
  have m (n) : MeasurableSet (B n) := Annuli.borel em d p (a₀ n) (ofBase s)
  let T (n) := {x | x∈B n ∧ 0<μ.value _ (sing x) ∧ ∀ y∈B n, μ.value _ (sing y)≤μ.value _ (sing x)}
  have k (n) := of_layers em sing c μ (B n) (m n)
  refine ⟨p,s,q,g,T,fun n => ⟨(k n).1,fun _ t => t.1⟩,?_⟩
  intro N
  obtain ⟨n,i,_,j⟩ := u N
  exact ⟨n,i,(k n).2 j⟩

include em in
/-- An exact criterion without quantification over probability measures
on a countable union of countable sets. -/
theorem criterion (c : Layered X) (l : Intrinsic d) (a : ∀ x, CompactAt d x) :
    Annuli.Converse d ↔ ∀ r, Annuli.Spaced r → FiniteHits d r :=
  ⟨fun k r j => finite_hits em c ((Annuli.mass_criterion em l a).mp k r j),
    fun k => Annuli.local_sufficient em l (fun r j => of_finite_hits em (k r j))⟩

/-- Countable multiple choice restricted to subsets of the point set. -/
def Multiple (X : Type) :=
  ∀ S : ℕ → Set X, (∀ i, (S i).Nonempty) →
    ∃ T : ℕ → Set X, ∀ i, (T i).Nonempty ∧ ListBound (T i) ∧ T i ⊆ S i

include em in
theorem of_multiple (l : Intrinsic d) (a : CompactAt d p) (h : ∀ R, ∃ x, R≤d.dist p x)
    (m : Multiple X) : Annuli.Converse d := by
  obtain ⟨r,s,t,q,_,f⟩ := Annuli.room_near a
  have g := f p (((d.eq_zero_iff _ _).mpr rfl).trans_le (ofBase_le_iff.mpr t.le))
  apply Annuli.local_sufficient em l
  intro b j
  let S (n) := {x | d.dist p x=b n}
  have k (n) : (S n).Nonempty := by
    obtain ⟨x,e⟩ := h (b n)
    obtain ⟨z,v,_⟩ := LengthConverse.split em l p x _ (j.nonneg n) e s q
    exact ⟨z,v⟩
  obtain ⟨T,u⟩ := m S k
  apply of_finite_hits em
  refine ⟨p,s,q,g,T,fun n => ⟨(u n).2.1,?_⟩,fun n => ⟨n,le_rfl,(u n).1⟩⟩
  intro x i
  have y : d.dist p x=b n := (u n).2.2 i
  exact ⟨y.ge,y.trans_le (le_add_of_nonneg_right (ofBase_le_iff.mpr q.le))⟩

end TailSelection
end PhiMeans.ChoiceFree.PHI1.Hausdorff
