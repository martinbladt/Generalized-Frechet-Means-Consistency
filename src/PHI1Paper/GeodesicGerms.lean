module
public import PHI1Paper.CompleteGeometry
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


namespace Germ
open CountableCharts Track Rinow LengthConverse
variable {U : ℕ → Set X} {p q : X} {F G : C → X → Prop} {s t : C}

/-- Unit-speed minimizing segment with arclength parameter. -/
structure Arm (d : DistanceData C X) (p y : X) (G : C → X → Prop) : Prop where
  unique : ∀ t, 0≤t → t≤d.dist p y → ∃! z, G t z
  inside : ∀ {t x}, G t x → Between d p x y ∧ d.dist p x=t
  speed : ∀ {s t x z}, s≤t → G s x → G t z → d.dist x z=t-s

include em in
theorem arm (proper : BallCompact d) (div : Divisible d) (basis : Basis d U) (p y : X) :
    ∃ G, Arm d p y G := by
  have v := interval em div p y
  refine ⟨graphAt d p U {x | Between d p x y},
    fun _ a b => v.unique_at em basis proper b a,fun h => ⟨h.1 0,h.2⟩,
    fun k a b => v.speed em basis proper k a b⟩

theorem Arm.pre (h : Arm d p y G) (r : s≤t) (a : G s x) (b : G t z) : Between d p x z := by
  unfold Between
  rw [(h.inside a).2,(h.inside b).2,h.speed r a b]
  ring

theorem Arm.zero (h : Arm d p y G) (a : G 0 x) : p=x :=
  (d.eq_zero_iff p x).mp (h.inside a).2

/-- Two minimizing arcs at a centre form a single unit-speed geodesic
when every cross-distance is the sum of the two parameters. -/
theorem cross (l : Between d x p y) (a : Arm d p x F) (b : Arm d p y G)
    (u : F s z) (v : G t w) : d.dist z w=s+t := by
  have j := ((l.pre (a.inside u).1.flip).2.extend (b.inside v).1).2
  rw [show d.dist z w=_ from j,d.symmetric z p,(a.inside u).2,(b.inside v).2]

/-- At each centre one global isometry matches at least one pair of
opposite, noncentral points on each pair of aligned arms. -/
def Matches (d : DistanceData C X) (p : X) (R : X ≃ X) :=
  ∀ x y, Between d x p y → 0<d.dist p x → 0<d.dist p y →
    ∀ F G, Arm d p x F → Arm d p y G →
    ∃ t, 0<t ∧ ∃ u v, F t u ∧ G t v ∧ R u=v

def Symmetric (d : DistanceData C X) :=
  ∀ p, ∃ R : X ≃ X, (∀ a b, d.dist (R a) (R b)=d.dist a b) ∧ R p=p ∧ Matches d p R

variable {R : X ≃ X}

theorem shorten (iso : ∀ a b, d.dist (R a) (R b)=d.dist a b) (fix : R p=p)
    (h : Arm d p y G) (r : s≤t) (u : G s x) (v : G t z)
    (g : Between d p (R z) w) : Between d p (R x) w := by
  have b := Between.map iso (h.pre r u v)
  rw [fix] at b
  exact precedes_trans b g

include em in
theorem common (div : Divisible d) (proper : BallCompact d) (basis : Basis d U)
    (sy : Symmetric d) (a1 : Between d a z y) (b1 : Between d b z y)
    (pa : 0<d.dist z a) (pb : 0<d.dist z b) (py : 0<d.dist z y) :
    ∃ v, Between d z v a ∧ Between d z v b ∧ 0<d.dist z v := by
  obtain ⟨R,i,f,m⟩ := sy z
  obtain ⟨G,g⟩ := arm em proper div basis z y
  obtain ⟨A,h⟩ := arm em proper div basis z a
  obtain ⟨B,k⟩ := arm em proper div basis z b
  obtain ⟨s,ps,u,v,gu,hv,e⟩ := m y a a1.flip py pa G A g h
  obtain ⟨t,pt,w,r,gw,kr,l⟩ := m y b b1.flip py pb G B g k
  subst v
  subst r
  rcases cut_le_total_of_em em s t with le|le
  · exact ⟨R u,(h.inside hv).1,shorten i f g le gu gw (k.inside kr).1,
      ps.trans_eq (h.inside hv).2.symm⟩
  exact ⟨R w,shorten i f g le gw gu (h.inside hv).1,(k.inside kr).1,pt.trans_eq (k.inside kr).2.symm⟩

end Germ

end PhiMeans.ChoiceFree.PHI1.Hausdorff
