module
public import PHI1Paper.EnergyBase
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



namespace Energy
open CutEuclidean Track LocalFlow LengthConverse
set_option maxHeartbeats 4300000
set_option maxRecDepth 7200
variable {n : ℕ} {p q : X} {r s t u h L R V : C}
local notation "E" => Tangent n

/-- The coefficients are written in coordinates orthonormal at the
chart centre. The bounds test first and second differences at small
velocities. The coefficient of the mixed term is unrestricted in sign. -/
structure Tensor (G : E → E → E → C) (R V : C) : Prop where
  quad : ∀ x v b, G x (v+b) (v+b)=G x v v+2*G x v b+G x b b ∧
    G x (v-b) (v-b)=G x v v-2*G x v b+G x b b
  elliptic : ∀ x b, norm x≤R+R →
    190*normSq b≤200*G x b b ∧ 200*G x b b≤210*normSq b
  first : ∀ x a v b, norm x≤R → norm a≤R → norm v≤V →
    200*(G (x+a) v b-G (x-a) v b)≤norm a*norm b ∧
    200*(G (x-a) v b-G (x+a) v b)≤norm a*norm b
  second : ∀ x a v, norm x≤R → norm a≤R → norm v≤V →
    200*(G (x+a) v v+G (x-a) v v-2*G x v v)≤normSq a ∧
    200*(2*G x v v-G (x+a) v v-G (x-a) v v)≤normSq a

variable {G : Tangent n → Tangent n → Tangent n → C}
def pair (G : E → E → E → C) (x v a b : E) :=
  50*(G (x+a) (v+b) (v+b)+G (x-a) (v-b) (v-b))

theorem cross (a b : E) : 2*norm a*norm b≤normSq a+normSq b := by
  rw [←ns,←ns]
  exact calc_le (cutMul_self_nonneg (norm a-norm b)) (by ring)


include em in
theorem constants {x y A B X Y P Z U W : C}
    (l : 190*B≤200*P) (z : 200*P≤210*B)
    (s : 190*B≤200*Z) (t : 200*Z≤210*B)
    (p : 200*(U-W)≤x) (q : 200*(W-U)≤x)
    (j : 200*(X+Y-2*y)≤A) (k : 200*(2*y-X-Y)≤A)
    (e : 2*x≤A+B) (a : 0≤A) (b : 0≤B) :
    100*y+90*B ≤ 50*((X+2*U+P)+(Y-2*W+Z))+A ∧
    50*((X+2*U+P)+(Y-2*W+Z))≤100*y+110*B+A := by
  have r := join e (join (scale 19 b) (scale 2 a))
  constructor
  · apply divide_le em (by decide : 0<4) (join (join l s) (join (join k (scale 2 q)) r))
    ring
  apply divide_le em (by decide : 0<4) (join (join z t) (join (join j (scale 2 p)) r))
  ring

include em in
theorem sandwich (T : Tensor G R V) {x a v : E} (hx : norm x≤R) (ha : norm a≤R)
    (hv : norm v≤V) (b : E) :
    100*G x v v+90*normSq b ≤ pair G x v a b+normSq a ∧
    pair G x v a b≤100*G x v v+110*normSq b+normSq a := by
  have h1 : norm (x+a)≤R+R := (norm_add_le x a).trans (BracketedReal.add_le_add hx ha)
  have h2 : norm (x-a)≤R+R := (subnorm x a).trans (BracketedReal.add_le_add hx ha)
  have f1 := T.elliptic (x+a) b h1
  have f2 := T.elliptic (x-a) b h2
  have f3 := T.first x a v b hx ha hv
  have f4 := T.second x a v hx ha hv
  have g := cross a b
  rw [_root_.mul_assoc] at g
  have f := constants em f1.1 f1.2 f2.1 f2.2 f3.1 f3.2 f4.1 f4.2 g
    (normSq_nonnegative a) (normSq_nonnegative b)
  have eq := congrArg (fun z : C => 50*z) (congrArg₂ (fun a b : C => a+b)
    (T.quad (x+a) v b).1 (T.quad (x-a) v b).2)
  exact ⟨f.1.trans_eq (congrArg (fun z => z+normSq a) eq.symm),eq.trans_le f.2⟩

include em in
theorem compare (T : Tensor G R V) {x a v c : E} (hx : norm x≤R) (ha : norm a≤R)
    (hc : norm c≤R) (hv : norm v≤V) {B : C} (u : normSq a≤B) (w : normSq c≤B)
    (b k m : E) :
    pair G x v c m + 180*dot b k ≤ pair G x v a b + (110*normSq m + 2*B + 90*normSq k) := by
  exact calc_le (join (join (sandwich em T hx ha hv b).1 (sandwich em T hx hc hv m).2)
    (join (join u w) (scale 90 (support b k)))) (by ring)

def Approx (d : DistanceData C X) (F : E → X) (G : E → E → E → C)
    (R V ε δ : C) :=
  ∀ x v : E, norm x≤R+R → norm v≤V+V → ∀ h : C, 0<h → h≤δ →
    let z := d.dist (F x) (F (x+h • v))
    z*z ≤ h*h*(G x v v+ε) ∧ h*h*(G x v v-ε) ≤ z*z

/-- A coordinate patch with a uniform quadratic first-order metric
expansion. F and g need satisfy the inverse relations only locally. -/
structure Chart (d : DistanceData C X) (p : X) (F : E → X) (g : X → E)
    (G : E → E → E → C) (R V L ρ : C) : Prop where
  size : 0<R
  speed : 0<V
  scale : 0<L
  reach : 0<ρ
  small : ∀ x, d.dist p x≤ρ → norm (g x)≤R
  inverse : ∀ x, d.dist p x≤ρ → F (g x)=x
  upper : LipBall d F R L
  lower : ∀ x y, d.dist p x≤ρ → d.dist p y≤ρ → norm (g x-g y)≤L*d.dist x y
  tensor : Tensor G R V
  expansion : ∀ ε : C, 0<ε → ∃ δ : Q, 0<δ ∧ Approx d F G R V ε (ofBase δ)

def Atlas (d : DistanceData C X) (n : ℕ) :=
  ∀ p, ∃ (F : Tangent n → X), ∃ g G R V L ρ, Chart d p F g G R V L ρ

include em in
theorem patch (a : Atlas d n) (p : X) : Patch d p n := by
  obtain ⟨F,g,G,R,V,L,ρ,c⟩ := a p
  obtain ⟨s,b,k⟩ := CutScalars.positive_lower_of_pos em c.reach
  exact ⟨F,R,L,s,c.size.le,c.scale,b,c.upper,fun x h =>
    ⟨g x,c.small _ (h.trans (ofBase_le_of_lower k)),c.inverse _ (h.trans (ofBase_le_of_lower k))⟩⟩

end Energy
end PhiMeans.ChoiceFree.PHI1.Hausdorff
