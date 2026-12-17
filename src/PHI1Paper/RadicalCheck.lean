module
public import PHI1Paper.FourFrontier
public import PHI1Paper.UniformAlgebraicTrees

@[expose] public section
namespace PHI1Paper.Quartic
open PhiMeans.ChoiceFree PHI1ACFree CompactAnalysis
open PHI1Choice.FiniteGram PHI1Equivariance.PermutationRepresentation PSDGram
open ProperTreeCoordinates GeneralTreeGram SharpGramFactor FiniteOrthogonalCongruence
open MaskAlgebra ClusterHeights BranchRestriction LinkParity NormalizedCompletion
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000
local instance : IsOrderedRing CutReal := CutScalars.orderedRing
local notation "C" => CutReal
variable (em : ∀ P : Prop, P ∨ ¬P)

/-- Arithmetic for two nested quadratic radicals, with integer coefficients.
The sign tests are one-way certificates. -/
abbrev B := Int × Int
abbrev A := B × B
structure Tower where
  d : Int
  e : B
def add (p q : B) : B := (p.1+q.1,p.2+q.2)
def sub (p q : B) : B := (p.1-q.1,p.2-q.2)
def mul (d : Int) (p q : B) : B := (p.1*q.1+d*p.2*q.2,p.1*q.2+p.2*q.1)
def plus (p q : A) : A := (add p.1 q.1,add p.2 q.2)
def minus (p q : A) : A := (sub p.1 q.1,sub p.2 q.2)
def times (t : Tower) (p q : A) : A :=
  (add (mul t.d p.1 q.1) (mul t.d t.e (mul t.d p.2 q.2)),
   add (mul t.d p.1 q.2) (mul t.d p.2 q.1))
def num (a : Int) : A := ((a,0),0,0)
def pos (d : Int) (p : B) : Bool :=
  (p.1>0 && (p.2>0 || p.1*p.1 > d*p.2*p.2)) ||
  (p.2>0 && d*p.2*p.2 > p.1*p.1)
def positive (t : Tower) (p : A) : Bool :=
  let x := mul t.d p.1 p.1
  let y := mul t.d t.e (mul t.d p.2 p.2)
  (pos t.d p.1 && (pos t.d p.2 || pos t.d (sub x y))) ||
  (pos t.d p.2 && pos t.d (sub y x))
def val (u : C) (p : B) : C := p.1+u*p.2
structure Roots (t : Tower) where
  x : C
  y : C
  xp : 0<x
  yp : 0<y
  xx : x*x=t.d
  yy : y*y=val x t.e
variable {t : Tower}
def ev (z : Roots t) (p : A) : C := val z.x p.1+z.y*val z.x p.2

theorem castPos {i : Int} (h : 0<i) : (0:C)<i := by
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt h)
  have hn := Int.natCast_pos.mp h
  rw [Int.cast_natCast]
  cases n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ n =>
    rw [Nat.cast_succ]
    exact add_pos_of_nonneg_of_pos (TreeAtoms.Partial.natCast_nonnegative _) CutAtomCompletion.one_positive

theorem difference {a b : C} : 0<a-b ↔ b<a := by
  constructor
  · intro h
    exact lt_of_lt_of_eq (lt_add_of_pos_right b h) (by ring)
  · intro h
    have k : 0 ≤ a-b := by
      calc
        (0:C) = b+(-b) := by ring
        _ ≤ a+(-b) := add_le_add h.le le_rfl
        _ = _ := by ring
    exact lt_of_le_of_ne k (fun e => h.ne (sub_eq_zero.mp e.symm).symm)

include em in
theorem dominant (a b : C) (h : 0<a) (e : b*b<a*a) : 0<a+b := by
  rcases em (0<a+b) with u|u
  · exact u
  have ab : a ≤ -b := by
    have ax : a+b ≤ 0 := by
      rcases cut_le_total_of_em em (a+b) 0 with k|k
      · exact k
      exact le_of_eq (em (0=a+b) |>.elim Eq.symm (fun t => (u (lt_of_le_of_ne k t)).elim))
    calc
      a = (a+b)+(-b) := by ring
      _ ≤ 0+(-b) := add_le_add ax le_rfl
      _ = _ := zero_add _
  have f := (mul_le_mul_of_nonneg_left ab h.le).trans (mul_le_mul_of_nonneg_right ab (h.le.trans ab))
  rw [show -b * -b = b*b by ring] at f
  exact (not_le_of_gt e f).elim

include em in
theorem signRule (a b x : C) (hx : 0<x)
    (h : (0<a ∧ (0<b ∨ 0<a*a-x*x*b*b)) ∨ (0<b ∧ 0<x*x*b*b-a*a)) : 0<a+x*b := by
  have he : x*x*b*b=(x*b)*(x*b) := by ring
  rw [he] at h
  rcases h with ⟨ha,hb|hb⟩|⟨hb,ha⟩
  · exact add_pos ha (CutScalars.product_positive em _ _ hx hb)
  · exact dominant em _ _ ha (difference.mp hb)
  rw [add_comm]
  exact dominant em _ _ (CutScalars.product_positive em _ _ hx hb) (difference.mp ha)

include em in
theorem pos_ok {d : Int} {x : C} (hx : 0<x) (e : x*x=d) (p : B)
    (h : pos d p = true) : 0 < val x p := by
  simp only [pos,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  apply signRule em _ _ _ hx
  rw [e]
  rcases h with ⟨a,b|b⟩|⟨b,a⟩
  · exact .inl ⟨castPos a,.inl (castPos b)⟩
  · have k := castPos (Int.sub_pos_of_lt b)
    simp only [Int.cast_sub,Int.cast_mul] at k
    exact .inl ⟨castPos a,.inr k⟩
  · have k := castPos (Int.sub_pos_of_lt a)
    simp only [Int.cast_sub,Int.cast_mul] at k
    exact .inr ⟨castPos b,k⟩

variable (z : Roots t)
theorem va (x : C) (a b : B) : val x (add a b) = val x a + val x b := by
  simp only [val,add,Int.cast_add];ring
theorem vs (x : C) (a b : B) : val x (sub a b) = val x a - val x b := by
  simp only [val,sub,Int.cast_sub];ring
theorem vm (a b : B) : val z.x (mul t.d a b) = val z.x a * val z.x b := by
  simp only [val,mul,Int.cast_add,Int.cast_mul,←z.xx];ring
theorem ep (a b : A) : ev z (plus a b) = ev z a + ev z b := by
  simp only [ev,plus,va];ring
theorem es (a b : A) : ev z (minus a b) = ev z a - ev z b := by
  simp only [ev,minus,vs];ring
theorem et (a b : A) : ev z (times t a b) = ev z a * ev z b := by
  simp only [ev,times,va,vm z,←z.yy];ring
theorem en (a : Int) : ev z (num a) = a := by
  simp only [ev,num,val,Int.cast_zero];ring

include em in
theorem positive_ok (p : A) (h : positive t p = true) : 0<ev z p := by
  simp only [positive,Bool.or_eq_true,Bool.and_eq_true] at h
  apply signRule em _ _ _ z.yp
  rw [z.yy]
  rcases h with ⟨a,b|b⟩|⟨b,a⟩
  · exact .inl ⟨pos_ok em z.xp z.xx _ a,.inl (pos_ok em z.xp z.xx _ b)⟩
  · have k := pos_ok em z.xp z.xx _ b
    rw [vs,vm z,vm z,vm z] at k
    rw [mul_assoc (val z.x t.e)]
    exact .inl ⟨pos_ok em z.xp z.xx _ a,.inr k⟩
  · have k := pos_ok em z.xp z.xx _ a
    rw [vs,vm z,vm z,vm z] at k
    rw [mul_assoc (val z.x t.e)]
    exact .inr ⟨pos_ok em z.xp z.xx _ b,k⟩

include em in
theorem roots (t : Tower) (h : 0<t.d) (k : pos t.d t.e=true) : Nonempty (Roots t) := by
  obtain ⟨x,l,e⟩ := CutRoots.nonnegative_square_root _ (castPos h).le
  have xp : 0<x := lt_of_le_of_ne l (by
    intro g
    rw [←g,zero_mul] at e
    exact (castPos h).ne e)
  have ep := pos_ok em xp e _ k
  obtain ⟨y,m,f⟩ := CutRoots.nonnegative_square_root _ ep.le
  exact ⟨⟨x,y,xp,lt_of_le_of_ne m (by intro g;rw [←g,zero_mul] at f;exact ep.ne f),e,f⟩⟩

#print axioms positive_ok
#print axioms roots
end PHI1Paper.Quartic
