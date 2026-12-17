module
public import PHI1Paper.VaryPolynomial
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

section


variable {u : I → C} {R S : (I → C) → Prop}
def Pin (s : I → Prop) (u : I → C) (R : (I → C) → Prop) :=
  ∃ p, Poly s p ∧ p u=0 ∧ ∀ v, p v=0 → R v
theorem Pin.all (h : ∀ v, R v) : Pin s u R := ⟨_,Poly.zero,rfl,fun v _ => h v⟩
theorem Pin.map (h : Pin s u R) (k : ∀ v, R v → S v) : Pin s u S := by
  obtain ⟨p,hp,e,a⟩ := h
  exact ⟨_,hp,e,fun v t => k v (a v t)⟩
theorem Poly.pin {p} (h : Poly s p) (e : p u=0) : Pin s u (fun v => p v=0) :=
  ⟨_,h,e,fun _ e => e⟩

include em in
theorem Pin.both (h : Pin s u R) (k : Pin s u S) : Pin s u (fun v => R v ∧ S v) := by
  obtain ⟨p,a,b,c⟩ := h
  obtain ⟨l,d,e,g⟩ := k
  refine ⟨_,(a.mul a).add (d.mul d),by rw [b,e,zero_mul,add_zero],?_⟩
  intro v t
  have ps := CutAtomCompletion.positiveScalars em
  have hp := TreeAtoms.Partial.square_nonnegative ps (p v)
  have hl := TreeAtoms.Partial.square_nonnegative ps (l v)
  have ep : p v*p v=0 := le_antisymm ((le_add_of_nonneg_right hl).trans t.le) hp
  have el : l v*l v=0 := le_antisymm ((le_add_of_nonneg_left hp).trans t.le) hl
  exact ⟨c v (TreeAtoms.Partial.zero_of_square ps _ ep),
    g v (TreeAtoms.Partial.zero_of_square ps _ el)⟩

/-- An equation with a leading coefficient nonzero at the original base. -/
def Relation (s : I → Prop) (u : I → C) (r : C) (n : ℕ) :=
  ∃ (a : (I → C) → C) (f : Slice I),
    Poly s a ∧ Deg s n f ∧ a u≠0 ∧ f u r+a u*r^n=0

variable {n m : ℕ} {f g : Slice I} {r : C}
include em in
theorem flat (h : Deg s m g) (e : g u r=0)
    (low : ∀ k, k<m → ¬Relation s u r k) :
    Pin s u (fun v => ∀ x, g v x=0) := by
  induction h with
  | nil => exact Pin.all (fun _ _ => rfl)
  | @step n f a hf ha ih =>
    have zero : a u=0 := by
      rcases em (a u=0) with p|p
      · exact p
      exact (low n (Nat.lt_succ_self _) ⟨a,f,ha,hf,p,e⟩).elim
    change f u r+a u*r^n=0 at e
    rw [zero,zero_mul,add_zero] at e
    have d := ih e (fun k l => low k (Nat.lt_succ_of_lt l))
    exact (Pin.both em d (ha.pin zero)).map (fun v t x => by dsimp only; rw [t.1 x,t.2,zero_mul,add_zero])

/- Pseudo-division. Once the lower coefficient identities are preserved,
every nearby root of the minimal equation is a root of the original equation. -/
include em in
theorem descend {a : (I → C) → C} (pa : Poly s a) (pf : Deg s n f)
    (eq : f u r+a u*r^n=0) (low : ∀ k, k<n → ¬Relation s u r k)
    (h : Deg s m g) (e : g u r=0) :
    Pin s u (fun v => a v≠0 → ∀ x, f v x+a v*x^n=0 → g v x=0) := by
  induction m generalizing g with
  | zero => cases h;exact Pin.all (fun _ _ _ _ => rfl)
  | succ m ih =>
    rcases Nat.lt_or_ge m n with l|l
    · exact (flat em h e (fun k b => low k (Nat.lt_of_lt_of_le b l))).map
        (fun v t _ x _ => t x)
    cases h with
    | @step _ z b pz pb =>
      change z u r+b u*r^m=0 at e
      let y : Slice I := fun v x => a v*z v x - b v*(f v x*x^(m-n))
      have hy : Deg s m y := (pz.scale pa).sub
        (((pf.shift (m-n)).widen (by omega)).scale pb)
      have rule (v : I → C) (x : C) (d : f v x+a v*x^n=0) :
          y v x=a v*(z v x+b v*x^m) := by
        have L : x^m=x^n*x^(m-n) := by rw [←pow_add,Nat.add_sub_of_le l]
        dsimp only [y]
        have w : f v x= -(a v*x^n) := by
          calc
            _ = f v x+a v*x^n - a v*x^n := by ring
            _ = _ := by rw [d,zero_sub]
        rw [w,L]
        ring
      have E : y u r=0 := by rw [rule _ _ eq,e,mul_zero]
      apply (ih hy E).map
      intro v t hne x hx
      apply TreeAtoms.Partial.zero_of_nonzero_mul (CutAtomCompletion.positiveScalars em) hne
      rw [←rule _ _ hx]
      exact t hne x hx

include em in
theorem minimal (e : ∃ n, Relation s u r n) :
    ∃ n, Relation s u r n ∧ ∀ k, k<n → ¬Relation s u r k := by
  obtain ⟨m,hm⟩ := e
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases em (∃ k, k<m ∧ Relation s u r k) with ⟨k,hk,y⟩|no
    · exact ih k hk y
    exact ⟨m,hm,fun k h l => no ⟨k,h,l⟩⟩


end

section

def Along (f : C → C) (r d : C) : Prop :=
  ∃ h : C → C, Varies (scalarAt r) h d ∧ ∀ x, f x - f r=(x-r)*h x
theorem Along.add {f g : C → C} {r a b} (h : Along f r a) (k : Along g r b) :
    Along (fun x => f x+g x) r (a+b) := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨l,hl,t⟩ := k
  refine ⟨_,hp.add hl,?_⟩
  intro x
  rw [mul_add,←e,←t]
  ring

theorem Along.scale {f : C → C} {r a} (h : Along f r a) (b : C) :
    Along (fun x => b*f x) r (b*a) := by
  obtain ⟨p,hp,e⟩ := h
  refine ⟨_,(fixed _ b).mul hp,?_⟩
  intro x
  rw [←mul_sub,e]
  ring

theorem Along.const (c r : C) : Along (fun _ => c) r 0 :=
  ⟨_,fixed _ 0,fun _ => by rw [sub_self,mul_zero]⟩

theorem power_slope (n : ℕ) (r : C) :
    Along (fun x => x^(n+1)) r (((n+1:ℕ):C)*r^n) := by
  induction n with
  | zero =>
    simp only [Nat.zero_add,Nat.cast_one,pow_zero,pow_one,mul_one]
    exact ⟨_,fixed _ 1,fun _ => by rw [mul_one]⟩
  | succ n ih =>
    obtain ⟨h,hc,he⟩ := ih
    have d := ((scalar r).pow (n+1)).add ((fixed _ r).mul hc)
    have g : r^(n+1)+r*((((n+1:ℕ):C))*r^n)=(((n+1+1:ℕ):C))*r^(n+1) := by
      rw [Nat.cast_succ (n+1),pow_succ];ring
    rw [g] at d
    refine ⟨_,d,?_⟩
    intro x
    calc
      _ = (x-r)*x^(n+1) + r*(x^(n+1)-r^(n+1)) := by ring
      _ = _ := by rw [he];ring

theorem derivative {n : ℕ} {f : Slice I} (h : Deg s (n+1) f) :
    ∃ d : Slice I, Deg s n d ∧ ∀ u r, Along (f u) r (d u r) := by
  induction n generalizing f with
  | zero =>
    cases h with
    | step t p =>
      cases t
      refine ⟨_,Deg.nil,fun u r => ?_⟩
      simp only [pow_zero,mul_one,zero_add]
      exact Along.const _ _
  | succ n ih =>
    cases h with
    | @step _ g b hg hb =>
      obtain ⟨d,k,e⟩ := ih hg
      refine ⟨_,k.step (hb.mul (Poly.nat (n+1))),fun u r => ?_⟩
      rw [mul_assoc]
      exact (e u r).add ((power_slope n r).scale (b u))

include em in
theorem simple {n : ℕ} {r : C} {u : I → C} {a : (I → C) → C} {f : Slice I}
    (h : Deg s (n+1) f) (p : Poly s a) (nz : a u≠0)
    (low : ∀ i, i<n+1 → ¬Relation s u r i) :
    ∃ d, d≠0 ∧ Along (fun x => f u x+a u*x^(n+1)) r d := by
  obtain ⟨g,b,c⟩ := derivative h
  have d := (c u r).add ((power_slope n r).scale (a u))
  rw [←mul_assoc] at d
  refine ⟨_,?_,d⟩
  intro t
  apply low n (Nat.lt_succ_self _)
  refine ⟨_,_,p.mul (Poly.nat (n+1)),b,?_,t⟩
  intro e
  have pn := TreeAtoms.Partial.natCast_positive (CutAtomCompletion.positiveScalars em) (Nat.succ_pos n)
  exact pn.ne' (TreeAtoms.Partial.zero_of_nonzero_mul (CutAtomCompletion.positiveScalars em) nz e)

end

section

theorem self_gap (r : C) {ε : Q} (p : 0<ε) : gap r r≤q ε := by
  rw [show gap r r=0 from (BracketedReal.cutDistanceData.eq_zero_iff _ _).mpr rfl]
  exact (positive_gap p).le

variable {u : I → C} {r : C} {m : ℕ} {g : Slice I}
include em in
theorem persists {d : C} (h : Deg s m g) (e : g u r=0)
    (nz : d≠0) (t : Along (g u) r d) (ε : Q) (p : 0<ε) :
    (atVec u).holds (fun v => ∃ x, gap r x≤q ε ∧ g v x=0) := by
  obtain ⟨f,c,a⟩ := t.scale d
  obtain ⟨δ,pδ,w⟩ := c.pos em (CutScalars.square_positive em _ nz)
  let b := min δ ε
  have pb : 0<b := lt_min pδ p
  let l := r-q b
  let z := r+q b
  have lr : l≤r := ((bracket r pb).mp (self_gap r pb)).1
  have rz : r≤z := ((bracket r pb).mp (self_gap r pb)).2
  have lz := lr.trans rz
  have pos (x : C) (xl : l≤x) (xz : x≤z) : 0<f x :=
    w x (((bracket r pb).mpr ⟨xl,xz⟩).trans
      (BracketedReal.ofBase_le_iff.mpr (min_le_left _ _)))
  have L : 0< -(d*g u l) := by
    have H := a l
    dsimp only at H
    rw [e,mul_zero,sub_zero,show l-r= -(q b) by unfold l;ring] at H
    rw [H,show -(-q b * f l)=q b * f l by ring]
    exact CutScalars.product_positive em _ _ (positive_gap pb) (pos _ le_rfl lz)
  have Z : 0<d*g u z := by
    have H := a z
    dsimp only at H
    rw [e,mul_zero,sub_zero,show z-r=q b by unfold z;ring] at H
    rw [H]
    exact CutScalars.product_positive em _ _ (positive_gap pb) (pos _ lz le_rfl)
  let U := atVec u
  have A := ((fixed U d).mul (h.left u l)).neg.pos em L
  have B := ((fixed U d).mul (h.left u z)).pos em Z
  apply U.imp (U.both A B)
  intro v hv
  obtain ⟨x,xl,xz,xg⟩ := intermediate em (f:=fun y => d*g v y)
    (fun y => (fixed _ d).mul (h.right v y)) lz (neg_pos.mp hv.1).le hv.2.le
  exact ⟨x,((bracket r pb).mpr ⟨xl,xz⟩).trans
      (BracketedReal.ofBase_le_iff.mpr (min_le_right _ _)),
    TreeAtoms.Partial.zero_of_nonzero_mul (CutAtomCompletion.positiveScalars em) nz xg⟩

include em in
theorem lift_step (h : Deg s m g) (e : g u r=0) (ε : Q) (p : 0<ε) :
    ∃ R, Pin s u R ∧
      (atVec u).holds (fun v => R v → ∃ x, gap r x≤q ε ∧ g v x=0) := by
  rcases em (∃ n, Relation s u r n) with yes|no
  · obtain ⟨n,⟨a,f,pa,pf,nz,eq⟩,low⟩ := minimal em yes
    cases n with
    | zero =>
      cases pf
      simp only [pow_zero,mul_one,zero_add] at eq
      exact (nz eq).elim
    | succ n =>
      obtain ⟨d,nd,t⟩ := simple em (r:=r) pf pa nz low
      have P := persists em (u:=u) (r:=r) (pf.step pa) eq nd t ε p
      refine ⟨_,descend em pa pf eq low h e,(atVec u).imp
        ((atVec u).both P ((pa.cont u).nz em nz)) ?_⟩
      rintro v ⟨⟨x,a,b⟩,y⟩ k
      exact ⟨x,a,k y x b⟩
  exact ⟨_,flat em h e (fun k _ j => no ⟨k,j⟩),
    (atVec u).all (fun _ k => ⟨r,self_gap r p,k r⟩)⟩

end

section

def pairZ (a : Int) : Z := (a.toNat,(-a).toNat)
theorem eval_pairZ (a : Int) : coeff (pairZ a) = a := by
  have h : (a.toNat:Int)-((-a).toNat:Int)=a := by omega
  unfold coeff pairZ
  have t := congrArg (fun i : Int => (i:C)) h
  simpa only [Int.cast_sub,Int.cast_natCast] using t

theorem integer {a : (I → C) → C} (h : Poly (fun _ => False) a) (u : I → C) :
    ∃ z : Int, a u=z := by
  induction h with
  | lit z => exact ⟨z,rfl⟩
  | var _ t => exact t.elim
  | add _ _ p t =>
    obtain ⟨x,h⟩ := p
    obtain ⟨y,k⟩ := t
    exact ⟨x+y,by dsimp only; rw [h,k,Int.cast_add]⟩
  | sub _ _ p t =>
    obtain ⟨x,h⟩ := p
    obtain ⟨y,k⟩ := t
    exact ⟨x-y,by dsimp only; rw [h,k,Int.cast_sub]⟩
  | mul _ _ p t =>
    obtain ⟨x,h⟩ := p
    obtain ⟨y,k⟩ := t
    exact ⟨x*y,by dsimp only; rw [h,k,Int.cast_mul]⟩

theorem shiftDown {n : ℕ} {f : Slice I} (h : Deg s (n+1) f) :
    ∃ a g, Poly s a ∧ Deg s n g ∧ ∀ v x, f v x=a v+x*g v x := by
  induction n generalizing f with
  | zero =>
    cases h with
    | step t p =>
      cases t
      refine ⟨_,_,p,Deg.nil,fun _ _ => ?_⟩
      simp only [pow_zero,mul_one,zero_add,mul_zero,add_zero]
  | succ n ih =>
    cases h with
    | @step _ g b hg hb =>
      obtain ⟨a,y,p,d,e⟩ := ih hg
      refine ⟨a,_,p,d.step hb,fun v x => ?_⟩
      dsimp only
      rw [e,pow_succ]
      ring

theorem as_horner {n : ℕ} {f : Slice I} (h : Deg (fun _ => False) n f)
    (u : I → C) (z : Int) :
    ∃ l : List Z, ∀ x, f u x+(z:C)*x^n=horner z (l.map coeff) x := by
  induction n generalizing f with
  | zero =>
    cases h
    exact ⟨[],fun _ => by simp only [pow_zero,mul_one,zero_add,List.map_nil,horner]⟩
  | succ n ih =>
    obtain ⟨a,g,pa,d,e⟩ := shiftDown h
    obtain ⟨y,k⟩ := integer pa u
    obtain ⟨l,c⟩ := ih d
    refine ⟨pairZ y::l,fun x => ?_⟩
    rw [e,k,List.map_cons,horner,eval_pairZ,←c,pow_succ]
    ring

include em in
theorem transcendental {n : ℕ} {f : Slice I} (h : Deg (fun _ => False) n f)
    {u : I → C} {r : C} (no : ¬Algebraic r) (e : f u r=0) :
    ∀ x, f u x=0 := by
  induction h with
  | nil => exact fun _ => rfl
  | @step n f a hf ha ih =>
    change f u r+a u*r^n=0 at e
    rcases em (a u=0) with p|p
    · rw [p,zero_mul,add_zero] at e
      exact fun x => by dsimp only; rw [p,zero_mul,add_zero,ih e]
    obtain ⟨z,k⟩ := integer ha u
    obtain ⟨l,t⟩ := as_horner hf u z
    apply False.elim
    apply no
    refine ⟨pairZ z::l,?_,?_⟩
    · rw [eval_pairZ,←k]
      exact p
    rw [eval_pairZ,←t,←k]
    exact e

private local instance (priority := 2500) : AddLeftReflectLE Q where
  le_of_add_le_add_left h := IsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ h
private local instance (priority := 2500) : AddRightReflectLE Q where
  le_of_add_le_add_right h := IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ h

theorem dense (r : C) {ε : Q} (p : 0<ε) :
    ∃ x, gap r x≤q ε ∧ Algebraic x := by
  obtain ⟨l,b,a,c,h⟩ := r.bracket p
  have w : LinkParity.RatCut (q l) := ⟨l,rfl⟩
  refine ⟨q l,(BracketedReal.cutDistanceData_dist_le_iff (positive_gap p).le).mpr ⟨?_,?_⟩,LinkParity.quadratic_root (w.mul w)⟩
  · rw [←BracketedReal.ofBase_add]
    refine (BracketedReal.le_ofBase_of_not_lower c).trans (BracketedReal.ofBase_le_iff.mpr ?_)
    rw [add_comm]
    have hh := add_lt_add_left h l
    rw [sub_add_cancel] at hh
    exact hh.le
  have s := BracketedReal.add_le_add (BracketedReal.ofBase_le_of_lower a) (positive_gap p).le
  rwa [add_zero] at s

end

section

variable {u v : I → C} {ε δ : Q}
theorem box.mono (h : box u v ε) (k : ε≤δ) : box u v δ :=
  fun i => (h i).trans (BracketedReal.ofBase_le_iff.mpr k)
theorem box.setCoord [DecidableEq I] (h : box u v ε) {i : I} {x : C}
    (k : gap (u i) x≤q ε) : box u (set v i x) ε := by
  intro j
  unfold set
  split
  next t => subst j;exact k
  next => exact h j

include em in
theorem project [DecidableEq I] (i : I) (L : List I) {p : (I → C) → C}
    (hp : Poly (fun j => j=i ∨ j∈L) p) (e : p u=0) (t : 0<ε) :
    ∃ v, box u v ε ∧ p v=0 ∧ Algebraic (v i) := by
  rcases em (Algebraic (u i)) with a|a
  · exact ⟨u,fun j => self_gap _ t,e,a⟩
  induction L generalizing p ε with
  | nil =>
    obtain ⟨n,h⟩ := slice (s:=fun _ => False) hp i (fun j h k =>
      h.elim k (List.not_mem_nil))
    have z := transcendental em h a (by rw [set_self,e])
    obtain ⟨x,b,c⟩ := dense (u i) t
    have d : box u u ε := fun _ => self_gap _ t
    refine ⟨set u i x,d.setCoord b,z x,?_⟩
    rwa [set,if_pos rfl]
  | cons j L ih =>
    by_cases h : i=j
    · subst j
      refine ih (hp.weaken ?_) e t
      intro k a
      rw [List.mem_cons] at a
      exact a.elim Or.inl id
    obtain ⟨n,g⟩ := slice (s:=fun k => k=i ∨ k∈L) hp j (by
      intro k a b
      rw [List.mem_cons] at a
      exact a.imp_right (fun l => l.resolve_left b))
    obtain ⟨R,⟨y,w,f,d⟩,δ,b,c⟩ := lift_step em (u:=u) (r:=u j) g
      (by rw [set_self,e]) ε t
    obtain ⟨v,hv,he,ha⟩ := ih w f (lt_min t b)
    obtain ⟨x,k,z⟩ := c v (hv.mono (min_le_right _ _)) (d v he)
    refine ⟨set v j x,(hv.mono (min_le_left _ _)).setCoord k,z,?_⟩
    rwa [set,if_neg h]

end

end PHI1Paper.Specialize

