module
public import PHI1Paper.PolynomialSpecialization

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

abbrev Full {I : Type} := fun _ : I => True
def Good (u : I → C) (R : (I → C) → Prop) : Prop :=
  ∃ A, Pin Full u A ∧ (atVec u).holds (fun v => A v → R v)
def LocalEquations (R : (I → C) → Prop) := ∀ u, R u → Good u R

variable {R S : (I → C) → Prop} {u : I → C}
theorem Good.near (h : (atVec u).holds R) : Good u R :=
  ⟨_,Pin.all (s:=Full) (u:=u) (R:=fun _ => True) (fun _ => trivial),
    (atVec u).imp h (fun _ t _ => t)⟩
theorem Good.all (h : ∀ v, R v) : Good u R := Good.near ((atVec u).all h)
theorem Good.map (h : Good u R) (k : ∀ v, R v → S v) : Good u S := by
  obtain ⟨_,a,b⟩ := h
  exact ⟨_,a,(atVec u).imp b (fun v d t => k v (d t))⟩
theorem Pin.good (h : Pin Full u R) : Good u R :=
  ⟨_,h,(atVec u).all (fun _ => id)⟩

include em in
theorem Good.both (h : Good u R) (k : Good u S) : Good u (fun v => R v ∧ S v) := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,c,d⟩ := k
  exact ⟨_,a.both em c,(atVec u).imp ((atVec u).both b d)
    (fun _ e z => ⟨e.1 z.1,e.2 z.2⟩)⟩

include em in
theorem Good.fin {n : ℕ} {P : (I → C) → Fin n → Prop}
    (h : ∀ j, Good u (fun v => P v j)) : Good u (fun v => ∀ j, P v j) := by
  induction n with
  | zero => exact Good.all (fun _ j => Fin.elim0 j)
  | succ n ih =>
    have t := ih (P:=fun v i => P v i.succ) (fun i => h i.succ)
    exact ((h 0).both em t).map (fun v e => Fin.cases e.1 e.2)

include em in
theorem Good.fn {n k : ℕ} {P : (I → C) → (Fin n → Fin k) → Prop}
    (h : ∀ j, Good u (fun v => P v j)) : Good u (fun v => ∀ j, P v j) := by
  induction n with
  | zero =>
    apply (h Fin.elim0).map
    intro v t j
    rw [show j=Fin.elim0 by funext i;exact Fin.elim0 i]
    exact t
  | succ n ih =>
    have a : Good u (fun v => ∀ i : Fin k, ∀ f : Fin n → Fin k, P v (Fin.cases i f)) :=
      Good.fin em (fun i => ih (P:=fun v f => P v (Fin.cases i f)) (fun f => h _))
    apply a.map
    intro v t j
    have e : Fin.cases (motive:=fun _ : Fin (n+1) => Fin k) (j 0) (fun i => j i.succ)=j :=
      funext (fun i => Fin.cases rfl (fun _ => rfl) i)
    exact e ▸ t (j 0) (fun i => j i.succ)

theorem coeff_poly (z : Z) : Poly (@Full I) (fun _ => coeff z) :=
  (Poly.nat z.1).sub (Poly.nat z.2)
theorem horner_poly (i : I) (a : Z) (l : List Z) :
    Poly Full (fun v => horner (coeff a) (l.map coeff) (v i)) := by
  induction l with
  | nil => exact coeff_poly a
  | cons b l ih => exact (coeff_poly b).add ((Poly.var i trivial).mul ih)
theorem alg_local (i : I) : LocalEquations (fun v => Algebraic (v i)) := by
  rintro u ⟨l,h⟩
  cases l with
  | nil => exact False.elim h
  | cons a l =>
    change coeff a ≠ 0 ∧ horner (coeff a) (l.map coeff) (u i)=0 at h
    exact ((horner_poly i a l).pin h.2).good.map (fun v e => ⟨a::l,h.1,e⟩)

include em in
theorem sample [DecidableEq I] (L : List I) (c : ∀ i, i∈L) (h : LocalEquations R)
    (e : ∃ u, R u) (J : List I) : ∃ v, R v ∧ ∀ i ∈ J, Algebraic (v i) := by
  induction J generalizing R with
  | nil =>
    obtain ⟨u,t⟩ := e
    exact ⟨u,t,fun i a => (List.not_mem_nil a).elim⟩
  | cons i J ih =>
    obtain ⟨u,t⟩ := e
    obtain ⟨A,⟨p,hp,z,w⟩,δ,d,g⟩ := h u t
    obtain ⟨v,hv,a,b⟩ := project em i L (hp.weaken (fun j _ => Or.inr (c j))) z d
    obtain ⟨y,⟨r,s⟩,l⟩ := ih (R:=fun x => R x ∧ Algebraic (x i))
      (fun x m => (h x m.1).both em (alg_local i x m.2)) ⟨v,g v hv (w v a),b⟩
    refine ⟨y,r,?_⟩
    intro j k
    rcases List.mem_cons.mp k with rfl|a
    · exact s
    exact l j a

include em in
theorem algebraic_solution [DecidableEq I] (L : List I) (c : ∀ i, i∈L)
    (h : LocalEquations R) (e : ∃ u, R u) :
    ∃ v, R v ∧ ∀ i, Algebraic (v i) := by
  obtain ⟨v,a,b⟩ := sample em L c h e L
  exact ⟨v,a,fun i => b i (c i)⟩

end PHI1Paper.Specialize

