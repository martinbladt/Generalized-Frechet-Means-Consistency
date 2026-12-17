module
public import PHI1Paper.CensusCodes

@[expose] public section
namespace PHI1Paper.Census
open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Paper TreeEquivariantExistence
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
attribute [local instance 3500] PHI1Paper.SupportedClosure.leafGroup

variable {G : Type} [Group G] {M : Model G}


def encode : List ℕ → ℕ
  | [] => 0
  | a::l => 2^a ||| encode l

theorem mem_code {j : ℕ} {l : List ℕ} : (encode l).testBit j=true ↔ j∈l := by
  induction l with
  | nil => simp [encode]
  | cons a l ih =>
    rw [encode,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_iff,ih,
        List.mem_cons,eq_comm (a:=a)]

def closedRow (M : Model G) (l : List ℕ) (s : ℕ) :=
  (encode l == s) && s.testBit 0 &&
    l.all (fun a => decide (a<M.size) && l.all (fun b => s.testBit (M.diff a b)))

/-- Verified row in a finite group table. The closure operation is right division. -/
structure Row (M : Model G) (s : ℕ) : Prop where
  id : s.testBit 0=true
  valid : ∀ i, s.testBit i=true → i<M.size
  closed : ∀ i j, s.testBit i=true → s.testBit j=true → s.testBit (M.diff i j)=true

theorem row_ok {l : List ℕ} {s : ℕ} (h : closedRow M l s=true) :
    encode l=s ∧ Row M s := by
  simp only [closedRow,Bool.and_eq_true_iff,beq_iff_eq,List.all_eq_true,decide_eq_true_iff] at h
  obtain ⟨⟨rfl,z⟩,p⟩ := h
  exact ⟨rfl,z,fun i a => (p i (mem_code.mp a)).1,fun i j a b =>
    (p i (mem_code.mp a)).2 j (mem_code.mp b)⟩

def owns (M : Model G) (s : ℕ) (a : G) := ∃ i, s.testBit i=true ∧ M.elt i=a

variable {s t : ℕ}

theorem Row.divide (v : Row M s) {a b : G} (ha : owns M s a) (hb : owns M s b) :
    owns M s (a*b⁻¹) := by
  obtain ⟨i,u,rfl⟩ := ha
  obtain ⟨j,w,rfl⟩ := hb
  exact ⟨_,v.closed i j u w,M.rule i j (v.valid i u) (v.valid j w)⟩

theorem Row.inv (v : Row M s) {a : G} (ha : owns M s a) : owns M s a⁻¹ := by
  have t := v.divide (a:=1) ⟨0,v.id,M.zero⟩ ha
  rwa [one_mul] at t

def Row.group (v : Row M s) : Subgroup G where
  carrier := owns M s
  one_mem' := ⟨0,v.id,M.zero⟩
  mul_mem' := by
    intro a b ha hb
    have e := v.divide ha (v.inv hb)
    rwa [inv_inv] at e
  inv_mem' := fun h => v.inv h

theorem Row.bit (v : Row M s) {i : ℕ} (h : i<M.size) :
    M.elt i∈v.group ↔ s.testBit i=true := by
  constructor
  · rintro ⟨j,a,b⟩
    exact M.inj _ _ (v.valid _ a) h b ▸ a
  exact fun a => ⟨i,a,rfl⟩

theorem Row.unique (v : Row M s) (w : Row M t) (h : v.group=w.group) : s=t := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases a : i<M.size
  · apply Bool.eq_iff_iff.mpr
    rw [←v.bit a,←w.bit a,h]
  have x : s.testBit i≠true := fun e => a (v.valid _ e)
  have y : t.testBit i≠true := fun e => a (w.valid _ e)
  exact Bool.eq_iff_iff.mpr ⟨fun e => (x e).elim,fun e => (y e).elim⟩

structure Data where
  count : ℕ
  items : ℕ → List ℕ
  masks : ℕ → ℕ

def allRows (M : Model G) (D : Data) :=
  decide (0<D.count) && (D.masks 0 == 1) &&
    check D.count (fun i => closedRow M (D.items i) (D.masks i) &&
      (i == 0 || decide (D.masks (i-1)<D.masks i)))

structure Catalog (M : Model G) (D : Data) : Prop where
  positive : 0<D.count
  start : D.masks 0=1
  enc : ∀ i, i<D.count → encode (D.items i)=D.masks i
  row : ∀ i, i<D.count → Row M (D.masks i)
  sorted : ∀ i, i+1<D.count → D.masks i < D.masks (i+1)

variable {D : Data}

theorem catalog_ok (h : allRows M D=true) : Catalog M D := by
  unfold allRows at h
  obtain ⟨z,f⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp z
  have r (i) (p : i<D.count) := by
    have l := checked f p
    exact row_ok (Bool.and_eq_true_iff.mp l).1
  refine ⟨of_decide_eq_true u,eq_of_beq v,fun i a => (r i a).1,fun i a => (r i a).2,?_⟩
  intro i e
  have w := checked f e
  have a := (Bool.and_eq_true_iff.mp w).2
  simpa only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_iff,Nat.succ_ne_zero,
    false_or,Nat.add_sub_cancel] using a

def Catalog.group (C : Catalog M D) (i : Fin D.count) : Subgroup G := (C.row _ i.isLt).group

theorem Catalog.inj (C : Catalog M D) : Function.Injective C.group := by
  have strict {i j : ℕ} (e : i<j) (b : j<D.count) : D.masks i < D.masks j := by
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with rfl|u
      · exact C.sorted _ b
      exact Nat.lt_trans (ih u (by omega)) (C.sorted _ b)
  intro i j h
  have r := (C.row _ i.isLt).unique (C.row _ j.isLt) h
  apply Fin.ext
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun e => (strict e i.isLt).ne r.symm))
    (Nat.le_of_not_gt (fun e => (strict e j.isLt).ne r))

end PHI1Paper.Census
