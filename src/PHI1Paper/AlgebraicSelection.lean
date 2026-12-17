module
public import PHI1Paper.SharpGramFactor
public import PHI1Paper.CutUniqueValue
public import PHI1Paper.LossCatalogCompactnessCore

@[expose] public section
namespace PHI1Paper.AlgebraicSelection
open PhiMeans.ChoiceFree PHI1ACFree CompactAnalysis
set_option autoImplicit false
local notation "C" => CutReal
variable (em : ∀ P : Prop, P ∨ ¬ P)

/-- Horner evaluation with explicit leading coefficient and lower
coefficients in increasing order. -/
def horner (a : C) : List C → C → C
  | [], _ => a
  | b :: l, x => b + x * horner a l x

theorem quotient (a r b : C) (l : List C) :
    ∃ t : List C, t.length = l.length ∧ ∀ x,
      horner a (b::l) x - horner a (b::l) r = (x-r) * horner a t x := by
  induction l generalizing b with
  | nil => exact ⟨[],rfl,fun x => by simp only [horner]; ring⟩
  | cons c l ih =>
    obtain ⟨t,ht,he⟩ := ih c
    refine ⟨horner a (c::l) r :: t,by rw [List.length_cons,List.length_cons,ht],?_⟩
    intro x
    change (b + x * horner a (c::l) x) - (b + r * horner a (c::l) r) = (x-r)*(horner a (c::l) r + x * horner a t x)
    calc
      _ = (x-r)*horner a (c::l) r + x*(horner a (c::l) x-horner a (c::l) r) := by ring
      _ = _ := by rw [he]; ring

include em in
theorem finite_roots (a : C) (ha : a≠0) (l : List C) :
    ∃ L : List C, ∀ x, horner a l x=0 → x∈L := by
  suffices h : ∀ m, ∀ u : List C, u.length=m → ∃ L : List C, ∀ x, horner a u x=0 → x∈L from
    h _ _ rfl
  intro m
  induction m with
  | zero =>
    intro u hu; cases u with
    | nil => exact ⟨[],fun _ h => (ha h).elim⟩
    | cons => exact (Nat.succ_ne_zero _ hu).elim
  | succ m ih =>
    intro u hu
    cases u with
    | nil => exact (Nat.zero_ne_add_one _ hu).elim
    | cons b u =>
      rcases em (∃ r, horner a (b::u) r=0) with ⟨r,hr⟩|hn
      · obtain ⟨t,ht,he⟩ := quotient a r b u
        obtain ⟨L,hL⟩ := ih t (ht.trans (Nat.succ.inj hu))
        refine ⟨r::L,fun x hx => ?_⟩
        rcases em (x=r) with h|h
        · exact List.mem_cons.mpr (.inl h)
        · obtain ⟨v,hv⟩ := SharpGramFactor.cut_inverse_witness em (x-r) (fun he => h (sub_eq_zero.mp he))
          apply List.mem_cons_of_mem
          apply hL
          calc
            horner a t x = (v*(x-r))*horner a t x := by rw [hv,one_mul]
            _ = 0 := by rw [mul_assoc,← he,hx,hr,sub_self,mul_zero]
      · exact ⟨[], fun x hx => (hn ⟨x,hx⟩).elim⟩

/-- Finite arithmetic coding of integer polynomials. Each coefficient
is represented as the difference of two natural numbers. -/
def join (i j : ℕ) := (i+j)*(i+j)+i

theorem join_inj {i j k m : ℕ} (h : join i j = join k m) : i=k ∧ j=m := by
  have lt (a b c d : ℕ) (he : a+b < c+d) : join a b < join c d := by
    have t : (a+b+1)*(a+b+1) ≤ (c+d)*(c+d) := Nat.mul_le_mul he he
    rw [Nat.mul_succ] at t
    have v : (a+b)*(a+b) ≤ (a+b+1)*(a+b) := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have w : (a+b)*(a+b)+a ≤ (a+b+1)*(a+b)+(a+b) :=
      Nat.add_le_add v (Nat.le_add_right _ _)
    exact Nat.lt_of_lt_of_le (Nat.succ_le_succ w) (Nat.le_trans t (Nat.le_add_right _ _))
  have h1 : ¬ i+j < k+m := fun e => Nat.ne_of_lt (lt i j k m e) h
  have h2 : ¬ k+m < i+j := fun e => Nat.ne_of_lt (lt k m i j e) h.symm
  have e : i+j=k+m := Nat.le_antisymm (Nat.le_of_not_gt h2) (Nat.le_of_not_gt h1)
  rw [join,join,e] at h
  have q : i=k := Nat.add_left_cancel h
  subst k
  exact ⟨rfl,Nat.add_left_cancel e⟩

abbrev Z := ℕ × ℕ
def coeff (p : Z) : C := (p.1 : C) - (p.2 : C)
def code : List Z → ℕ
  | [] => 0
  | p :: l => join (join p.1 p.2) (code l) + 1

theorem code_inj : Function.Injective code := by
  intro a
  induction a with
  | nil => intro b h; cases b <;> simp_all only [code,Nat.zero_ne_add_one]
  | cons x a ih =>
    intro b h
    cases b with
    | nil => simp [code] at h
    | cons y b =>
      rw [code,code] at h
      obtain ⟨e,f⟩ := join_inj (Nat.succ.inj h)
      obtain ⟨i,j⟩ := join_inj e
      rw [Prod.ext i j,ih f]

def Root (L : List Z) (x : C) : Prop :=
  match L with
  | [] => False
  | p::l => coeff p ≠ 0 ∧ horner (coeff p) (l.map coeff) x = 0

def Algebraic (x : C) : Prop := ∃ L, Root L x

include em in
theorem finite_min (L : List C) (P : C → Prop) (h : ∃ x ∈ L, P x) :
    ∃ x ∈ L, P x ∧ ∀ y ∈ L, P y → x ≤ y := by
  induction L with
  | nil => obtain ⟨x,hx,_⟩ := h; exact (List.not_mem_nil hx).elim
  | cons a L ih =>
    rcases em (∃ x ∈ L, P x) with ht|ht
    · obtain ⟨b,hb,hp,hmin⟩ := ih ht
      rcases em (P a) with ha|ha
      · rcases cut_le_total_of_em em a b with le|le
        · refine ⟨a,List.mem_cons_self,ha,fun y hy hpy => ?_⟩
          rcases List.mem_cons.mp hy with rfl|hy
          · exact le_rfl
          · exact le.trans (hmin y hy hpy)
        · refine ⟨b,List.mem_cons_of_mem _ hb,hp,fun y hy hpy => ?_⟩
          rcases List.mem_cons.mp hy with rfl|hy
          · exact le
          · exact hmin y hy hpy
      · refine ⟨b,List.mem_cons_of_mem _ hb,hp,fun y hy hpy => ?_⟩
        rcases List.mem_cons.mp hy with rfl|hy
        · exact (ha hpy).elim
        · exact hmin y hy hpy
    · obtain ⟨x,hx,hp⟩ := h
      rcases List.mem_cons.mp hx with rfl|hx
      · refine ⟨x,List.mem_cons_self,hp,fun y hy hpy => ?_⟩
        rcases List.mem_cons.mp hy with rfl|hy
        · exact le_rfl
        · exact (ht ⟨y,hy,hpy⟩).elim
      · exact (ht ⟨x,hx,hp⟩).elim

open PhiMeans.ChoiceFree.PHI1
def First (P : C → Prop) (x : C) : Prop :=
  ∃ L, Root L x ∧ P x ∧
    LeastNaturalCode (fun k => ∃ M, code M=k ∧ ∃ y, Root M y ∧ P y) (code L) ∧
    ∀ y, Root L y → P y → x ≤ y

include em in
theorem first_unique (P : C → Prop) (h : ∃ x, Algebraic x ∧ P x) : ∃! x, First P x := by
  obtain ⟨x,⟨A,ha⟩,hx⟩ := h
  let U (k : ℕ) := ∃ L, code L=k ∧ ∃ y, Root L y ∧ P y
  obtain ⟨i,hi,hu⟩ := leastNaturalCode_existsUnique em U ⟨code A,A,rfl,x,ha,hx⟩
  obtain ⟨L,rfl,y,hy,hpy⟩ := hi.1
  cases L with
  | nil => exact (show False from hy).elim
  | cons a L =>
    let W := a::L
    obtain ⟨S,hs⟩ := finite_roots em (coeff a) hy.1 (L.map coeff)
    obtain ⟨z,_,⟨hz,hpz⟩,hm⟩ := finite_min em S (fun t => Root W t ∧ P t) ⟨y,hs y hy.2,hy,hpy⟩
    have small (t : C) (hr : Root W t) (ht : P t) : z ≤ t := hm t (hs t hr.2) ⟨hr,ht⟩
    refine ⟨z,⟨W,hz,hpz,hi,small⟩,?_⟩
    rintro t ⟨M,hr,ht,hc,hmin⟩
    have e : M=W := code_inj (hu _ hc)
    subst M
    exact le_antisymm (hmin z hz hpz) (small t hr ht)

end PHI1Paper.AlgebraicSelection
