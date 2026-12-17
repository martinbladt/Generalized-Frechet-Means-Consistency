module
public import PHI1Paper.AlgebraicSelection
public import PHI1Paper.ScalarIntermediateValue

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

/-- Polynomial functions with integral coefficients and restricted variables. -/
inductive Poly (s : I → Prop) : ((I → C) → C) → Prop
  | lit (z : Int) : Poly s (fun _ => z)
  | var (i : I) (h : s i) : Poly s (fun v => v i)
  | add {f g} : Poly s f → Poly s g → Poly s (fun v => f v + g v)
  | sub {f g} : Poly s f → Poly s g → Poly s (fun v => f v - g v)
  | mul {f g} : Poly s f → Poly s g → Poly s (fun v => f v * g v)

theorem Poly.zero : Poly s (fun _ => 0) := by
  simpa only [Int.cast_zero] using Poly.lit (s:=s) 0
theorem Poly.one : Poly s (fun _ => 1) := by
  simpa only [Int.cast_one] using Poly.lit (s:=s) 1
theorem Poly.nat (n : ℕ) : Poly s (fun _ => n) := by
  simpa only [Int.cast_natCast] using Poly.lit (s:=s) n
theorem Poly.weaken {f} (h : Poly s f) {t : I → Prop} (ht : ∀ i, s i → t i) :
    Poly t f := by
  induction h with
  | lit n => exact .lit n
  | var i e => exact .var i (ht i e)
  | add _ _ u v => exact .add u v
  | sub _ _ u v => exact .sub u v
  | mul _ _ u v => exact .mul u v

/-- Degree strictly less than n in one scalar argument. -/
abbrev Slice (I : Type) := (I → C) → C → C
inductive Deg (s : I → Prop) : ℕ → Slice I → Prop
  | nil : Deg s 0 (fun _ _ => 0)
  | step {n f a} : Deg s n f → Poly s a → Deg s (n+1) (fun u x => f u x + a u * x^n)

variable {n m : ℕ} {f g : Slice I}
theorem Deg.up (h : Deg s n f) : Deg s (n+1) f := by
  simpa only [zero_mul,add_zero] using h.step Poly.zero
theorem Deg.widen (h : Deg s n f) (e : n≤m) : Deg s m f := by
  induction e with
  | refl => exact h
  | step _ ih => exact ih.up

theorem Deg.const {a} (h : Poly s a) : Deg s 1 (fun v _ => a v) := by
  simpa only [pow_zero,mul_one,zero_add] using Deg.nil.step h

theorem Deg.zero (n : ℕ) : Deg s n (fun _ _ => 0) := Deg.nil.widen (Nat.zero_le n)

theorem Deg.add (h : Deg s n f) (k : Deg s n g) :
    Deg s n (fun v x => f v x+g v x) := by
  induction h generalizing g with
  | nil => simpa only [zero_add] using k
  | @step n f a hf ha ih =>
    cases k with
    | @step _ g b hg hb =>
      refine (show (fun v x => f v x+g v x+(a v+b v)*x^n) =
        (fun v x => f v x+a v*x^n+(g v x+b v*x^n)) by funext v x; ring) ▸
          ((ih hg).step (ha.add hb))

theorem Deg.sub (h : Deg s n f) (k : Deg s n g) :
    Deg s n (fun v x => f v x-g v x) := by
  induction h generalizing g with
  | nil => cases k;simpa only [sub_zero] using (Deg.nil (s:=s))
  | @step n f a hf ha ih =>
    cases k with
    | @step _ g b hg hb =>
      exact (show (fun v x => f v x-g v x+(a v-b v)*x^n) =
        (fun v x => f v x+a v*x^n-(g v x+b v*x^n)) by funext v x; ring) ▸
          ((ih hg).step (ha.sub hb))

theorem Deg.scale (h : Deg s n f) {a} (ha : Poly s a) :
    Deg s n (fun v x => a v*f v x) := by
  induction h with
  | nil => simpa only [mul_zero] using (Deg.nil (s:=s))
  | step _ hb ih => simpa only [mul_add,mul_assoc] using ih.step (ha.mul hb)

theorem Deg.shift (h : Deg s n f) (m : ℕ) :
    Deg s (n+m) (fun v x => f v x*x^m) := by
  induction h with
  | nil => simpa only [zero_mul] using (Deg.zero (s:=s) (0+m))
  | @step n f a hf ha ih =>
    rw [Nat.succ_add]
    simpa only [add_mul,pow_add,mul_assoc] using ih.step ha

theorem Deg.mul (h : Deg s n f) (k : Deg s m g) :
    Deg s (m+n) (fun v x => f v x*g v x) := by
  induction h with
  | nil => simpa only [zero_mul] using (Deg.zero (s:=s) (m+0))
  | @step n f a hf ha ih =>
    have e : (fun v x => f v x*g v x + (a v*g v x)*x^n) =
        (fun v x => (f v x+a v*x^n)*g v x) := by funext v x;ring
    exact e ▸ (ih.add ((k.scale ha).shift n)).up

def set [DecidableEq I] (v : I → C) (i : I) (x : C) : I → C :=
  fun j => if j=i then x else v j
theorem set_self [DecidableEq I] (u : I → C) (i : I) : set u i (u i)=u := by
  funext j
  unfold set
  split
  next h => rw [h]
  next => rfl

theorem slice [DecidableEq I] {t : I → Prop} {p} (h : Poly t p) (j : I)
    (w : ∀ i, t i → i≠j → s i) : ∃ n, Deg s n (fun v x => p (set v j x)) := by
  induction h with
  | lit z => exact ⟨1,Deg.const (.lit z)⟩
  | var i e =>
    by_cases b : i=j
    · subst i
      refine ⟨2,?_⟩
      simp only [set,if_true]
      simpa only [zero_add,one_mul,pow_one] using (Deg.zero (s:=s) 1).step Poly.one
    simp only [set,b,if_false]
    exact ⟨1,Deg.const (.var i (w i e b))⟩
  | add _ _ u v =>
    obtain ⟨m,a⟩ := u
    obtain ⟨n,b⟩ := v
    exact ⟨m+n,(a.widen (Nat.le_add_right m n)).add (b.widen (Nat.le_add_left n m))⟩
  | sub _ _ u v =>
    obtain ⟨m,a⟩ := u
    obtain ⟨n,b⟩ := v
    exact ⟨m+n,(a.widen (Nat.le_add_right m n)).sub (b.widen (Nat.le_add_left n m))⟩
  | mul _ _ u v =>
    obtain ⟨m,a⟩ := u
    obtain ⟨n,b⟩ := v
    exact ⟨n+m,a.mul b⟩

end PHI1Paper.Specialize

