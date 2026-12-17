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


theorem scan_add {f : ℕ → Bool} {a n m : ℕ} (u : scan f a n=true)
    (v : scan f (a+n) m=true) : scan f a (n+m)=true := by
  induction m with
  | zero => exact u
  | succ m ih =>
    rw [scan] at v
    rw [Nat.add_succ,scan,←Nat.add_assoc]
    exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp v).1,ih (Bool.and_eq_true_iff.mp v).2⟩

end PHI1Paper.Census
