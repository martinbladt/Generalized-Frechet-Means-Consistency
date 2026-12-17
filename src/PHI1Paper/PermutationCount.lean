module
public import PHI1Paper.PetersenGroup
@[expose] public section

namespace PHI1Paper.FourLink
open PhiMeans.ChoiceFree PHI1ACFree MaskAlgebra MaskPermutations ClusterHeights
open ProperTreeCoordinates TreeRayPoints TreeRayCoordinateBridge NormalizedCompletion SourceCentering
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 3200000
local notation "C" => CutReal
local notation "L" => Fin 4
local notation "V" => Fin 10
local notation "Z" => Fin 5
local notation "W" => Fin 11

attribute [local instance 4000] smallAll smallSome

open FinitePartialPermutation Lee.ChoiceFree.Exterior
variable {n : ℕ}

def chop (p : Equiv.Perm (Fin (n+1))) (e : p 0=0) (i : Fin n) : Fin n :=
  (p i.succ).pred (fun h => Fin.succ_ne_zero i (p.injective (h.trans e.symm)))

theorem chop_succ (p : Equiv.Perm (Fin (n+1))) (e : p 0=0) (i : Fin n) :
    (chop p e i).succ=p i.succ := Fin.succ_pred _ _

def restrictZero (p : Equiv.Perm (Fin (n+1))) (e : p 0=0) : Equiv.Perm (Fin n) :=
  let h : p.symm 0=0 := p.injective ((p.apply_symm_apply _).trans e.symm)
  { toFun := chop p e
    invFun := chop p.symm h
    left_inv := fun i => by
      apply Fin.succ_injective
      rw [chop_succ,chop_succ,p.symm_apply_apply]
    right_inv := fun i => by
      apply Fin.succ_injective
      rw [chop_succ,chop_succ,p.apply_symm_apply] }

theorem extend_restrict (p : Equiv.Perm (Fin (n+1))) (e : p 0=0) :
    extendTail (restrictZero p e)=p := by
  apply Equiv.ext
  intro i
  cases i using Fin.cases with
  | zero => exact e.symm
  | succ i => exact chop_succ p e i

def pack (w : Fin (n+1) × Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  (extendTail w.2).trans (swap 0 w.1)

theorem pack_zero (w : Fin (n+1) × Equiv.Perm (Fin n)) : pack w 0=w.1 :=
  swap_left 0 w.1

theorem pack_inj : Function.Injective (@pack n) := by
  rintro ⟨i,p⟩ ⟨j,q⟩ h
  have a : i=j := (pack_zero (i,p)).symm.trans ((congrArg (fun r => r 0) h).trans (pack_zero (j,q)))
  subst j
  refine Prod.ext rfl ?_
  change p=q
  apply Equiv.ext
  intro x
  apply Fin.succ_injective
  apply (swap 0 i).injective
  exact DFunLike.congr_fun h x.succ

def unpack (p : Equiv.Perm (Fin (n+1))) : Fin (n+1) × Equiv.Perm (Fin n) :=
  ⟨p 0,restrictZero (p.trans (swap 0 (p 0)).symm) (by
    change (swap 0 (p 0)).symm (p 0)=0
    exact (swap 0 (p 0)).injective (((swap 0 (p 0)).apply_symm_apply _).trans
      (swap_left _ _).symm))⟩

theorem pack_unpack (p : Equiv.Perm (Fin (n+1))) : pack (unpack p)=p := by
  unfold pack unpack
  dsimp only
  rw [extend_restrict]
  apply Equiv.ext
  exact fun i => (swap 0 (p 0)).apply_symm_apply (p i)

def splitPerm (n : ℕ) : Fin (n+1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n+1)) where
  toFun := pack
  invFun := unpack
  left_inv := fun _ => pack_inj (pack_unpack _)
  right_inv := pack_unpack

def enumerate : (n : ℕ) → Fin (Nat.factorial n) ≃ Equiv.Perm (Fin n)
  | 0 => { toFun := fun _ => Equiv.refl _
           invFun := fun _ => ⟨0,by decide⟩
           left_inv := fun i => Fin.ext (by change 0=i.val;have h : i.val<1 := i.isLt;omega)
           right_inv := fun _ => Equiv.ext (fun i => Fin.elim0 i) }
  | n+1 => (finProductEquiv (n+1) (Nat.factorial n)).symm.trans
      (((Equiv.refl _).prodCongr (enumerate n)).trans (splitPerm n))

def graph_120 : Fin 120 ≃ Aut := (enumerate 5).trans petersen_iso

end PHI1Paper.FourLink
