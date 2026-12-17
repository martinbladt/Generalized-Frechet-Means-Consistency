module
public import PHI1Paper.PetersenLabels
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
def first (i : Z) : V := match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | _ => 6

def second (i : Z) : V := match i.val with
  | 0 => 1
  | 1 => 3
  | 2 => 3
  | 3 => 4
  | _ => 7


def common (a b : V) := if has b (lo a) then lo a else hi a
def other (a : V) (x : Z) := if lo a=x then hi a else lo a
theorem common_has : ∀ a b, ¬apart a b → has a (common a b) ∧ has b (common a b) := by decide
theorem common_unique : ∀ a b x, a≠b → has a x → has b x → common a b=x := by decide
theorem adjacent_third : ∀ a b c, a≠b → ¬apart a b → ¬apart a c → ¬apart b c →
    ¬has c (common a b) → c=pair (other a (common a b)) (other b (common a b)) := by decide
theorem remaining : ∀ a b d : V, a≠b ∧ ¬apart a b ∧ has d (common a b) ∧ a≠d ∧ b≠d →
    apart (pair (other a (common a b)) (other b (common a b))) d := by decide
theorem misses : ∀ a b c d, a≠b → ¬apart a b → ¬has c (common a b) →
    has d (common a b) → a≠d → b≠d → ¬apart a c → ¬apart b c → apart c d := by
  intro a b c d e h i j k l u v
  rw [adjacent_third a b c e h u v i]
  exact remaining a b d ⟨e,h,j,k,l⟩

theorem star_four {a b c d : V} (e : a≠b) (h : ¬apart a b) (ac : ¬apart a c) (bc : ¬apart b c)
    (ad : ¬apart a d) (bd : ¬apart b d) (cd : ¬apart c d) (u : a≠d) (v : b≠d) (w : c≠d) :
    has c (common a b) := by
  by_cases i : has c (common a b)
  · exact i
  by_cases j : has d (common a b)
  · exact (cd (misses a b c d e h i j u v ac bc)).elim
  exact (w ((adjacent_third a b c e h ac bc i).trans (adjacent_third a b d e h ad bd j).symm)).elim

theorem two_at : ∀ x, first x≠second x ∧ has (first x) x ∧ has (second x) x := by decide
theorem spare : ∀ x c, has c x → ∃ d, has d x ∧ first x≠d ∧ second x≠d ∧ c≠d := by decide

def Preserves (π : Equiv.Perm V) := ∀ a b, apart (π a) (π b) ↔ apart a b
def Aut := {π : Equiv.Perm V // Preserves π}
def imagePoint (π : Equiv.Perm V) (x : Z) := common (π (first x)) (π (second x))

variable {π : Equiv.Perm V}
theorem Preserves.back (h : Preserves π) : Preserves π.symm := by
  intro a b
  rw [←h,π.apply_symm_apply,π.apply_symm_apply]

theorem Preserves.incident (h : Preserves π) (x : Z) (c : V) (cx : has c x) :
    has (π c) (imagePoint π x) := by
  obtain ⟨e,a,b⟩ := two_at x
  obtain ⟨d,y,i,j,k⟩ := spare x c cx
  have g {p q : V} (l : has p x) (r : has q x) : ¬apart (π p) (π q) :=
    fun m => (apart_iff p q).mp ((h p q).mp m) x l r
  exact star_four (π.injective.ne e) (g a b) (g a cx) (g b cx) (g a y) (g b y) (g cx y)
    (π.injective.ne i) (π.injective.ne j) (π.injective.ne k)

theorem Preserves.inverse (h : Preserves π) (x : Z) : imagePoint π.symm (imagePoint π x)=x := by
  obtain ⟨e,a,b⟩ := two_at x
  have u := h.back.incident _ _ (h.incident _ _ a)
  have v := h.back.incident _ _ (h.incident _ _ b)
  rw [π.symm_apply_apply] at u v
  exact (common_unique _ _ _ e u v).symm.trans (common_unique _ _ _ e a b)

def recover (q : Aut) : Equiv.Perm Z where
  toFun := imagePoint q.val
  invFun := imagePoint q.val.symm
  left_inv := q.property.inverse
  right_inv := q.property.back.inverse

def send (σ : Equiv.Perm Z) (a : V) := pair (σ (lo a)) (σ (hi a))
theorem send_iff (σ : Equiv.Perm Z) (a : V) (x : Z) : has (send σ a) (σ x) ↔ has a x := by
  rw [send,pair_spec _ _ (σ.injective.ne (distinct a)),σ.injective.eq_iff,σ.injective.eq_iff]
  rfl

theorem send_inverse (σ : Equiv.Perm Z) (a : V) : send σ.symm (send σ a)=a := by
  apply has_ext
  intro i
  exact ((show has (send σ.symm (send σ a)) i ↔ has (send σ a) (σ i) by
    have e := send_iff σ.symm (send σ a) (σ i)
    rwa [σ.symm_apply_apply] at e)).trans (send_iff σ a i)

def onPairs (σ : Equiv.Perm Z) : Equiv.Perm V where
  toFun := send σ
  invFun := send σ.symm
  left_inv := send_inverse σ
  right_inv := send_inverse σ.symm

def induce (σ : Equiv.Perm Z) : Aut := by
  refine ⟨onPairs σ,?_⟩
  intro a b
  rw [apart_iff,apart_iff]
  constructor
  · intro h x ha hb
    exact h (σ x) ((send_iff σ _ _).mpr ha) ((send_iff σ _ _).mpr hb)
  intro h y
  obtain ⟨x,rfl⟩ := σ.surjective y
  exact fun ha hb => h x ((send_iff σ _ _).mp ha) ((send_iff σ _ _).mp hb)

theorem recover_induce (σ : Equiv.Perm Z) : recover (induce σ)=σ := by
  apply Equiv.ext
  intro x
  obtain ⟨e,a,b⟩ := two_at x
  exact common_unique _ _ _ ((onPairs σ).injective.ne e)
    ((send_iff σ _ _).mpr a) ((send_iff σ _ _).mpr b)

theorem induce_recover (q : Aut) : induce (recover q)=q := by
  apply Subtype.ext
  apply Equiv.ext
  intro a
  exact (contains_two (q.val a) _ _ ((recover q).injective.ne (distinct a))
    (q.property.incident _ a (.inl rfl)) (q.property.incident _ a (.inr rfl))).symm

def petersen_iso : Equiv.Perm Z ≃ Aut where
  toFun := induce
  invFun := recover
  left_inv := recover_induce
  right_inv := induce_recover

theorem onPairs_trans (σ τ : Equiv.Perm Z) :
    onPairs (σ.trans τ)=(onPairs σ).trans (onPairs τ) := by
  apply Equiv.ext
  intro a
  apply has_ext
  intro x
  obtain ⟨i,rfl⟩ := (σ.trans τ).surjective x
  exact (send_iff (σ.trans τ) a i).trans
    ((send_iff τ (send σ a) (σ i)).trans (send_iff σ a i)).symm

end PHI1Paper.FourLink
