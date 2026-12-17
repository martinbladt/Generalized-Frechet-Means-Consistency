module
public import PHI1Paper.AlgebraicSample
public import PHI1Paper.PolynomialTube
public import PHI1Paper.TreeGramCollisionCriterion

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

open FiniteCoordinateCompactness ProperTreeCoordinates GeneralTreeGram
open PHI1Choice.FiniteGram PSDGram MaskAlgebra BracketedReal
variable {X : Type} {n : ℕ}
theorem Nearby.fin (U : Nearby X) {P : X → Fin n → Prop}
    (h : ∀ i, U.holds (fun v => P v i)) : U.holds (fun v => ∀ i, P v i) := by
  induction n with
  | zero => exact U.all (fun _ i => Fin.elim0 i)
  | succ n ih =>
    have t := ih (P:=fun v i => P v i.succ) (fun i => h i.succ)
    exact U.imp (U.both (h 0) t) (fun v e => Fin.cases e.1 e.2)

include em in
theorem sign_support {U : Nearby X} {f : X → C} {a : C}
    (h : Varies U f a) : U.holds (fun v => posPart a ≠ 0 → 0 < f v) := by
  rcases cut_le_total_of_em em 0 a with p|p
  · rcases em (a=0) with z|z
    · exact U.all (fun _ t => (t ((posPart_of_nonneg p).trans z)).elim)
    exact U.imp (h.pos em (lt_of_le_of_ne p (Ne.symm z))) (fun _ e _ => e)
  exact U.all (fun _ t => (t (posPart_of_nonpos p)).elim)

abbrev W (n : ℕ) := Fin (ProperClusterIndex.size n) → C
theorem left_active {a b : C} (h : 0<a-b) (k : 0≤b) : a≠0 := by
  have t : b<a := lt_of_lt_of_eq (lt_add_of_pos_right b h) (by ring)
  exact (lt_of_le_of_lt k t).ne'

theorem restore {x y a b : W n}
    (h : ∀ i, posPart (x i) ≠ 0 → 0<y i) (e : y=a-b)
    (ha : Admissible a) (hb : Admissible b) : Admissible (fun i => posPart (x i)) := by
  subst y
  exact ⟨fun _ => posPart_nonneg _,fun i j hi hj =>
    ha.2 i j (left_active (h i hi) (hb.1 i)) (left_active (h j hj) (hb.1 j))⟩

theorem split_coeff (x : W n) :
    (fun i => posPart (x i)) - (fun i => posPart (-x i)) = x := by
  funext i
  exact posPart_add_neg_posPart_neg _

def Safe (M : ProperMatrix n) (y : W n) : Prop :=
  ∀ a b, Admissible a → Admissible b → y=a-b → CutEuclidean.norm y=1 →
    form M y y≠0

include em in
theorem safe_local {U : Nearby X} {x : W n} {y : X → W n}
    {M : ProperMatrix n} {N : X → ProperMatrix n}
    (nc : NoCompatibleCollisions M)
    (f : ∀ i, Varies U (fun v => y v i) (x i))
    (g : ∀ i j, Varies U (fun v => N v i j) (M i j))
    (c : Varies U (fun v => CutEuclidean.norm (y v)) (CutEuclidean.norm x)) :
    U.holds (fun v => Safe (N v) (y v)) := by
  rcases em (CutEuclidean.norm x=1) with hx|hx
  · rcases em (form M x x=0) with z|z
    · have a := U.fin (P:=fun v i => posPart (x i)≠0 → 0<y v i)
        (fun i => sign_support em (f i))
      have b := U.fin (P:=fun v i => posPart (-x i)≠0 → 0< -y v i)
        (fun i => sign_support em (f i).neg)
      apply U.imp (U.both a b)
      intro v t l r hl hr e _ _
      have al := restore (x:=x) (y:=y v) t.1 e hl hr
      have ar := restore (x:= -x) (y:= -y v) t.2 (by rw [e,neg_sub]) hr hl
      have eq := nc _ _ al ar (by simp only [Pi.neg_apply,split_coeff];exact z)
      have ex := split_coeff x
      change (fun i => posPart (x i))=(fun i => posPart (-x i)) at eq
      rw [eq,sub_self] at ex
      rw [(CutEuclidean.norm_eq_zero_iff x).mpr ex.symm] at hx
      exact CutAtomCompletion.one_positive.ne hx
    exact U.imp ((varieForm (f:=y) (N:=N) f g).nz em z)
      (fun _ e _ _ _ _ _ _ => e)
  have p := (c.sub (fixed U 1)).nz em (fun e => hx (sub_eq_zero.mp e))
  exact U.imp p (fun _ t _ _ _ _ _ l => (t (sub_eq_zero.mpr l)).elim)

open CutEuclidean in
include em in
theorem normalize {M : ProperMatrix n} (symm : Symmetric M)
    (k : ∀ x ∈ cutClosedBox25 (n:=ProperClusterIndex.size n) (fun _ => -1) (fun _ => 1),
      Safe M x) : NoCompatibleCollisions M := by
  intro a b ha hb e
  rcases em (a=b) with eq|ne
  · exact eq
  let w := a-b
  have hn : norm w ≠ 0 := fun h => ne (sub_eq_zero.mp ((norm_eq_zero_iff w).mp h))
  have hp := sphereScalar_positive_of_nonzero_of_em em (norm_nonnegative w) hn
  let j := reciprocalPositive (norm w) hp
  have hj : 0 ≤ j := (reciprocalPositive_hasPositiveLowerBound hp).nonneg
  have hjabs : cutAbs j = j := BracketedReal.le_antisymm
    ((cutAbs_le_iff hj).mpr ⟨le_rfl,(neg_nonpos.mpr hj).trans hj⟩) (le_cutAbs j)
  have he : norm (j • w) = 1 := by
    rw [norm_smul,hjabs]
    exact reciprocalPositive_signedMul hp
  have box' : j • w ∈ cutClosedBox25 (fun _ => -1) (fun _ => 1) := by
    intro i
    have h := (cutAbs_coordinate_le_norm (j • w) i).trans he.le
    have l := (cutAbs_le_iff CutAtomCompletion.one_positive.le).mp h
    exact ⟨neg_le.mp l.2,l.1⟩
  apply False.elim
  apply k _ box' (PSDGram.scale j a) (PSDGram.scale j b)
    (TreeGramCollisionCriterion.admissible_scale a ha j hj)
    (TreeGramCollisionCriterion.admissible_scale b hb j hj) (smul_sub j a b) he
  change form M (PSDGram.scale j w) (PSDGram.scale j w)=0
  rw [form_scale_left,form_scale_right M symm]
  change j*(j*form M (a-b) (a-b))=0
  rw [e,mul_zero,mul_zero]

include em in
theorem collision_open {M : (I → C) → ProperMatrix n} {u : I → C}
    (poly : ∀ i j, Poly Full (fun v => M v i j)) (symm : ∀ v, Symmetric (M v))
    (nc : NoCompatibleCollisions (M u)) :
    (atVec u).holds (fun v => NoCompatibleCollisions (M v)) := by
  have k := hasFiniteCutOpenSubcovers_cutClosedBox25.{0} em (ProperClusterIndex.size n)
    (fun _ => -1) (fun _ => 1) (fun _ =>
      (neg_nonpos.mpr CutAtomCompletion.one_positive.le).trans CutAtomCompletion.one_positive.le)
  refine (atVec u).imp (tube (P:=fun v x => Safe (M v) x) k ?_)
    (fun v t => normalize em (symm v) t)
  intro x _
  apply safe_local em (x:=x) (y:=Prod.snd) (N:=fun z => M z.1) nc
    (coord_cont u x) _ (norm_cont u x)
  intro i j
  exact (poly i j).varies (v:=Prod.fst) (u:=u)
    (fun l ε h => ⟨ε,h,fun _ _ b _ => b l⟩)

end PHI1Paper.Specialize

