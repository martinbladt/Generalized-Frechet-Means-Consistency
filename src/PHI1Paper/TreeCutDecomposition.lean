module

public import PHI1Paper.TreeConvexity
public import PHI1Paper.TreeClusterCount
public import PHI1ACFree.SourceCellBridge

@[expose] public section

/-! # Ultrametrics as sums of cut matrices

The article states that an ultrametric is the integral over the thresholds
`t` of the cut vectors of its partitions into classes of `d ≤ t`, and that a
projective cell is therefore the convex hull of its normalized cut vectors.
Here is the finite form of that statement.

A matrix `e` follows `d` when `d i j ≤ d p q` implies `e i j ≤ e p q`, that is,
when `e` is a nondecreasing function of `d`. The ultrametrics following a
given ultrametric `d` form a set closed under affine interpolation, and they
have the clusters of `d`. Every ultrametric `d` is a finite sum of matrices
that follow `d`, are ultrametric and take exactly two values, zero and a
positive constant. Each summand is a positive multiple of the cut matrix of
a threshold partition of `d`. The total masses of the summands add up to the
total mass of `d`, so that on the unit slice the normalized summands carry
weights adding up to one.

The proof peels off the least positive value. No sorting and no selection of
an enumeration of the values is used.
-/

namespace PHI1Paper.TreeCutDecomposition

open PhiMeans.ChoiceFree PHI1ACFree MaskAlgebra
open NormalizedCompletion SourceCentering
open PHI1ACFree.CompactAnalysis
open PHI1Paper.Tripod PHI1Paper.TreeConvexity PHI1Paper.TreeClusterCount

set_option autoImplicit false
local notation "C" => CutReal
private local instance : IsOrderedRing C := CutScalars.orderedRing
private instance memberDecision {n : ℕ} (i : Fin n) (A : Mask n) :
    Decidable (ClusterHeights.Member i A) := inferInstanceAs (Decidable (bit A i = true))

variable {n : ℕ} {d e x y : Matrix C n} {t : C}

/-- `e` is a nondecreasing function of `d`. -/
def Follows (d e : Matrix C n) : Prop := ∀ i j p q, d i j ≤ d p q → e i j ≤ e p q

/-- A positive multiple of a nonzero matrix with entries zero and one. -/
def CutMatrix (c : Matrix C n) : Prop :=
  ∃ v : C, 0 < v ∧ (∀ i j, c i j = 0 ∨ c i j = v) ∧ ∃ i j, c i j = v

/-- The ultrametrics that are nondecreasing functions of `d`. -/
def cell (d : Matrix C n) : Set (Matrix C n) := {e | Ultra e ∧ Follows d e}

theorem follows_refl (d : Matrix C n) : Follows d d := fun _ _ _ _ h => h

theorem follows_trans {f : Matrix C n} (a : Follows d e) (b : Follows e f) : Follows d f :=
  fun i j p q h => b i j p q (a i j p q h)

/-- A nonnegative nondecreasing function of an ultrametric that vanishes on the
diagonal is an ultrametric. -/
theorem follows_ultra (hd : Ultra d) (hz : ∀ i, e i i = 0) (hn : ∀ i j, 0 ≤ e i j)
    (f : Follows d e) : Ultra e := by
  refine ⟨hz,fun i j => ?_,hn,fun i j k => ?_⟩
  · exact le_antisymm (f i j j i (hd.2.1 i j).le) (f j i i j (hd.2.1 j i).le)
  · rcases hd.2.2.2 i j k with u | u
    · exact .inl (f i j i k u)
    · exact .inr (f i j j k u)

theorem mem_cell_self (hd : Ultra d) : d ∈ cell d := ⟨hd,follows_refl d⟩

/-- From each leaf, `e` orders the leaves as `d` does. -/
def RowFollows (d e : Matrix C n) : Prop := ∀ i j l, d i j ≤ d i l → e i j ≤ e i l

theorem rowFollows_of_follows (f : Follows d e) : RowFollows d e := fun i j l h => f i j i l h

theorem rowFollows_ultra (hd : Ultra d) (hz : ∀ i, e i i = 0) (hsym : ∀ i j, e i j = e j i)
    (hn : ∀ i j, 0 ≤ e i j) (f : RowFollows d e) : Ultra e := by
  refine ⟨hz,hsym,hn,fun i j l => ?_⟩
  rcases hd.2.2.2 i j l with u | u
  · exact .inl (f i j l u)
  · right
    have v : d j i ≤ d j l := by rw [hd.2.1 j i]; exact u
    rw [hsym i j]
    exact f j i l v

/-- The ultrametrics following `d` are closed under affine interpolation. -/
theorem cell_convex (hd : Ultra d) (hx : x ∈ cell d) (hy : y ∈ cell d)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : mix x y t ∈ cell d := by
  have s : 0 ≤ 1-t := sub_nonneg.mpr h1
  have fol : Follows d (mix x y t) := by
    intro i j p q h
    rw [mix_entry,mix_entry]
    exact add_le_add (mul_le_mul_of_nonneg_right (hx.2 i j p q h) s)
      (mul_le_mul_of_nonneg_right (hy.2 i j p q h) h0)
  refine ⟨follows_ultra hd (fun i => ?_) (fun i j => ?_) fol,fol⟩
  · rw [mix_entry,hx.1.1 i,hy.1.1 i]; ring
  · rw [mix_entry]
    exact add_nonneg (mul_nonneg (hx.1.2.2.1 i j) s) (mul_nonneg (hy.1.2.2.1 i j) h0)

section Lists

variable {α : Type}

/-- Among finitely many listed values, a least nonzero one. -/
theorem exists_min (em : ∀ P : Prop, P ∨ ¬P) (f : α → C) : ∀ l : List α,
    (∃ a ∈ l, f a ≠ 0) → ∃ a ∈ l, f a ≠ 0 ∧ ∀ b ∈ l, f b ≠ 0 → f a ≤ f b
  | [], ⟨_,m,_⟩ => by cases m
  | a :: l, h => by
    rcases em (∃ b ∈ l, f b ≠ 0) with w | w
    · obtain ⟨b,hb,nb,least⟩ := exists_min em f l w
      rcases em (f a ≠ 0) with na | za
      · rcases cut_le_total_of_em em (f a) (f b) with u | u
        · refine ⟨a,List.mem_cons.mpr (.inl rfl),na,fun c hc nc => ?_⟩
          rcases List.mem_cons.mp hc with e | mc
          · rw [e]
          · exact u.trans (least c mc nc)
        · refine ⟨b,List.mem_cons.mpr (.inr hb),nb,fun c hc nc => ?_⟩
          rcases List.mem_cons.mp hc with e | mc
          · rw [e]; exact u
          · exact least c mc nc
      · refine ⟨b,List.mem_cons.mpr (.inr hb),nb,fun c hc nc => ?_⟩
        rcases List.mem_cons.mp hc with e | mc
        · exact (za (e ▸ nc)).elim
        · exact least c mc nc
    · obtain ⟨b,hb,nb⟩ := h
      rcases List.mem_cons.mp hb with e | mb
      · refine ⟨a,List.mem_cons.mpr (.inl rfl),e ▸ nb,fun c hc nc => ?_⟩
        rcases List.mem_cons.mp hc with e' | mc
        · rw [e']
        · exact (w ⟨c,mc,nc⟩).elim
      · exact (w ⟨b,mb,nb⟩).elim

theorem filter_ne_length [DecidableEq α] (l : List α) (a : α) (h : a ∈ l) :
    (l.filter (fun x => decide (x ≠ a))).length < l.length := by
  have s := filter_split (fun x => decide (x ≠ a)) l
  have m : a ∈ l.filter (fun x => !decide (x ≠ a)) :=
    List.mem_filter.mpr ⟨h,by simp⟩
  have p := List.length_pos_of_mem m
  omega

end Lists

/-- All positions of a square matrix. -/
def positions (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun i => (List.finRange n).map (fun j => (i,j)))

theorem mem_positions (p : Fin n × Fin n) : p ∈ positions n :=
  List.mem_flatMap.mpr ⟨p.1,List.mem_finRange _,List.mem_map.mpr ⟨p.2,List.mem_finRange _,rfl⟩⟩

theorem mass_add (x y : Matrix C n) : mass (fun i j => x i j + y i j) = mass x + mass y := by
  unfold mass
  rw [matSum_add]
  ring

theorem mass_zero (h : ∀ i j, d i j = 0) : mass d = 0 := by
  have e : (fun i j => d i j + d i j) = d := by
    funext i j
    rw [h i j,add_zero]
  have a := mass_add d d
  rw [e] at a
  have b : mass d + mass d - mass d = mass d - mass d := by rw [← a]
  have c : mass d + mass d - mass d = mass d := by ring
  rw [c,sub_self] at b
  exact b

/-- Peeling off the least positive value. -/
theorem peel (em : ∀ P : Prop, P ∨ ¬P) : ∀ (k : ℕ) (d : Matrix C n), Ultra d →
    (∃ l : List (Fin n × Fin n), l.length ≤ k ∧ ∀ i j, d i j ≠ 0 → (i,j) ∈ l) →
    ∃ L : List (Matrix C n), (∀ c ∈ L, CutMatrix c ∧ Ultra c ∧ Follows d c) ∧
      (∀ i j, d i j = (L.map (fun c => c i j)).sum) ∧ mass d = (L.map mass).sum := by
  intro k
  induction k with
  | zero =>
    intro d _ ⟨l,len,sup⟩
    have nil : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp len)
    have z : ∀ i j, d i j = 0 := fun i j => (em (d i j = 0)).elim id (fun w => by
      have m := sup i j w
      rw [nil] at m
      cases m)
    refine ⟨[],fun c m => ?_,fun i j => ?_,?_⟩
    · cases m
    · rw [z i j]; rfl
    · rw [mass_zero z]; rfl
  | succ k ih =>
    intro d hd ⟨l,len,sup⟩
    rcases em (∃ p ∈ positions n, d p.1 p.2 ≠ 0) with w | w
    · obtain ⟨p0,_,np0,least⟩ := exists_min em (fun p : Fin n × Fin n => d p.1 p.2) (positions n) w
      obtain ⟨m,hmd⟩ : ∃ m : C, m = d p0.1 p0.2 := ⟨_,rfl⟩
      have hm : 0 < m := by
        rw [hmd]; exact lt_of_le_of_ne (hd.2.2.1 p0.1 p0.2) (Ne.symm np0)
      have minimal : ∀ i j, d i j ≠ 0 → m ≤ d i j := fun i j h => by
        rw [hmd]; exact least (i,j) (mem_positions _) h
      have val0 : ∀ i j, d i j = 0 → BracketedReal.posPart (d i j - m) = 0 := fun i j z =>
        BracketedReal.posPart_of_nonpos (by rw [z,zero_sub]; exact neg_nonpos.mpr hm.le)
      have val1 : ∀ i j, d i j ≠ 0 → BracketedReal.posPart (d i j - m) = d i j - m :=
        fun i j nz => BracketedReal.posPart_of_nonneg (sub_nonneg.mpr (minimal i j nz))
      have c0 : ∀ i j, d i j = 0 → d i j - BracketedReal.posPart (d i j - m) = 0 :=
        fun i j z => by rw [val0 i j z,z,sub_zero]
      have c1 : ∀ i j, d i j ≠ 0 → d i j - BracketedReal.posPart (d i j - m) = m :=
        fun i j nz => by rw [val1 i j nz]; ring
      have cnn : ∀ i j, 0 ≤ d i j - BracketedReal.posPart (d i j - m) := fun i j =>
        (em (d i j = 0)).elim (fun z => (c0 i j z).ge) (fun nz => by rw [c1 i j nz]; exact hm.le)
      have fr : Follows d (fun i j => BracketedReal.posPart (d i j - m)) :=
        fun i j p q h => BracketedReal.posPart_mono (sub_le_sub_right h m)
      have fc : Follows d (fun i j => d i j - BracketedReal.posPart (d i j - m)) := by
        intro i j p q h
        change d i j - BracketedReal.posPart (d i j - m) ≤ d p q - BracketedReal.posPart (d p q - m)
        rcases em (d i j = 0) with z | nz
        · rw [c0 i j z]; exact cnn p q
        · have npq : d p q ≠ 0 := fun e => nz (le_antisymm (e ▸ h) (hd.2.2.1 i j))
          rw [c1 i j nz,c1 p q npq]
      have uc : Ultra (fun i j => d i j - BracketedReal.posPart (d i j - m)) :=
        follows_ultra hd (fun i => c0 i i (hd.1 i)) cnn fc
      have ur : Ultra (fun i j => BracketedReal.posPart (d i j - m)) :=
        follows_ultra hd (fun i => val0 i i (hd.1 i))
          (fun i j => BracketedReal.posPart_nonneg _) fr
      have cut : CutMatrix (fun i j => d i j - BracketedReal.posPart (d i j - m)) :=
        ⟨m,hm,fun i j => (em (d i j = 0)).elim (fun z => .inl (c0 i j z))
          (fun nz => .inr (c1 i j nz)),p0.1,p0.2,c1 _ _ np0⟩
      have mem0 : p0 ∈ l := sup p0.1 p0.2 np0
      have shorter := filter_ne_length l p0 mem0
      obtain ⟨L,hL,sum,ms⟩ := ih (fun i j => BracketedReal.posPart (d i j - m)) ur
        ⟨l.filter (fun x => decide (x ≠ p0)),by omega,fun i j nz => by
          have nd : d i j ≠ 0 := fun z => nz (val0 i j z)
          refine List.mem_filter.mpr ⟨sup i j nd,decide_eq_true (fun e => nz ?_)⟩
          have e1 : i = p0.1 := congrArg Prod.fst e
          have e2 : j = p0.2 := congrArg Prod.snd e
          change BracketedReal.posPart (d i j - m) = 0
          rw [val1 i j nd,e1,e2,hmd,sub_self]⟩
      refine ⟨(fun i j => d i j - BracketedReal.posPart (d i j - m)) :: L,?_,?_,?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with e | hc
        · rw [e]; exact ⟨cut,uc,fc⟩
        · exact ⟨(hL c hc).1,(hL c hc).2.1,follows_trans fr (hL c hc).2.2⟩
      · intro i j
        rw [List.map_cons,List.sum_cons,← sum i j]
        ring
      · rw [List.map_cons,List.sum_cons,← ms,← mass_add]
        congr 1
        funext i j
        ring
    · have z : ∀ i j, d i j = 0 := fun i j => (em (d i j = 0)).elim id
        (fun nz => (w ⟨(i,j),mem_positions _,nz⟩).elim)
      refine ⟨[],fun c m => ?_,fun i j => ?_,?_⟩
      · cases m
      · rw [z i j]; rfl
      · rw [mass_zero z]; rfl

/-- Every ultrametric is a finite sum of positive multiples of cut matrices of its own
threshold partitions. Each summand is an ultrametric with the clusters of `d`. -/
theorem cut_decomposition (em : ∀ P : Prop, P ∨ ¬P) (d : Matrix C n) (hd : Ultra d) :
    ∃ L : List (Matrix C n), (∀ c ∈ L, CutMatrix c ∧ c ∈ cell d) ∧
      (∀ i j, d i j = (L.map (fun c => c i j)).sum) ∧ mass d = (L.map mass).sum := by
  obtain ⟨L,hL,sum,ms⟩ := peel em (positions n).length d hd
    ⟨positions n,le_rfl,fun i j _ => mem_positions (i,j)⟩
  exact ⟨L,fun c m => ⟨(hL c m).1,(hL c m).2.1,(hL c m).2.2⟩,sum,ms⟩

/-- On the unit slice the summands have total masses adding up to one. Dividing each
summand by its total mass therefore writes the point as a convex combination of
normalized cut matrices of its own cell. -/
theorem slice_cut_decomposition (em : ∀ P : Prop, P ∨ ¬P) (d : Matrix C n) (hd : d ∈ slice n) :
    ∃ L : List (Matrix C n), (∀ c ∈ L, CutMatrix c ∧ c ∈ cell d) ∧
      (∀ i j, d i j = (L.map (fun c => c i j)).sum) ∧ (L.map mass).sum = 1 := by
  obtain ⟨L,hL,sum,ms⟩ := cut_decomposition em d hd.1
  exact ⟨L,hL,sum,by rw [← ms,hd.2]⟩

section Cells

variable {α : Type}

/-- Among finitely many listed values, a greatest one. -/
theorem exists_max (em : ∀ P : Prop, P ∨ ¬P) (f : α → C) : ∀ l : List α, l ≠ [] →
    ∃ a ∈ l, ∀ b ∈ l, f b ≤ f a
  | [], ne => absurd rfl ne
  | [a], _ => ⟨a,List.mem_cons.mpr (.inl rfl),fun b hb => by
      rcases List.mem_cons.mp hb with e | m
      · rw [e]
      · cases m⟩
  | a :: b :: l, _ => by
    obtain ⟨c,hc,top⟩ := exists_max em f (b :: l) (List.cons_ne_nil _ _)
    rcases cut_le_total_of_em em (f a) (f c) with u | u
    · refine ⟨c,List.mem_cons.mpr (.inr hc),fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with e | m
      · rw [e]; exact u
      · exact top x m
    · refine ⟨a,List.mem_cons.mpr (.inl rfl),fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with e | m
      · rw [e]
      · exact (top x m).trans u

/-- A nonempty threshold class of a matrix following `d` is a threshold class of `d`. -/
theorem threshold_of_rowFollows (em : ∀ P : Prop, P ∨ ¬P) (hd : Ultra d) (f : RowFollows d e)
    {t : C} {i : Fin n} {A : Mask n} (ne : ∃ j, ClusterHeights.Member j A)
    (h : LatticeSource.ThresholdAt e t i A) :
    ∃ s : C, 0 ≤ s ∧ LatticeSource.ThresholdAt d s i A := by
  obtain ⟨j1,hj1⟩ := ne
  have nonempty : (List.finRange n).filter (fun j => decide (ClusterHeights.Member j A)) ≠ [] :=
    List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_finRange j1,decide_eq_true hj1⟩)
  obtain ⟨j0,hj0,top⟩ := exists_max em (fun j => d i j) _ nonempty
  have m0 : ClusterHeights.Member j0 A := of_decide_eq_true (List.mem_filter.mp hj0).2
  refine ⟨d i j0,hd.2.2.1 i j0,fun j => ⟨fun hj => ?_,fun le => ?_⟩⟩
  · exact top j (List.mem_filter.mpr ⟨List.mem_finRange j,decide_eq_true hj⟩)
  · exact (h j).mpr ((f i j j0 le).trans ((h j0).mp m0))

/-- Every matrix following `d` lies in every topology cell that contains `d`: if all
proper threshold classes of `d` are listed clusters, so are those of the matrix. -/
theorem rowFollows_thresholdSupported (em : ∀ P : Prop, P ∨ ¬P) {k : ℕ} (F : Fin k → Mask n)
    (hd : Ultra d) (he : RowFollows d e) (hs : LatticeSource.ThresholdSupported F d) :
    LatticeSource.ThresholdSupported F e := by
  intro t i A _ hA h
  obtain ⟨s,hs0,hthr⟩ := threshold_of_rowFollows em hd he
    (exists_member (Nat.le_of_succ_le hA.1)) h
  exact hs s i A hs0 hA hthr

theorem follows_thresholdSupported (em : ∀ P : Prop, P ∨ ¬P) {k : ℕ} (F : Fin k → Mask n)
    (hd : Ultra d) (he : Follows d e) (hs : LatticeSource.ThresholdSupported F d) :
    LatticeSource.ThresholdSupported F e :=
  rowFollows_thresholdSupported em F hd (rowFollows_of_follows he) hs

/-- The same statement for the canonical cluster coefficients. -/
theorem follows_supported (em : ∀ P : Prop, P ∨ ¬P) (hn : 2 ≤ n) {k : ℕ} (F : Fin k → Mask n)
    (hF : ClusterHeights.IsHierarchy F) (hd : Ultra d) (he : e ∈ cell d)
    (hs : SourceMetric.SupportedIn F (NativeClusterCoefficients.coefficients d)) :
    SourceMetric.SupportedIn F (NativeClusterCoefficients.coefficients e) :=
  (SourceCellBridge.thresholdSupported_iff_canonical_support em hn F hF e he.1).mp
    (follows_thresholdSupported em F hd he.2
      ((SourceCellBridge.thresholdSupported_iff_canonical_support em hn F hF d hd).mpr hs))

end Cells

end PHI1Paper.TreeCutDecomposition
