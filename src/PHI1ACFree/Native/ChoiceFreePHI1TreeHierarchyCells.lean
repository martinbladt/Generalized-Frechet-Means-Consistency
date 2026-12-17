module

public import PHI1ACFree.Native.ChoiceFreePHI1TreeClusterRays
public import PHI1ACFree.Native.ChoiceFreeSimpleIntegralBounds
@[expose] public section

/-! # Cells cut out from the actual cluster-direction cone

A hierarchy cell is the nonnegative-coordinate part of the equidistant point
plus the nonnegative span of its proper cluster directions. There is NO
sum-of-coefficients bound; balanced cells therefore retain their extra
boundary vertices, rather than being replaced by triangles.
-/

namespace PhiMeans.ChoiceFree.TreeHierarchyCells

open TreeClusters TreeAffine TreeClusterGeometry

variable {n k : ℕ}

private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

/-- The hierarchy data consist of actual finite proper clusters. Repeated
indices do not change the cell; compatibility is the laminar condition. -/
def IsHierarchy (F : Fin k → Finset (Fin n)) : Prop :=
  (∀ a, IsCl (F a)) ∧ ∀ a b, Compat (F a) (F b)

/-- The point with the displayed nonnegative cluster coefficients. -/
def cellPoint (F : Fin k → Finset (Fin n)) (t : Fin k → C) : Matrix C n :=
  fun i j => normalizedEquidistant n i j+
    sumFin (fun a => t a*clusterDirection (F a) i j)

/-- The full topology cell: positivity cuts off its cluster-direction cone. -/
def hierarchyCell (F : Fin k → Finset (Fin n)) : Set (Matrix C n) :=
  {x | ∃ t : Fin k → C, (∀ a, 0 ≤ t a) ∧ x=cellPoint F t ∧ ∀ i j, 0 ≤ x i j}

/-- Actual segments, with scalar endpoints rather than a chosen path. -/
def segment (A : Finset (Fin n)) : Set (Matrix C n) :=
  {x | ∃ t : C, 0 ≤ t ∧ t ≤ 1 ∧
    ∀ i j, x i j=normalizedEquidistant n i j+t*clusterDirection A i j}

private theorem equidistant_nonnegative (i j : Fin n) :
    0 ≤ normalizedEquidistant n i j := by
  unfold normalizedEquidistant equidistant
  by_cases h : i=j
  · rw [if_pos h]
  · rw [if_neg h]
    exact reciprocalNat_nonnegative _

theorem equidistant_mem (F : Fin k → Finset (Fin n)) :
    normalizedEquidistant n ∈ hierarchyCell F := by
  refine ⟨fun _ => 0,fun _ => le_rfl,?_,equidistant_nonnegative⟩
  funext i j
  change normalizedEquidistant n i j = normalizedEquidistant n i j+
    sumFin (fun a => 0*clusterDirection (F a) i j)
  rw [sumFin_congr (fun _ => zero_mul _),sumFin_zero,add_zero]

theorem cluster_mem (F : Fin k → Finset (Fin n)) (hF : ∀ a, IsCl (F a)) (a : Fin k) :
    normalizedCluster (F a) ∈ hierarchyCell F := by
  refine ⟨fun b => if b=a then 1 else 0,?_,?_,(normalizedCluster_mem (hF a)).1.2.2.1⟩
  · intro b
    dsimp only
    by_cases h : b=a
    · rw [if_pos h]
      exact BracketedReal.ofBase_le_iff.mpr (show (0 : ConstructiveRational) ≤ 1 from zero_le_one)
    · rw [if_neg h]
  · funext i j
    have he : (fun b => (if b=a then (1 : C) else 0)*clusterDirection (F b) i j) =
        fun b => if b=a then clusterDirection (F a) i j else 0 := by
      funext b
      by_cases h : b=a
      · subst b; rw [if_pos rfl,if_pos rfl,one_mul]
      · rw [if_neg h,if_neg h,zero_mul]
    change normalizedCluster (F a) i j=normalizedEquidistant n i j+sumFin _
    rw [he,TreeAffine.sumFin_single]
    unfold clusterDirection
    ring

/-- The hierarchy with no proper clusters has exactly the equidistant point. -/
theorem empty_cell (F : Fin 0 → Finset (Fin n)) :
    hierarchyCell F = {normalizedEquidistant n} := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨t,_,rfl,_⟩
    apply funext
    intro i
    apply funext
    intro j
    exact add_zero _
  · intro h
    change x=normalizedEquidistant n at h
    rw [h]
    exact equidistant_mem F

private theorem scalar_sum_nonnegative {m : ℕ} (t : Fin m → C) (ht : ∀ a, 0 ≤ t a) :
    0 ≤ sumFin t := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    change 0 ≤ t 0+sumFin (fun a : Fin m => t a.succ)
    exact add_nonneg (ht 0) (ih _ (fun a => ht a.succ))

/-- All distinct cluster directions in one cell prevent it from lying in a line. -/
theorem line_cell_clusters_equal (F : Fin k → Finset (Fin n))
    (hF : ∀ a, IsCl (F a)) (w : Matrix C n)
    (hline : ∀ x, x ∈ hierarchyCell F → ∃ t : C,
      ∀ i j, x i j=normalizedEquidistant n i j+t*w i j) (a b : Fin k) : F a=F b := by
  rcases cluster_eq_or_ne (F a) (F b) with hab | hab
  · exact hab
  · obtain ⟨t,ht⟩ := hline _ (cluster_mem F hF a)
    obtain ⟨u,hu⟩ := hline _ (cluster_mem F hF b)
    have he : ∀ i j, u*clusterDirection (F a) i j=t*clusterDirection (F b) i j := by
      intro i j
      unfold clusterDirection
      rw [ht i j,hu i j]
      ring
    have hz := clusterDirections_independent (hF a) (hF b) hab u t he
    apply False.elim
    apply clusterDirection_nonzero (hF a)
    funext i j
    unfold clusterDirection
    rw [ht i j,hz.2,zero_mul,add_zero,sub_self]
    rfl

/-- Repeated copies of one cluster have exactly the same cell. -/
theorem constant_hierarchy_cell (F : Fin k → Finset (Fin n)) (a : Fin k)
    (hF : ∀ b, F b=F a) :
    hierarchyCell F = hierarchyCell (fun _ : Fin 1 => F a) := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨t,ht,hx,hpos⟩
    refine ⟨fun _ => sumFin t,fun _ => scalar_sum_nonnegative t ht,?_,hpos⟩
    rw [hx]
    funext i j
    change normalizedEquidistant n i j+sumFin (fun b => t b*clusterDirection (F b) i j) =
      normalizedEquidistant n i j+(sumFin t*clusterDirection (F a) i j+0)
    rw [add_zero]
    congr 1
    have hh := sumFin_congr (fun b => congrArg (fun A => t b*clusterDirection A i j) (hF b))
    rw [hh]
    calc
      _ = sumFin (fun b => clusterDirection (F a) i j*t b) :=
        sumFin_congr (fun _ => mul_comm _ _)
      _ = _ := by rw [sumFin_mul_left,mul_comm]
  · rintro ⟨t,ht,hx,hpos⟩
    refine ⟨fun b => if b=a then t 0 else 0,?_,?_,hpos⟩
    · intro b
      dsimp only
      by_cases h : b=a
      · rw [if_pos h]; exact ht 0
      · rw [if_neg h]
    · rw [hx]
      funext i j
      have he : (fun b => (if b=a then t 0 else 0)*clusterDirection (F b) i j) =
          fun b => if b=a then t 0*clusterDirection (F a) i j else 0 := by
        funext b
        by_cases h : b=a
        · subst b; rw [if_pos rfl,if_pos rfl]
        · rw [if_neg h,if_neg h,zero_mul]
      change normalizedEquidistant n i j+(t 0*clusterDirection (F a) i j+0) =
        normalizedEquidistant n i j+sumFin _
      rw [he,TreeAffine.sumFin_single,add_zero]



/-- A one-cluster cell is exactly its full segment. -/
theorem singleton_cell_segment (A : Finset (Fin n)) (hA : IsCl A) :
    hierarchyCell (fun _ : Fin 1 => A)=segment A := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨t,ht,hx,hpos⟩
    have he (i j : Fin n) :
        x i j=normalizedEquidistant n i j+t 0*clusterDirection A i j := by
      rw [hx]
      change normalizedEquidistant n i j+(t 0*clusterDirection A i j+0)=_
      rw [add_zero]
    refine ⟨t 0,ht 0,?_,he⟩
    obtain ⟨i,j,hij,hi,hj⟩ := cluster_two_members hA.1
    have hval := he i j
    unfold clusterDirection normalizedCluster normalizedEquidistant clusterVector equidistant at hval
    simp only [if_neg hij,if_pos (show Member i A ∧ Member j A from ⟨hi,hj⟩),zero_sub] at hval
    have hbase := reciprocalNat_inverse (n.choose 2) (Nat.choose_pos (by have := hA.1; have := hA.2; omega))
    have hN : (0 : C) ≤ (n.choose 2 : C) := by
      have hn (m : ℕ) : (0 : C) ≤ m := by
        induction m with
        | zero => rw [Nat.cast_zero]
        | succ m ih => rw [Nat.cast_succ]; exact add_nonneg ih zero_le_one
      exact hn _
    have hh := mul_nonneg hN (hpos i j)
    rw [hval] at hh
    have hid : (n.choose 2 : C)*(reciprocalNat (n.choose 2)+t 0*(-reciprocalNat (n.choose 2)))=1-t 0 := by
      calc
        _ = ((n.choose 2 : C)*reciprocalNat (n.choose 2))*(1-t 0) := by ring
        _ = _ := by rw [hbase,one_mul]
    rw [hid] at hh
    exact sub_nonneg.mp hh
  · rintro ⟨t,ht0,ht1,hx⟩
    refine ⟨fun _ => t,fun _ => ht0,?_,?_⟩
    · funext i j
      rw [hx i j]
      change _=normalizedEquidistant n i j+(t*clusterDirection A i j+0)
      rw [add_zero]
    · intro i j
      rw [hx i j]
      have hn := (normalizedCluster_mem hA).1.2.2.1 i j
      have hf := equidistant_nonnegative (n := n) i j
      have hp := add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hf) (mul_nonneg ht0 hn)
      convert hp using 1 <;> first | rfl | (unfold clusterDirection; ring)

/-- Pairwise collinearity of the actual generating vertices forces a single
cluster, without any ambient dimension calculation. -/
theorem generators_on_line_equal (F : Fin k → Finset (Fin n))
    (hF : ∀ a, IsCl (F a)) (w : Matrix C n)
    (hline : ∀ a, ∃ t : C, ∀ i j,
      normalizedCluster (F a) i j=normalizedEquidistant n i j+t*w i j)
    (a b : Fin k) : F a=F b := by
  rcases cluster_eq_or_ne (F a) (F b) with hab | hab
  · exact hab
  · obtain ⟨t,ht⟩ := hline a
    obtain ⟨u,hu⟩ := hline b
    have he : ∀ i j, u*clusterDirection (F a) i j=t*clusterDirection (F b) i j := by
      intro i j
      unfold clusterDirection
      rw [ht i j,hu i j]
      ring
    have hz := clusterDirections_independent (hF a) (hF b) hab u t he
    apply False.elim
    apply clusterDirection_nonzero (hF a)
    funext i j
    unfold clusterDirection
    rw [ht i j,hz.2,zero_mul,add_zero,sub_self]
    rfl

private theorem sum_mono {m : ℕ} (a b : Fin m → C) (h : ∀ i, a i ≤ b i) :
    sumFin a ≤ sumFin b := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    change a 0+sumFin (fun i : Fin m => a i.succ) ≤ b 0+sumFin (fun i : Fin m => b i.succ)
    exact add_le_add (h 0) (ih _ _ (fun i => h i.succ))

private instance memberDecision (i : Fin n) (A : Finset (Fin n)) :
    Decidable (Member i A) := inferInstanceAs (Decidable (i ∈ A.val))

private theorem list_all_or_counterexample {α : Type*} (p : α → Prop) [DecidablePred p]
    (l : List α) :
    (∀ a, a ∈ l → p a) ∨ ∃ a, a ∈ l ∧ ¬ p a := by
  induction l with
  | nil => exact Or.inl (fun _ h => nomatch h)
  | cons a l ih =>
    by_cases ha : p a
    · rcases ih with h | ⟨b,hb,hp⟩
      · left
        intro b hb
        rcases List.mem_cons.mp hb with he | hb
        · exact he.symm ▸ ha
        · exact h b hb
      · exact Or.inr ⟨b,List.Mem.tail _ hb,hp⟩
    · exact Or.inr ⟨a,List.Mem.head _,ha⟩

private theorem direction_comparison (A : Finset (Fin n)) {i j r s : Fin n}
    (hij : i≠j) (hrs : r≠s)
    (h : (Member r A ∧ Member s A) → (Member i A ∧ Member j A)) :
    clusterDirection A i j ≤ clusterDirection A r s := by
  unfold clusterDirection normalizedCluster normalizedEquidistant clusterVector equidistant
  simp only [if_neg hij,if_neg hrs]
  apply sub_le_sub_right
  by_cases h1 : Member i A ∧ Member j A
  · rw [if_pos h1]
    by_cases h2 : Member r A ∧ Member s A
    · rw [if_pos h2]
    · rw [if_neg h2]
      exact reciprocalNat_nonnegative _
  · have h2 : ¬ (Member r A ∧ Member s A) := fun h2 => h1 (h h2)
    rw [if_neg h1,if_neg h2]

private theorem compatible_pattern {A B : Finset (Fin n)} {i j r : Fin n}
    (hAB : Compat A B) (hi : Member i B) (hr : Member r B) (hj : ¬ Member j B)
    (hjr : Member j A ∧ Member r A) : Member i A ∧ Member j A := by
  rcases hAB with hdis | hinc | hinc
  · exact (hdis r hjr.2 hr).elim
  · exact (hj (hinc j hjr.1)).elim
  · exact ⟨hinc i hi,hjr.1⟩

/-- Laminar nonnegative cluster coefficients satisfy the actual strong triangle
inequalities. This theorem verifies that the constructed full cells lie in
native ultrametric space. -/
theorem hierarchyCell_isUltrametric (F : Fin k → Finset (Fin n)) (hF : IsHierarchy F)
    {x : Matrix C n} (hx : x ∈ hierarchyCell F) : IsUltrametric x := by
  obtain ⟨t,ht,rfl,hpos⟩ := hx
  have hdiag (A : Finset (Fin n)) (i : Fin n) : clusterDirection A i i=0 := by
    unfold clusterDirection normalizedCluster normalizedEquidistant clusterVector equidistant
    simp only [ite_true,sub_self]
  have hsym (A : Finset (Fin n)) (ha : IsCl A) (i j : Fin n) :
      clusterDirection A i j=clusterDirection A j i := by
    unfold clusterDirection
    rw [(normalizedCluster_mem ha).1.2.1 i j]
    have he : normalizedEquidistant n i j=normalizedEquidistant n j i := by
      unfold normalizedEquidistant equidistant
      by_cases h : i=j
      · subst j; rfl
      · rw [if_neg h,if_neg (Ne.symm h)]
    rw [he]
  refine ⟨?_,?_,hpos,?_⟩
  · intro i
    unfold cellPoint normalizedEquidistant equidistant
    rw [if_pos rfl]
    have hh := sumFin_congr (fun a => (by rw [hdiag (F a) i,mul_zero] : t a*clusterDirection (F a) i i=0))
    rw [hh,sumFin_zero,add_zero]
  · intro i j
    unfold cellPoint
    have he : normalizedEquidistant n i j=normalizedEquidistant n j i := by
      unfold normalizedEquidistant equidistant
      by_cases h : i=j
      · subst j; rfl
      · rw [if_neg h,if_neg (Ne.symm h)]
    rw [he]
    congr 1
    exact sumFin_congr (fun a => congrArg (fun z => t a*z) (hsym (F a) (hF.1 a) i j))
  · intro i j r
    by_cases hij : i=j
    · subst j
      left
      have hd : cellPoint F t i i=0 := by
        unfold cellPoint normalizedEquidistant equidistant
        rw [if_pos rfl]
        rw [sumFin_congr (fun a => (by rw [hdiag (F a) i,mul_zero] : t a*clusterDirection (F a) i i=0)),sumFin_zero,add_zero]
      rw [hd]
      exact hpos i r
    by_cases hir : i=r
    · subst r
      right
      have he : cellPoint F t i j=cellPoint F t j i := by
        unfold cellPoint
        have ht0 : normalizedEquidistant n i j=normalizedEquidistant n j i := by
          unfold normalizedEquidistant equidistant
          rw [if_neg hij,if_neg (Ne.symm hij)]
        rw [ht0]
        congr 1
        exact sumFin_congr (fun a => congrArg (fun z => t a*z) (hsym (F a) (hF.1 a) i j))
      exact he.le
    by_cases hjr : j=r
    · subst r
      left
      exact le_rfl
    have hcompare {a b c d : Fin n} (hab : a≠b) (hcd : c≠d)
        (h : ∀ q, clusterDirection (F q) a b ≤ clusterDirection (F q) c d) :
        cellPoint F t a b ≤ cellPoint F t c d := by
      unfold cellPoint normalizedEquidistant equidistant
      rw [if_neg hab,if_neg hcd]
      apply add_le_add_right
      exact sum_mono _ _ (fun q => mul_le_mul_of_nonneg_left (h q) (ht q))
    rcases list_all_or_counterexample
        (fun a : Fin k => (Member i (F a) ∧ Member r (F a)) → Member j (F a)) (List.finRange k) with hall | hbad
    · left
      apply hcompare hij hir
      intro a
      exact direction_comparison (F a) hij hir (fun h => ⟨h.1,hall a (List.mem_finRange a) h⟩)
    · obtain ⟨b,_,hb⟩ := hbad
      have hbi : Member i (F b) := by
        by_cases hi : Member i (F b)
        · exact hi
        · exact (hb (fun h => (hi h.1).elim)).elim
      have hbr : Member r (F b) := by
        by_cases hr : Member r (F b)
        · exact hr
        · exact (hb (fun h => (hr h.2).elim)).elim
      have hbj : ¬ Member j (F b) := fun hj => hb (fun _ => hj)
      right
      apply hcompare hij hjr
      intro a
      exact direction_comparison (F a) hij hjr
        (compatible_pattern (hF.2 a b) hbi hbr hbj)

end PhiMeans.ChoiceFree.TreeHierarchyCells
