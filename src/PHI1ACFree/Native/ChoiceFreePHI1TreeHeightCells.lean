module

public import PHI1ACFree.Native.ChoiceFreePHI1TreeHierarchyCells
@[expose] public section

/-! # Exact root-level and cluster-drop coordinates for hierarchy cells

This module identifies the full normalized cluster-direction cell with the
nonnegative root-level-minus-drops model. No sum bound on the direction
coefficients is introduced. In particular balanced cells retain their full
quadrilateral geometry. The equivalence is algebraic and does not require the
clusters to be laminar; laminarity enters their interpretation as tree heights.
-/

namespace PhiMeans.ChoiceFree.TreeHeightCells

open TreeClusters TreeAffine TreeClusterGeometry TreeHierarchyCells

variable {n k : ℕ}

private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing

private instance memberDecision (i : Fin n) (A : Finset (Fin n)) :
    Decidable (Member i A) := inferInstanceAs (Decidable (i ∈ A.val))

private theorem sum_sub {m : ℕ} (a b : Fin m → C) :
    sumFin (fun i => a i-b i)=sumFin a-sumFin b := by
  induction m with
  | zero => exact (sub_self 0).symm
  | succ m ih =>
    change (a 0-b 0)+sumFin (fun i : Fin m => a i.succ-b i.succ)=
      (a 0+sumFin (fun i : Fin m => a i.succ))-
      (b 0+sumFin (fun i : Fin m => b i.succ))
    rw [ih]
    abel

private theorem natCast_nonnegative (m : ℕ) : (0 : C) ≤ m := by
  induction m with
  | zero => rw [Nat.cast_zero]
  | succ m ih => rw [Nat.cast_succ]; exact add_nonneg ih zero_le_one

private theorem choose_two_strict {a b : ℕ} (ha : 1 ≤ a) (hab : a<b) :
    a.choose 2 < b.choose 2 := by
  induction b with
  | zero => omega
  | succ b ih =>
    have he : (b+1).choose 2=b+b.choose 2 := by
      rw [show (2 : ℕ)=1+1 from rfl,Nat.choose_succ_succ',Nat.choose_one_right]
    rw [he]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h | h
    · have h' := ih h
      omega
    · subst a
      omega

/-- Positive unordered-pair gap for a proper cluster. -/
theorem clusterGap_positive {A : Finset (Fin n)} (hA : IsCl A) :
    0 < n.choose 2-A.card.choose 2 :=
  Nat.sub_pos_of_lt (choose_two_strict (by have := hA.1; omega) hA.2)

theorem clusterGap_cast {A : Finset (Fin n)} (hA : IsCl A) :
    ((n.choose 2-A.card.choose 2 : ℕ) : C)=
      (n.choose 2 : C)-(A.card.choose 2 : C) := by
  have h := choose_two_strict (by have := hA.1; omega) hA.2
  have he : (A.card.choose 2 : C)+((n.choose 2-A.card.choose 2 : ℕ) : C)=
      (n.choose 2 : C) := by
    rw [← Nat.cast_add,Nat.add_sub_of_le h.le]
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans he)

theorem clusterGap_inverse {A : Finset (Fin n)} (hA : IsCl A) :
    ((n.choose 2 : C)-(A.card.choose 2 : C))*
      reciprocalNat (n.choose 2-A.card.choose 2)=1 := by
  rw [← clusterGap_cast hA]
  exact reciprocalNat_inverse _ (clusterGap_positive hA)

/-- Root-level minus all cluster drops containing a given pair. -/
def dropPoint (F : Fin k → Finset (Fin n)) (H : C) (w : Fin k → C) : Matrix C n :=
  fun i j => if i=j then 0 else
    H-sumFin (fun a => if Member i (F a) ∧ Member j (F a) then w a else 0)

/-- Each coefficient along a normalized cluster direction is its drop times
the corresponding unordered-pair gap. -/
def directionCoefficients (F : Fin k → Finset (Fin n)) (w : Fin k → C) : Fin k → C :=
  fun a => ((n.choose 2-(F a).card.choose 2 : ℕ) : C)*w a

/-- Actual drops recovered from normalized direction coefficients. -/
def clusterDrops (F : Fin k → Finset (Fin n)) (t : Fin k → C) : Fin k → C :=
  fun a => t a*reciprocalNat (n.choose 2-(F a).card.choose 2)

/-- The root level in the displayed normalized coordinates. -/
def rootLevel (F : Fin k → Finset (Fin n)) (t : Fin k → C) : C :=
  reciprocalNat (n.choose 2)+sumFin (fun a =>
    t a*(reciprocalNat (n.choose 2-(F a).card.choose 2)-reciprocalNat (n.choose 2)))

/-- The literal matrix formula relating both coordinate systems. -/
theorem cellPoint_eq_dropPoint (F : Fin k → Finset (Fin n)) (t : Fin k → C) :
    cellPoint F t=dropPoint F (rootLevel F t) (clusterDrops F t) := by
  funext i j
  by_cases hij : i=j
  · subst j
    unfold cellPoint dropPoint normalizedEquidistant equidistant
    rw [if_pos rfl]
    have he : (fun a => t a*clusterDirection (F a) i i)=fun _ => (0 : C) := by
      funext a
      unfold clusterDirection normalizedCluster clusterVector normalizedEquidistant equidistant
      simp only [if_pos rfl,ite_true,sub_self,mul_zero]
    rw [he,sumFin_zero,add_zero,if_pos rfl]
  · have he (a : Fin k) : t a*clusterDirection (F a) i j=
        t a*(reciprocalNat (n.choose 2-(F a).card.choose 2)-reciprocalNat (n.choose 2))-
        (if Member i (F a) ∧ Member j (F a) then clusterDrops F t a else 0) := by
      unfold clusterDirection normalizedCluster clusterVector normalizedEquidistant equidistant clusterDrops
      simp only [if_neg hij]
      by_cases h : Member i (F a) ∧ Member j (F a)
      · simp only [if_pos h]
        ring
      · simp only [if_neg h]
        ring
    unfold cellPoint dropPoint normalizedEquidistant equidistant rootLevel
    simp only [if_neg hij]
    rw [sumFin_congr he,sum_sub]
    ring

/-- The root level satisfies the exact projective normalization equation. -/
theorem rootLevel_normalization (F : Fin k → Finset (Fin n)) (hn : 2 ≤ n)
    (hF : ∀ a, IsCl (F a)) (t : Fin k → C) :
    (n.choose 2 : C)*rootLevel F t =
      1+sumFin (fun a => ((F a).card.choose 2 : C)*clusterDrops F t a) := by
  have hz := reciprocalNat_inverse (n.choose 2) (Nat.choose_pos hn)
  have hs : (n.choose 2 : C)*sumFin (fun a =>
        t a*(reciprocalNat (n.choose 2-(F a).card.choose 2)-reciprocalNat (n.choose 2)))=
      sumFin (fun a => ((F a).card.choose 2 : C)*clusterDrops F t a) := by
    rw [← sumFin_mul_left]
    apply sumFin_congr
    intro a
    have hg := clusterGap_inverse (hF a)
    have hgap : (n.choose 2 : C)*reciprocalNat (n.choose 2-(F a).card.choose 2)-1=
        ((F a).card.choose 2 : C)*reciprocalNat (n.choose 2-(F a).card.choose 2) := by
      calc
        _ = (n.choose 2 : C)*reciprocalNat (n.choose 2-(F a).card.choose 2)-
          (((n.choose 2 : C)-((F a).card.choose 2 : C))*
            reciprocalNat (n.choose 2-(F a).card.choose 2)) := by rw [hg]
        _ = _ := by ring
    calc
      _ = t a*((n.choose 2 : C)*reciprocalNat (n.choose 2-(F a).card.choose 2)-
          (n.choose 2 : C)*reciprocalNat (n.choose 2)) := by ring
      _ = _ := by rw [hz,hgap]; unfold clusterDrops; ring
  rw [rootLevel,mul_add,hz,hs]

theorem clusterDrops_directionCoefficients (F : Fin k → Finset (Fin n))
    (hF : ∀ a, IsCl (F a)) (w : Fin k → C) :
    clusterDrops F (directionCoefficients F w)=w := by
  funext a
  change (((n.choose 2-(F a).card.choose 2 : ℕ) : C)*w a)*
    reciprocalNat (n.choose 2-(F a).card.choose 2)=w a
  calc
    _ = (((n.choose 2-(F a).card.choose 2 : ℕ) : C)*
      reciprocalNat (n.choose 2-(F a).card.choose 2))*w a := by ring
    _ = _ := by rw [reciprocalNat_inverse _ (clusterGap_positive (hF a)),one_mul]

theorem rootLevel_directionCoefficients (F : Fin k → Finset (Fin n)) (hn : 2 ≤ n)
    (hF : ∀ a, IsCl (F a)) (H : C) (w : Fin k → C)
    (hNorm : (n.choose 2 : C)*H=1+sumFin (fun a => ((F a).card.choose 2 : C)*w a)) :
    rootLevel F (directionCoefficients F w)=H := by
  have h := rootLevel_normalization F hn hF (directionCoefficients F w)
  rw [clusterDrops_directionCoefficients F hF w] at h
  have he := h.trans hNorm.symm
  have hz := reciprocalNat_inverse (n.choose 2) (Nat.choose_pos hn)
  have hleft : reciprocalNat (n.choose 2)*(n.choose 2 : C)=1 := (mul_comm _ _).trans hz
  have hc := congrArg (fun z : C => reciprocalNat (n.choose 2)*z) he
  simpa only [← mul_assoc,hleft,one_mul] using hc

/-- The full normalized, coordinatewise nonnegative cluster-drop model. -/
def normalizedDropCell (F : Fin k → Finset (Fin n)) : Set (Matrix C n) :=
  {x | ∃ H : C, ∃ w : Fin k → C, (∀ a, 0 ≤ w a) ∧
    (n.choose 2 : C)*H=1+sumFin (fun a => ((F a).card.choose 2 : C)*w a) ∧
    x=dropPoint F H w ∧ ∀ i j, 0 ≤ x i j}

/-- Exact equality of the complete direction cell with the normalized drop
coordinates. No simplex or coefficient-sum restriction is substituted. -/
theorem hierarchyCell_eq_normalizedDropCell (F : Fin k → Finset (Fin n))
    (hn : 2 ≤ n) (hF : ∀ a, IsCl (F a)) :
    hierarchyCell F=normalizedDropCell F := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨t,ht,hx,hpos⟩
    exact ⟨rootLevel F t,clusterDrops F t,
      fun a => mul_nonneg (ht a) (reciprocalNat_nonnegative _),
      rootLevel_normalization F hn hF t,hx.trans (cellPoint_eq_dropPoint F t),hpos⟩
  · rintro ⟨H,w,hw,hNorm,hx,hpos⟩
    refine ⟨directionCoefficients F w,
      fun a => mul_nonneg (natCast_nonnegative _) (hw a),?_,hpos⟩
    have he := cellPoint_eq_dropPoint F (directionCoefficients F w)
    rw [rootLevel_directionCoefficients F hn hF H w hNorm,
      clusterDrops_directionCoefficients F hF w] at he
    exact hx.trans he.symm

private theorem sum_swap {m l : ℕ} (f : Fin m → Fin l → C) :
    sumFin (fun i => sumFin (f i))=sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero => exact (sumFin_zero l).symm
  | succ m ih =>
    change sumFin (f 0)+sumFin (fun i : Fin m => sumFin (f i.succ))=
      sumFin (fun j => f 0 j+sumFin (fun i : Fin m => f i.succ j))
    rw [sumFin_add,ih]

private theorem matrixSum_sub (x y : Matrix C n) :
    matrixSum (fun i j => x i j-y i j)=matrixSum x-matrixSum y := by
  unfold matrixSum
  rw [sumFin_congr (fun i => sum_sub (x i) (y i)),sum_sub]

private theorem matrixSum_weighted (M : Fin k → Matrix C n) (w : Fin k → C) :
    matrixSum (fun i j => sumFin (fun a => w a*M a i j))=
      sumFin (fun a => w a*matrixSum (M a)) := by
  unfold matrixSum
  rw [sumFin_congr (fun i => sum_swap (fun j a => w a*M a i j)),sum_swap]
  apply sumFin_congr
  intro a
  rw [sumFin_congr (fun i => sumFin_mul_left (w a) (M a i)),sumFin_mul_left]

/-- The literal ordered-pair coordinate sum of the root-minus-drops matrix. -/
theorem matrixSum_dropPoint (F : Fin k → Finset (Fin n)) (H : C) (w : Fin k → C) :
    matrixSum (dropPoint F H w)=
      2*((n.choose 2 : C)*H-sumFin (fun a => ((F a).card.choose 2 : C)*w a)) := by
  let M : Fin k → Matrix C n := fun a i j =>
    if i=j then 0 else if Member i (F a) ∧ Member j (F a) then 1 else 0
  have he : dropPoint F H w=fun i j => equidistant H i j-
      sumFin (fun a => w a*M a i j) := by
    funext i j
    unfold dropPoint equidistant
    by_cases hij : i=j
    · subst j
      have hh : (fun a => w a*M a i i)=fun _ => (0 : C) := by
        funext a
        dsimp only [M]
        rw [if_pos rfl,mul_zero]
      rw [if_pos rfl,if_pos rfl,hh,sumFin_zero,sub_self]
    · simp only [if_neg hij]
      congr 1
      apply sumFin_congr
      intro a
      dsimp only [M]
      rw [if_neg hij]
      by_cases h : Member i (F a) ∧ Member j (F a)
      · rw [if_pos h,if_pos h,mul_one]
      · rw [if_neg h,if_neg h,mul_zero]
  rw [he,matrixSum_sub,matrixSum_equidistant,matrixSum_weighted]
  have hM (a : Fin k) : matrixSum (M a)=2*((F a).card.choose 2 : C) := by
    rw [show matrixSum (M a)=orderedCount (F a).card from sum_inside_ordered (F a),
      orderedCount_choose]
  rw [sumFin_congr (fun a => congrArg (fun z => w a*z) (hM a)),orderedCount_choose]
  rw [sumFin_congr (fun a => show w a*(2*((F a).card.choose 2 : C))=
      2*(((F a).card.choose 2 : C)*w a) by ring),sumFin_mul_left]
  ring

/-- The displayed scalar normalization is exactly the actual projective slice. -/
theorem dropPoint_projectiveSlice_iff (F : Fin k → Finset (Fin n)) (H : C) (w : Fin k → C) :
    dropPoint F H w ∈ projectiveSlice n ↔
      (n.choose 2 : C)*H=1+sumFin (fun a => ((F a).card.choose 2 : C)*w a) := by
  change matrixSum (dropPoint F H w)=2 ↔ _
  rw [matrixSum_dropPoint]
  constructor
  · intro h
    have hh := congrArg (fun z : C => reciprocalNat 2*z) h
    have hz : reciprocalNat 2*(2 : C)=1 :=
      (mul_comm _ _).trans (reciprocalNat_inverse 2 (by omega))
    rw [← mul_assoc,hz,one_mul] at hh
    calc
      _ = ((n.choose 2 : C)*H-sumFin (fun a => ((F a).card.choose 2 : C)*w a))+
        sumFin (fun a => ((F a).card.choose 2 : C)*w a) := by ring
      _ = _ := by rw [hh]
  · intro h
    rw [h]
    ring

private instance includedDecision (A B : Finset (Fin n)) :
    Decidable (Included A B) :=
  inferInstanceAs (Decidable (∀ i : Fin n, Member i A → Member i B))

private theorem sum_mono {m : ℕ} (a b : Fin m → C) (h : ∀ i, a i ≤ b i) :
    sumFin a ≤ sumFin b := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    change a 0+sumFin (fun i : Fin m => a i.succ) ≤ b 0+sumFin (fun i : Fin m => b i.succ)
    exact add_le_add (h 0) (ih _ _ (fun i => h i.succ))

/-- The height of an actual cluster is the root level less the drops along
its ancestor chain. The formula is independent of any selected parent or LCA. -/
def ancestorHeight (F : Fin k → Finset (Fin n)) (H : C) (w : Fin k → C)
    (A : Finset (Fin n)) : C :=
  H-sumFin (fun a => if Included A (F a) then w a else 0)

/-- Nonnegative drops produce inclusion-monotone cophenetic heights. -/
theorem ancestorHeight_mono (F : Fin k → Finset (Fin n)) (H : C) (w : Fin k → C)
    (hw : ∀ a, 0 ≤ w a) {A B : Finset (Fin n)} (hAB : Included A B) :
    ancestorHeight F H w A ≤ ancestorHeight F H w B := by
  apply sub_le_sub_left
  apply sum_mono
  intro a
  by_cases hb : Included B (F a)
  · have ha : Included A (F a) := fun i hi => hb i (hAB i hi)
    rw [if_pos hb,if_pos ha]
  · rw [if_neg hb]
    by_cases ha : Included A (F a)
    · rw [if_pos ha]; exact hw a
    · rw [if_neg ha]

/-- A relational least common ancestor, including the root cluster. -/
def IsPairLCA (F : Fin k → Finset (Fin n)) (A : Finset (Fin n))
    (i j : Fin n) : Prop :=
  (A=finUniverse n ∨ ∃ a, A=F a) ∧ Member i A ∧ Member j A ∧
    ∀ a, Member i (F a) → Member j (F a) → Included A (F a)

/-- The actual matrix entry equals the height of every relational LCA. -/
theorem dropPoint_eq_lcaHeight (F : Fin k → Finset (Fin n)) (H : C) (w : Fin k → C)
    {i j : Fin n} (hij : i≠j) {A : Finset (Fin n)} (hA : IsPairLCA F A i j) :
    dropPoint F H w i j=ancestorHeight F H w A := by
  unfold dropPoint ancestorHeight
  rw [if_neg hij]
  congr 1
  apply sumFin_congr
  intro a
  by_cases h : Member i (F a) ∧ Member j (F a)
  · rw [if_pos h,if_pos (hA.2.2.2 a h.1 h.2)]
  · have hn : ¬ Included A (F a) := fun hh => h ⟨hh i hA.2.1,hh j hA.2.2.1⟩
    rw [if_neg h,if_neg hn]

/-- Every cluster of at least two leaves receives a nonnegative height
whenever the actual matrix coordinates are nonnegative. -/
theorem ancestorHeight_nonnegative (F : Fin k → Finset (Fin n)) (H : C) (w : Fin k → C)
    (hw : ∀ a, 0 ≤ w a) (hpos : ∀ i j, 0 ≤ dropPoint F H w i j)
    (A : Finset (Fin n)) (hA : 2 ≤ A.card) :
    0 ≤ ancestorHeight F H w A := by
  obtain ⟨i,j,hij,hi,hj⟩ := cluster_two_members hA
  have hentry : dropPoint F H w i j ≤ ancestorHeight F H w A := by
    unfold dropPoint ancestorHeight
    rw [if_neg hij]
    apply sub_le_sub_left
    apply sum_mono
    intro a
    by_cases ha : Included A (F a)
    · rw [if_pos ha,if_pos (show Member i (F a) ∧ Member j (F a) from ⟨ha i hi,ha j hj⟩)]
    · rw [if_neg ha]
      by_cases h : Member i (F a) ∧ Member j (F a)
      · rw [if_pos h]; exact hw a
      · rw [if_neg h]
  exact le_trans (hpos i j) hentry

private theorem list_chain_minimum {α : Type*} (P : α → Prop) [DecidablePred P]
    (R : α → α → Prop) (hrefl : ∀ a, R a a)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    (htotal : ∀ a b, P a → P b → R a b ∨ R b a) (l : List α) :
    (∀ a, a ∈ l → ¬P a) ∨ ∃ a, a ∈ l ∧ P a ∧ ∀ b, b ∈ l → P b → R a b := by
  induction l with
  | nil => exact Or.inl (fun _ h => nomatch h)
  | cons a l ih =>
    by_cases ha : P a
    · rcases ih with hnone | ⟨b,hb,hPb,hmin⟩
      · right
        refine ⟨a,List.mem_cons_self,ha,?_⟩
        intro c hc hPc
        rcases List.mem_cons.mp hc with he | hc
        · subst c; exact hrefl a
        · exact (hnone c hc hPc).elim
      · rcases htotal a b ha hPb with hab | hba
        · right
          refine ⟨a,List.mem_cons_self,ha,?_⟩
          intro c hc hPc
          rcases List.mem_cons.mp hc with he | hc
          · subst c; exact hrefl a
          · exact htrans a b c hab (hmin c hc hPc)
        · right
          refine ⟨b,List.mem_cons_of_mem a hb,hPb,?_⟩
          intro c hc hPc
          rcases List.mem_cons.mp hc with he | hc
          · subst c; exact hba
          · exact hmin c hc hPc
    · rcases ih with hnone | ⟨b,hb,hPb,hmin⟩
      · left
        intro c hc hPc
        rcases List.mem_cons.mp hc with he | hc
        · subst c; exact ha hPc
        · exact hnone c hc hPc
      · right
        refine ⟨b,List.mem_cons_of_mem a hb,hPb,?_⟩
        intro c hc hPc
        rcases List.mem_cons.mp hc with he | hc
        · subst c; exact (ha hPc).elim
        · exact hmin c hc hPc

/-- Every pair in a finite laminar hierarchy has an actual relational LCA.
The finite minimum is eliminated only in Prop; no family of nodes is selected. -/
theorem exists_pairLCA (F : Fin k → Finset (Fin n))
    (hF : ∀ a b, Compat (F a) (F b)) (i j : Fin n) :
    ∃ A : Finset (Fin n), IsPairLCA F A i j := by
  have htotal (a b : Fin k) (ha : Member i (F a) ∧ Member j (F a))
      (hb : Member i (F b) ∧ Member j (F b)) : Included (F a) (F b) ∨ Included (F b) (F a) := by
    rcases hF a b with hd | hab | hba
    · exact (hd i ha.1 hb.1).elim
    · exact Or.inl hab
    · exact Or.inr hba
  rcases list_chain_minimum
    (fun a => Member i (F a) ∧ Member j (F a))
    (fun a b => Included (F a) (F b))
    (fun _ _ h => h) (fun _ _ _ hab hbc u hu => hbc u (hab u hu))
    htotal (List.finRange k) with hn | ⟨a,_,hi,hmin⟩
  · refine ⟨finUniverse n,Or.inl rfl,List.mem_finRange i,List.mem_finRange j,?_⟩
    intro a hai haj
    exact (hn a (List.mem_finRange a) ⟨hai,haj⟩).elim
  · exact ⟨F a,Or.inr ⟨a,rfl⟩,hi.1,hi.2,
      fun b hbi hbj => hmin b (List.mem_finRange b) ⟨hbi,hbj⟩⟩

/-- All inclusion-monotone, nonnegative cophenetic heights on the given
hierarchy, read by relational LCAs. Singletons have implicit height zero. -/
def HasMonotoneLCAHeights (F : Fin k → Finset (Fin n)) (x : Matrix C n) : Prop :=
  ∃ H : C, ∃ h : Fin k → C, 0 ≤ H ∧ (∀ a, 0 ≤ h a) ∧ (∀ a, h a ≤ H) ∧
    (∀ a b, Included (F a) (F b) → h a ≤ h b) ∧
    (∀ i, x i i=0) ∧
    (∀ i j, i≠j → IsPairLCA F (finUniverse n) i j → x i j=H) ∧
    (∀ a i j, i≠j → IsPairLCA F (F a) i j → x i j=h a)

/-- The literal projective cell described by monotone LCA heights. -/
def lcaHeightCell (F : Fin k → Finset (Fin n)) : Set (Matrix C n) :=
  {x | x ∈ projectiveSlice n ∧ HasMonotoneLCAHeights F x}

private theorem sum_nonnegative {m : ℕ} (a : Fin m → C) (h : ∀ i, 0 ≤ a i) :
    0 ≤ sumFin a := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact add_nonneg (h 0) (ih _ (fun i => h i.succ))

theorem ancestorHeight_root (F : Fin k → Finset (Fin n)) (hF : ∀ a, IsCl (F a))
    (H : C) (w : Fin k → C) : ancestorHeight F H w (finUniverse n)=H := by
  unfold ancestorHeight
  have he : (fun a => if Included (finUniverse n) (F a) then w a else 0)=fun _ => (0 : C) := by
    funext a
    obtain ⟨i,hi⟩ := cluster_outside (hF a).2
    exact if_neg (fun h => hi (h i (List.mem_finRange i)))
  rw [he,sumFin_zero,sub_zero]

/-- Every actual full direction cell has the manuscript's monotone LCA-height
description. The reverse implication is a separate finite-parent obligation. -/
theorem hierarchyCell_subset_lcaHeightCell (F : Fin k → Finset (Fin n)) (hn : 2 ≤ n)
    (hF : IsHierarchy F) : hierarchyCell F ⊆ lcaHeightCell F := by
  intro x hx
  rw [hierarchyCell_eq_normalizedDropCell F hn hF.1] at hx
  obtain ⟨H,w,hw,hNorm,rfl,hpos⟩ := hx
  refine ⟨(dropPoint_projectiveSlice_iff F H w).mpr hNorm,
    H,fun a => ancestorHeight F H w (F a),?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← ancestorHeight_root F hF.1 H w]
    exact ancestorHeight_nonnegative F H w hw hpos (finUniverse n)
      (show 2 ≤ (finUniverse n).card by simpa only [show (finUniverse n).card=n from List.length_finRange] using hn)
  · intro a
    exact ancestorHeight_nonnegative F H w hw hpos (F a) (hF.1 a).1
  · intro a
    apply sub_le_self
    apply sum_nonnegative
    intro b
    by_cases h : Included (F a) (F b)
    · rw [if_pos h]; exact hw b
    · rw [if_neg h]
  · intro a b hab
    exact ancestorHeight_mono F H w hw hab
  · intro i
    exact if_pos rfl
  · intro i j hij hLCA
    exact (dropPoint_eq_lcaHeight F H w hij hLCA).trans (ancestorHeight_root F hF.1 H w)
  · intro a i j hij hLCA
    exact dropPoint_eq_lcaHeight F H w hij hLCA

end PhiMeans.ChoiceFree.TreeHeightCells
