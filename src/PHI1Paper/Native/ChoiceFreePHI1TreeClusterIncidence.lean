module

public import PHI1ACFree.Native.ChoiceFreePHI1TreeMatrixBridge
@[expose] public section

/-! # Co-singleton incidence from actual Euclidean distances

A co-singleton cluster vector is a star matrix. Its scalar product with any
cluster vector is twice the corresponding row sum. The two possible row sums
distinguish whether the omitted leaf belongs to the cluster. Consequently
equal cardinalities and preserved squared distances force the actual leaf
incidence relation; no incidence oracle is assumed.
-/

namespace PhiMeans.ChoiceFree.TreeClusterGeometry

open TreeClusters TreeAffine TreeLeafAction

variable {n : ℕ}

private instance memberDecision (i : Fin n) (A : Finset (Fin n)) :
    Decidable (Member i A) := inferInstanceAs (Decidable (i ∈ A.val))

private theorem member_coSingleton_iff (i j : Fin n) :
    Member j (coSingleton i) ↔ j ≠ i := by
  constructor
  · intro h
    exact ((Multiset.mem_filter (p := fun x : Fin n => x ≠ i)
      (a := j) (s := (finUniverse n).val)).mp h).2
  · intro h
    change j ∈ (finUniverse n).val.filter (fun x => x ≠ i)
    exact Multiset.mem_filter.mpr ⟨List.mem_finRange j,h⟩

section Algebra
variable {K : Type*} [CommRing K]

private theorem sum_const (m : ℕ) (a : K) :
    sumFin (fun _ : Fin m => a) = (m : K)*a := by
  induction m with
  | zero => rw [Nat.cast_zero]; exact (zero_mul a).symm
  | succ m ih =>
    change a+sumFin (fun _ : Fin m => a)=(↑(m+1) : K)*a
    rw [ih,Nat.cast_succ]
    ring

private theorem sum_sub {m : ℕ} (a b : Fin m → K) :
    sumFin (fun i => a i-b i) = sumFin a-sumFin b := by
  induction m with
  | zero => exact (sub_self 0).symm
  | succ m ih =>
    change (a 0-b 0)+sumFin (fun i : Fin m => a i.succ-b i.succ) =
      (a 0+sumFin (fun i : Fin m => a i.succ))-
      (b 0+sumFin (fun i : Fin m => b i.succ))
    rw [ih]
    ring

private theorem matrixSum_add (x y : Matrix K n) :
    matrixSum (fun i j => x i j+y i j)=matrixSum x+matrixSum y := by
  unfold matrixSum
  rw [sumFin_congr (fun _ => sumFin_add _ _),sumFin_add]

private theorem matrixSum_sub (x y : Matrix K n) :
    matrixSum (fun i j => x i j-y i j)=matrixSum x-matrixSum y := by
  unfold matrixSum
  rw [sumFin_congr (fun _ => sum_sub _ _),sum_sub]

private theorem matrixSum_scale (c : K) (x : Matrix K n) :
    matrixSum (fun i j => c*x i j)=c*matrixSum x := by
  unfold matrixSum
  rw [sumFin_congr (fun _ => sumFin_mul_left _ _),sumFin_mul_left]

theorem matrixSquaredDistance_dot (x y : Matrix K n) :
    matrixSquaredDistance x y=matrixDot x x+matrixDot y y-2*matrixDot x y := by
  have he (i j : Fin n) : (x i j-y i j)^2=
      (x i j*x i j+y i j*y i j)-2*(x i j*y i j) := by ring
  unfold matrixSquaredDistance
  rw [sumFin_congr (fun i => sumFin_congr (he i))]
  change matrixSum (fun i j => (x i j*x i j+y i j*y i j)-2*(x i j*y i j))=_
  rw [matrixSum_sub,matrixSum_add,matrixSum_scale]
  rfl

theorem clusterVector_symmetric (A : Finset (Fin n)) (a : K) (i j : Fin n) :
    clusterVector A a i j=clusterVector A a j i := by
  unfold clusterVector
  by_cases h : i=j
  · subst j; rfl
  · rw [if_neg h,if_neg (Ne.symm h)]
    by_cases hm : Member i A ∧ Member j A
    · rw [if_pos hm,if_pos ⟨hm.2,hm.1⟩]
    · rw [if_neg hm,if_neg (fun ht => hm ⟨ht.2,ht.1⟩)]

theorem clusterVector_dot_self (A : Finset (Fin n)) (a : K) :
    matrixDot (clusterVector A a) (clusterVector A a)=
      (orderedCount (K := K) n-orderedCount (K := K) A.card)*a^2 := by
  have he (i j : Fin n) : clusterVector A a i j*clusterVector A a i j=
      clusterVector A (a^2) i j := by
    unfold clusterVector
    by_cases h : i=j
    · rw [if_pos h,if_pos h,zero_mul]
    · rw [if_neg h,if_neg h]
      by_cases hm : Member i A ∧ Member j A
      · rw [if_pos hm,if_pos hm,zero_mul]
      · rw [if_neg hm,if_neg hm,pow_two]
  unfold matrixDot
  rw [sumFin_congr (fun i => sumFin_congr (he i))]
  exact matrixSum_clusterVector A (a^2)

/-- A co-singleton cluster is the star at its omitted leaf. -/
theorem clusterVector_coSingleton (i : Fin n) (c : K) (u v : Fin n) :
    clusterVector (coSingleton i) c u v=
      if u=v then 0 else if u=i ∨ v=i then c else 0 := by
  unfold clusterVector
  by_cases huv : u=v
  · rw [if_pos huv,if_pos huv]
  · rw [if_neg huv,if_neg huv]
    by_cases hu : u=i
    · subst u
      rw [if_neg (fun hm => (member_coSingleton_iff i i).mp hm.1 rfl),
        if_pos (Or.inl rfl)]
    · by_cases hv : v=i
      · subst v
        rw [if_neg (fun hm => (member_coSingleton_iff i i).mp hm.2 rfl),
          if_pos (Or.inr rfl)]
      · rw [if_pos ⟨(member_coSingleton_iff i u).mpr hu,
          (member_coSingleton_iff i v).mpr hv⟩,
          if_neg (fun h => h.elim hu hv)]

/-- Dotting with a star reads its row and column. -/
theorem matrixDot_coSingleton (x : Matrix K n) (hx : ∀ i, x i i=0)
    (i : Fin n) (c : K) :
    matrixDot x (clusterVector (coSingleton i) c)=
      c*(sumFin (x i)+sumFin (fun u => x u i)) := by
  have he (u v : Fin n) : x u v*clusterVector (coSingleton i) c u v=
      c*((if u=i then x i v else 0)+(if v=i then x u i else 0)) := by
    rw [clusterVector_coSingleton]
    by_cases huv : u=v
    · subst v
      rw [if_pos rfl,mul_zero]
      by_cases hu : u=i
      · subst u
        rw [if_pos rfl,hx i,add_zero,mul_zero]
      · rw [if_neg hu,if_neg hu,add_zero,mul_zero]
    · rw [if_neg huv]
      by_cases hu : u=i
      · subst u
        rw [if_pos (Or.inl rfl),if_pos rfl,if_neg (Ne.symm huv),add_zero,mul_comm]
      · by_cases hv : v=i
        · subst v
          rw [if_pos (Or.inr rfl),if_neg hu,if_pos rfl,zero_add,mul_comm]
        · rw [if_neg (fun h => h.elim hu hv),if_neg hu,if_neg hv,
            mul_zero,add_zero,mul_zero]
  have hr (u : Fin n) : sumFin (fun v => if u=i then x i v else 0)=
      if u=i then sumFin (x i) else 0 := by
    by_cases hu : u=i
    · rw [if_pos hu]
      exact sumFin_congr (fun _ => if_pos hu)
    · rw [if_neg hu]
      exact (sumFin_congr (fun _ => if_neg hu)).trans (sumFin_zero _)
  unfold matrixDot
  rw [sumFin_congr (fun u => sumFin_congr (he u))]
  rw [sumFin_congr (fun _ => sumFin_mul_left _ _),sumFin_mul_left]
  rw [sumFin_congr (fun _ => sumFin_add _ _),sumFin_add]
  rw [sumFin_congr hr,sumFin_single,
    sumFin_congr (fun u => sumFin_single i (x u i))]

/-- The row sum of a cluster detects whether the row leaf lies in it. -/
theorem clusterVector_row_sum (A : Finset (Fin n)) (a : K) (i : Fin n) :
    sumFin (clusterVector A a i)=
      a*((n : K)-1-(if Member i A then (A.card : K)-1 else 0)) := by
  by_cases hi : Member i A
  · rw [if_pos hi]
    have he (j : Fin n) : clusterVector A a i j=
        a*(1-(if Member j A then 1 else 0)) := by
      unfold clusterVector
      by_cases hij : i=j
      · subst j
        rw [if_pos rfl,if_pos hi,sub_self,mul_zero]
      · rw [if_neg hij]
        by_cases hj : Member j A
        · rw [if_pos ⟨hi,hj⟩,if_pos hj,sub_self,mul_zero]
        · rw [if_neg (fun hm => hj hm.2),if_neg hj,sub_zero,mul_one]
    rw [sumFin_congr he,sumFin_mul_left,sum_sub,sum_const,mul_one]
    erw [member_sum (K := K) A]
    ring
  · rw [if_neg hi,sub_zero]
    have he (j : Fin n) : clusterVector A a i j=
        a*(1-(if j=i then 1 else 0)) := by
      unfold clusterVector
      by_cases hij : i=j
      · subst j
        rw [if_pos rfl,if_pos rfl,sub_self,mul_zero]
      · rw [if_neg hij,if_neg (Ne.symm hij),
          if_neg (fun hm => hi hm.1),sub_zero,mul_one]
    rw [sumFin_congr he,sumFin_mul_left,sum_sub,sum_const,mul_one,sumFin_single]

theorem clusterVector_dot_coSingleton (A : Finset (Fin n)) (a c : K) (i : Fin n) :
    matrixDot (clusterVector A a) (clusterVector (coSingleton i) c)=
      2*c*a*((n : K)-1-(if Member i A then (A.card : K)-1 else 0)) := by
  rw [matrixDot_coSingleton (clusterVector A a)
    (fun u => (if_pos (rfl : u=u))) i c]
  rw [sumFin_congr (fun u => clusterVector_symmetric A a u i),clusterVector_row_sum]
  ring

theorem clusterVector_coSingleton_squaredDistance (A : Finset (Fin n))
    (a c : K) (i : Fin n) :
    matrixSquaredDistance (clusterVector A a) (clusterVector (coSingleton i) c)=
      (orderedCount (K := K) n-orderedCount (K := K) A.card)*a^2+
      (orderedCount (K := K) n-orderedCount (K := K) (n-1))*c^2-
      4*c*a*((n : K)-1-(if Member i A then (A.card : K)-1 else 0)) := by
  rw [matrixSquaredDistance_dot,clusterVector_dot_self,clusterVector_dot_self,
    card_erase_univ,clusterVector_dot_coSingleton]
  ring

end Algebra

/-- Compatibility with a co-singleton is exactly omission of its missing leaf.
The statement also includes clusters of cardinality `n-1`. -/
theorem compat_coSingleton_iff {A : Finset (Fin n)} (hA : IsCl A) (i : Fin n) :
    Compat A (coSingleton i) ↔ ¬ Member i A := by
  constructor
  · intro hc hi
    rcases hc with hdis | hinc | hinc
    · have he (j : Fin n) : (if Member j A then (1 : ℤ) else 0)=
          if j=i then 1 else 0 := by
        by_cases hji : j=i
        · subst j
          rw [if_pos hi,if_pos rfl]
        · rw [if_neg hji]
          exact if_neg (fun hj => hdis j hj ((member_coSingleton_iff i j).mpr hji))
      have hs := member_sum (K := ℤ) A
      erw [sumFin_congr he,sumFin_single] at hs
      have hcard : A.card=1 := Int.ofNat.inj hs.symm
      have := hA.1
      omega
    · exact (member_coSingleton_iff i i).mp (hinc i hi) rfl
    · have hall (j : Fin n) : Member j A := by
        by_cases hji : j=i
        · exact hji.symm ▸ hi
        · exact hinc j ((member_coSingleton_iff i j).mpr hji)
      have hs := member_sum (K := ℤ) A
      erw [sumFin_congr (fun j => (if_pos (hall j) :
        (if Member j A then (1 : ℤ) else 0)=1)),sum_const,mul_one] at hs
      have hcard : n=A.card := Int.ofNat.inj hs
      have := hA.2
      omega
  · intro hi
    right; left
    intro j hj
    exact (member_coSingleton_iff i j).mpr (fun he => hi (he ▸ hj))

section Native

open BracketedReal
private abbrev Q := ConstructiveRational
private local instance (priority := 2500) : Nontrivial Q := IsStrictOrderedRing.toNontrivial

private theorem cut_one_ne_zero : (1 : CutReal) ≠ 0 := by
  intro h
  have hh : ofBase (1 : Q)=ofBase (0 : Q) := h
  exact one_ne_zero (ofBase_injective hh)

private theorem choose_two_strict {k m : ℕ} (hk : 1 ≤ k) (hkm : k<m) :
    k.choose 2<m.choose 2 := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hc : (m+1).choose 2=m+m.choose 2 := by
      rw [show (2 : ℕ)=1+1 from rfl,Nat.choose_succ_succ',Nat.choose_one_right]
    rw [hc]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkm with h | h
    · have hh := ih h; omega
    · subst k; omega

private theorem gap_positive {A : Finset (Fin n)} (hA : IsCl A) :
    0<n.choose 2-A.card.choose 2 :=
  Nat.sub_pos_of_lt (choose_two_strict (by have := hA.1; omega) hA.2)

/-- Equal cardinalities and actual co-singleton distances force leaf incidence. -/
theorem normalizedCluster_coSingleton_incidence (hn : 3 ≤ n)
    {A B : Finset (Fin n)} (hA : IsCl A) (hcard : A.card=B.card)
    (i j : Fin n)
    (hd : matrixSquaredDistance (normalizedCluster A) (normalizedCluster (coSingleton i))=
      matrixSquaredDistance (normalizedCluster B) (normalizedCluster (coSingleton j))) :
    Member i A ↔ Member j B := by
  let g := n.choose 2-A.card.choose 2
  let h := n.choose 2-(n-1).choose 2
  let a := reciprocalNat g
  let c := reciprocalNat h
  have ha : (g : CutReal)*a=1 := reciprocalNat_inverse _ (gap_positive hA)
  have hc : (h : CutReal)*c=1 := by
    have hh := gap_positive (isCl_erase hn i)
    rw [card_erase_univ] at hh
    exact reciprocalNat_inverse _ hh
  have hfour : (4 : CutReal)*reciprocalNat 4=1 := by
    exact reciprocalNat_inverse 4 (by decide)
  unfold normalizedCluster at hd
  rw [card_erase_univ,card_erase_univ,← hcard] at hd
  change matrixSquaredDistance (clusterVector A a) (clusterVector (coSingleton i) c)=
    matrixSquaredDistance (clusterVector B a) (clusterVector (coSingleton j) c) at hd
  rw [clusterVector_coSingleton_squaredDistance,clusterVector_coSingleton_squaredDistance,
    ← hcard] at hd
  let Z : CutReal :=
    (orderedCount (K := CutReal) n-orderedCount (K := CutReal) A.card)*a^2+
    (orderedCount (K := CutReal) n-orderedCount (K := CutReal) (n-1))*c^2
  let b : CutReal := (n : CutReal)-1
  let u : CutReal := if Member i A then (A.card : CutReal)-1 else 0
  let v : CutReal := if Member j B then (A.card : CutReal)-1 else 0
  change Z-4*c*a*(b-u)=Z-4*c*a*(b-v) at hd
  have hx : 4*c*a*u=4*c*a*v := by
    calc
      _ = (Z-4*c*a*(b-u))-Z+4*c*a*b := by ring
      _ = (Z-4*c*a*(b-v))-Z+4*c*a*b := congrArg (fun w => w-Z+4*c*a*b) hd
      _ = _ := by ring
  let r : CutReal := reciprocalNat 4*(g : CutReal)*(h : CutReal)
  have hr : r*(4*c*a)=1 := by
    calc
      _ = (4*reciprocalNat 4)*((g : CutReal)*a)*((h : CutReal)*c) := by dsimp [r]; ring
      _ = 1 := by rw [hfour,ha,hc,one_mul,one_mul]
  have huv : u=v := by
    calc
      u = (r*(4*c*a))*u := by rw [hr,one_mul]
      _ = r*(4*c*a*u) := by ring
      _ = r*(4*c*a*v) := congrArg (fun w => r*w) hx
      _ = (r*(4*c*a))*v := by ring
      _ = v := by rw [hr,one_mul]
  have hm : ((A.card : CutReal)-1)*reciprocalNat (A.card-1)=1 := by
    have hh := reciprocalNat_inverse (A.card-1) (by have := hA.1; omega)
    rw [Nat.cast_sub (by have := hA.1; omega),Nat.cast_one] at hh
    exact hh
  have hm0 : (A.card : CutReal)-1 ≠ 0 := by
    intro he
    rw [he,zero_mul] at hm
    exact cut_one_ne_zero hm.symm
  constructor
  · intro hi
    by_cases hj : Member j B
    · exact hj
    · have hz : (A.card : CutReal)-1=0 := by
        simpa only [u,v,if_pos hi,if_neg hj] using huv
      exact (hm0 hz).elim
  · intro hj
    by_cases hi : Member i A
    · exact hi
    · have hz : 0=(A.card : CutReal)-1 := by
        simpa only [u,v,if_neg hi,if_pos hj] using huv
      exact (hm0 hz.symm).elim

/-- Squared distances now supply the co-singleton compatibility input of the
finite relabeling theorem. No compatibility hypothesis is supplied. -/
theorem clusterRelabeling_of_squaredDistances (hn : 3 ≤ n)
    (π : Finset (Fin n) → Finset (Fin n))
    (hcl : ∀ A, IsCl A → IsCl (π A))
    (hcard : ∀ A, IsCl A → (π A).card=A.card)
    (hinj : ∀ A B, IsCl A → IsCl B → π A=π B → A=B)
    (hd : ∀ A B, IsCl A → IsCl B →
      matrixSquaredDistance (normalizedCluster (π A)) (normalizedCluster (π B))=
      matrixSquaredDistance (normalizedCluster A) (normalizedCluster B)) :
    ∃! σ : Equiv.Perm (Fin n), ∀ A, IsCl A → π A=A.map σ.toEmbedding := by
  have hcomp (A : Finset (Fin n)) (hA : IsCl A) (i : Fin n) :
      Compat (π A) (π (coSingleton i)) ↔ Compat A (coSingleton i) := by
    obtain ⟨j,hj⟩ := eq_erase_of_card
      ((hcard _ (isCl_erase hn i)).trans (card_erase_univ i)) (by omega)
    have hdist := hd A (coSingleton i) hA (isCl_erase hn i)
    rw [hj] at hdist
    have hm := normalizedCluster_coSingleton_incidence hn hA (hcard A hA).symm i j hdist.symm
    rw [hj,compat_coSingleton_iff (hcl A hA),compat_coSingleton_iff hA]
    exact not_congr hm.symm
  obtain ⟨σ,hσ⟩ := relabeling_of_compat hn π hcl hcard hinj hcomp
  refine ⟨σ,hσ,?_⟩
  intro τ hτ
  exact relabeling_unique hn π τ σ hτ hσ

end Native

end PhiMeans.ChoiceFree.TreeClusterGeometry
