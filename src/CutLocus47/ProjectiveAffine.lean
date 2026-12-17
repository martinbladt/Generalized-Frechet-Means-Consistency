module
public import CutLocus47.ProjectiveCalculus
public import CutLocus47.ProjectiveMaps
@[expose] public noncomputable section
namespace CutLocus47.ProjectiveNoChoice.Affine
open Ambient Scalar Reciprocal
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
attribute [local instance] finEnumeration

variable {n : ℕ}
local notation "I" => Fin (n+1)

/-- The pivot is moved into slot zero by a decidable finite transposition. -/
def flip (i j : I) : I := if j = 0 then i else if j = i then 0 else j

theorem flip_zero (i : I) : flip i 0 = i := if_pos rfl

theorem flip_pivot (i : I) : flip i i = 0 := by
  by_cases h : i = 0
  · rw [h,flip_zero]
  · rw [flip,if_neg h,if_pos rfl]

theorem flip_twice (i j : I) : flip i (flip i j) = j := by
  by_cases h : j = 0
  · rw [h,flip_zero,flip_pivot]
  by_cases k : j = i
  · rw [k,flip_pivot,flip_zero]
  simp only [flip,if_neg h,if_neg k]

def slot (i : I) (j : Fin n) : I := flip i j.succ

theorem slots (i k : I) : k = i ∨ ∃ j : Fin n, k = slot i j := by
  have he : ∀ l : I, flip i l = i ∨ ∃ j : Fin n, flip i l = slot i j := by
    intro l
    refine Fin.cases ?_ (fun j => .inr ⟨j,rfl⟩) l
    exact .inl (flip_zero i)
  have hh := he (flip i k)
  rwa [flip_twice] at hh

variable {R K : Type} [CommRing R] [ScalarOrder R] [IsStrictOrderedRing R]
  [IsOrderedRing R] [AddLeftStrictMono R] [AddRightStrictMono R]
  [Reciprocal R] [SupSet R] [Scalar.Complete R] [TopologicalSpace R]
  [IntervalBasis R] [Ring K] [StarRing K] [Algebra R K] [TopologicalSpace K]
  (D : Parts R K)

def insert (i : I) (a : K) (w : Fin n → K) (k : I) :=
  Fin.cases (motive := fun _ => K) a w (flip i k)

theorem insert_pivot (i : I) (a : K) (w : Fin n → K) : insert i a w i = a := by
  rw [insert,flip_pivot,Fin.cases_zero]

theorem insert_slot (i : I) (a : K) (w : Fin n → K) (j : Fin n) :
    insert i a w (slot i j) = w j := by
  rw [insert,slot,flip_twice,Fin.cases_succ]

def weight (z : I → K) := total (fun j => D.norm.q (z j))

def normalize (z : I → K) : Mat I K :=
  recip (weight D z) • put (P z)

def pivot (i : I) (p : Mat I K) := D.re (entry p i i)

def affine (i : I) (p : Mat I K) (j : Fin n) :=
  recip (pivot D i p) • entry p i (slot i j)

def param (i : I) (w : Fin n → K) := normalize D (insert i 1 w)

def image (n : ℕ) (K : Type) [Ring K] [StarRing K] [TopologicalSpace K] (R : Type)
    [CommRing R] [Algebra R K] [TopologicalSpace R] : Set (Mat (Fin (n+1)) K) :=
  {p | OnImage (coordinates (R := R)) p}

theorem weight_pos {z : I → K} {i : I} (h : z i = 1) : 0 < weight D z := by
  have hh := (sum_bounds (fun j => D.norm.q (z j)) (fun _ => D.norm.nonneg _) Enumeration.items).2
    i (Enumeration.covers _)
  have hq : D.norm.q (z i) = 1 := by
    apply scalar_faithful _ D.norm.nonzero
    rw [← D.norm.left,h,star_one,one_mul,one_smul]
  exact (Scalar.one_pos.trans_eq hq.symm).trans_le hh

theorem weight_corr (z : I → K) : corr z z = weight D z • (1:K) := row_square D.norm z

theorem normalized {z : I → K} (hw : 0 < weight D z) : normalize D z ∈ image n K R := by
  obtain ⟨t,ht,he⟩ := sqrt_exists (reciprocal_pos hw)
  refine ⟨t • z,?_,?_⟩
  · rw [corr_scale,← corr_star z (t • z),corr_scale,weight_corr D,D.norm.conjugate,
        D.norm.conjugate,star_one,smul_smul,he,smul_smul,law _ hw.ne',one_smul]
  · change put (P (t • z)) = normalize D z
    apply Ambient.ext
    intro i j
    change star (t • z i) * (t • z j) = recip (weight D z) • (star (z i) * z j)
    rw [D.norm.conjugate,smul_mul_assoc,mul_smul_comm,smul_smul,he]

theorem param_mem (i : I) (w : Fin n → K) : param D i w ∈ image n K R :=
  normalized D (weight_pos D (insert_pivot i 1 w))

theorem pivot_p (x : I → K) (i : I) : pivot D i (put (P x)) = D.norm.q (x i) := by
  change D.re (star (x i)*x i) = _
  rw [D.norm.left,re_scalar D]

theorem pivot_param (i : I) (w : Fin n → K) :
    pivot D i (param D i w) = recip (weight D (insert i 1 w)) := by
  change D.re (recip (weight D (insert i 1 w)) •
    (star (insert i 1 w i)*insert i 1 w i)) = _
  rw [insert_pivot,star_one,one_mul,re_scalar D]

theorem param_pos (i : I) (w : Fin n → K) : 0 < pivot D i (param D i w) :=
  (reciprocal_pos (weight_pos D (insert_pivot i 1 w))).trans_eq (pivot_param D i w).symm

theorem affine_param (i : I) (w : Fin n → K) : affine D i (param D i w) = w := by
  funext j
  have h := param_pos D i w
  rw [pivot_param] at h
  rw [affine,pivot_param]
  change recip (recip _) • (recip (weight D (insert i 1 w)) •
    (star (insert i 1 w i)*insert i 1 w (slot i j))) = _
  rw [insert_pivot,star_one,one_mul,insert_slot,smul_smul,law _ h.ne',one_smul]

theorem normalize_phase {x : I → K} (hx : corr x x = 1) (a : K)
    (hw : 0 < weight D (phase a x)) : normalize D (phase a x) = put (P x) := by
  have h : weight D (phase a x) = D.norm.q a := by
    apply scalar_faithful _ D.norm.nonzero
    rw [← weight_corr D,corr_self_phase hx,D.norm.right]
  rw [normalize,h]
  rw [h] at hw
  apply Ambient.ext
  intro i j
  change recip (D.norm.q a) • (star (a*x i)*(a*x j)) = star (x i)*x j
  rw [star_mul,mul_assoc,← mul_assoc (star a),D.norm.left,smul_mul_assoc,
    one_mul,mul_smul_comm,smul_smul,law _ hw.ne',one_smul]

theorem param_affine (i : I) {p : Mat I K} (hp : p ∈ image n K R)
    (hi : 0 < pivot D i p) : param D i (affine D i p) = p := by
  obtain ⟨x,hx,rfl⟩ := hp
  change 0 < pivot D i (put (P x)) at hi
  rw [pivot_p] at hi
  let b := recip (D.norm.q (x i)) • star (x i)
  have ha : insert i 1 (affine D i (put (P x))) = phase b x := by
    funext k
    rcases slots i k with h|⟨j,h⟩
    · rw [h,insert_pivot,phase]
      unfold b
      rw [smul_mul_assoc,D.norm.left,smul_smul,law _ hi.ne',one_smul]
    · rw [h,insert_slot,affine,pivot_p,phase]
      exact (smul_mul_assoc _ _ _).symm
  change normalize D (insert i 1 (affine D i (put (P x)))) = put (P x)
  rw [ha]
  exact normalize_phase D hx b (weight_pos D (i := i) (by rw [← ha,insert_pivot]))

theorem cover {p : Mat I K} (hp : p ∈ image n K R) : ∃ i, 0 < pivot D i p := by
  obtain ⟨x,hx,rfl⟩ := hp
  have h (l : List I) : (l.map (fun i => D.norm.q (x i))).sum = 0 ∨
      ∃ i, 0 < D.norm.q (x i) := by
    induction l with
    | nil => exact .inl rfl
    | cons i l ih =>
      rcases ltGe 0 (D.norm.q (x i)) with hi|hi
      · exact .inr ⟨i,hi⟩
      rcases ih with he|ha
      · exact .inl (by rw [List.map_cons,List.sum_cons,le_antisymm hi (D.norm.nonneg _),he,zero_add])
      exact .inr ha
  rcases h Enumeration.items with hz|⟨i,hi⟩
  · change weight D x = 0 at hz
    rw [weight_corr D,hz,zero_smul] at hx
    exact False.elim (D.norm.nonzero hx.symm)
  exact ⟨i,hi.trans_eq (pivot_p D x i).symm⟩

end CutLocus47.ProjectiveNoChoice.Affine
