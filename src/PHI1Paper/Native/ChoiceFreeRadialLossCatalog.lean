module

public import PHI1Paper.Native.ChoiceFreeRadialLossNets
public import PHI1Paper.RationalIntervalGrid
@[expose] public section

/-! # Explicit finite nets of rational Lipschitz loss profiles -/

namespace PhiMeans.ChoiceFree

open BracketedReal Set

local notation "C" => CutReal
local notation "Q" => ConstructiveRational
private local instance : IsOrderedRing C := FiniteMeasurablePartition.cutOrderedRing
private local instance (priority := 2000) : IsOrderedRing Q := BracketedReal.orderedRingOfStrictLinearOrder
private local instance (priority := 2000) : IsOrderedAddMonoid Q := ConstructiveRational.instIsOrderedAddMonoid

private def decodeProfileInteger (n : ℕ) : Int :=
  let p := localizedIndexSplit n
  (p.1 : Int) - (p.2 : Int)

private def encodeProfileInteger (z : Int) : ℕ := localizedIndexPair z.toNat (-z).toNat

private theorem decodeProfileInteger_encode (z : Int) : decodeProfileInteger (encodeProfileInteger z) = z := by
  unfold encodeProfileInteger decodeProfileInteger
  rw [localizedIndex_split_pair]
  change (z.toNat : Int) - ((-z).toNat : Int) = z
  omega

private def decodeProfileRational (n : ℕ) : Q :=
  let p := localizedIndexSplit n
  ConstructiveRational.fraction (decodeProfileInteger p.1) (Int.ofNat (p.2+1)) (Int.natCast_pos.mpr (Nat.succ_pos _))

private theorem exists_decodeProfileRational (x : Q) : ∃ n, decodeProfileRational n = x := by
  refine Quotient.inductionOn x ?_
  rintro ⟨num,den,hDenPos⟩
  have hDen : Int.ofNat (den.toNat-1+1) = den := by
    change ((den.toNat-1+1 : ℕ) : Int) = den
    omega
  refine ⟨localizedIndexPair (encodeProfileInteger num) (den.toNat-1),?_⟩
  unfold decodeProfileRational
  apply Quotient.sound
  let p := localizedIndexSplit (localizedIndexPair (encodeProfileInteger num) (den.toNat-1))
  change decodeProfileInteger p.1*den = num*Int.ofNat (p.2+1)
  unfold p
  rw [localizedIndex_split_pair,decodeProfileInteger_encode,hDen]

private def encodeProfileRational (x : Q) : ℕ := Nat.find (exists_decodeProfileRational x)

private theorem decodeProfileRational_encode (x : Q) : decodeProfileRational (encodeProfileRational x) = x :=
  Nat.find_spec (exists_decodeProfileRational x)

private def encodeProfileSamples : List (Q × Q) → ℕ
  | [] => 0
  | (x,y) :: tail => localizedIndexPair (encodeProfileRational x)
      (localizedIndexPair (encodeProfileRational y) (encodeProfileSamples tail))

private def decodeProfileSamples : ℕ → ℕ → List (Q × Q)
  | 0, _ => []
  | n+1, j =>
    let (a,b) := localizedIndexSplit j
    let (c,d) := localizedIndexSplit b
    (decodeProfileRational a,decodeProfileRational c) :: decodeProfileSamples n d

private theorem decodeProfileSamples_encode (samples : List (Q × Q)) :
    decodeProfileSamples samples.length (encodeProfileSamples samples) = samples := by
  induction samples with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨x,y⟩ := p
    simp only [List.length_cons,encodeProfileSamples,decodeProfileSamples,localizedIndex_split_pair,
      decodeProfileRational_encode,ih]

/-- A rational, downward-pointing cone with a nonnegative Lipschitz constant. -/
def cutProfileCone (L : Q) (sample : Q × Q) (t : C) : C :=
  ofBase sample.2-ofBase (max L 0)*cutDistanceData.dist t (ofBase sample.1)

/-- The nonnegative part of the maximum of finitely many rational cones. -/
def cutRationalConeProfile (L : Q) (samples : List (Q × Q)) (t : C) : C :=
  samples.foldr (fun sample rest => cutProfileCone L sample t ⊔ rest) 0

private theorem cutRationalConeProfile_le {L : Q} {samples : List (Q × Q)} {t A : C}
    (hA : 0 ≤ A) (h : ∀ s ∈ samples, cutProfileCone L s t ≤ A) : cutRationalConeProfile L samples t ≤ A := by
  induction samples with
  | nil => exact hA
  | cons s tail ih => exact sup_le (h s List.mem_cons_self) (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)))

private theorem cutProfileCone_le_profile {L : Q} {samples : List (Q × Q)} {s : Q × Q} (hs : s ∈ samples) (t : C) :
    cutProfileCone L s t ≤ cutRationalConeProfile L samples t := by
  induction samples with
  | nil => exact (List.not_mem_nil hs).elim
  | cons a tail ih =>
    rcases List.mem_cons.mp hs with rfl | hs
    · exact le_sup_left
    · exact (ih hs).trans le_sup_right

/-- Every coded profile is nonnegative, including on negative inputs. -/
theorem cutRationalConeProfile_nonnegative (L : Q) (samples : List (Q × Q)) (t : C) :
    0 ≤ cutRationalConeProfile L samples t := by
  induction samples with
  | nil => exact BracketedReal.le_refl _
  | cons s tail ih => exact ih.trans le_sup_right

/-- The profiles have a global rational upper bound. -/
theorem cutRationalConeProfile_bounded (L : Q) (samples : List (Q × Q)) :
    ∃ B : Q, 0 ≤ B ∧ ∀ t : C, cutRationalConeProfile L samples t ≤ ofBase B := by
  induction samples with
  | nil => exact ⟨0,le_rfl,fun _ => ofBase_le_iff.mpr le_rfl⟩
  | cons s tail ih =>
    obtain ⟨B,hB,hTop⟩ := ih
    refine ⟨max s.2 B,hB.trans (le_max_right _ _),fun t => sup_le ?_ ((hTop t).trans (ofBase_le_iff.mpr (le_max_right _ _)))⟩
    change ofBase s.2-ofBase (max L 0)*cutDistanceData.dist t (ofBase s.1) ≤ ofBase (max s.2 B)
    exact (sub_le_self _ (mul_nonneg (ofBase_le_iff.mpr (le_max_right _ _))
      (cutDistanceData.nonnegative _ _))).trans (ofBase_le_iff.mpr (le_max_left _ _))

/-- The profiles are globally Lipschitz with their rational slope bound. -/
theorem cutRationalConeProfile_lipschitz (L : Q) (samples : List (Q × Q)) (x y : C) :
    cutDistanceData.dist (cutRationalConeProfile L samples x) (cutRationalConeProfile L samples y) ≤
      ofBase (max L 0)*cutDistanceData.dist x y := by
  let K := ofBase (max L 0)
  have hK : 0 ≤ K := ofBase_le_iff.mpr (le_max_right _ _)
  have direct (t u : C) : cutRationalConeProfile L samples t ≤
      cutRationalConeProfile L samples u+K*cutDistanceData.dist t u := by
    have hDist0 := mul_nonneg hK (cutDistanceData.nonnegative t u)
    apply cutRationalConeProfile_le (BracketedReal.add_nonneg (cutRationalConeProfile_nonnegative _ _ _) hDist0)
    intro s hs
    have hTri := cutDistanceData.triangle u t (ofBase s.1)
    rw [cutDistanceData.symmetric u t] at hTri
    have hProd := cut_mul_le_mul_left hTri hK
    rw [mul_add] at hProd
    have hCone : cutProfileCone L s t ≤ cutProfileCone L s u+K*cutDistanceData.dist t u := by
      change ofBase s.2-K*cutDistanceData.dist t (ofBase s.1) ≤
        ofBase s.2-K*cutDistanceData.dist u (ofBase s.1)+K*cutDistanceData.dist t u
      let shift := ofBase s.2-K*cutDistanceData.dist u (ofBase s.1)-K*cutDistanceData.dist t (ofBase s.1)
      calc
        _ = K*cutDistanceData.dist u (ofBase s.1)+shift := by unfold shift; ring
        _ ≤ (K*cutDistanceData.dist t u+K*cutDistanceData.dist t (ofBase s.1))+shift :=
          BracketedReal.add_le_add hProd (BracketedReal.le_refl _)
        _ = _ := by unfold shift; ring
    exact hCone.trans (BracketedReal.add_le_add (cutProfileCone_le_profile hs u) (BracketedReal.le_refl _))
  refine (cutDistanceData_dist_le_iff (mul_nonneg hK (cutDistanceData.nonnegative x y))).mpr ⟨direct x y,?_⟩
  rw [cutDistanceData.symmetric x y]
  exact direct y x

/-- The rational slope and finite sample table of a catalog entry. -/
def cutRationalConeCatalogCode (n : ℕ) : Q × List (Q × Q) :=
  let (l,j) := localizedIndexSplit n
  let (m,k) := localizedIndexSplit j
  (decodeProfileRational l, decodeProfileSamples m k)

/-- The fixed countable catalog ranges over rational slopes and all finite
rational sample tables. -/
def cutRationalConeCatalog (n : ℕ) : C → C :=
  let code := cutRationalConeCatalogCode n
  cutRationalConeProfile code.1 code.2

private def rationalConeProfileIndex (L : Q) (samples : List (Q × Q)) : ℕ :=
  localizedIndexPair (encodeProfileRational L) (localizedIndexPair samples.length (encodeProfileSamples samples))

private theorem cutRationalConeCatalog_atIndex (L : Q) (samples : List (Q × Q)) :
    cutRationalConeCatalog (rationalConeProfileIndex L samples) = cutRationalConeProfile L samples := by
  simp only [cutRationalConeCatalog,cutRationalConeCatalogCode,rationalConeProfileIndex,localizedIndex_split_pair,decodeProfileRational_encode,
    decodeProfileSamples_encode]

/-- Every finite rational cone profile has an index in the fixed catalog. -/
theorem exists_cutRationalConeCatalog_eq_profile (L : Q) (samples : List (Q × Q)) :
    ∃ j, cutRationalConeCatalog j = cutRationalConeProfile L samples :=
  ⟨rationalConeProfileIndex L samples,cutRationalConeCatalog_atIndex L samples⟩

theorem cutRationalConeCatalog_nonnegative (j : ℕ) (t : C) : 0 ≤ cutRationalConeCatalog j t :=
  cutRationalConeProfile_nonnegative _ _ _

theorem cutRationalConeCatalog_bounded (j : ℕ) : ∃ B : Q, 0 ≤ B ∧ ∀ t, cutRationalConeCatalog j t ≤ ofBase B :=
  cutRationalConeProfile_bounded _ _

/-- The catalog has a witnessed global Lipschitz bound at every index. -/
theorem cutRationalConeCatalog_lipschitz (j : ℕ) : ∃ L : Q, 0 ≤ L ∧ ∀ x y,
    cutDistanceData.dist (cutRationalConeCatalog j x) (cutRationalConeCatalog j y) ≤
      ofBase L*cutDistanceData.dist x y := by
  unfold cutRationalConeCatalog cutRationalConeCatalogCode
  cases localizedIndexSplit j with
  | mk l k =>
    cases localizedIndexSplit k with
    | mk m a =>
      exact ⟨max (decodeProfileRational l) 0,le_max_right _ _,cutRationalConeProfile_lipschitz _ _⟩

private def rationalSampleTables (levels : List Q) : List Q → List (List (Q × Q))
  | [] => [[]]
  | x :: knots => levels.flatMap fun y => (rationalSampleTables levels knots).map ((x,y) :: ·)

private theorem exists_rationalSampleTable (levels knots : List Q) (P : Q × Q → Prop)
    (h : ∀ x ∈ knots, ∃ y ∈ levels, P (x,y)) :
    ∃ T ∈ rationalSampleTables levels knots, (∀ s ∈ T, P s) ∧ ∀ x ∈ knots, ∃ y, (x,y) ∈ T := by
  induction knots with
  | nil => exact ⟨[],List.mem_cons_self,fun _ h => (List.not_mem_nil h).elim,fun _ h => (List.not_mem_nil h).elim⟩
  | cons x tail ih =>
    obtain ⟨y,hy,hxy⟩ := h x List.mem_cons_self
    obtain ⟨T,hT,hGood,hAll⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    refine ⟨(x,y) :: T,List.mem_flatMap.mpr ⟨y,hy,List.mem_map.mpr ⟨T,hT,rfl⟩⟩,?_,?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact hxy
      · exact hGood s hs
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨y,List.mem_cons_self⟩
      · obtain ⟨w,hw⟩ := hAll z hz
        exact ⟨w,List.mem_cons_of_mem _ hw⟩

private theorem cutRationalConeProfile_approx {f : C → C} {L δ mesh : Q} {t : C}
    {T : List (Q × Q)} (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hf₀ : 0 ≤ f t)
    (hFit : ∀ s ∈ T, cutDistanceData.dist (f (ofBase s.1)) (ofBase s.2) ≤ ofBase δ)
    (hLip : ∀ s ∈ T, cutDistanceData.dist (f t) (f (ofBase s.1)) ≤
      ofBase L*cutDistanceData.dist t (ofBase s.1))
    (hMesh : (L+L)*mesh ≤ δ) (hNear : ∃ s ∈ T, cutDistanceData.dist t (ofBase s.1) ≤ ofBase mesh) :
    cutDistanceData.dist (f t) (cutRationalConeProfile L T t) ≤ ofBase δ+ofBase δ := by
  have hδ₀ : (0 : C) ≤ ofBase δ := ofBase_le_iff.mpr hδ
  have hL₀ : (0 : C) ≤ ofBase L := ofBase_le_iff.mpr hL
  let G := cutRationalConeProfile L T t
  let W (s : Q × Q) := ofBase L*cutDistanceData.dist t (ofBase s.1)
  have hModel (s : Q × Q) : cutProfileCone L s t = ofBase s.2-W s := by
    simp only [cutProfileCone,W,max_eq_left hL]
  have hSamples (s : Q × Q) (hs : s ∈ T) := (cutDistanceData_dist_le_iff hδ₀).mp (hFit s hs)
  have hLoc (s : Q × Q) (hs : s ∈ T) :=
    (cutDistanceData_dist_le_iff (mul_nonneg hL₀ (cutDistanceData.nonnegative t (ofBase s.1)))).mp (hLip s hs)
  refine (cutDistanceData_dist_le_iff (BracketedReal.add_nonneg hδ₀ hδ₀)).mpr ⟨?_,?_⟩
  · obtain ⟨s,hs,hClose⟩ := hNear
    have hCone : ofBase s.2-W s ≤ G := (hModel s).symm.trans_le (cutProfileCone_le_profile hs t)
    have hError : W s+W s ≤ ofBase δ := by
      calc
        _ = (ofBase L+ofBase L)*cutDistanceData.dist t (ofBase s.1) := by unfold W; ring
        _ ≤ (ofBase L+ofBase L)*ofBase mesh := cut_mul_le_mul_left hClose (BracketedReal.add_nonneg hL₀ hL₀)
        _ = ofBase ((L+L)*mesh) := by rw [ofBase_mul,ofBase_add]
        _ ≤ _ := ofBase_le_iff.mpr hMesh
    calc
      f t ≤ f (ofBase s.1)+W s := (hLoc s hs).1
      _ ≤ (ofBase s.2+ofBase δ)+W s := BracketedReal.add_le_add (hSamples s hs).1 (BracketedReal.le_refl _)
      _ = (ofBase s.2-W s)+(ofBase δ+(W s+W s)) := by ring
      _ ≤ _ := BracketedReal.add_le_add hCone (BracketedReal.add_le_add (BracketedReal.le_refl _) hError)
  · have hTop : G ≤ f t+ofBase δ := by
      apply cutRationalConeProfile_le (BracketedReal.add_nonneg hf₀ hδ₀)
      intro s hs
      rw [hModel]
      apply sub_le_iff_le_add.mpr
      exact ((hSamples s hs).2.trans (BracketedReal.add_le_add (hLoc s hs).2 (BracketedReal.le_refl _))).trans_eq
        (by ring)
    exact hTop.trans (BracketedReal.add_le_add (BracketedReal.le_refl _) (le_add_of_nonneg_right hδ₀))

/-- A class of loss profiles with common nonnegative bounds and Lipschitz
constants on rational intervals has finite nets in the fixed catalog.
Only finitely many height choices are used at each requested tolerance. -/
theorem hasFiniteCutLossNets_of_uniform_lipschitz {Λ : Type*} (active : Set Λ) (loss : Λ → C → C)
    (hCommon : ∀ R : Q, 0 < R → ∃ L M : Q, 0 < L ∧ 0 < M ∧
      (∀ a ∈ active, ∀ t, 0 ≤ t → t ≤ ofBase R → 0 ≤ loss a t ∧ loss a t ≤ ofBase M) ∧
      ∀ a ∈ active, ∀ x y, 0 ≤ x → 0 ≤ y → x ≤ ofBase R → y ≤ ofBase R →
        cutDistanceData.dist (loss a x) (loss a y) ≤ ofBase L*cutDistanceData.dist x y) :
    HasFiniteCutLossNets active loss cutRationalConeCatalog := by
  intro R hR ε hε
  obtain ⟨A,hA,hRA⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge R
  obtain ⟨L,M,hL,hM,hBound,hLip⟩ := hCommon A hA
  obtain ⟨δ,hδ,hδε⟩ := UniformSimpleApproximation.exists_rational_half hε
  obtain ⟨m,hm⟩ := exists_mul_natReciprocal_lt ((L+L)*A) hδ
  obtain ⟨k,hk⟩ := exists_mul_natReciprocal_lt M hδ
  let knot (i : Fin (m+2)) := CutEuclidean.rationalIntervalGridNode 0 A m i
  let level (i : Fin (k+2)) := CutEuclidean.rationalIntervalGridNode 0 M k i
  let knots := (List.finRange (m+2)).map knot
  let levels := (List.finRange (k+2)).map level
  let mesh := CutEuclidean.rationalIntervalGridStep 0 A m
  have hMesh : (L+L)*mesh ≤ δ := by
    simpa only [mesh,CutEuclidean.rationalIntervalGridStep,sub_zero,_root_.mul_assoc] using (hm m le_rfl).le
  have hHeight : CutEuclidean.rationalIntervalGridStep 0 M k ≤ δ := by
    simpa only [CutEuclidean.rationalIntervalGridStep,sub_zero] using (hk k le_rfl).le
  have hKnot {a : Q} (ha : a ∈ knots) : 0 ≤ (ofBase a : C) ∧ ofBase a ≤ ofBase A := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨h0,h1⟩ := CutEuclidean.rationalIntervalGridNode_mem hA.le i
    exact ⟨ofBase_le_iff.mpr h0, ofBase_le_iff.mpr h1⟩
  refine ⟨(rationalSampleTables levels knots).map (rationalConeProfileIndex L),fun a ha => ?_⟩
  let P (s : Q × Q) := s.1 ∈ knots ∧ cutDistanceData.dist (loss a (ofBase s.1)) (ofBase s.2) ≤ ofBase δ
  have hAssign : ∀ x ∈ knots, ∃ y ∈ levels, P (x,y) := by
    intro x hx
    obtain ⟨h0,h1⟩ := hKnot hx
    obtain ⟨g0,g1⟩ := hBound a ha (ofBase x) h0 h1
    obtain ⟨i,hi⟩ := CutEuclidean.exists_rationalIntervalGridNode_near hM.le k (loss a (ofBase x)) g0 g1
    exact ⟨level i,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,hx,hi.trans (ofBase_le_iff.mpr hHeight)⟩
  obtain ⟨T,hT,hGood,hCovers⟩ := exists_rationalSampleTable levels knots P hAssign
  refine ⟨rationalConeProfileIndex L T,List.mem_map.mpr ⟨T,hT,rfl⟩,fun t ht htR => ?_⟩
  have htA := htR.trans hRA
  obtain ⟨i,hi⟩ := CutEuclidean.exists_rationalIntervalGridNode_near hA.le m t ht htA
  obtain ⟨y,hy⟩ := hCovers (knot i) (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  rw [cutRationalConeCatalog_atIndex,← hδε,ofBase_add]
  exact cutRationalConeProfile_approx hL.le hδ.le (hBound a ha t ht htA).1
    (fun s hs => (hGood s hs).2)
    (fun s hs => hLip a ha t (ofBase s.1) ht (hKnot (hGood s hs).1).1 htA (hKnot (hGood s hs).1).2)
    hMesh ⟨(knot i,y),hy,hi⟩

/-- Nonnegative increasing convex losses under a common increasing
envelope have genuine finite local nets in the rational catalog. -/
theorem hasFiniteCutLossNets_of_convex_envelope {Λ : Type*} (active : Set Λ) (loss : Λ → C → C)
    {ψ : C → C} (hψ : ∀ s t, 0 ≤ s → s ≤ t → ψ s ≤ ψ t)
    (hConv : ∀ a ∈ active, HasNonnegativeCutChordConvexity (loss a))
    (hNonneg : ∀ a ∈ active, ∀ t, 0 ≤ t → 0 ≤ loss a t)
    (hMono : ∀ a ∈ active, ∀ s t, 0 ≤ s → s ≤ t → loss a s ≤ loss a t)
    (hDom : ∀ a ∈ active, ∀ t, 0 ≤ t → loss a t ≤ ψ t) :
    HasFiniteCutLossNets active loss cutRationalConeCatalog := by
  apply hasFiniteCutLossNets_of_uniform_lipschitz active loss
  intro R hR
  obtain ⟨B,hB,hTop⟩ := UniformSimpleApproximation.exists_pos_ofBase_ge (ψ (ofBase R+1))
  have hOne : (0 : C) ≤ 1 := ofBase_le_iff.mpr (by decide : (0 : Q) ≤ 1)
  have hUp (x : C) (hx : 0 ≤ x) (hxR : x ≤ ofBase R) := hψ x (ofBase R+1) hx
    (hxR.trans (le_add_of_nonneg_right hOne))
  refine ⟨B,B,hB,hB,fun a ha t ht htR => ⟨hNonneg a ha t ht,(hDom a ha t ht).trans ((hUp t ht htR).trans hTop)⟩,?_⟩
  intro a ha x y hx hy hxR hyR
  exact (cutAbs_loss_sub_le_of_convex_domination (hConv a ha) (hNonneg a ha) (hMono a ha) hψ
    (hDom a ha) hy hx hyR hxR).trans (cut_mul_le_mul_right hTop (cutDistanceData.nonnegative x y))

end PhiMeans.ChoiceFree
