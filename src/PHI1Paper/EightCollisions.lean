module
public import PHI1Paper.EightCrossings
public import PHI1Paper.CurveSymmetries
public import PHI1Paper.TreeSourceCompactness

@[expose] public section
namespace PHI1Paper.CyclicEight
open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Choice.FiniteGram PSDGram SourceCentering NormalizedCompletion
open ProperTreeCoordinates TreeRayPoints GeneralTreeGram ProjectiveGramClassification
open FourLink Shape MaskAlgebra ClusterHeights
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
private local instance : IsOrderedRing CutReal := CutScalars.orderedRing
local notation "C" => CutReal
local notation "F" => (Fin 3 → CutReal)
local notation "four" => (by decide : 2≤4)
local notation "V" => Fin 10
local notation "M" => Fin 11
attribute [local instance 4000] smallAll smallSome
variable (em : ∀ P : Prop, P ∨ ¬P)

open TreeSourceCompactness SourceMetric SourceEuclidean BracketedReal
open PhiMeans.ChoiceFree.PHI1.Hausdorff

theorem limit_mark (m : M) (r s : Fin 4) : (mark em m).val r s≤2 := by
  apply (matrix_entry_le_sum _ (mark em m).property.1.2.2.1 r s).trans
  rw [←two_mul_mass,FourLink.normalized,mul_one]

theorem near {i j : V} {a b : C} (pa : 0≤a) (pb : 0≤b) (r s : Fin 4) :
    cutAbs ((mark em 0).val r s-affine em i j a b r s) ≤ 2*(a+b) := by
  let A (m : M) := (mark em m).val r s
  have pos (m : M) : 0≤A m := (mark em m).property.1.2.2.1 r s
  have le (m k : M) : A m - A k≤2 :=
    (sub_le_self _ (pos k)).trans (limit_mark em m r s)
  have f (m k n l : M) : a*(A m-A k)+b*(A n-A l)≤2*(a+b) :=
    (BracketedReal.add_le_add (mul_le_mul_of_nonneg_left (le _ _) pa)
      (mul_le_mul_of_nonneg_left (le _ _) pb)).trans_eq (by ring)
  apply (cutAbs_le_iff (show 0≤2*(a+b) from mul_nonneg ((pos 0).trans (limit_mark em 0 r s)) (BracketedReal.add_nonneg pa pb))).mpr
  change A 0-((1-a-b)*A 0+(a*A i.succ+b*A j.succ))≤_ ∧
    -(A 0-((1-a-b)*A 0+(a*A i.succ+b*A j.succ)))≤_
  constructor
  · exact (show _=a*(A 0-A i.succ)+b*(A 0-A j.succ) by ring).trans_le (f _ _ _ _)
  exact (show _=a*(A i.succ-A 0)+b*(A j.succ-A 0) by ring).trans_le (f _ _ _ _)

theorem realize_side {v : Sector} (h : valid v) {t : C} (p : 0<t) (l : 96*t≤1) :
    ∃ d : ProjectiveTree 4, d.val=affine em v.i v.j (t*ev v.a) (t*ev v.b) ∧
      coordinates d.val=weights v t ∧ distance (mark em 0).val d.val≤1152*t := by
  obtain ⟨a,b,c⟩ := valid_scale em h p
  have z : 0≤1-t*ev v.a-t*ev v.b := by rw [sub_sub];exact sub_nonneg.mpr (c.trans l)
  have nn (m : M) (r s : Fin 4) := (mark em m).property.1.2.2.1 r s
  obtain ⟨x,e,u,w,s⟩ := realize em h.1 a.le b (fun r k =>
    BracketedReal.add_nonneg (mul_nonneg z (nn _ r k)) (BracketedReal.add_nonneg (mul_nonneg a.le (nn _ r k)) (mul_nonneg b (nn _ r k))))
  refine ⟨x,e,?_,?_⟩
  · have g := supported_eq ((petersen _ _).mp h.1).1 (coordinates x.val) s
    unfold weight at u w
    rwa [u,w] at g
  apply (source_distance_le_of_coordinate_bound (mark em 0).val x.val
    (mark em 0).property.1 x.property.1 (D:=2*(t*ev v.a+t*ev v.b))
    (fun r k => by rw [e];exact near em a.le b r k)).trans
  rw [nsmul_eq_mul,upperPairs_length,show Nat.choose 4 2=6 by decide,Nat.cast_ofNat]
  have pc := (pos6 : 0<(6:C)).le
  have p2 : 0≤(2:C) := by rw [show (2:C)=1+1 by ring];exact BracketedReal.add_nonneg CutAtomCompletion.one_positive.le CutAtomCompletion.one_positive.le
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c p2) pc).trans_eq (by ring)

/-- Explicit distinct trees on the two prescribed cells with a common image. -/
theorem collision (i : Case) {t : C} (p : 0<t) (l : 96*t≤1) :
    ∃ x y : ProjectiveTree 4, x≠y ∧ model i x=model i y ∧
      x.val=affine em (left i).i (left i).j (t*ev (left i).a) (t*ev (left i).b) ∧
      y.val=affine em (right i).i (right i).j (t*ev (right i).a) (t*ev (right i).b) ∧
      distance (mark em 0).val x.val≤1152*t ∧ distance (mark em 0).val y.val≤1152*t := by
  obtain ⟨a,b,_,_,e⟩ := crosses i
  obtain ⟨x,f,h,u⟩ := realize_side em a p l
  obtain ⟨y,g,k,v⟩ := realize_side em b p l
  refine ⟨x,y,fun r => weight_ne em i p (h.symm.trans (r.symm ▸ k)),grow_inj ?_,f,g,u,v⟩
  rw [images i _ _ h,images i _ _ k,e]

theorem arbitrarily_close {f : ProjectiveTree 4 → F} (u : CyclicData em f) (p : PreservesFullCells f)
    {ε : C} (h : 0<ε) :
    ∃ x y : ProjectiveTree 4, x≠y ∧ f x=f y ∧
      distance (star em four).val x.val<ε ∧ distance (star em four).val y.val<ε := by
  obtain ⟨i,rfl⟩ := exhaustive em u p
  have u1 : 0<(96:C) := by exact Quartic.castPos (by decide : (0:Int)<96)
  have u2 : 0<(1152:C) := by exact Quartic.castPos (by decide : (0:Int)<1152)
  obtain ⟨pδ,k⟩ := half_inside em h
  obtain ⟨a,pa,y⟩ := divide_pos em u1 CutAtomCompletion.one_positive
  obtain ⟨b,pb,z⟩ := divide_pos em u2 pδ
  obtain ⟨t,pt,sa,sb,_⟩ := smaller em pa pb pa
  have r := (mul_le_mul_of_nonneg_left sa u1.le).trans_eq y
  have w := ((mul_le_mul_of_nonneg_left sb u2.le).trans_eq z).trans_lt k
  obtain ⟨x,y,n,e,_,_,i1,i2⟩ := collision em i pt r
  exact ⟨x,y,n,e,i1.trans_lt w,i2.trans_lt w⟩

end PHI1Paper.CyclicEight
