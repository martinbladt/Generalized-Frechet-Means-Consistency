module
public import PHI1Paper.TreeRayCoordinateBridge
public import PHI1Paper.ProperTreeSymmetry
public import PHI1Paper.CrossingRegions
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

local instance (priority := 4000) smallAll {m : ℕ} (R : Fin m → Prop) [DecidablePred R] :
    Decidable (∀ i, R i) := ClusterHeights.finiteAll R (fun _ => inferInstance)
local instance (priority := 4000) smallSome {m : ℕ} (R : Fin m → Prop) [DecidablePred R] :
    Decidable (∃ i, R i) := ClusterHeights.finiteAny R (fun _ => inferInstance)
def label (i : V) : Mask 4 := match i.val with
  | 0 => (true,true,false,false,PUnit.unit)
  | 1 => (true,false,true,false,PUnit.unit)
  | 2 => (true,false,false,true,PUnit.unit)
  | 3 => (false,true,true,false,PUnit.unit)
  | 4 => (false,true,false,true,PUnit.unit)
  | 5 => (false,false,true,true,PUnit.unit)
  | 6 => (true,true,true,false,PUnit.unit)
  | 7 => (true,true,false,true,PUnit.unit)
  | 8 => (true,false,true,true,PUnit.unit)
  | _ => (false,true,true,true,PUnit.unit)

def lo (i : V) : Z := match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 1
  | 5 => 2
  | 6 => 3
  | 7 => 2
  | 8 => 1
  | _ => 0

def hi (i : V) : Z := match i.val with
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 2
  | 4 => 3
  | 5 => 3
  | 6 => 4
  | 7 => 4
  | 8 => 4
  | _ => 4


def has (a : V) (x : Z) := x=lo a ∨ x=hi a
def apart (a b : V) := ¬has b (lo a) ∧ ¬has b (hi a)
instance dh (a : V) (x : Z) : Decidable (has a x) := by unfold has;infer_instance
instance da (a b : V) : Decidable (apart a b) := by unfold apart;infer_instance

theorem label_proper : ∀ i, Proper (label i) := by decide
theorem label_inj : ∀ i j, label i=label j → i=j := by decide
theorem label_onto : ∀ i : Fin (ProperClusterIndex.size 4), ∃ j, label j=cluster i := by
  change ∀ i : Fin 10, ∃ j, label j=cluster (n:=4) i
  decide

theorem label_all (A : Mask 4) (h : Proper A) : ∃! v, label v=A := by
  obtain ⟨j,l⟩ := label_onto (clusterIndex A h)
  rw [cluster_clusterIndex] at l
  exact ⟨j,l,fun k e => label_inj _ _ (e.trans l.symm)⟩

theorem distinct : ∀ a, lo a≠hi a := by decide
theorem apart_iff (a b : V) : apart a b ↔ ∀ x, has a x → ¬has b x := by
  constructor
  · rintro ⟨u,v⟩ x (rfl|rfl)
    · exact u
    exact v
  exact fun h => ⟨h _ (.inl rfl),h _ (.inr rfl)⟩
theorem apart_symm : ∀ a b, apart a b ↔ apart b a := by decide

def pair (x y : Z) : V :=
  match (min x y).val,(max x y).val with
  | 0, 1 => 0
  | 0, 2 => 1
  | 0, 3 => 2
  | 1, 2 => 3
  | 1, 3 => 4
  | 2, 3 => 5
  | 3, 4 => 6
  | 2, 4 => 7
  | 1, 4 => 8
  | 0, 4 => 9

  | _, _ => 0
theorem pair_spec : ∀ x y, x≠y → ∀ z, has (pair x y) z ↔ z=x ∨ z=y := by decide
theorem pair_id : ∀ v, pair (lo v) (hi v)=v := by decide
theorem contains_two : ∀ (v : V) (x y : Z), x≠y → has v x → has v y → v=pair x y := by decide
theorem has_ext {a b : V} (h : ∀ i, has a i ↔ has b i) : a=b := by
  exact (pair_id a).symm.trans (contains_two b _ _ (distinct a)
    ((h _).mp (.inl rfl)) ((h _).mp (.inr rfl))).symm

theorem petersen : ∀ a b, apart a b ↔ a≠b ∧ Compat (label a) (label b) := by
  have t : ∀ a b, apart a b ↔ a≠b ∧ ¬(0<Crossing.sizeOfRegion (label a) (label b) true false ∧
      0<Crossing.sizeOfRegion (label a) (label b) false true ∧
      0<Crossing.sizeOfRegion (label a) (label b) true true) := by decide
  intro a b
  rw [t,←Crossing.crossing_iff]
  constructor
  · rintro ⟨i,h⟩
    refine ⟨i,?_⟩
    by_cases j : Below (label a) (label b)
    · exact .inr (.inl j)
    by_cases k : Below (label b) (label a)
    · exact .inr (.inr k)
    exact .inl (fun x u v => h (fun r => r.elim (fun f => f x u v) (fun f => f.elim j k)))
  exact fun ⟨i,j⟩ => ⟨i,fun h => h j⟩

theorem no_triangle : ∀ a b c, apart a b → apart a c → apart b c → False := by decide

end PHI1Paper.FourLink
