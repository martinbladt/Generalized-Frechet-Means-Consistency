module

public import PHI1Paper.FreePairOrbitClosure
public import PHI1ACFree.LatticeUltrametricSource
public import PHI1ACFree.Native.ChoiceFreeSimpleIntegral

@[expose] public section

/-! # Actual integer colours for finite unordered-pair orbits

Each free orbit receives one plus its least literal pair code.  Least
witnesses and the finite table are constructed inside Prop by induction.
The resulting symmetric integer matrix has exactly the orbit-closure
stabilizer and is zero at every prescribed entry.
-/

namespace PHI1Paper.FiniteOrbitColors

open PhiMeans.ChoiceFree PHI1ACFree FreePairOrbitClosure

theorem exists_least_nat (em : ∀ P : Prop, P ∨ ¬P) (P : ℕ → Prop)
    (b : ℕ) (hb : P b) : ∃ a, P a ∧ ∀ k, P k → a≤k := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rcases em (∃ k, k<b ∧ P k) with hsmall | hsmall
    · obtain ⟨k,hk,hPk⟩ := hsmall
      exact ih k hk hPk
    · refine ⟨b,hb,?_⟩
      intro k hk
      by_cases hbk : b≤k
      · exact hbk
      · exact False.elim (hsmall ⟨k,Nat.lt_of_not_ge hbk,hk⟩)

def pairCode {m : ℕ} (i j : Fin m) : ℕ := ((finProductEquiv m m) (i,j)).val

theorem pairCode_injective {m : ℕ} {i j k l : Fin m}
    (h : pairCode i j=pairCode k l) : i=k ∧ j=l := by
  have he : (finProductEquiv m m) (i,j)=(finProductEquiv m m) (k,l) := Fin.ext h
  have hh := (finProductEquiv m m).injective he
  exact ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩

variable {G : Type*} [Group G] {m : ℕ} [MulAction G (Fin m)]

def LeastCode (H : Subgroup G) (i j : Fin m) (c : ℕ) : Prop :=
  (∃ a b : Fin m, SameOrbit H i j a b ∧ pairCode a b=c) ∧
    ∀ a b : Fin m, SameOrbit H i j a b → c≤pairCode a b

theorem exists_leastCode (em : ∀ P : Prop, P ∨ ¬P)
    (H : Subgroup G) (i j : Fin m) : ∃ c, LeastCode H i j c := by
  let P := fun c => ∃ a b : Fin m, SameOrbit H i j a b ∧ pairCode a b=c
  have hp : P (pairCode i j) := ⟨i,j,sameOrbit_refl H i j,rfl⟩
  obtain ⟨c,hc,hmin⟩ := exists_least_nat em P (pairCode i j) hp
  exact ⟨c,hc,fun a b hab => hmin (pairCode a b) ⟨a,b,hab,rfl⟩⟩

theorem leastCode_eq_iff (H : Subgroup G) {i j k l : Fin m} {c d : ℕ}
    (hc : LeastCode H i j c) (hd : LeastCode H k l d) :
    c=d ↔ SameOrbit H i j k l := by
  constructor
  · intro he
    obtain ⟨a,b,hab,hc'⟩ := hc.1
    obtain ⟨u,v,huv,hd'⟩ := hd.1
    have hcode : pairCode a b=pairCode u v := hc'.trans (he.trans hd'.symm)
    obtain ⟨ha,hb⟩ := pairCode_injective hcode
    rw [ha,hb] at hab
    exact sameOrbit_trans H hab (sameOrbit_symm H huv)
  · intro hij
    obtain ⟨a,b,hab,hc'⟩ := hc.1
    obtain ⟨u,v,huv,hd'⟩ := hd.1
    apply Nat.le_antisymm
    · exact (hc.2 u v (sameOrbit_trans H hij huv)).trans_eq hd'
    · exact (hd.2 a b (sameOrbit_trans H (sameOrbit_symm H hij) hab)).trans_eq hc'

def EntryColor (F : Fin m → Fin m → Prop) (H : Subgroup G)
    (i j : Fin m) (c : ℕ) : Prop :=
  (¬F i j → c=0) ∧ (F i j → ∃ k, LeastCode H i j k ∧ c=k+1)

theorem exists_entryColor (em : ∀ P : Prop, P ∨ ¬P)
    (F : Fin m → Fin m → Prop) (H : Subgroup G) (i j : Fin m) :
    ∃ c, EntryColor F H i j c := by
  rcases em (F i j) with hf | hf
  · obtain ⟨k,hk⟩ := exists_leastCode em H i j
    exact ⟨k+1,fun hn => False.elim (hn hf),fun _ => ⟨k,hk,rfl⟩⟩
  · exact ⟨0,fun _ => rfl,fun h => False.elim (hf h)⟩

theorem exists_colour_table (em : ∀ P : Prop, P ∨ ¬P)
    (F : Fin m → Fin m → Prop) (H : Subgroup G) :
    ∃ C : Fin m → Fin m → ℕ, ∀ i j, EntryColor F H i j (C i j) := by
  have hr : ∀ i : Fin m, ∃ c : Fin m → ℕ, ∀ j, EntryColor F H i j (c j) :=
    fun i => LatticeSource.finite_choice _ (exists_entryColor em F H i)
  exact LatticeSource.finite_choice _ hr

theorem colour_eq_iff_orbit (F : Fin m → Fin m → Prop) (H : Subgroup G)
    (C : Fin m → Fin m → ℕ) (hC : ∀ i j, EntryColor F H i j (C i j))
    {i j k l : Fin m} (hij : F i j) (hkl : F k l) :
    C i j=C k l ↔ SameOrbit H i j k l := by
  obtain ⟨c,hc,hc'⟩ := (hC i j).2 hij
  obtain ⟨d,hd,hd'⟩ := (hC k l).2 hkl
  rw [hc',hd',Nat.add_right_cancel_iff]
  exact leastCode_eq_iff H hc hd

theorem colour_symmetric (em : ∀ P : Prop, P ∨ ¬P)
    (F : Fin m → Fin m → Prop) (hF : ∀ i j, F i j ↔ F j i) (H : Subgroup G)
    (C : Fin m → Fin m → ℕ) (hC : ∀ i j, EntryColor F H i j (C i j)) :
    ∀ i j, C i j=C j i := by
  intro i j
  rcases em (F i j) with hij | hij
  · exact (colour_eq_iff_orbit F H C hC hij ((hF i j).mp hij)).mpr
      (sameOrbit_swap_target H (sameOrbit_refl H i j))
  · rw [(hC i j).1 hij,(hC j i).1 (fun h => hij ((hF i j).mpr h))]

theorem colour_stabilizer_eq_closure (em : ∀ P : Prop, P ∨ ¬P)
    (F : Fin m → Fin m → Prop)
    (hF : ∀ g : G, ∀ i j, F (g•i) (g•j) ↔ F i j) (H : Subgroup G)
    (C : Fin m → Fin m → ℕ) (hC : ∀ i j, EntryColor F H i j (C i j)) :
    FiniteGramStabilizer.stabilizer (G := G) C=closure F hF H := by
  apply Subgroup.ext
  intro g
  constructor
  · intro hg i j hij
    exact (colour_eq_iff_orbit F H C hC hij ((hF g i j).mpr hij)).mp (hg i j).symm
  · intro hg i j
    rcases em (F i j) with hij | hij
    · exact ((colour_eq_iff_orbit F H C hC hij ((hF g i j).mpr hij)).mpr (hg i j hij)).symm
    · have hgj : ¬F (g•i) (g•j) := fun h => hij ((hF g i j).mp h)
      rw [(hC _ _).1 hgj,(hC _ _).1 hij]

/-- The orbit-colouring conclusion is constructed, not supplied as a hypothesis. -/
theorem exists_symmetric_colour_matrix (em : ∀ P : Prop, P ∨ ¬P)
    (F : Fin m → Fin m → Prop) (hs : ∀ i j, F i j ↔ F j i)
    (hF : ∀ g : G, ∀ i j, F (g•i) (g•j) ↔ F i j) (H : Subgroup G) :
    ∃ C : Fin m → Fin m → ℕ,
      (∀ i j, C i j=C j i) ∧ (∀ i j, ¬F i j → C i j=0) ∧
      FiniteGramStabilizer.stabilizer (G := G) C=closure F hF H := by
  obtain ⟨C,hC⟩ := exists_colour_table em F H
  exact ⟨C,colour_symmetric em F hs H C hC,fun i j => (hC i j).1,
    colour_stabilizer_eq_closure em F hF H C hC⟩

end PHI1Paper.FiniteOrbitColors
