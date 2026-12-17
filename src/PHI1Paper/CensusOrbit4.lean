module
public import PHI1Paper.CensusConjugacy
public import PHI1Paper.CensusAll4

@[expose] public section
namespace PHI1Paper.Orbit4
open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Paper TreeEquivariantExistence
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
attribute [local instance 3500] PHI1Paper.SupportedClosure.leafGroup

open Census Table4 List4 All4

def actionRows (i : ℕ) : ℕ :=
  (if i < 5 then (if i < 2 then (if i < 1 then 0x0 else 0x20206060909060603030e0e09090e0e0101020203030101) else (if i < 3 then 0xa0a0a0a0a0a1818181818180f0f0f0f0f0f040404040404 else (if i < 4 then 0xb0b0b0b0b0b191919191919101010101010050505050505 else 0x111107070c0c07070c0c11110c0c1111070711110c0c0707))) else (if i < 8 then (if i < 6 then 0x141408080d0d08080d0d14140d0d1414080814140d0d0808 else (if i < 7 then 0x161b1b1216121b1212161b161216161b121b1b1616121b12 else 0x131313131313131313131313131313131313131313131313)) else (if i < 9 then 0x171c1c1517151c1515171c171517171c151c1c1717151c15 else (if i < 10 then 0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a else 0x1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d))))

def orbits : Orbits :=
  ⟨11,byte 0x1d1a151312080705040100,byte 0xa0806090302080608050706040302010504030201050401030201010100,byte 0x171616171111171714171714170b0b0d131317171315151505050f170717,tab actionRows⟩

set_option maxHeartbeats 20000000 in
theorem orbits_checked : orbitTest model data orbits=true := by decide +kernel

theorem classes (em : ∀ P : Prop, P ∨ ¬P) :
    ∃ r : Fin 11 → Subgroup (Leaf 4), ∀ H, ∃! k, Conjugate (r k) H :=
  ⟨_,(orbits_ok orbits_checked).classes catalog (Catalog.exhaustive em catalog extended)⟩

theorem census (em : ∀ P : Prop, P ∨ ¬P) :
    (∃ f : Fin 30 → Subgroup (Leaf 4), Function.Bijective f) ∧
    (∃ r : Fin 11 → Subgroup (Leaf 4), ∀ H, ∃! k, Conjugate (r k) H) ∧
    (∀ H : Subgroup (Leaf 4), TreeFreePairClosure.orbitClosure H=H ↔
      H≠FiniteEvenPermutations.alternating 4) :=
  ⟨subgroups em,classes em,SupportedClosure.closed_iff_ne_alternating em (by decide) (by decide)⟩

end PHI1Paper.Orbit4
