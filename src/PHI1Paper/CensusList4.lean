module
public import PHI1Paper.CensusGroups
public import PHI1Paper.CensusTable4

@[expose] public section
namespace PHI1Paper.List4
open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Paper TreeEquivariantExistence
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
attribute [local instance 3500] PHI1Paper.SupportedClosure.leafGroup

open Census Table4

def items (i : ℕ) : List ℕ :=
  (if i < 15 then (if i < 7 then (if i < 3 then (if i < 1 then [0] else (if i < 2 then [0, 1] else [0, 2])) else (if i < 5 then (if i < 4 then [0, 4] else [0, 3, 5]) else (if i < 6 then [0, 1, 2, 3, 4, 5] else [0, 6]))) else (if i < 11 then (if i < 9 then (if i < 8 then [0, 7] else [0, 1, 6, 7]) else (if i < 10 then [0, 12] else [0, 8, 14])) else (if i < 13 then (if i < 12 then [0, 2, 6, 8, 12, 14] else [0, 16]) else (if i < 14 then [0, 4, 12, 16] else [0, 18])))) else (if i < 22 then (if i < 18 then (if i < 16 then [0, 13, 19] else (if i < 17 then [0, 1, 12, 13, 18, 19] else [0, 20])) else (if i < 20 then (if i < 19 then [0, 11, 15, 20] else [0, 7, 16, 20]) else (if i < 21 then [0, 2, 18, 20] else [0, 2, 7, 11, 15, 16, 18, 20]))) else (if i < 26 then (if i < 24 then (if i < 23 then [0, 7, 17, 21] else [0, 1, 6, 7, 16, 17, 20, 21]) else (if i < 25 then [0, 10, 22] else [0, 4, 6, 10, 18, 22])) else (if i < 28 then (if i < 27 then [0, 3, 5, 7, 8, 10, 13, 14, 16, 19, 20, 22] else [0, 9, 16, 23]) else (if i < 29 then [0, 4, 7, 9, 12, 16, 20, 23] else [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23])))))

def masks (i : ℕ) : ℕ :=
  (if i < 15 then (if i < 7 then (if i < 3 then (if i < 1 then 0x1 else (if i < 2 then 0x3 else 0x5)) else (if i < 5 then (if i < 4 then 0x11 else 0x29) else (if i < 6 then 0x3f else 0x41))) else (if i < 11 then (if i < 9 then (if i < 8 then 0x81 else 0xc3) else (if i < 10 then 0x1001 else 0x4101)) else (if i < 13 then (if i < 12 then 0x5145 else 0x10001) else (if i < 14 then 0x11011 else 0x40001)))) else (if i < 22 then (if i < 18 then (if i < 16 then 0x82001 else (if i < 17 then 0xc3003 else 0x100001)) else (if i < 20 then (if i < 19 then 0x108801 else 0x110081) else (if i < 21 then 0x140005 else 0x158885))) else (if i < 26 then (if i < 24 then (if i < 23 then 0x220081 else 0x3300c3) else (if i < 25 then 0x400401 else 0x440451)) else (if i < 28 then (if i < 27 then 0x5965a9 else 0x810201) else (if i < 29 then 0x911291 else 0xffffff)))))

def data : Data := ⟨30,items,masks⟩
theorem rows_checked : allRows model data=true := by decide +kernel
theorem catalog : Catalog model data := catalog_ok rows_checked

end PHI1Paper.List4
