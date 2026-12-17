module
public import PHI1Paper.CensusCodes

@[expose] public section
namespace PHI1Paper.Table4
open PhiMeans.ChoiceFree PHI1ACFree
open PHI1Paper TreeEquivariantExistence
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
attribute [local instance 3500] PHI1Paper.SupportedClosure.leafGroup

open Census

def cols (i : ℕ) : ℕ :=
  (if i < 2 then (if i < 1 then 0x30303030303020202020202010101010101000000000000 else 0x2020101030300000101030302020000030302020101) else (if i < 3 then 0x10200010002010003010300000203000302010203010302 else 0x20101000200000101030003020000030203020101030203))

def rows (i : ℕ) : ℕ :=
  (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 0x90a11140d1215100b08130c0f16170e0706030405020100 else (if i < 2 then 0xa091411120d1015080b0c13160f0e170607040302050001 else 0xd110a120914130b100c1508071716060f0e010504000302)) else (if i < 4 then 0x110d120a14090b130c100815170706160e0f050100040203 else (if i < 5 then 0x14120d09110a080c13150b100e06070f1716020001030504 else 0x1214090d0a110c081513100b060e0f071617000203010405))) else (if i < 9 then (if i < 7 then 0x30410150f1614110502170e0d12130c0100090a0b080706 else (if i < 8 then 0x4031510160f111402050e17120d0c1300010a09080b0607 else 0xf10041603151705110e1402011312000d0c070b0a060908)) else (if i < 10 then 0x100f1604150305170e110214130100120c0d0b07060a0809 else (if i < 11 then 0x15160f031004020e171405110c00010d1312080607090b0a else 0x1615030f04100e0214171105000c0d011213060809070a0b)))) else (if i < 18 then (if i < 15 then (if i < 13 then 0x70b0517011316040a0612000315140209080f10110e0d0c else (if i < 14 then 0xb07170513010416060a0012150302140809100f0e110c0d else 0x1050b130717120a040016060914150803020d11100c0f0e)) else (if i < 16 then 0x501130b17070a1200040616140908150203110d0c100e0f else (if i < 17 then 0x17130107050b060012160a040208090314150e0c0d0f1110 else 0x131707010b0500061612040a0802030915140c0e0f0d1011))) else (if i < 21 then (if i < 19 then 0x8060e020c00030f0709010d100405110b0a151617141312 else (if i < 20 then 0x608020e000c0f0309070d01041011050a0b161514171213 else 0xc0e0600080201070f0d03090b05040a1011131716121514)) else (if i < 22 then 0xe0c0006020807010d0f0903050b0a041110171312161415 else (if i < 23 then 0x2000c080e06090d0103070f110a0b100504141213151716 else 0x2080c060e0d0903010f070a11100b0405121415131617)))))

theorem id_perm : perm 4 0=1 := by
  apply Equiv.ext
  intro i
  cases i using Fin.cases with | zero => rfl | succ i => cases i using Fin.cases with | zero => rfl | succ i => cases i using Fin.cases with | zero => rfl | succ i => cases i using Fin.cases with | zero => rfl | succ i => exact Fin.elim0 i

theorem action : images 4 cols=true := by decide +kernel

theorem products : check 24 (verifyRow 4 cols rows)=true := by decide +kernel

def model : Model (Leaf 4) := leafModel 4 cols rows action products id_perm

end PHI1Paper.Table4
