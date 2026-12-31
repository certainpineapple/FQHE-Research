import FQHEResearch.ChargedB09L2

/-! Electronic coefficients for spin 2, one row in level 2. -/

namespace FQHEResearch.ChargedB09.L2K2
open L2

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def u8 := unpack 112 8 0xAD5738A410007F8FFFF000000000117E3BBC00007D9FFFF000000000129F95F400007BAFFFF00000000001E121EC000079BFFFF000000000129F95F4000077CFFFF00000000001E121EC000075DFFFF00000000002261B26000073EFFFF000000000003783EA100071FFFFF
private theorem u8_eq : oneSide 2 [8,2,1,0] [9,13,16,17] = u8 := by
  apply eq_of_beq
  decide +kernel
def v8 := unpack 112 0 0x0
private theorem v8_eq : oneSide 2 [9,13,16,17] [8,2,1,0] = v8 := by
  rw [oneSide, show minor 2 [8,2,1,0] 0 = [] by decide +kernel, contract_nil]
  rfl
def r8 := u8 ++ v8

theorem get8 : single 2 e8 = r8 :=
  congrArg₂ List.append u8_eq v8_eq

def u9 := unpack 112 8 0x2DD798800007F8FFFF000000000004A053810007D9FFFF000000000016EBCC410007BAFFFF0000000000025029C100079BFFFF000000000016EBCC4100077CFFFF0000000000025029C100075DFFFF00000000000B75E62100073EFFFF0000000000012814E000071FFFFF
private theorem u9_eq : oneSide 2 [7,2,1,0] [10,13,16,17] = u9 := by
  apply eq_of_beq
  decide +kernel
def v9 := unpack 112 0 0x0
private theorem v9_eq : oneSide 2 [10,13,16,17] [7,2,1,0] = v9 := by
  rw [oneSide, show minor 2 [7,2,1,0] 0 = [] by decide +kernel, contract_nil]
  rfl
def r9 := u9 ++ v9

theorem get9 : single 2 e9 = r9 :=
  congrArg₂ List.append u9_eq v9_eq

def r10 : Row := []

theorem get10 : single 2 e10 = r10 :=
  single_nil (by decide +kernel) (by decide +kernel)

def r11 : Row := []

theorem get11 : single 2 e11 = r11 :=
  single_nil (by decide +kernel) (by decide +kernel)

def u12 := unpack 112 8 0xFC8A8EF800007F8FFFF000000000197C5E4810007D9FFFF00000000004809A6810007BAFFFF00000000000745158100079BFFFF0000000003ED40D94100077CFFFF0000000000657294C100075DFFFF00000000006581F64100073EFFFF00000000000A3E6FC000071FFFFF
private theorem u12_eq : oneSide 2 [8,2,1,0] [10,12,16,17] = u12 := by
  apply eq_of_beq
  decide +kernel
def v12 := unpack 112 0 0x0
private theorem v12_eq : oneSide 2 [10,12,16,17] [8,2,1,0] = v12 := by
  rw [oneSide, show minor 2 [8,2,1,0] 0 = [] by decide +kernel, contract_nil]
  rfl
def r12 := u12 ++ v12

theorem get12 : single 2 e12 = r12 :=
  congrArg₂ List.append u12_eq v12_eq

def u13 := unpack 112 8 0x1D0F878800007F8FFFF00000000002EEC73810007D9FFFF0000000000E87C3C410007BAFFFF0000000000177639C100079BFFFF00000000005EF572C000077CFFFF000000000009953F4000075DFFFF00000000002F7AB96000073EFFFF000000000004CA9FA100071FFFFF
private theorem u13_eq : oneSide 2 [7,2,1,0] [11,12,16,17] = u13 := by
  apply eq_of_beq
  decide +kernel
def v13 := unpack 112 0 0x0
private theorem v13_eq : oneSide 2 [11,12,16,17] [7,2,1,0] = v13 := by
  rw [oneSide, show minor 2 [7,2,1,0] 0 = [] by decide +kernel, contract_nil]
  rfl
def r13 := u13 ++ v13

theorem get13 : single 2 e13 = r13 :=
  congrArg₂ List.append u13_eq v13_eq

end FQHEResearch.ChargedB09.L2K2
