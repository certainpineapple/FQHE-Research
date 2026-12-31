import FQHEResearch.ChargedB09L2

/-! Electronic coefficients for spin 2, one row in level 2. -/

namespace FQHEResearch.ChargedB09.L2K2
open L2

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def u20 := unpack 112 8 0x33C3A96A400007F8FFFF00000000053952DBC10007D9FFFF0000000001093ACDC10007BAFFFF00000000001AC42C4100079BFFFF000000001FBBE335C100077CFFFF000000000333D7844100075DFFFF0000000001C3DF718100073EFFFF00000000002D9A128000071FFFFF
private theorem u20_eq : oneSide 2 [9,2,1,0] [10,12,15,17] = u20 := by
  apply eq_of_beq
  decide +kernel
def v20 := unpack 112 0 0x0
private theorem v20_eq : oneSide 2 [10,12,15,17] [9,2,1,0] = v20 := by
  rw [oneSide, show minor 2 [9,2,1,0] 0 = [] by decide +kernel, contract_nil]
  rfl
def r20 := u20 ++ v20

theorem get20 : single 2 e20 = r20 :=
  congrArg₂ List.append u20_eq v20_eq

def u21 := unpack 112 8 0xE7798DF5C10007F8FFFF00000000175C1EC4400007D9FFFF000000000DE40AEC800007BAFFFF000000000166DDDF8000079BFFFF00000000005EF572C100077CFFFF000000000009953F4100075DFFFF00000000002F7AB96100073EFFFF000000000004CA9FA000071FFFFF
private theorem u21_eq : oneSide 2 [9,2,1,0] [10,13,14,17] = u21 := by
  apply eq_of_beq
  decide +kernel
def v21 := unpack 112 0 0x0
private theorem v21_eq : oneSide 2 [10,13,14,17] [9,2,1,0] = v21 := by
  rw [oneSide, show minor 2 [9,2,1,0] 0 = [] by decide +kernel, contract_nil]
  rfl
def r21 := u21 ++ v21

theorem get21 : single 2 e21 = r21 :=
  congrArg₂ List.append u21_eq v21_eq

def u22 := unpack 112 10 0x5744B2C0000BB9FFFF00000000002BA25960000B3DFFFF0000000001DE9BED000007F8FFFF000000000009AC51800007D9FFFF00000000001CCF1F400007BAFFFF0000000000006BAA8100079BFFFF0000000000EF4DF68100077CFFFF000000000004D628C000075DFFFF00000000000E678FA000073EFFFF00000000000035D54000071FFFFF
private theorem u22_eq : oneSide 2 [5,4,1,0] [10,13,16,17] = u22 := by
  apply eq_of_beq
  decide +kernel
def v22 := unpack 112 0 0x0
private theorem v22_eq : oneSide 2 [10,13,16,17] [5,4,1,0] = v22 := by
  rw [oneSide, show minor 2 [5,4,1,0] 0 = [] by decide +kernel, contract_nil]
  rfl
def r22 := u22 ++ v22

theorem get22 : single 2 e22 = r22 :=
  congrArg₂ List.append u22_eq v22_eq

def u23 := unpack 112 10 0x3752682C0000BB9FFFF0000000000B4C52921000B3DFFFF0000000012F676AD000007F8FFFF0000000000621CF1800007D9FFFF00000000012434CF400007BAFFFF000000000004440A8100079BFFFF0000000003DF678F8000077CFFFF00000000001409844100075DFFFF00000000003BAD09E100073EFFFF000000000000DF05C100071FFFFF
private theorem u23_eq : oneSide 2 [5,4,1,0] [11,12,16,17] = u23 := by
  apply eq_of_beq
  decide +kernel
def v23 := unpack 112 0 0x0
private theorem v23_eq : oneSide 2 [11,12,16,17] [5,4,1,0] = v23 := by
  rw [oneSide, show minor 2 [5,4,1,0] 0 = [] by decide +kernel, contract_nil]
  rfl
def r23 := u23 ++ v23

theorem get23 : single 2 e23 = r23 :=
  congrArg₂ List.append u23_eq v23_eq

def u24 := unpack 112 10 0x9D650B881000BB9FFFF00000000012B34AE00000B3DFFFF0000000035F34A6E010007F8FFFF0000000001172379010007D9FFFF00000000033F58F3810007BAFFFF00000000000C22EF0000079BFFFF000000000668F2080100077CFFFF0000000000212A3C0000075DFFFF000000000062C6220000073EFFFF00000000000171240000071FFFFF
private theorem u24_eq : oneSide 2 [5,4,1,0] [11,13,15,17] = u24 := by
  apply eq_of_beq
  decide +kernel
def v24 := unpack 112 0 0x0
private theorem v24_eq : oneSide 2 [11,13,15,17] [5,4,1,0] = v24 := by
  rw [oneSide, show minor 2 [5,4,1,0] 0 = [] by decide +kernel, contract_nil]
  rfl
def r24 := u24 ++ v24

theorem get24 : single 2 e24 = r24 :=
  congrArg₂ List.append u24_eq v24_eq

end FQHEResearch.ChargedB09.L2K2
