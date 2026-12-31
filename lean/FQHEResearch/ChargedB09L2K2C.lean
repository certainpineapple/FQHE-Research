import FQHEResearch.ChargedB09L2

/-! Electronic coefficients for spin 2, one row in level 2. -/

namespace FQHEResearch.ChargedB09.L2K2
open L2

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def u14 := unpack 112 8 0x28EE35E0010007F8FFFF0000000004216F20000007D9FFFF00000000021C4860C00007BAFFFF00000000003686214000079BFFFF00000000127B9120C000077CFFFF0000000001DD7F614000075DFFFF00000000012EE2C1E000073EFFFF00000000001E91032100071FFFFF
private theorem u14_eq : oneSide 2 [9,2,1,0] [10,11,16,17] = u14 := by
  apply eq_of_beq
  decide +kernel
def v14 := unpack 112 0 0x0
private theorem v14_eq : oneSide 2 [10,11,16,17] [9,2,1,0] = v14 := by
  rw [oneSide, show minor 2 [9,2,1,0] 0 = [] by decide +kernel, contract_nil]
  rfl
def r14 := u14 ++ v14

theorem get14 : single 2 e14 = r14 :=
  congrArg₂ List.append u14_eq v14_eq

def u15 := unpack 112 8 0x15AAE714800007F8FFFF00000000022FC777810007D9FFFF000000000253F2BE810007BAFFFF00000000003C243D8100079BFFFF000000000253F2BE8100077CFFFF00000000003C243D8100075DFFFF000000000044C364C100073EFFFF000000000006F07D4000071FFFFF
private theorem u15_eq : oneSide 2 [8,2,1,0] [9,14,15,17] = u15 := by
  apply eq_of_beq
  decide +kernel
def v15 := unpack 112 0 0x0
private theorem v15_eq : oneSide 2 [9,14,15,17] [8,2,1,0] = v15 := by
  rw [oneSide, show minor 2 [8,2,1,0] 0 = [] by decide +kernel, contract_nil]
  rfl
def r15 := u15 ++ v15

theorem get15 : single 2 e15 = r15 :=
  congrArg₂ List.append u15_eq v15_eq

def u16 := unpack 112 8 0x5BAF31010007F8FFFF00000000000940A7000007D9FFFF00000000002DD798800007BAFFFF000000000004A0538000079BFFFF00000000002DD7988000077CFFFF000000000004A0538000075DFFFF000000000016EBCC4000073EFFFF0000000000025029C100071FFFFF
private theorem u16_eq : oneSide 2 [7,2,1,0] [10,14,15,17] = u16 := by
  apply eq_of_beq
  decide +kernel
def v16 := unpack 112 0 0x0
private theorem v16_eq : oneSide 2 [10,14,15,17] [7,2,1,0] = v16 := by
  rw [oneSide, show minor 2 [7,2,1,0] 0 = [] by decide +kernel, contract_nil]
  rfl
def r16 := u16 ++ v16

theorem get16 : single 2 e16 = r16 :=
  congrArg₂ List.append u16_eq v16_eq

def r17 : Row := []

theorem get17 : single 2 e17 = r17 :=
  single_nil (by decide +kernel) (by decide +kernel)

def u18 := unpack 112 8 0x2FAF1D7C00007F8FFFF00000000004CFE92410007D9FFFF00000000030E9762410007BAFFFF00000000004EFA23C100079BFFFF000000000647C01B4000077CFFFF0000000000A24002C000075DFFFF0000000000AD8B9CC000073EFFFF00000000001183854100071FFFFF
private theorem u18_eq : oneSide 2 [8,2,1,0] [10,13,15,17] = u18 := by
  apply eq_of_beq
  decide +kernel
def v18 := unpack 112 0 0x0
private theorem v18_eq : oneSide 2 [10,13,15,17] [8,2,1,0] = v18 := by
  rw [oneSide, show minor 2 [8,2,1,0] 0 = [] by decide +kernel, contract_nil]
  rfl
def r18 := u18 ++ v18

theorem get18 : single 2 e18 = r18 :=
  congrArg₂ List.append u18_eq v18_eq

def u19 := unpack 112 8 0x52ADFC3010007F8FFFF0000000000858045000007D9FFFF0000000002956FE1800007BAFFFF000000000042C0228000079BFFFF00000000009D2C540100077CFFFF00000000000FDC8C0100075DFFFF00000000004E962A0100073EFFFF000000000007EE460000071FFFFF
private theorem u19_eq : oneSide 2 [7,2,1,0] [11,13,15,17] = u19 := by
  apply eq_of_beq
  decide +kernel
def v19 := unpack 112 0 0x0
private theorem v19_eq : oneSide 2 [11,13,15,17] [7,2,1,0] = v19 := by
  rw [oneSide, show minor 2 [7,2,1,0] 0 = [] by decide +kernel, contract_nil]
  rfl
def r19 := u19 ++ v19

theorem get19 : single 2 e19 = r19 :=
  congrArg₂ List.append u19_eq v19_eq

end FQHEResearch.ChargedB09.L2K2
