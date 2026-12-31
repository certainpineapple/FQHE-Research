import FQHEResearch.ChargedB09L1

/-! Electronic coefficients for spin 1, one row in level 2. -/

namespace FQHEResearch.ChargedB09.L1K2
open L1

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def r0 : Row := []

theorem get0 : single 2 e0 = r0 :=
  single_nil (by decide +kernel) (by decide +kernel)

def r1 : Row := []

theorem get1 : single 2 e1 = r1 :=
  single_nil (by decide +kernel) (by decide +kernel)

def r2 : Row := []

theorem get2 : single 2 e2 = r2 :=
  single_nil (by decide +kernel) (by decide +kernel)

def u3 := unpack 112 2 0x729AFD400007BCFFFF00000000000B90D0C000079DFFFF
private theorem u3_eq : oneSide 2 [8,2,1,0] [10,13,16,17] = u3 := by
  apply eq_of_beq
  decide +kernel
def v3 := unpack 112 0 0x0
private theorem v3_eq : oneSide 2 [10,13,16,17] [8,2,1,0] = v3 := by
  rw [oneSide, show minor 2 [8,2,1,0] 0 = [] by decide +kernel, contract_nil]
  rfl
def r3 := u3 ++ v3

theorem get3 : single 2 e3 = r3 :=
  congrArg₂ List.append u3_eq v3_eq

def r4 : Row := []

theorem get4 : single 2 e4 = r4 :=
  single_nil (by decide +kernel) (by decide +kernel)

def r5 : Row := []

theorem get5 : single 2 e5 = r5 :=
  single_nil (by decide +kernel) (by decide +kernel)

def u6 := unpack 112 2 0x40772E7400007BCFFFF0000000000681756C000079DFFFF
private theorem u6_eq : oneSide 2 [9,2,1,0] [10,12,16,17] = u6 := by
  apply eq_of_beq
  decide +kernel
def v6 := unpack 112 0 0x0
private theorem v6_eq : oneSide 2 [10,12,16,17] [9,2,1,0] = v6 := by
  rw [oneSide, show minor 2 [9,2,1,0] 0 = [] by decide +kernel, contract_nil]
  rfl
def r6 := u6 ++ v6

theorem get6 : single 2 e6 = r6 :=
  congrArg₂ List.append u6_eq v6_eq

end FQHEResearch.ChargedB09.L1K2
