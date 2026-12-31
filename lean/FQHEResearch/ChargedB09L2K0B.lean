import FQHEResearch.ChargedB09L2

/-! Electronic coefficients for spin 2, ordinary rows. -/

namespace FQHEResearch.ChargedB09.L2K0
open L2

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def r16 := unpack 112 0 0x0

theorem get16 : ordinary e16 = r16 := by
  apply eq_of_beq
  decide +kernel

def r17 := unpack 112 0 0x0

theorem get17 : ordinary e17 = r17 := by
  apply eq_of_beq
  decide +kernel

def r18 := unpack 112 0 0x0

theorem get18 : ordinary e18 = r18 := by
  apply eq_of_beq
  decide +kernel

def r19 := unpack 112 0 0x0

theorem get19 : ordinary e19 = r19 := by
  apply eq_of_beq
  decide +kernel

def r20 := unpack 112 0 0x0

theorem get20 : ordinary e20 = r20 := by
  apply eq_of_beq
  decide +kernel

def r21 := unpack 112 0 0x0

theorem get21 : ordinary e21 = r21 := by
  apply eq_of_beq
  decide +kernel

def r22 := unpack 112 0 0x0

theorem get22 : ordinary e22 = r22 := by
  apply eq_of_beq
  decide +kernel

def r23 := unpack 112 0 0x0

theorem get23 : ordinary e23 = r23 := by
  apply eq_of_beq
  decide +kernel

def r24 := unpack 112 0 0x0

theorem get24 : ordinary e24 = r24 := by
  apply eq_of_beq
  decide +kernel

def r25 := unpack 112 0 0x0

theorem get25 : ordinary e25 = r25 := by
  apply eq_of_beq
  decide +kernel

def r26 := unpack 112 4 0x315A4700003F3FFFF000000000002CF73B1000377FFFF00000000000044AA200002FBFFFF0000000000003E8FA000027FFFFF

theorem get26 : ordinary e26 = r26 := by
  apply eq_of_beq
  decide +kernel

def r27 := unpack 112 4 0x7AD5510003F3FFFF0000000000007AD550000377FFFF0000000000000AAE610002FBFFFF0000000000000AAE6100027FFFFF

theorem get27 : ordinary e27 = r27 := by
  apply eq_of_beq
  decide +kernel

end FQHEResearch.ChargedB09.L2K0
