import FQHEResearch.ChargedB06Certificate

/-! Paper III, B.29 at N = 4, f = 4, D = 7. Entries in the two sparse
triangles are (16-bit column, 8-bit coefficient) modulo 199. The last
two words store the positive and negative parts of the integer vectors.
All entries and every original equation are checked by the kernel. -/

namespace FQHEResearch.TwoHoles.D7

open ChargedB06

set_option maxRecDepth 2048
set_option maxHeartbeats 4000000

def columns := tabulate 7
    0x1201000000001120000000010111000000000310000000010030000000002011000000011002
    7 17
    0x3000100020002
    0x50001000000000000000000000000000000000000000600030004000000000002

def targets := tabulate 7
    0x220000000001111000000001030000000000301000000010021000000002002000000010102
    7 17
    0x1000300020000000000000001
    0x400000000000000000000000000000000000300000006000100020005

def triangular := getRow
    0xD000C000A00080006000400020000
    0x20006C500065E0005C10005100004BE0006C60003C30004C600028A0004C50001C50004C40000

def earlier := getRow
    0x60004000200010001000100000000
    0xB60005040003310004650001040002450000

def positive := atBits 0
    0x0

def negative := atBits 0
    0x0

def data : Data :=
  ⟨4, 4, 7, 7, 0, columns, targets, triangular, earlier, positive, negative⟩

theorem columns_ok : columns.check 4 4 7 0 = true := by decide +kernel
theorem rows_ok : targets.check 4 4 6 1 = true := by decide +kernel
theorem bounds_ok : run data.bounds 0 7 = true := by decide +kernel
theorem free_ok : run data.free 0 0 = true := by decide +kernel
theorem equations : run data.test 0 7 = true := by decide +kernel

theorem verified : data.Verified :=
  ⟨rfl, by decide, columns_ok, rows_ok, bounds_ok, free_ok, equations⟩

end FQHEResearch.TwoHoles.D7
