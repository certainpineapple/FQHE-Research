import FQHEResearch.ChargedB06Certificate

/-! Paper III, B.29 at N = 4, f = 4, D = 6. Entries in the two sparse
triangles are (16-bit column, 8-bit coefficient) modulo 199. The last
two words store the positive and negative parts of the integer vectors.
All entries and every original equation are checked by the kernel. -/

namespace FQHEResearch.TwoHoles.D6

open ChargedB06

set_option maxRecDepth 2048
set_option maxHeartbeats 4000000

def columns := tabulate 7
    0x301000000001111000000001030000000010102000000002002000000000220000000010021
    7 17
    0x200030000000000010000
    0x40000000000000000000000000000000300060002000100050000

def targets := tabulate 5
    0x211000000001021000000001102000000000130000000010012
    5 11
    0x0
    0x2000000010000000000030000000000040000

def triangular := getRow
    0xD000A0007000400020000
    0xC50006C10005640004C30005C60004040003C50005C30003C40002C40004C10001C50003C50000

def earlier := getRow
    0x200010000000000000000
    0xA60001020000

def positive := atBits 96
    0x300000000000000000000000000000000000100000000000C00000000000C000000000003000000000004000000000000000000000000000000000000000000000000000000000000000000000000

def negative := atBits 96
    0x4000000000006000000000006000000000006000000000003000000000004

def data : Data :=
  ⟨4, 4, 6, 5, 2, columns, targets, triangular, earlier, positive, negative⟩

theorem columns_ok : columns.check 4 4 6 0 = true := by decide +kernel
theorem rows_ok : targets.check 4 4 5 1 = true := by decide +kernel
theorem bounds_ok : run data.bounds 0 7 = true := by decide +kernel
theorem free_ok : run data.free 0 2 = true := by decide +kernel
theorem equations : run data.test 0 5 = true := by decide +kernel

theorem verified : data.Verified :=
  ⟨rfl, by decide, columns_ok, rows_ok, bounds_ok, free_ok, equations⟩

end FQHEResearch.TwoHoles.D6
