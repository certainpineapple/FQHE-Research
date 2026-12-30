import FQHEResearch.ChargedB06Certificate

/-! Paper III, B.29 at N = 4, f = 4, D = 8. Entries in the two sparse
triangles are (16-bit column, 8-bit coefficient) modulo 199. The last
two words store the positive and negative parts of the integer vectors.
All entries and every original equation are checked by the kernel. -/

namespace FQHEResearch.TwoHoles.D8

open ChargedB06

set_option maxRecDepth 2048
set_option maxHeartbeats 4000000

def columns := tabulate 8
    0x11011000000002101000000001210000000000400000000002020000000010201000000020002000000010120
    11 17
    0x1000300000000000200020000000000000001
    0x30000000000000000000000000002000100040007000500000006

def targets := tabulate 7
    0x1201000000002011000000000310000000001120000000010111000000011002000000010030
    7 17
    0x3000100020002
    0x30005000000000000000000000000000000000000000600040002000100000000

def triangular := getRow
    0xD000C000900070005000300010000
    0x5C0006BF0007C50006860005BE0005C50004C30005C40003C40007C50002C50007C30001C10000

def earlier := getRow
    0x50003000200020001000000000000
    0x310005020002850003430000A60000

def positive := atBits 48
    0x200000000000000000000000C000000000000000000000000000000000000000000000000000000000000

def negative := atBits 48
    0x36000000000010000000000003000000000001000000000000

def data : Data :=
  ⟨4, 4, 8, 7, 1, columns, targets, triangular, earlier, positive, negative⟩

theorem columns_ok : columns.check 4 4 8 0 = true := by decide +kernel
theorem rows_ok : targets.check 4 4 7 1 = true := by decide +kernel
theorem bounds_ok : run data.bounds 0 8 = true := by decide +kernel
theorem free_ok : run data.free 0 1 = true := by decide +kernel
theorem equations : run data.test 0 7 = true := by decide +kernel

theorem verified : data.Verified :=
  ⟨rfl, by decide, columns_ok, rows_ok, bounds_ok, free_ok, equations⟩

end FQHEResearch.TwoHoles.D8
