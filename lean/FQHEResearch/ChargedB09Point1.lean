import FQHEResearch.ChargedB09Cross1
import FQHEResearch.ChargedB09Ends1
import FQHEResearch.ChargedB09Split
import FQHEResearch.ChargedB09States
import FQHEResearch.ChargedB09Test
import FQHEResearch.ChargedB09Dot

/-! Projection of the two-promotion witness at singlet probe 1. -/

namespace FQHEResearch.ChargedB09.Point1
open Cross1 Ends1

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

variable {K : Type*} [CommRing K]

theorem middle (x : ℕ → K) :
    pairing x (block 2 [7,4,1,0] [10,13,16,17] 1 1) =
      pairing x value := by
  rw [block, first, second, joined_eq, ← collect, pairing_combine]
  unfold joined batches
  simp only [List.flatMap_cons, List.flatMap_nil, List.flatten_cons, List.flatten_nil,
    step0, step1]

def result := end0 ++ value ++ end1

theorem projection (x : ℕ → K) :
    pairing x (double p1) = pairing x result := by
  simp only [double,p1,pairing_append,side0,side1,middle,result]

theorem evaluated : dot result States.d = 1035800423188400944294752000 := by
  decide +kernel

theorem read : pairing (liftRows (ket K States.d)) (double p1) =
    1035800423188400944294752000 := by
  rw [projection, ← dot_eq, evaluated]
  norm_cast

end FQHEResearch.ChargedB09.Point1
