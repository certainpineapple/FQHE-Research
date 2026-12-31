import FQHEResearch.ChargedB09Cross3
import FQHEResearch.ChargedB09Ends3
import FQHEResearch.ChargedB09Split
import FQHEResearch.ChargedB09States
import FQHEResearch.ChargedB09Test
import FQHEResearch.ChargedB09Dot

/-! Projection of the two-promotion witness at singlet probe 3. -/

namespace FQHEResearch.ChargedB09.Point3
open Cross3 Ends3

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

variable {K : Type*} [CommRing K]

theorem middle (x : ℕ → K) :
    pairing x (block 2 [8,5,1,0] [9,12,16,17] 1 1) =
      pairing x value := by
  rw [block, first, second, joined_eq, ← collect, pairing_combine]
  unfold joined batches
  simp only [List.flatMap_cons, List.flatMap_nil, List.flatten_cons, List.flatten_nil,
    step0, step1, step2, step3, step4, step5, step6, step7, step8, step9]

def result := end0 ++ value ++ end1

theorem projection (x : ℕ → K) :
    pairing x (double p3) = pairing x result := by
  simp only [double,p3,pairing_append,side0,side1,middle,result]

theorem evaluated : dot result States.d = -4022612002436591358758880000 := by
  decide +kernel

theorem read : pairing (liftRows (ket K States.d)) (double p3) =
    -4022612002436591358758880000 := by
  rw [projection, ← dot_eq, evaluated]
  norm_cast

end FQHEResearch.ChargedB09.Point3
