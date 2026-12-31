import FQHEResearch.ChargedB09S4P1H0Data
import FQHEResearch.ChargedB09Split

namespace FQHEResearch.ChargedB09.S4P1H0

theorem value_eq {K : Type*} [CommRing K] (x : ℕ → K) :
    pairing x (contract (lastColumn 4 [7,4,1,0] 1) (minor 4 [10,13,16,17] 0)) =
      pairing x value := by
  rw [partial_eq x 4 1 7 [4,1,0] [10,13,16,17] (by decide) batches cover, ← collect, pairing_combine]
  unfold pieces batches finalPart
  simp only [List.flatMap_cons, List.flatMap_nil, List.flatten_cons,
    List.flatten_nil, Nat.reduceSub, step0, step1, step2, final_step]

end FQHEResearch.ChargedB09.S4P1H0
