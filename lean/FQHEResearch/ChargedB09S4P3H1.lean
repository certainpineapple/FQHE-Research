import FQHEResearch.ChargedB09S4P3H1Data
import FQHEResearch.ChargedB09Split

namespace FQHEResearch.ChargedB09.S4P3H1

theorem value_eq {K : Type*} [CommRing K] (x : ℕ → K) :
    pairing x (contract (lastColumn 4 [9,12,16,17] 1) (minor 4 [8,5,1,0] 0)) =
      pairing x value := by
  rw [partial_eq x 4 1 9 [12,16,17] [8,5,1,0] (by decide) batches cover, ← collect, pairing_combine]
  unfold pieces batches finalPart
  simp only [List.flatMap_cons, List.flatMap_nil, List.flatten_cons,
    List.flatten_nil, Nat.reduceSub, step0, step1, step2, step3, step4, final_step]

end FQHEResearch.ChargedB09.S4P3H1
