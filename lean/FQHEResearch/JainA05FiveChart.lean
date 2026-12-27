import FQHEResearch.JainA05PairResidual

/-! Paper I, §10. Label the two strata by the number of pairs.
In both charts the pair centers come before the singletons. -/

namespace FQHEResearch.JainA05FiveChart
open FQHEResearch.JainA05PairMap
open FQHEResearch.JainA02FirstPairPhysical

def single : Fin 5 → Fin 1 ⊕ Fin 3 :=
  ![.inl 0,.inl 0,.inr 0,.inr 1,.inr 2]

def double : Fin 5 → Fin 2 ⊕ Fin 1 :=
  ![.inl 0,.inl 0,.inl 1,.inl 1,.inr 0]

theorem single_paired : Paired single := by
  constructor <;> intro i <;> fin_cases i <;> decide

theorem double_paired : Paired double := by
  constructor <;> intro i <;> fin_cases i <;> decide

end FQHEResearch.JainA05FiveChart
