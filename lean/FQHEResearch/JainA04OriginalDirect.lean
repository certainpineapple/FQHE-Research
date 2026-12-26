import FQHEResearch.JainA04LiteralMatrices

namespace FQHEResearch.JainA04Original
open FQHEResearch.JainTargetTransportActual
open FQHEResearch.JainMixedWeightModel
open FQHEResearch.JainElectronicNativeRows

/-- Extend an internal word by the two fixed endpoint flags of Eq. (7). -/
def extendWord {k : ℕ} (w : Fin k→Bool) (i : Fin (k+2)) : Bool :=
  if h : 0 < i.val ∧ i.val < k+1 then
    w ⟨i.val-1,by omega⟩
  else false

theorem extend_valid {k : ℕ} (w : Fin k→Bool) :
    validWord (active k) (extendWord w) := by
  intro i hi
  have h : ¬(0 < i.val ∧ i.val < k+1) := by simpa [active] using hi
  exact dif_neg h

theorem extend_internal {k : ℕ} (w : Fin k→Bool) :
    internalWord (extendWord w)=w := by
  funext i
  have hi := i.isLt
  have h : 0 < (Fin.castSucc i.succ : Fin (k+2)).val ∧
      (Fin.castSucc i.succ : Fin (k+2)).val < k+1 := by
    change 0 < i.val+1 ∧ i.val+1 < k+1
    omega
  unfold internalWord extendWord
  rw [dif_pos h]
  congr 1

end FQHEResearch.JainA04Original
