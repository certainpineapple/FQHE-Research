import FQHEResearch.PairedH04Minor

open Matrix Equiv Equiv.Perm
open scoped BigOperators
namespace FQHEResearch.PairedH04
open FQHEResearch.JainSixSlaterSplit
open FQHEResearch.JainSixCanonicalFrame
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainSixBlockDependence
open FQHEResearch.JainSixCoefficientFactor
open FQHEResearch.JainSixExplicitFrames
open FQHEResearch.JainSixInternalReindex
open FQHEResearch.JainSixCommonSums
open FQHEResearch.JainSixNativeRank
open FQHEResearch.JainElectronicSaturation
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainSlaterFrame
open FQHEResearch.JainSlaterFactor
open FQHEResearch.JainSlaterGroups

variable {n q : ℕ} (hn : 4 ≤ n)

variable (M : ℝ) (π : Fin q → Equiv.Perm (Part n)) (m : Part n → ℕ)

theorem minor_agree (r c : Part n) (hr : r ≠ boundary hn true) :
    minor hn true (outputRestrictedMatrix M π m) (switch hn r) c =
      minor hn false (outputRestrictedMatrix M π m) r c := by
  simp only [minor, restrictedSlater, show selectedSet true = S1 by rfl,
    show selectedSet false = S0 by rfl, switch_rows]
  by_cases hc : sixCols c = true
  · simp only [fill,hc,if_true]
    have h (i : Fin 6) : physicalRowFrame hn true i = switch hn r ↔
        physicalRowFrame hn false i = r := by
      rw [← switch_frame, (switch hn).injective.eq_iff]
    simp only [h]
  · by_cases he : r = boundary hn false
    · subst r
      have hh : sixRows S0 (boundary hn false) = true := physicalRowFrame_mem hn false 5
      simp [hh, Ne.symm hc]
    · rw [show switch hn r = r from Equiv.swap_apply_of_ne_of_ne he hr]
      simp only [fill,hc,Bool.false_eq_true,if_false]

theorem seventh_entry (hmin : 6*q ≤ inputExponent π (seventh hn).val)
    (hm : m (seventh hn).val = 6*q+3) (r : Part n) (hr : r ≠ boundary hn true) :
    minor hn false (outputRestrictedMatrix M π m) r (seventh hn).val = 0 := by
  simp only [minor,restrictedSlater,fill,(seventh hn).prop,Bool.false_eq_true,if_false]
  split
  · rename_i h
    have hl : 6 ≤ sortedRowIndex r := by simpa [selectedSet, sixRows,S0] using h
    have hne : sortedRowIndex r ≠ 6 := by
      have hb : sortedRowIndex (boundary hn true) = 6 := by
        simp [boundary, sortedRowIndex, show 3 ≠ n by omega]
      exact hb ▸ (sortedRowIndex_injective n).ne hr
    have hs : 3 < (rowLabel r).val := by
      rw [← sortedRowIndex_weight]
      unfold FQHEResearch.JainRowSaturation.shiftedRow
      omega
    rw [outputRestrictedMatrix, if_neg (by omega)]
  · rfl

theorem boundary_entry (hm : m (seventh hn).val = 6*q+3) :
    (6*(q:ℝ)+3) * minor hn false (outputRestrictedMatrix M π m)
        (boundary hn true) (seventh hn).val =
    (M-1-6*(q:ℝ)) * minor hn true (outputRestrictedMatrix M π m)
        (switch hn (boundary hn true)) (seventh hn).val := by
  have h₁ : sixRows S0 (boundary hn true) = false := by
    simp [sixRows, boundary, S0, sortedRowIndex, show 3 ≠ n by omega]
  have h₂ : sixRows S1 (boundary hn false) = false := upper_rows hn _
  rw [switch,Equiv.swap_apply_right]
  simp only [minor, restrictedSlater, selectedSet, if_true, Bool.false_eq_true, if_false,
    h₁,h₂,(seventh hn).prop,fill, outputRestrictedMatrix,hm]
  change _ * (if inputExponent π (seventh hn).val + 3 = 6*q+3 then _ else 0) =
    _ * (if inputExponent π (seventh hn).val + 3 = 6*q+3 then _ else 0)
  split
  · rename_i h
    have he : inputExponent π (seventh hn).val = 6*q := by omega
    simp only [physicalWeight, Matrix.of_apply, he]
    simp [boundary]
    ring
  · ring

end FQHEResearch.PairedH04
