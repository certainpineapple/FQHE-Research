import FQHEResearch.StaticD03TKRows0
import FQHEResearch.StaticD03TKRows5
import FQHEResearch.StaticD03TKRows10
import FQHEResearch.StaticD03TKRows15

/-! Cross-check the TK entries using the full exchange sum, including
the constant coefficient of the labelled contact and every spectator. -/

namespace FQHEResearch.StaticD03.TK
open Chart

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

theorem south_raw : ∀ i j, signedRaw edge₂ perm₂ sign₂ (southWord i) (southWord j) =
    2^15 * 2 * south i j := by decide +kernel

theorem north_raw : ∀ i j, signedRaw edge₃ perm₃ sign₃ (northWord i) (northWord j) =
    2^15 * 6 * north i j := by
  intro i j
  have he : alt withThird (northWord i) (northWord j) = 2^16 * north i j := by
    fin_cases i
    · exact row_0 j
    · exact row_1 j
    · exact row_2 j
    · exact row_3 j
    · exact row_4 j
    · exact row_5 j
    · exact row_6 j
    · exact row_7 j
    · exact row_8 j
    · exact row_9 j
    · exact row_10 j
    · exact row_11 j
    · exact row_12 j
    · exact row_13 j
    · exact row_14 j
    · exact row_15 j
    · exact row_16 j
    · exact row_17 j
    · exact row_18 j
  rw [raw_reduced, he]
  ring

theorem south_entry (i j : Fin 6) : entry 2 (southWord i) (southWord j) 0 = south i j / 4 := by
  have h := signedRaw_eq edge₂ edge₂_bij perm₂ sign₂ listing₂ (southWord i) (southWord j)
    (southSmall i)
  rw [south_raw] at h
  push_cast at h
  norm_num [Nat.factorial] at h
  linarith

theorem north_entry (i j : Fin 19) : entry 2 (northWord i) (northWord j) 0 = north i j / 4 := by
  have h := signedRaw_eq edge₃ edge₃_bij perm₃ sign₃ listing₃ (northWord i) (northWord j)
    (northSmall i)
  rw [north_raw] at h
  push_cast at h
  norm_num [Nat.factorial] at h
  linarith

theorem south_realization : energy 2 southWord 0 = dimer := by
  funext x
  rw [dimer_eq]
  simp only [energy, south_entry, quad, matrix, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem north_realization : energy 2 northWord 0 = trimer := by
  funext x
  rw [trimer_eq]
  simp only [energy, north_entry, quad, matrix, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end FQHEResearch.StaticD03.TK