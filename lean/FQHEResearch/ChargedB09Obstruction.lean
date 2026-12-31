import FQHEResearch.ChargedB09S0
import FQHEResearch.ChargedB09S2
import FQHEResearch.ChargedB09S3
import FQHEResearch.ChargedB09S4
import FQHEResearch.ChargedB09Dual
import FQHEResearch.ChargedB09Cutoff

/-! A common linear obstruction, without a cutoff on the promoted level.
The probe values are coefficients, not a choice of kernel basis. -/

namespace FQHEResearch.ChargedB09

variable {K : Type*} [CommRing K] [NoZeroDivisors K] [CharZero K]

theorem ordinary_relation {x : ℕ → K} (hx : Highest 0 x) :
    relation (fun p => pairing (liftRows x) (ordinary p)) = 0 := by
  apply of_identity hx (m := 1) (by decide) (u := S0.dual)
  rw [S0.read0,S0.read1,S0.read2,S0.read3]
  exact S0.certificate

theorem single_relation {k : ℕ} {x : ℕ → K} (hk : 2 ≤ k) (hw : SingleWeight k 0 x)
    (hx : Highest k x) :
    relation (fun p => pairing (liftRows x) (single k p)) = 0 := by
  by_cases hl : 4 < k
  · have hz := single_zero hl hw hx
    have he (s : List Term) : pairing (liftRows x) s = 0 := by
      induction s with
      | nil => rfl
      | cons a t ih => rw [pairing, ih, liftRows, hz]; simp
    simp [relation, he]
  have : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases this with rfl|rfl|rfl
  · apply of_identity hx (m := 3) (by decide) (u := S2.dual)
    rw [S2.read0,S2.read1,S2.read2,S2.read3]
    exact S2.certificate
  · apply of_identity hx (m := 1) (by decide) (u := S3.dual)
    rw [S3.read0,S3.read1,S3.read2,S3.read3]
    exact S3.certificate
  · exact S4.fourth hx

end FQHEResearch.ChargedB09
