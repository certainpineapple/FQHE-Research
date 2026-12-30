import FQHEResearch.JainA07OrderedBlock
import FQHEResearch.JainA07Readout

/-! Equations (90), (91), (99), (110) and (111). The three columns
with their original coefficients yield the six-particle readout on
the complete exchange space, including all lower channels. -/

open MvPolynomial
namespace FQHEResearch.JainA07
open JainA02RelativeIdeal JainA02GlobalRaise JainA02PhysicalHilbert
open JainA01LocalRieszDirection JainA06

variable {p M : ℕ}

noncomputable def B (p M : ℕ) (u : Label 5) (F : P 5) :=
  ∑ r ∈ Finset.range (limit p+1),
    Polynomial.C (factor (sixSpin p M) r) * orderedBlock M u r F

theorem B_move (p M : ℕ) (u : Label 5) (F : P 5) :
    Polynomial.derivative (B p M u F) = B p M u (globalRaise F) := by
  simp only [B,map_sum,Polynomial.derivative_C_mul,orderedBlock_move]

theorem B_zero (p : ℕ) (u : Label 5) (f : H 5 M) :
    (B p M u (polynomial f).val).coeff 0 =
      ∑ r ∈ Finset.range (limit p+1), b (sixSpin p M) r * coeff u (polynomial (block r f)).val := by
  rw [B,Polynomial.finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro r _
  rw [Polynomial.coeff_C_mul,← orderedBlock_coeff,b,← mul_assoc,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

noncomputable def sixD (p M : ℕ) (F : P 5) :=
  if 5*p+1 ≤ M then ∑ z : Bool × Bool,
    Polynomial.C (ellWeight p z) * B p M (label16 p z.1 z.2) F
  else 0

theorem sixD_move (p M : ℕ) (F : P 5) :
    Polynomial.derivative (sixD p M F) = sixD p M (globalRaise F) := by
  unfold sixD
  split
  · simp only [map_sum,Polynomial.derivative_C_mul,B_move]
  · exact map_zero _

theorem sixD_zero (hp : 1 ≤ p) {f : H 5 M} (hf : f ∈ exchangeSpace p M) :
    (sixD p M (polynomial f).val).coeff 0 = @inner ℂ _ _ (localDirection p M) f := by
  by_cases hM : 5*p+1 ≤ M
  · rw [sixD,if_pos hM,highest_read hp hM hf,Polynomial.finset_sum_coeff]
    simp only [Polynomial.coeff_C_mul,B_zero,ellLocal,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro z _
    rw [mul_left_comm]
    rfl
  · rw [sixD,if_neg hM,Polynomial.coeff_zero,six_absent (lt_of_not_ge hM),inner_zero_left]

theorem six_readout (hp : 1 ≤ p) (M : ℕ) :
    Readout (sixDirection p M) (sixD p M) (exchangeSpace p M) :=
  ⟨fun _ h => up_exchange h,fun _ h => sixD_zero hp h,sixD_move p M⟩

theorem sixD_eq (hp : 1 ≤ p) {f : H 5 M} (hf : f ∈ exchangeSpace p M) :
    sixD p M (polynomial f).val = differential (sixDirection p M) (polynomial f).val := by
  apply Polynomial.ext
  intro r
  rw [(six_readout hp M).coeff hf,(differential_readout _).coeff (show f ∈ (⊤ : Submodule ℂ (H 5 M)) from Submodule.mem_top)]

end FQHEResearch.JainA07