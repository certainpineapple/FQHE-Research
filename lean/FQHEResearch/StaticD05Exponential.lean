import FQHEResearch.StaticD05Window
import Mathlib.Analysis.SpecificLimits.Normed

/-! Absorb the linear bare-energy bound into a geometric envelope.
M+1 is the actual angular degree, including in the final exponent. -/

namespace FQHEResearch.StaticD05.Four
open Filter
noncomputable section

def envelope (B : ℕ) : ℝ := 40000 * (4^(B+5) : ℝ)^2

theorem envelope_pos (B : ℕ) : 0 < envelope B := by unfold envelope; positivity

theorem shift_power (M : ℕ) :
    (3/4 : ℝ)^(M+1-3) ≤ 2 * (3/4 : ℝ)^M := by
  have h : M ≤ M+1-3+2 := by omega
  have he := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num : (3:ℝ)/4 ≤ 1) h
  rw [pow_add] at he
  linarith [show 0 ≤ (3/4 : ℝ)^(M+1-3) by positivity]

theorem absorb (M : ℕ) :
    (M+1 : ℝ) * (3/4 : ℝ)^M ≤ 6 * (7/8 : ℝ)^M := by
  have h : (M+1 : ℝ) ≤ 6*(7/6 : ℝ)^M := by
    have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1/6) M
    rw [show (1:ℝ)+1/6 = 7/6 by norm_num] at hb
    linarith
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (3/4 : ℝ)^M)).trans_eq
  rw [mul_assoc,← mul_pow]
  norm_num

theorem exponential (M B : ℕ) :
    loss (M+1) (B+1) * (384 * (M+1 : ℝ)) ≤ envelope B * (7/8 : ℝ)^(M+1) := by
  unfold loss error envelope
  calc
    _ ≤ 7 * ((4^(B+5) : ℝ)^2 * (2 * (3/4 : ℝ)^M)) * (384 * (M+1 : ℝ)) := by
      have h := shift_power M
      gcongr
    _ = (4^(B+5) : ℝ)^2 * 5376 * ((M+1 : ℝ) * (3/4 : ℝ)^M) := by ring
    _ ≤ (4^(B+5) : ℝ)^2 * 5376 * (6 * (7/8 : ℝ)^M) :=
      mul_le_mul_of_nonneg_left (absorb M) (by positivity)
    _ ≤ _ := by
      rw [pow_succ (7/8 : ℝ)]
      linarith only [show 0 ≤ (4^(B+5) : ℝ)^2 * (7/8 : ℝ)^M by positivity]

theorem small_loss (B : ℕ) : ∀ᶠ M : ℕ in atTop, loss (M+1) (B+1) < 1 := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 7/8) (by norm_num : (7:ℝ)/8 < 1)).const_mul (envelope B)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with M h
  apply lt_of_le_of_lt _ h
  apply le_trans _ ((exponential M B).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ M)) (envelope_pos B).le))
  exact le_mul_of_one_le_right (loss_nonneg _ _) (by linarith [Nat.cast_nonneg (α := ℝ) M])

end
end FQHEResearch.StaticD05.Four
