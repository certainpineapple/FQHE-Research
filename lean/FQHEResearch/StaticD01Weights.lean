import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace FQHEResearch.StaticD01
noncomputable section

/-- Twice (p−1)! / 2^(p−1), also for p = 1. -/
def planeWeight (p : ℕ) : ℝ := 2 * (Nat.factorial (p - 1) : ℝ) / 2 ^ (p - 1)

def tkRatio (M : ℕ) : ℝ := (M : ℝ) * (M + 1) / (M + 2) ^ 2

/-- D.1 with the paper's finite-sphere TK convention at p = 2. -/
def sphereWeight (p M : ℕ) : ℝ :=
  (if p = 2 then tkRatio M else 1) * (planeWeight p / (M + 1))

theorem planeWeight_pos (p : ℕ) : 0 < planeWeight p := by
  have hf := Nat.factorial_pos (p - 1)
  unfold planeWeight
  positivity

theorem sphereWeight_pos (p M : ℕ) (hM : 0 < M) : 0 < sphereWeight p M := by
  unfold sphereWeight
  have hp := planeWeight_pos p
  unfold tkRatio
  split_ifs <;> positivity

theorem tk_weight (M : ℕ) : sphereWeight 2 M = M / ((M : ℝ) + 2) ^ 2 := by
  norm_num [sphereWeight, planeWeight, tkRatio, Nat.factorial]
  field_simp
  ring

/-- Check the finite-flux ratio on the V₁ channel against the two factors
in the TK convention (s = M/2, omitting the common 1/(4π)). -/
theorem tk_normalization (M : ℕ) (hM : 0 < M) :
    let s := (M : ℝ) / 2
    6 * (2 * s + 1) * (6 * s - 1) / (16 * s ^ 2 - 1) *
      (s * (2 * s + 1) * (4 * s + 1) / (6 * (s + 1) ^ 2 * (6 * s - 1))) =
      tkRatio M * (2 * (M + 1) / (2 * M - 1)) := by
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h₁ : 0 < 16 * ((M : ℝ) / 2) ^ 2 - 1 := by nlinarith
  have h₂ : 0 < 6 * ((M : ℝ) / 2) - 1 := by linarith
  have h₃ : 0 < 2 * (M : ℝ) - 1 := by linarith
  dsimp [tkRatio]
  rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
  ring

end
end FQHEResearch.StaticD01
