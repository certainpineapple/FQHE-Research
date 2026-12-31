import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite sums of (D.19). In the crossing estimate b = 1 − σ. -/

namespace FQHEResearch.StaticD07
noncomputable section

def etaTerm (ρ : ℝ) (D n j : ℕ) : ℝ :=
  (n.choose j : ℝ) * D.choose j * ρ^(n-j)

def tauTerm (b : ℝ) (D n r : ℕ) : ℝ :=
  ((n+D).choose D : ℝ) * ((n+D).choose r : ℝ)^2 / n.choose r * b^(n-r)

def eta (ρ : ℝ) (D n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (D+1), etaTerm ρ D n j

def tau (b : ℝ) (D L n : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (L+1), tauTerm b D n r

variable {ρ b : ℝ} {D L n j r : ℕ}

theorem etaTerm_nonneg (hρ : 0 ≤ ρ) : 0 ≤ etaTerm ρ D n j := by
  unfold etaTerm
  positivity

theorem tauTerm_nonneg (hb : 0 ≤ b) : 0 ≤ tauTerm b D n r := by
  unfold tauTerm
  positivity

theorem eta_nonneg (hρ : 0 ≤ ρ) : 0 ≤ eta ρ D n :=
  Finset.sum_nonneg fun _ _ => etaTerm_nonneg hρ

theorem tau_nonneg (hb : 0 ≤ b) : 0 ≤ tau b D L n :=
  Finset.sum_nonneg fun _ _ => tauTerm_nonneg hb

/-- Ratio of consecutive binomial coefficients, including k = 0. -/
def growth (n k : ℕ) : ℝ := (n+1 : ℝ) / (n+1-k)

theorem growth_pos {k : ℕ} (h : k ≤ n) : 0 < growth n k := by
  have hk : (k:ℝ) ≤ n := by exact_mod_cast h
  exact div_pos (by positivity) (by linarith)

theorem choose_step {k : ℕ} (h : k ≤ n) :
    ((n+1).choose k : ℝ) = growth n k * n.choose k := by
  have hk : (k:ℝ) ≤ n := by exact_mod_cast h
  have hp : 0 < (n+1:ℝ)-k := by linarith
  have he := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_succ_eq n k)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ n+1), Nat.cast_add,
    Nat.cast_one] at he
  rw [growth, div_mul_eq_mul_div, eq_div_iff hp.ne']
  exact he.symm.trans (mul_comm _ _)

theorem growth_le {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ n) : growth n k ≤ growth n l := by
  have h₁ : (l:ℝ) ≤ n := by exact_mod_cast hl
  have h₂ : (k:ℝ) ≤ l := by exact_mod_cast hkl
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

theorem growth_anti {k m : ℕ} (hk : k ≤ n) (hn : n ≤ m) : growth m k ≤ growth n k := by
  have h₁ : (k:ℝ) ≤ n := by exact_mod_cast hk
  have h₂ : (n:ℝ) ≤ m := by exact_mod_cast hn
  rw [growth, growth, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) k)]

end
end FQHEResearch.StaticD07
