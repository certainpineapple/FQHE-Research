import FQHEResearch.StaticD03Stationary
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! The three scaled columns of (D.41). We remove the common contact
factor cₚ and clear j! in both the energy and the mass. -/

namespace FQHEResearch.StaticD06
open StaticD03 StaticD03.TK

abbrev I := Fin 3
abbrev Amplitude := I → ℝ
abbrev ProductAmplitude := I → I → ℝ

def first (j : ℕ) : I → ℤ := ![1, -(j+1 : ℤ), (j+1 : ℤ)*(j+2)]
def second (j : ℕ) : I → ℤ := ![0, 2, -4*(j+2 : ℤ)]

def metric (j : ℕ) : I → ℤ := ![1, j+1, 4*(j+1 : ℤ)*(j+2)]

def weight (j : ℕ) (i : I) : ℤ := j.factorial * metric j i

def lastEntry (i l : I) : ℤ := if i = 2 ∧ l = 2 then 1 else 0

/-- Integer Gram matrix j! Kⱼ/cₚ of (D.42). -/
def gram (p j : ℕ) (i l : I) : ℤ :=
  2^j * (first j i * first j l +
    (if j + 2 ≤ p - 1 then second j i * second j l + 8 * lastEntry i l else 0) +
    (if j + 4 ≤ p - 1 then 16 * lastEntry i l else 0))

theorem gram_symm (p j : ℕ) (i l : I) : gram p j i l = gram p j l i := by
  simp only [gram, lastEntry, and_comm (a := i = 2), mul_comm (first j i),
    mul_comm (second j i)]

noncomputable section

def scale (p : ℕ) : ℝ := (p-1).factorial / (2:ℝ)^(p-1)

theorem scale_pos (p : ℕ) : 0 < scale p :=
  div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by positivity)

def w (j : ℕ) (i : I) : ℝ := weight j i

theorem w_pos (j : ℕ) (i : I) : 0 < w j i := by
  have h : (0 : ℝ) < j.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  fin_cases i <;> simp [w, weight, metric] <;> positivity

def single (p j : ℕ) := quad (gram p j)

/-- The ordered jets with their Gaussian moments, in scaled coordinates. -/
theorem single_eq (p j : ℕ) (x : Amplitude) :
    single p j x = (2:ℝ)^j * (
      (x 0 - (j+1:ℝ) * x 1 + (j+1:ℝ)*(j+2)*x 2)^2 +
      (if j + 2 ≤ p - 1 then (2*x 1 - 4*(j+2:ℝ)*x 2)^2 + 8*(x 2)^2 else 0) +
      (if j + 4 ≤ p - 1 then 16*(x 2)^2 else 0)) := by
  simp [single, quad, matrix, gram, first, second, lastEntry, Fin.sum_univ_succ]
  split_ifs <;> ring

theorem single_form (p j : ℕ) : Form (single p j) := by
  refine quad_form fun x => ?_
  rw [← single, single_eq]
  split_ifs <;> positivity

/-- The Kronecker sum, multiplied by j! k! / cₚ. -/
def coupled (p j k : ℕ) := joint (single p j) (single p k) (w j) (w k)

theorem coupled_form (p j k : ℕ) : Form (coupled p j k) :=
  joint_form (single_form p j) (single_form p k) (w_pos j) (w_pos k)

def oneLow : Set Amplitude := {x | x 0 = 1}
def twoLow : Set ProductAmplitude := {x | x 0 0 = 1}

def e (p j : ℕ) := minimum (single p j) oneLow / j.factorial

def together (p j k : ℕ) :=
  minimum (coupled p j k) twoLow / ((j.factorial : ℝ) * k.factorial)

/-- The dimensionless excess dⱼₖ/cₚ. Both lifts may vary in all high coordinates. -/
def excess (p j k : ℕ) := together p j k - e p j - e p k

end
end FQHEResearch.StaticD06
