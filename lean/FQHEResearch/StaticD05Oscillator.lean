import FQHEResearch.StaticD05RowBounds

/-! The contact form in the orthogonal outgoing oscillator basis.
Summing over all bit strings counts each spectator four times.
The factors are the D.2 normalization, center radial mass 1/2,
and squared coefficients of the normalized center excitations. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane StaticD01
noncomputable section

abbrev Channel4 := Pattern 4 × Fin 4

def rowWeight (p : ℕ) (i : Fin 4) : ℝ :=
  ![1,1/2,1/2,if p = 1 then 0 else 1] i

def weight (p M : ℕ) (e : Fin 6) (a : Channel4) : ℝ :=
  planeWeight p / 8 * rowWeight p a.2 / (M + index p e a.1 a.2).factorial

def output (p M : ℕ) (e : Fin 6) (a : Channel4) :=
  tensor (M + index p e a.1 a.2) ∘ₗ row p e a.1 a.2

/-- The physical degree is M+1. -/
def cost (p M : ℕ) (e : Fin 6) (F : Wave 4) : ℝ :=
  ∑ a : Channel4, weight p M e a * ‖output p M e a F‖^2

variable {p M B : ℕ} {e : Fin 6} {F G : Wave 4}

theorem weight_nonneg (p M : ℕ) (e : Fin 6) (a : Channel4) : 0 ≤ weight p M e a := by
  have hw (i : Fin 4) : 0 ≤ rowWeight p i := by
    fin_cases i <;> norm_num [rowWeight] <;> split_ifs <;> norm_num
  exact div_nonneg (mul_nonneg (div_nonneg (planeWeight_pos _).le (by norm_num))
    (hw _)) (by positivity)

theorem cost_nonneg (p M : ℕ) (e : Fin 6) (F : Wave 4) : 0 ≤ cost p M e F :=
  Finset.sum_nonneg fun a _ => mul_nonneg (weight_nonneg _ _ _ a) (sq_nonneg _)

theorem cost_analysis (p B : ℕ) (e : Fin 6) (hF : F ∈ Lifts (M+1) 0) :
    (∑ i : Incident e, cost p M e (window (M+1) (B+1) i.val F)) ≤
      (1 + loss (M+1) (B+1)) * cost p M e F := by
  unfold cost
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [← Finset.mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (row_analysis (grade_row p e a.1 a.2)
    (index_le p e a.1 a.2) hF) (weight_nonneg _ _ _ _)

theorem cost_synthesis (p : ℕ) (hF : F ∈ Lifts (M+1) 0)
    (hs : Synthesized (M+1) (B+1) e F) :
    (1 - loss (M+1) (B+1)) * cost p M e F ≤
      ∑ i : Incident e, cost p M e (window (M+1) (B+1) i.val F) := by
  unfold cost
  rw [Finset.mul_sum,Finset.sum_comm (s := Finset.univ (α := Incident e))]
  apply Finset.sum_le_sum
  intro a _
  rw [← Finset.mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (row_synthesis (grade_row p e a.1 a.2)
    (index_le p e a.1 a.2) hF hs) (weight_nonneg _ _ _ _)

end
end FQHEResearch.StaticD05.Four
