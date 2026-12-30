import FQHEResearch.StaticD03Stationary
import FQHEResearch.StaticD03TKPositive
import FQHEResearch.StaticD03TKSolutions

/-! Minima in the full 19- and 114-dimensional TK blocks.
The metric of the input is 2 and the integer contact scale is 4. -/

namespace FQHEResearch.StaticD03.TK
noncomputable section

def basis {n : ℕ} [NeZero n] (i : Fin n) : ℝ := if i = 0 then 1 else 0

def yA (i : Fin 19) : ℝ := (singleLift i : ℝ) / 67500

def yAB (i : Fin 19) (j : Fin 6) : ℝ := (jointLift i j : ℝ) / 484889681002212

def yB (j : Fin 6) : ℝ := (nullLift j : ℝ) / 14

theorem dot_north (x : Fin 19 → ℝ) :
    ∑ i, x i * matrix north yA i = x 0 * (114696 / 67500) := by
  have ht (i : Fin 19) : matrix north yA i = (if i = 0 then 114696 else 0 : ℝ) / 67500 := by
    have h := congrArg (Int.cast (R := ℝ)) (single_equations i)
    simpa [matrix, yA, ← mul_div_assoc, ← Finset.sum_div, cast_isum] using
      congrArg (fun a : ℝ => a / 67500) h
  simp [ht, ite_div, mul_ite]

theorem dot_joint (x : Fin 19 → Fin 6 → ℝ) :
    (∑ i, ∑ j, x i j * action north south northMass southMass yAB i j) =
      x 0 0 * (1048413909635640 / 484889681002212) := by
  have ht (i : Fin 19) (j : Fin 6) : action north south northMass southMass yAB i j =
      (if i = 0 ∧ j = 0 then 1048413909635640 else 0 : ℝ) / 484889681002212 := by
    have h' := congrArg (Int.cast (R := ℝ)) (joint_equations i j)
    simpa [action, northMass, southMass, matrix, yAB, ← mul_div_assoc, ← Finset.sum_div,
      ← add_div, cast_isum] using congrArg (fun a : ℝ => a / 484889681002212) h'
  simp [ht, ite_div, mul_ite, ite_and]

theorem south_null : yB ∈ fixed {0} basis ∧ quad south yB = 0 := by
  have ht (j : Fin 6) : matrix south yB j = 0 := by
    have h' := congrArg (Int.cast (R := ℝ)) (null_equations j)
    simpa [matrix, yB, ← mul_div_assoc, ← Finset.sum_div, cast_isum] using
      congrArg (fun a : ℝ => a / 14) h'
  constructor
  · rintro i (rfl : i = 0)
    norm_num [yB, null_low, basis]
  · simp [quad, ht]

theorem north_minimum :
    minimum (quad north) (fixed {0} basis) = 114696 / 67500 := by
  have hy : yA 0 = 1 := by norm_num [yA, single_low]
  refine stationary north_form.nonneg (y := yA) ?_ ?_ ?_
  · rintro i (rfl : i = 0)
    simpa [basis] using hy
  · rw [quad, dot_north, hy, one_mul]
  · intro x hx
    rw [quad_sub north_symm, dot_north, hx 0 rfl, basis, if_pos rfl, one_mul]

theorem joint_minimum :
    minimum combined (both {0} {0} basis basis) = 1048413909635640 / 484889681002212 := by
  have hy : yAB 0 0 = 1 := by norm_num [yAB, joint_low]
  refine stationary combined_form.nonneg (y := yAB) ?_ ?_ ?_
  · rintro i (rfl : i = 0) j (rfl : j = 0)
    simpa [basis] using hy
  · have h' := dot_joint yAB
    rw [joint_dot, hy, one_mul] at h'
    exact h'
  · intro x hx
    unfold combined
    rw [joint_sub north_symm south_symm, dot_joint, hx 0 rfl 0 rfl]
    simp [basis]

/-- The D03 constant computed from the two constrained minima. -/
theorem tk_exact :
    (minimum combined (both {0} {0} basis basis) -
      minimum (quad north) (fixed {0} basis)) / 8 = 54130344250743 / 935358180945625 := by
  rw [joint_minimum, north_minimum]
  norm_num

end
end FQHEResearch.StaticD03.TK