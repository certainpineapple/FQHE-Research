import FQHEResearch.StaticD01Spinor
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Every affine spinor (1,z) occurs, up to a nonzero factor. -/

namespace FQHEResearch.StaticD01
open Complex
noncomputable section

def chartU (s : Axis × Axis) : ℂ := Real.sqrt (1 - s.1.val)

def chartV (s : Axis × Axis) : ℂ :=
  (Real.sqrt s.1.val : ℂ) * exp (((2 * Real.pi * s.2.val : ℝ) : ℂ) * I)

theorem phase_cover (z : ℂ) :
    ∃ t : Axis, exp (((2 * Real.pi * t.val : ℝ) : ℂ) * I) = exp (arg z * I) := by
  have hπ := Real.pi_pos
  have hp : 0 < 2 * Real.pi := by positivity
  have h₁ := arg_le_pi z
  have h₂ := neg_pi_lt_arg z
  by_cases hz : 0 ≤ arg z
  · refine ⟨⟨arg z / (2 * Real.pi), div_nonneg hz hp.le,
      (div_le_one hp).mpr (by linarith)⟩, ?_⟩
    dsimp only
    rw [mul_div_cancel₀ _ hp.ne']
  · refine ⟨⟨(arg z + 2 * Real.pi) / (2 * Real.pi),
      div_nonneg (by linarith) hp.le, (div_le_one hp).mpr (by linarith)⟩, ?_⟩
    dsimp only
    rw [mul_div_cancel₀ _ hp.ne', ofReal_add, add_mul, ofReal_mul, ofReal_ofNat,
      exp_add, exp_two_pi_mul_I, mul_one]

theorem chart_cover (z : ℂ) :
    ∃ s : Axis × Axis, chartU s ≠ 0 ∧ chartV s = chartU s * z := by
  obtain ⟨t,ht⟩ := phase_cover z
  let x := ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2)
  have h : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x < 1 := (div_lt_one h).mpr (by linarith)
  have he : Real.sqrt x = Real.sqrt (1 - x) * ‖z‖ := by
    rw [← Real.sqrt_sq (norm_nonneg z), ← Real.sqrt_mul (sub_nonneg.mpr hx'.le)]
    congr 1
    unfold x
    field_simp
  refine ⟨(⟨x,hx,hx'.le⟩,t), ?_, ?_⟩
  · change (Real.sqrt (1 - x) : ℂ) ≠ 0
    exact ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hx')).ne'
  · change (Real.sqrt x : ℂ) * exp _ = (Real.sqrt (1 - x) : ℂ) * z
    rw [ht, he, ofReal_mul, mul_assoc, norm_mul_exp_arg_mul_I]

end
end FQHEResearch.StaticD01
