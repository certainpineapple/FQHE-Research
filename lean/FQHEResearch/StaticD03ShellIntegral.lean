import FQHEResearch.StaticD03WorldMetric

/-! Uniform spinor integrals for the two shells. The physical
angular sectors shared by both levels have a zero cross term. -/

namespace FQHEResearch.StaticD03.Sphere
open StaticD01 MeasureTheory Chart
noncomputable section

def beta (a b : ℕ) := ∫ x : Axis, x.val^a * (1-x.val)^b ∂uniform

theorem beta_step (a b : ℕ) :
    (a+b+2:ℝ) * beta (a+1) b = (a+1:ℝ) * beta a b := by
  unfold beta
  rw [uniform_moment, uniform_moment, show a+1+b+1 = a+b+1+1 by omega,
    Nat.factorial_succ (a+b+1), Nat.factorial_succ a]
  push_cast
  have := Nat.factorial_pos (a+b+1)
  rw [show (a:ℝ)+b+1+1 = a+b+2 by ring]
  field_simp
  ring

private theorem integrable_axis {f : Axis → ℝ} (hf : Continuous f) : Integrable f uniform :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem shells_orthogonal (a b : ℕ) :
    ∫ x : Axis, x.val^a * (1-x.val)^b * ((a+b+2:ℝ)*x.val - (a+1:ℝ)) ∂uniform = 0 := by
  have he (x : Axis) : x.val^a * (1-x.val)^b * ((a+b+2:ℝ)*x.val - (a+1:ℝ)) =
      (a+b+2:ℝ) * (x.val^(a+1)*(1-x.val)^b) - (a+1:ℝ)*(x.val^a*(1-x.val)^b) := by ring
  simp_rw [he]
  rw [integral_sub, integral_const_mul, integral_const_mul]
  · exact sub_eq_zero.mpr (beta_step a b)
  all_goals apply integrable_axis; fun_prop

theorem excited_variance (a b : ℕ) :
    ∫ x : Axis, x.val^a * (1-x.val)^b * ((a+b+2:ℝ)*x.val - (a+1:ℝ))^2 ∂uniform =
      (a+b+2:ℝ) * beta (a+1) (b+1) := by
  let y (x : Axis) := (a+b+2:ℝ)*x.val - (a+1:ℝ)
  have he (x : Axis) : x.val^a * (1-x.val)^b * y x ^ 2 =
      (a+b+2:ℝ) * (x.val^(a+1)*(1-x.val)^b * ((a+1+b+2:ℝ)*x.val - (a+1+1:ℝ))) -
      (a+1:ℝ) * (x.val^a*(1-x.val)^b * y x) +
      (a+b+2:ℝ) * (x.val^(a+1)*(1-x.val)^(b+1)) := by unfold y; ring
  change ∫ x : Axis, x.val^a * (1-x.val)^b * y x ^ 2 ∂uniform = _
  simp_rw [he]
  rw [integral_add, integral_sub, integral_const_mul, integral_const_mul, integral_const_mul]
  · have h₁ := shells_orthogonal (a+1) b
    push_cast at h₁
    unfold y beta
    rw [h₁, shells_orthogonal, mul_zero, mul_zero, sub_zero, zero_add]
  all_goals apply integrable_axis; try unfold y
  all_goals fun_prop

end
end FQHEResearch.StaticD03.Sphere