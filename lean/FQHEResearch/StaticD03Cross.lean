import FQHEResearch.StaticD01Integral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity

/-! Opposite-pole monomial moments. A fixed number of differentiations
can remove c powers, but the remaining x(1−x) gives a geometric bound. -/

namespace FQHEResearch.StaticD03
open FQHEResearch.StaticD01 Filter Topology MeasureTheory
noncomputable section

/-- The residual powers r,s allow unequal north and south deficits. -/
def crossMoment (c r s N : ℕ) : ℝ :=
  ∫ x : Axis, (x.val * (1 - x.val)) ^ (N-c) * x.val^r * (1 - x.val)^s ∂uniform

theorem crossMoment_bound (c r s N : ℕ) :
    ‖crossMoment c r s N‖ ≤ (1/4 : ℝ) ^ (N-c) := by
  unfold crossMoment
  have h (x : Axis) : ‖(x.val * (1 - x.val)) ^ (N-c) * x.val^r * (1 - x.val)^s‖ ≤
      (1/4 : ℝ) ^ (N-c) := by
    obtain ⟨hx, hx'⟩ := x.prop
    have hy := sub_nonneg.mpr hx'
    have hz : x.val * (1 - x.val) ≤ 1/4 := by nlinarith [sq_nonneg (x.val - 1/2)]
    rw [Real.norm_of_nonneg (by positivity)]
    refine le_trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ hy (sub_le_self _ hx))) ?_
    exact le_trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hx hx'))
      (pow_le_pow_left₀ (mul_nonneg hx hy) hz _)
  simpa using norm_integral_le_of_norm_le_const (μ := uniform) (Eventually.of_forall h)

theorem crossMoment_decay (c r s k : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^k * crossMoment c r s n) atTop (𝓝 0) := by
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one k
    (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num)).div_const ((1/4 : ℝ)^c)
  rw [zero_div] at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tendsto_const_nhds.squeeze' ht (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [eventually_ge_atTop c] with n hn
  rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)^k)]
  refine le_trans (mul_le_mul_of_nonneg_left (crossMoment_bound c r s n) (by positivity)) ?_
  rw [pow_sub₀ _ (by norm_num : (1/4 : ℝ) ≠ 0) hn, mul_div_assoc, div_eq_mul_inv ((1/4 : ℝ)^n)]

/-- A finite expansion after the angular integration. Coefficients can
include bounded orbital normalizations and the finite-flux TK factor. -/
structure CrossTerm where
  loss : ℕ
  north : ℕ
  south : ℕ
  order : ℕ
  coeff : ℝ → ℝ
  regular : ContinuousAt coeff 0

def CrossTerm.eval (a : CrossTerm) (n : ℕ) :=
  a.coeff (1 / n) * ((n:ℝ)^a.order * crossMoment a.loss a.north a.south n)

theorem CrossTerm.decay (a : CrossTerm) : Tendsto a.eval atTop (𝓝 0) := by
  have h := (a.regular.tendsto.comp tendsto_one_div_atTop_nhds_zero_nat).mul
    (crossMoment_decay a.loss a.north a.south a.order)
  rw [mul_zero] at h
  exact h

theorem cross_sum_decay {ι : Type*} [Fintype ι] (a : ι → CrossTerm) :
    Tendsto (fun n => ∑ i, (a i).eval n) atTop (𝓝 0) := by
  simpa using tendsto_finset_sum Finset.univ (fun i _ => (a i).decay)

end
end FQHEResearch.StaticD03