import FQHEResearch.StaticD03Moments
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination

/-! Exact evaluation of the area moments with x = |v|². -/

namespace FQHEResearch.StaticD03
open StaticD01 MeasureTheory
noncomputable section

private theorem derivative (b : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => (1-x)^(b+1)) (-((b:ℝ)+1) * (1-x)^b) x := by
  simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_neg, mul_one, neg_mul] using ((hasDerivAt_id' x).const_sub 1).pow (b+1)

theorem beta_integral (a b : ℕ) :
    ∫ x : ℝ in (0:ℝ)..1, x^a * (1-x)^b =
      (Nat.factorial a : ℝ) * Nat.factorial b / Nat.factorial (a+b+1) := by
  induction a generalizing b with
  | zero =>
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := 1) (f' := fun x : ℝ => -((b:ℝ)+1) * (1-x)^b)
      (fun x _ => derivative b x) (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_const_mul] at h
    simp at h
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.zero_add, Nat.factorial_succ]
    push_cast
    have hb := Nat.factorial_pos b
    field_simp
    linear_combination -(b.factorial : ℝ) * h
  | succ a ih =>
    have hu (x : ℝ) : HasDerivAt (fun x : ℝ => x^(a+1)) (((a:ℝ)+1) * x^a) x := by
      simpa using (hasDerivAt_id' x).pow (a+1)
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := 0) (b := 1) (u' := fun x : ℝ => ((a:ℝ)+1) * x^a)
      (v' := fun x : ℝ => -((b:ℝ)+1) * (1-x)^b)
      (fun x _ => hu x) (fun x _ => derivative b x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    simp only [mul_assoc, mul_left_comm _ (-((b:ℝ)+1)),
      intervalIntegral.integral_const_mul, ih, sub_self, sub_zero, zero_pow
        (Nat.succ_ne_zero _), mul_zero, zero_mul, zero_sub] at h
    rw [Nat.factorial_succ a, show a+1+b+1 = a+(b+1)+1 by omega]
    rw [Nat.factorial_succ b] at h
    push_cast at h ⊢
    have hc := Nat.factorial_pos (a+(b+1)+1)
    field_simp at h ⊢
    apply mul_left_cancel₀ (by positivity : (b:ℝ) + 1 ≠ 0)
    linear_combination -h

theorem uniform_moment (a b : ℕ) :
    ∫ x : Axis, x.val ^ a * (1-x.val)^b ∂uniform =
      (Nat.factorial a : ℝ) * Nat.factorial b / Nat.factorial (a+b+1) := by
  rw [uniform, integral_subtype_comap measurableSet_Icc (fun x : ℝ => x^a * (1-x)^b),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact beta_integral a b

theorem radial_uniform {N b c a : ℕ} (hn : 0 < N) (hk : a+1 ≤ b*N+c) :
    radial b c a (1/N) = (N:ℝ)^(a+1) *
      ∫ x : Axis, x.val^a * (1-x.val)^(b*N+c-(a+1)) ∂uniform := by
  rw [radial_flux hn hk, uniform_moment, show a+(b*N+c-(a+1))+1 = b*N+c by omega]
  ring

end
end FQHEResearch.StaticD03