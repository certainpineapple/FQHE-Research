import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Data.Nat.Choose.Basic

/-! Paper I, Eq. (103). The radial coordinate on the sphere is
x = |w|²/(1+|w|²). The integral with integer exponents follows by
parts, including the two endpoints of each multiplet. -/

open intervalIntegral
open scoped Interval
namespace FQHEResearch.JainA07

noncomputable def radial (s t : ℕ) : ℝ :=
  ∫ x in (0:ℝ)..1, x^s * (1-x)^t

theorem radial_step (s t : ℕ) :
    ((s:ℝ)+1) * radial s (t+1) = ((t:ℝ)+1) * radial (s+1) t := by
  have hu : ∀ x ∈ [[(0:ℝ),1]], HasDerivAt (fun y : ℝ => y^(s+1))
      (((s:ℝ)+1) * x^s) x := by
    intro x _
    simpa using (hasDerivAt_id' x).pow (s+1)
  have hv : ∀ x ∈ [[(0:ℝ),1]], HasDerivAt (fun y : ℝ => (1-y)^(t+1))
      (-((t:ℝ)+1) * (1-x)^t) x := by
    intro x _
    rw [neg_mul]
    simpa using ((hasDerivAt_id' x).const_sub 1).pow (t+1)
  have h := integral_mul_deriv_eq_deriv_mul hu hv ?_ ?_
  · simp only [sub_self,zero_pow (Nat.succ_ne_zero _),zero_mul,mul_zero,sub_zero,
      zero_sub,mul_assoc,mul_left_comm _ (-((t:ℝ)+1)),integral_const_mul] at h
    rw [neg_mul] at h
    exact (neg_inj.mp h).symm
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem radial_factorial (s t : ℕ) :
    ((s+t+1).factorial:ℝ) * radial s t = (s.factorial:ℝ) * t.factorial := by
  induction t generalizing s with
  | zero =>
    simp only [radial,pow_zero,mul_one,integral_pow,one_pow,
      zero_pow (Nat.succ_ne_zero _),sub_zero,add_zero,Nat.factorial_succ,
      Nat.factorial_zero,Nat.cast_one,Nat.cast_mul,Nat.cast_add]
    field_simp
  | succ t ih =>
    have ht := ih (s+1)
    rw [show s+1+t+1 = s+(t+1)+1 by omega,Nat.factorial_succ s] at ht
    push_cast at ht
    rw [Nat.factorial_succ t]
    push_cast
    apply mul_left_cancel₀ (show (s:ℝ)+1 ≠ 0 by positivity)
    rw [mul_left_comm,radial_step,mul_left_comm _ ((t:ℝ)+1),ht]
    ring

theorem radial_choose (n s : ℕ) (hs : s ≤ n) :
    ((n:ℝ)+1) * radial s (n-s) = ((n.choose s:ℝ))⁻¹ := by
  have h := radial_factorial s (n-s)
  rw [Nat.add_sub_of_le hs,Nat.factorial_succ] at h
  push_cast at h
  have hc := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_factorial_mul_factorial hs)
  push_cast at hc
  rw [← one_div,eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos hs).ne')]
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial:ℝ) ≠ 0)
  rw [← mul_assoc,← mul_assoc,mul_comm _ ((n:ℝ)+1),h,mul_one]
  rw [← hc]
  ring

end FQHEResearch.JainA07