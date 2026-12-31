import FQHEResearch.StaticD05Radial
import FQHEResearch.StaticD02Fubini
import FQHEResearch.JainSphereAngular

/-! One standard complex Gaussian on the product of two uniform axes. -/

namespace FQHEResearch.StaticD05.Four
open MeasureTheory StaticD01 StaticD01.Plane JainSphereAngular
noncomputable section

def sample (s : Disk) : ℂ := (Real.sqrt (-Real.log s.1.val) : ℂ) * angle s

theorem angular_zero (m n : ℕ) (hne : m ≠ n) :
    (∫ t, angularMode ((n:ℤ) - m) (2 * Real.pi * t.val) ∂uniform) = 0 := by
  rw [StaticD02.uniform_integral (fun t => angularMode ((n:ℤ)-m) (2 * Real.pi * t)),
    intervalIntegral.integral_comp_mul_left _ (by positivity : 2 * Real.pi ≠ 0),
    mul_zero,mul_one]
  have h := angularIntegral_exact ((n:ℤ)-m)
  rw [if_neg (by omega)] at h
  unfold angularIntegral at h
  rw [h,smul_zero]

theorem angle_pair (s : Disk) (m n : ℕ) :
    star (angle s)^m * angle s^n =
      angularMode ((n:ℤ)-m) (2 * Real.pi * s.2.val) := by
  simp only [angularMode,angle,Complex.star_def,← Complex.exp_conj,← Complex.exp_nat_mul,
    ← Complex.exp_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  push_cast
  ring

theorem sample_sq (s : Disk) : ‖sample s‖^2 = -Real.log s.1.val := by
  have hp := neg_nonneg.mpr (Real.log_nonpos s.1.prop.1 s.1.prop.2)
  rw [sample,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  simp [angle,Complex.norm_exp,Real.sq_sqrt hp]

theorem sample_integral (m n : ℕ) :
    (∫ s, star (sample s)^m * sample s^n ∂μ) =
      if m = n then (n.factorial : ℂ) else 0 := by
  split_ifs with h
  · subst m
    have he (s : Disk) : star (sample s)^n * sample s^n =
        (((-Real.log s.1.val)^n : ℝ) : ℂ) := by
      rw [← mul_pow,mul_comm,Complex.star_def,Complex.mul_conj,
        Complex.normSq_eq_norm_sq,sample_sq,Complex.ofReal_pow]
    simp_rw [he]
    rw [integral_complex_ofReal,μ,integral_fun_fst (fun t : Axis => (-Real.log t.val)^n),measureReal_univ_eq_one,one_smul,
      radial_factorial,Complex.ofReal_natCast]
  · let r (t : Axis) := (Real.sqrt (-Real.log t.val) : ℂ)
    have he (s : Disk) : star (sample s)^m * sample s^n =
        (r s.1 ^ m * r s.1 ^ n) *
          angularMode ((n:ℤ)-m) (2 * Real.pi * s.2.val) := by
      rw [← angle_pair,sample,star_mul,show star (Real.sqrt (-Real.log s.1.val) : ℂ) = _ from
        Complex.conj_ofReal (Real.sqrt (-Real.log s.1.val)),mul_pow,mul_pow]
      unfold r
      ring
    simp_rw [he]
    rw [μ,integral_prod_mul (fun t => r t ^ m * r t ^ n)
      (fun t : Axis => angularMode ((n:ℤ)-m) (2 * Real.pi * t.val)),angular_zero m n h,mul_zero]

end
end FQHEResearch.StaticD05.Four
