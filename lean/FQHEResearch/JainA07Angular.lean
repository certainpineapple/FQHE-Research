import FQHEResearch.JainA07Radial

/-! The azimuth t is measured in turns, so dt is the normalized
angular measure. Orthogonality follows from the complex exponential
integral on [0,1]. -/

open intervalIntegral
open scoped ComplexConjugate Real
namespace FQHEResearch.JainA07

attribute [local fun_prop] Complex.continuous_conj

noncomputable def phase (t : ℝ) : ℂ := Complex.exp ((2*π*Complex.I) * t)

theorem phase_product (s r : ℕ) (t : ℝ) :
    conj (phase t ^ s) * phase t ^ r =
      Complex.exp ((((r:ℂ)-s)*(2*π*Complex.I)) * t) := by
  rw [phase,← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_conj,← Complex.exp_add]
  simp only [map_mul,map_natCast,map_ofNat,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  ring

theorem phase_integral (s r : ℕ) :
    (∫ t in (0:ℝ)..1, conj (phase t ^ s) * phase t ^ r) = if s = r then 1 else 0 := by
  simp_rw [phase_product]
  by_cases h : s = r
  · subst r; simp
  rw [if_neg h,integral_exp_mul_complex]
  · rw [Complex.ofReal_zero,mul_zero,Complex.exp_zero,Complex.ofReal_one,mul_one,sub_mul,
      Complex.exp_sub,Complex.exp_nat_mul_two_pi_mul_I,Complex.exp_nat_mul_two_pi_mul_I]
    simp
  · have he : (r:ℂ) ≠ s := by exact_mod_cast (Ne.symm h)
    exact mul_ne_zero (sub_ne_zero.mpr he)
      (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)

noncomputable def angular (n : ℕ) (f : ℕ → ℂ) (t : ℝ) :=
  ∑ s ∈ Finset.range (n+1), phase t ^ s * f s

theorem angular_pair (n : ℕ) (f g : ℕ → ℂ) :
    (∫ t in (0:ℝ)..1, conj (angular n f t) * angular n g t) =
      ∑ s ∈ Finset.range (n+1), conj (f s) * g s := by
  simp only [angular,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro s hs
    rw [integral_finset_sum]
    · rw [Finset.sum_eq_single_of_mem s hs]
      · simp_rw [mul_mul_mul_comm (conj (_ ^ s)) (conj (f s))]
        rw [integral_mul_const,phase_integral,if_pos rfl,one_mul]
      · intro r _ hr
        simp_rw [mul_mul_mul_comm (conj (_ ^ r)) (conj (f r))]
        rw [integral_mul_const,phase_integral,if_neg hr,zero_mul]
    · intros; apply Continuous.intervalIntegrable; unfold phase; fun_prop
  · intros; apply Continuous.intervalIntegrable; unfold phase; fun_prop

end FQHEResearch.JainA07