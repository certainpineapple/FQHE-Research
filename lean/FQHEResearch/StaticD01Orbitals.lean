import FQHEResearch.StaticD01Chart
import FQHEResearch.StaticD01Contact
import FQHEResearch.ChargedMultiplyMatrix
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases

/-! Independence of homogeneous single-particle orbitals on the real sphere. -/

namespace FQHEResearch.StaticD01
open Polynomial
noncomputable section

theorem separate_linear (f g : ℂ[X]) (h : ∀ z : ℂ, f.eval z + g.eval z * star z = 0) :
    f = 0 ∧ g = 0 := by
  have h₁ : f + g * X = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
    rintro _ ⟨t,rfl⟩
    simpa only [IsRoot, eval_add, eval_mul, eval_X, Complex.star_def, Complex.conj_ofReal]
      using h t
  have h₂ : f - g * X = 0 := by
    have hi : Function.Injective (fun t : ℝ => (t : ℂ) * Complex.I) :=
      fun _ _ he => Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero he)
    apply eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨t,rfl⟩
    change (f - g * X).eval ((t : ℂ) * Complex.I) = 0
    rw [eval_sub, eval_mul, eval_X]
    simpa only [IsRoot, eval_sub, eval_mul, eval_X, Complex.star_def, map_mul,
      Complex.conj_ofReal, Complex.conj_I, mul_neg, sub_eq_add_neg] using h (t * Complex.I)
  have h₃ : g * X = 0 := by
    have h₄ : (2 : ℂ[X]) * (g * X) = 0 := by
      rw [two_mul]
      exact (congrArg (· + g * X) (sub_eq_zero.mp h₂).symm).trans h₁
    exact (mul_eq_zero.mp h₄).resolve_left (by norm_num)
  exact ⟨by simpa [h₃] using h₁, (mul_eq_zero.mp h₃).resolve_right X_ne_zero⟩

variable {M : ℕ}

def mode (s : Axis × Axis) (l : Label M) : ℂ :=
  orbital (chartU s) (chartV s) (star (chartU s)) (star (chartV s)) l

theorem mode_affine (s : Axis × Axis) (z : ℂ) (hs : chartV s = chartU s * z)
    (l : Label M) :
    mode s l = chartU s ^ (M+1) * star (chartU s) *
      (z ^ l.2.val * (if l.1 = 0 then 1 else star z)) := by
  have he : M + 1 - l.2.val + l.2.val = M + 1 := by omega
  unfold mode orbital
  rw [hs, star_mul, mul_pow, ← mul_assoc, ← pow_add, he]
  split_ifs <;> ring

theorem mode_independent (t : Label M → ℂ)
    (ht : ∀ s, ∑ l, t l * mode s l = 0) : ∀ l, t l = 0 := by
  let f := fun i : Fin 2 => chargedCoefficientPolynomial (fun k => t (i,k))
  have hz (z : ℂ) : (f 0).eval z + (f 1).eval z * star z = 0 := by
    obtain ⟨s,hu,hv⟩ := chart_cover z
    have hh := ht s
    have hc : chartU s ^ (M+1) * star (chartU s) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hu) (star_ne_zero.mpr hu)
    apply (mul_eq_zero.mp (show chartU s ^ (M+1) * star (chartU s) *
      ((f 0).eval z + (f 1).eval z * star z) = 0 from ?_)).resolve_left hc
    rw [← hh, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [mode_affine s z hv, f, chargedCoefficientPolynomial, eval_finset_sum, eval_mul,
      eval_C, eval_pow, eval_X, Finset.sum_mul, mul_add, Finset.mul_sum, if_true, show (1 : Fin 2) ≠ 0 by decide,
      if_false]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  have hf := separate_linear _ _ hz
  rintro ⟨i,k⟩
  have he : f i = 0 := by fin_cases i <;> [exact hf.1; exact hf.2]
  have h := congrArg (fun p : ℂ[X] => p.coeff k.val) he
  simpa only [f, chargedCoefficientPolynomial_coeff, coeff_zero] using h

end
end FQHEResearch.StaticD01
